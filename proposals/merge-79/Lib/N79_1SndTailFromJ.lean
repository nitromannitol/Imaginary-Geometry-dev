import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.N79_1SndLine2Root
import IGBlueprint.Lib.N79_1SndTailRoot
import IGBlueprint.Lib.N79_1SndRayBase
import IGBlueprint.Lib.N79_1SndPinch
import IGBlueprint.Lib.N79_1SndPhiBar
import IGBlueprint.Lib.N79_1SndRayCarried
import IGBlueprint.Lib.N79_1SndLift
import IGBlueprint.Lib.N79_1SndGraphBack

/-! `TailShape` and `SecondRemainder` from `linesGiven` and `JExtends`: the rest of line 2 of `I` is lifted to the grown cut
along the stopped lines of the grown cut, so that it follows the field of the grown cut. -/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Back

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2
  IGBlueprint.Root79Tail MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint.Lib.N62_7Fin
open Complex Metric IGBlueprint.Lib.N79_1RingEdge
open scoped NNReal ENNReal Real Classical

/-- Where line 1 lands, a landed line 2 of `I` continues as a landed line 2 of the grown cut. -/
def TailGraph (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ G, I.graphAt p h true G →
    ∃ H, J.graphAt p (restrictField J.window h) true H ∧ Continues I J Φ G H

/-- A path into a compact set on which `P` is injective is continuous if its image under `P` is. -/
theorem cont_of_inj {K : Set ℂ} (hK : IsCompact K) {P : ℂ → Sph} (hP : ContinuousOn P K) (hi : InjOn P K)
    {l : ℝ → ℂ} {S : Set ℝ} (hl : MapsTo l S K) (hc : ContinuousOn (fun s => P (l s)) S) : ContinuousOn l S := by
  intro x hx
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · exact eventually_mem_nhdsWithin.mono fun s hs => hl hs
  · intro y hy hcl
    set L : Filter ℝ := comap l (𝓝 y) ⊓ 𝓝[S] x with hL
    haveI : L.NeBot := by
      have : (map l L).NeBot := by
        rw [hL, Filter.push_pull']
        exact hcl
      exact Filter.NeBot.of_map this
    have ly : Tendsto l L (𝓝 y) := tendsto_comap.mono_left inf_le_left
    have inS : ∀ᶠ s in L, s ∈ S := (inf_le_right : L ≤ _) self_mem_nhdsWithin
    have a : Tendsto (fun s => P (l s)) L (𝓝 (P y)) :=
      (hP y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ly, inS.mono fun s hs => hl hs⟩)
    have b : Tendsto (fun s => P (l s)) L (𝓝 (P (l x))) := (hc x hx).mono_left (inf_le_right : L ≤ _)
    exact hi hy (hl hx) (tendsto_nhds_unique a b)

/-- A simple curve which runs along an injective path from its start is an initial part of the curve of the path. -/
theorem piece_of {E : ℝ → Sph} (Ec : ContinuousOn E (Icc (0 : ℝ) 1)) (Ei : InjOn E (Icc (0 : ℝ) 1)) :
    ∃ φ : ℝ → ℝ, Clocked E φ ∧ StrictMonoOn φ (Icc (0 : ℝ) 1) ∧ ∀ c : Curve, c.Simple → ∀ v ∈ Ioc (0 : ℝ) 1,
      c.run 0 = E 0 → c.run 1 = E v → c.run '' Icc (0 : ℝ) 1 ⊆ E '' Icc 0 v → (Curve.ofFun E).part 0 (φ v) = c := by
  obtain ⟨φ, hφ⟩ := exists_clocked Ec
  have φm : StrictMonoOn φ (Icc (0 : ℝ) 1) := by
    refine hφ.strict fun a b a0 ab b1 => ⟨b, ⟨ab.le, le_rfl⟩, fun e => ?_⟩
    exact ab.ne' (Ei ⟨a0.trans ab.le, b1⟩ ⟨a0, ab.le.trans b1⟩ e)
  refine ⟨φ, hφ, φm, fun c hc v vI h0 h1 htr => ?_⟩
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have vm : v ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self vI
  have Gs : (Curve.ofFun E).Simple := (IGBlueprint.Lib.N79_1Lift.simple_ends Ec Ei).1
  have G0 : (Curve.ofFun E).run 0 = E 0 := (ends_of Ec).1
  have c1 : c = Curve.ofFun (fun y => E (v*y)) := eq_piece hc Ec Ei vI h0 h1 htr
  have φv : φ v ∈ Icc (0 : ℝ) 1 := hφ.maps vm
  have vpos : 0 < φ v := by
    have := φm z01 vm vI.1
    rwa [hφ.toClk.zero] at this
  have c2 : (Curve.ofFun E).part 0 (φ v) = Curve.ofFun (fun y => E (v*y)) := by
    have run : ∀ y ∈ Icc (0 : ℝ) 1, ((Curve.ofFun E).part 0 (φ v)).run y = (Curve.ofFun E).run (φ v * y) :=
      fun y hy => IGBlueprint.Lib.N27_1.CurveSplit.run_part0 (Curve.ofFun E) φv hy
    have simple : ((Curve.ofFun E).part 0 (φ v)).Simple := by
      intro a ha b hb e
      rw [run a ha, run b hb] at e
      exact mul_left_cancel₀ vpos.ne' (Gs (unitInterval.mul_mem φv ha) (unitInterval.mul_mem φv hb) e)
    refine eq_piece simple Ec Ei vI ?_ ?_ ?_
    · rw [run 0 z01, mul_zero]; exact G0
    · rw [run 1 o01, mul_one]; exact hφ.run v vm
    · rintro _ ⟨a, ha, rfl⟩
      rw [run a ha]
      have mem : φ v * a ∈ Icc (φ 0) (φ v) := by
        rw [hφ.toClk.zero]
        exact ⟨mul_nonneg vpos.le ha.1, mul_le_of_le_one_right vpos.le ha.2⟩
      obtain ⟨r, hr, e⟩ := intermediate_value_Icc vm.1 (hφ.cont.mono (Icc_subset_Icc_right vm.2)) mem
      refine ⟨r, hr, ?_⟩
      rw [← e]; exact (hφ.run r ⟨hr.1, hr.2.trans vm.2⟩).symm
  rw [c2, ← c1]

/-- A curve whose points before the end all lie on initial stopped lines follows the field. -/
theorem follows_of_initial (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (G : Curve)
    (initial : ∀ x ∈ Ico (0 : ℝ) 1, ∃ τ : ℝ, x < τ ∧ τ ∈ Icc (0 : ℝ) 1 ∧ I.lineBefore p h s (G.part 0 τ)) :
    I.follows p h s G := by
  refine (follows_iff p I h s G).2 ⟨?_, ?_⟩
  · intro x hx hstrip
    obtain ⟨τ, xτ, τI, line⟩ := initial x ⟨hx.1.le, hx.2⟩
    have τ0 : 0 < τ := hx.1.trans xτ
    have y01 : x/τ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx.1 τ0, (div_lt_one τ0).2 xτ⟩
    have run : (G.part 0 τ).run (x/τ) = G.run x := by
      rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 G τI (Ioo_subset_Icc_self y01), mul_div_cancel₀ _ τ0.ne']
    have F := ((follows_iff p I h s _).1 line.2.2.2.2).1 (x/τ) y01 (by rw [run]; exact hstrip)
    obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, a0, a1, a2, a3, a4⟩ := F
    have aI : a ∈ unitInterval := ⟨a0.le, (a1.trans (a2.trans a3)).le⟩
    have bI : b ∈ unitInterval := ⟨(a0.trans (a1.trans a2)).le, a3.le⟩
    rw [part_part G τI aI bI] at a4
    refine ⟨c, z, δ, η, ε, τ*a, τ*b, h1, h2, h3, h4, h5, h6, h7, mul_pos τ0 a0, ?_, ?_, ?_, a4⟩
    · have := (lt_div_iff₀ τ0).1 a1; linarith
    · have := (div_lt_iff₀ τ0).1 a2; linarith
    · exact (mul_lt_of_lt_one_right τ0 a3).trans_le τI.2
  · intro x hx hbase
    obtain ⟨τ, xτ, τI, line⟩ := initial x hx
    have τ0 : 0 < τ := hx.1.trans_lt xτ
    have y01 : x/τ ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hx.1 τ0.le, (div_lt_one τ0).2 xτ⟩
    have run : (G.part 0 τ).run (x/τ) = G.run x := by
      rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 G τI (Ico_subset_Icc_self y01), mul_div_cancel₀ _ τ0.ne']
    have F := ((follows_iff p I h s _).1 line.2.2.2.2).2 (x/τ) y01 (by rw [run]; exact hbase)
    obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, a2, a3, a4⟩ := F
    have ab : a ≤ x/τ ∧ 0 ≤ a := by
      rcases h4 with ⟨e, rfl, -⟩ | ⟨a0, a1, -⟩
      · exact ⟨y01.1, le_rfl⟩
      · exact ⟨a1.le, a0.le⟩
    have aI : a ∈ unitInterval := ⟨ab.2, ab.1.trans y01.2.le⟩
    have bI : b ∈ unitInterval := ⟨y01.1.trans a2.le, a3.le⟩
    rw [part_part G τI aI bI] at a4
    refine ⟨c, ε, y, τ*a, τ*b, h1, h2, h3, ?_, h5, ?_, ?_, a4⟩
    · rcases h4 with ⟨e, a0, ey⟩ | ⟨a0, a1, ex⟩
      · refine Or.inl ⟨?_, by rw [a0, mul_zero], ey⟩
        rcases (div_eq_zero_iff.1 e) with h' | h'
        · exact h'
        · exact absurd h' τ0.ne'
      · refine Or.inr ⟨mul_pos τ0 a0, ?_, ex⟩
        have := (lt_div_iff₀ τ0).1 a1; linarith
    · have := (div_lt_iff₀ τ0).1 a2; linarith
    · exact (mul_lt_of_lt_one_right τ0 a3).trans_le τI.2

/-- The tail of `G` from its continuous lift `l` to the strip of `J`. -/
theorem isTail_of_lift {I J : AnnularCut} {A G : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ)
    (hc : Closes I J Φ Φc) (Gs : G.Simple) (Gf : G.finish ∈ I.oneEdge) (Gft : G.firstTime I.oneEdge = 1)
    {T₀ : ℝ} (hT₀ : T₀ ∈ Ico (0 : ℝ) 1) {l : ℝ → ℂ} (lc : ContinuousOn l (Icc T₀ 1))
    (l0 : l T₀ = J.force * Complex.I) (hl : ∀ t ∈ Icc T₀ 1, l t ∈ closedStrip J.modulus ∧ G.run t = pt (Φc (l t))) :
    IsTail I J Φ G (Curve.ofFun fun s => pt (l (T₀ + (1 - T₀) * s))) := by
  have mJ : 0 < J.modulus := hg.markJ.2.2.2.1
  set af : ℝ → ℝ := fun s => T₀ + (1 - T₀) * s with haf
  have d0 : 0 < 1 - T₀ := by linarith [hT₀.2]
  have afm : MapsTo af unitInterval (Icc T₀ 1) := by
    intro s hs
    have h0 : 0 ≤ s := hs.1
    have h1' : s ≤ 1 := hs.2
    constructor
    · show T₀ ≤ T₀ + (1 - T₀) * s
      nlinarith
    · show T₀ + (1 - T₀) * s ≤ 1
      nlinarith
  have afc : Continuous af := by fun_prop
  set F : ℝ → Sph := fun s => pt (l (af s)) with hF
  have Fc : ContinuousOn F unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (lc.comp afc.continuousOn afm)
  have m01 : ∀ t ∈ Icc T₀ 1, t ∈ unitInterval := fun t ht => ⟨hT₀.1.trans ht.1, ht.2⟩
  have Fi : InjOn F unitInterval := by
    intro a ha b hb e
    have e' : l (af a) = l (af b) := OnePoint.coe_injective e
    have : G.run (af a) = G.run (af b) := by rw [(hl _ (afm ha)).2, (hl _ (afm hb)).2, e']
    have := Gs (m01 _ (afm ha)) (m01 _ (afm hb)) this
    exact mul_left_cancel₀ d0.ne' (add_left_cancel this)
  obtain ⟨Hs, H0, H1, Htr, Hft⟩ := IGBlueprint.Lib.N79_1Lift.simple_ends Fc Fi
  set H := Curve.ofFun F with hH
  have af0 : af 0 = T₀ := by simp [haf]
  have af1 : af 1 = 1 := by simp [haf]
  have T1 : (1 : ℝ) ∈ Icc T₀ 1 := ⟨hT₀.2.le, le_rfl⟩
  have Hstart : H.start = J.start true := by
    rw [H0]
    show pt (l (af 0)) = _
    rw [af0, l0]
    rfl
  -- only the last point is on the outer edge
  have end1 : (l 1).re = J.modulus := by
    obtain ⟨v, hv, ev⟩ := Gf
    have : pt v = pt (Φc (l 1)) := ev.trans (hl 1 T1).2
    have vv := OnePoint.coe_injective this
    refine (hc.edge _ (hl 1 T1).1).2 ?_
    rw [← vv]
    exact hv
  have onEdge : F 1 ∈ J.oneEdge := by
    show pt (l (af 1)) ∈ J.oneEdge
    rw [af1]
    exact ⟨l 1, end1, rfl⟩
  have only : ∀ s ∈ unitInterval, F s ∈ J.oneEdge → s = 1 := by
    intro s hs ⟨w, hw, e⟩
    have ww : w = l (af s) := OnePoint.coe_injective e
    have re : (l (af s)).re = J.modulus := ww ▸ hw
    have im : (Φc (l (af s))).re = I.modulus := (hc.edge _ (hl _ (afm hs)).1).1 re
    have mem : G.run (af s) ∈ I.oneEdge := ⟨_, im, ((hl _ (afm hs)).2).symm⟩
    have t01 := m01 _ (afm hs)
    have le : G.firstTime I.oneEdge ≤ af s :=
      csInf_le ⟨0, fun x hx => by
        rcases hx with rfl | hx
        · exact zero_le_one
        · exact hx.1.1⟩ (mem_insert_of_mem _ ⟨t01, mem⟩)
    have t1 : af s = 1 := le_antisymm t01.2 (Gft ▸ le)
    exact mul_left_cancel₀ d0.ne' (add_left_cancel (t1.trans af1.symm))
  have tr : H.trace ⊆ J.strip ∪ J.base ∪ J.oneEdge := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := Htr hq
    have h := (hl _ (afm hs)).1
    show pt (l (af s)) ∈ _
    rcases h.1.lt_or_eq with h0 | h0
    · rcases h.2.lt_or_eq with h1' | h1'
      · exact Or.inl (Or.inl ⟨_, ⟨h0, h1'⟩, rfl⟩)
      · exact Or.inr ⟨_, h1', rfl⟩
    · exact Or.inl (Or.inr ⟨_, h0.symm, rfl⟩)
  -- the two curves are the same curve on the surface
  have same : phys J H = phys I (G.part T₀ 1) := by
    set rF : RawCurve := ⟨fun u => F u, Fc.comp_continuous continuous_subtype_val fun u => u.2⟩ with hrF
    have eH : H = Curve.ofRaw rF := by
      rw [hH]
      exact IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => rfl
    have KJ : IsCompact (range rF) := isCompact_range rF.continuous
    have KI : IsCompact (range (IGBlueprint.Lib.N4_5B.partP G T₀ 1)) :=
      isCompact_range (IGBlueprint.Lib.N4_5B.partP G T₀ 1).continuous
    have cJ : ContinuousOn (J.logPoint ∘ value) (range rF) := by
      refine (cont_logPoint J hg.markJ (Z := l '' Icc T₀ 1) ?_).mono ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact (hl t ht).1
      · rintro _ ⟨u, rfl⟩
        exact ⟨_, ⟨_, afm u.2, rfl⟩, rfl⟩
    have cI : ContinuousOn (I.logPoint ∘ value) (range (IGBlueprint.Lib.N4_5B.partP G T₀ 1)) := by
      refine (cont_logPoint I hg.markI (Z := (fun t => Φc (l t)) '' Icc T₀ 1) ?_).mono ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact hc.maps _ (hl t ht).1
      · rintro _ ⟨u, rfl⟩
        exact ⟨_, ⟨_, afm u.2, rfl⟩, ((hl _ (afm u.2)).2).symm⟩
    show H.map (J.logPoint ∘ value) = (G.part T₀ 1).map (I.logPoint ∘ value)
    rw [eH, IGBlueprint.Lib.N4_5B.part_eq,
      IGBlueprint.Lib.N17_2Chart.map_ofRaw KJ (fun u => mem_range_self u) cJ,
      IGBlueprint.Lib.N17_2Chart.map_ofRaw KI (fun u => mem_range_self u) cI]
    refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
    show J.logPoint (value (pt (l (af u)))) = I.logPoint (value (G.run (af u)))
    rw [(hl _ (afm u.2)).2]
    exact (hc.comm _ (hl _ (afm u.2)).1).symm
  -- the landing limit
  have lim : Tendsto Φ (𝓝[J.openStrip] (value H.finish)) (𝓝 (value G.finish)) := by
    have e2 : value H.finish = l 1 := by
      rw [H1]
      show l (af 1) = l 1
      rw [af1]
    have e3 : value G.finish = Φc (l 1) := by
      show value (G.run 1) = _
      rw [(hl 1 T1).2]
      rfl
    rw [e2, e3]
    have sub : J.openStrip ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
    exact ((hc.cont _ (hl 1 T1).1).mono_left (nhdsWithin_mono _ sub)).congr'
      (eventually_mem_nhdsWithin.mono fun z hz => hc.eq hz)
  show IsTail I J Φ G H
  refine ⟨⟨⟨T₀, hT₀, same⟩, lim⟩, Hs, Hstart, ?_, Hft _ only onEdge, tr⟩
  rw [H1]
  exact onEdge

/-- **The rest of line 2 in the grown cut**, from the landed line `G` of `I`, the stopped lines `B n` of `J` and, for each,
a stopped line of `I` which ends with it.  No probability. -/
theorem carry {p : PairParameters} {I J : AnnularCut} {A G : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ)
    (hc : Closes I J Φ Φc) {h : Fld I.window} (hG : I.graphAt p h true G)
    (hB : ∀ n : ℕ, 1/((n:ℝ)+1) < J.modulus → ∃ B, J.lineBefore p (restrictField J.window h) true B ∧
      (∃ w, B.finish = pt w ∧ w.re = J.modulus - 1/((n:ℝ)+1)) ∧
      ∃ A, I.lineBefore p h true A ∧ A.Prefix G ∧
        ∃ T₀ ∈ Ico (0 : ℝ) 1, A.part T₀ 1 = B.map (fun q => pt (Φc (value q))))
    (nest : ∀ A B, J.lineBefore p (restrictField J.window h) true A →
      J.lineBefore p (restrictField J.window h) true B → A.Prefix B ∨ B.Prefix A) :
    ∃ H, J.graphAt p (restrictField J.window h) true H ∧ Continues I J Φ G H := by
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨Gs, G0, G1, Gft, Gtr, -⟩ := hG
  obtain ⟨M, hM⟩ := hc.near
  -- the path of `G` in the strip of `I`
  set γ : ℝ → ℂ := fun x => value (G.run x) with hγ
  have inC : ∀ x ∈ Icc (0 : ℝ) 1, G.run x = pt (γ x) ∧ (γ x).re ∈ Icc 0 I.modulus := by
    intro x hx
    rcases Gtr (mem_image_of_mem _ hx) with (⟨v, hv, e⟩ | ⟨v, hv, e⟩) | ⟨v, hv, e⟩ <;>
      (have wv : γ x = v := by show value (G.run x) = v; rw [← e]; rfl) <;> rw [wv, ← e] <;>
      refine ⟨rfl, ?_⟩
    · exact Ioo_subset_Icc_self hv
    · rw [show v.re = 0 from hv]; exact ⟨le_rfl, mI.le⟩
    · rw [show v.re = I.modulus from hv]; exact ⟨mI.le, le_rfl⟩
  have early : ∀ x ∈ Ico (0 : ℝ) 1, (γ x).re < I.modulus := by
    intro x hx
    have x1 : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
    refine lt_of_le_of_ne (inC x x1).2.2 fun e => ?_
    have mem : G.run x ∈ I.oneEdge := by
      rw [(inC x x1).1]; exact ⟨_, e, rfl⟩
    have le : G.firstTime I.oneEdge ≤ x :=
      csInf_le ⟨0, fun y hy => by
        rcases hy with rfl | hy
        · exact zero_le_one
        · exact hy.1.1⟩ (mem_insert_of_mem _ ⟨x1, mem⟩)
    rw [Gft] at le
    exact hx.2.not_ge le
  have g1 : (γ 1).re = I.modulus := by
    obtain ⟨v, hv, e⟩ := G1
    have : pt v = pt (γ 1) := e.trans (inC 1 o01).1
    rw [← OnePoint.coe_injective this]; exact hv
  have γc : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    intro x hx
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt := crun G x hx
    have e : ∀ s ∈ Icc (0 : ℝ) 1, G.run s = pt (γ s) := fun s hs => (inC s hs).1
    rw [ContinuousWithinAt, e x hx] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => e s hs)
  -- the stopped lines
  obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt mJ
  have small : ∀ n, n0 ≤ n → 1/((n:ℝ)+1) < J.modulus := fun n hn =>
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hn0
  have data : ∀ n, n0 ≤ n → ∃ B : Curve, J.lineBefore p (restrictField J.window h) true B ∧
      (value (B.run 1)).re = J.modulus - 1/((n:ℝ)+1) ∧ ∃ τ : ℝ, τ ∈ Icc (0 : ℝ) 1 ∧
      ∃ A, I.lineBefore p h true A ∧ A = G.part 0 τ ∧ ∃ T₀ ∈ Ico (0 : ℝ) 1,
        A.part T₀ 1 = B.map (fun q => pt (Φc (value q))) := by
    intro n hn
    obtain ⟨B, hB', ⟨v, hv, vre⟩, A', hA', ⟨τ, hτ, e⟩, T₀, hT₀, eq⟩ := hB n (small n hn)
    refine ⟨B, hB', ?_, τ, hτ, A', hA', e.symm, T₀, hT₀, eq⟩
    have : value (B.run 1) = v := by
      show value B.finish = v
      rw [hv]; rfl
    rw [this]; exact vre
  choose! B Bl Bre τ τ01 L Ll Le t ht heq using data
  set z : ℕ → ℝ → ℂ := fun n u => value ((B n).run u) with hz
  have zC : ∀ n, n0 ≤ n → ∀ u ∈ Icc (0 : ℝ) 1, (B n).run u = pt (z n u) ∧ (z n u).re ∈ Ico 0 J.modulus := by
    intro n hn u hu
    rcases (Bl n hn).2.2.2.1 (mem_image_of_mem _ hu) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩ <;>
      (have wv : z n u = v := by show value ((B n).run u) = v; rw [← e]; rfl) <;> rw [wv, ← e] <;>
      refine ⟨rfl, ?_⟩
    · exact ⟨hv.1.le, hv.2⟩
    · rw [show v.re = 0 from hv]; exact ⟨le_rfl, mJ⟩
  have zc : ∀ n, n0 ≤ n → ContinuousOn (z n) (Icc (0 : ℝ) 1) := by
    intro n hn x hx
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt := crun (B n) x hx
    have e : ∀ s ∈ Icc (0 : ℝ) 1, (B n).run s = pt (z n s) := fun s hs => (zC n hn s hs).1
    rw [ContinuousWithinAt, e x hx] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => e s hs)
  have zi : ∀ n, n0 ≤ n → InjOn (z n) (Icc (0 : ℝ) 1) := by
    intro n hn a ha b hb e
    exact (Bl n hn).1 ha hb (by rw [(zC n hn a ha).1, (zC n hn b hb).1, e])
  have z0 : ∀ n, n0 ≤ n → z n 0 = J.force * Complex.I := by
    intro n hn
    have : pt (z n 0) = pt (J.force * Complex.I) := (zC n hn 0 z01).1.symm.trans (Bl n hn).2.1
    exact OnePoint.coe_injective this
  set P : ℂ → Sph := fun w => pt (Φc w) with hP
  have Pc : ContinuousOn P (closedStrip J.modulus) := OnePoint.continuous_coe.comp_continuousOn hc.cont
  have zcl : ∀ n, n0 ≤ n → MapsTo (z n) (Icc (0 : ℝ) 1) (closedStrip J.modulus) := by
    intro n hn u hu
    exact ⟨(zC n hn u hu).2.1, (zC n hn u hu).2.2.le⟩
  have piece : ∀ n, n0 ≤ n →
      InjOn (fun u => P (z n u)) (Icc (0 : ℝ) 1) ∧ G.run (τ n * t n) = P (z n 0) ∧
        P (z n 1) = G.run (τ n) ∧ (fun u => P (z n u)) '' Icc (0 : ℝ) 1 = G.run '' Icc (τ n * t n) (τ n) ∧
        τ n * t n < τ n := by
    intro n hn
    have Fc : ContinuousOn (fun u => P (z n u)) (Icc (0 : ℝ) 1) := Pc.comp (zc n hn) (zcl n hn)
    have nc : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, P (z n c) ≠ P (z n a) := by
      intro a b a0 ab b1
      have sub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc a0 b1
      obtain ⟨c, hcm, ne⟩ := not_const g hc (z := z n) ab ((zc n hn).mono sub) ((zi n hn).mono sub)
        (fun x hx => (zC n hn x (sub hx)).2)
      exact ⟨c, hcm, fun e => ne (OnePoint.coe_injective e)⟩
    have eF : (L n).part (t n) 1 = Curve.ofFun (fun u => P (z n u)) := heq n hn
    obtain ⟨inj, e0, e1, im⟩ := rest_of (Ll n hn).1 (ht n hn) Fc nc eF
    have run : ∀ s ∈ Icc (0 : ℝ) 1, (L n).run s = G.run (τ n * s) := by
      intro s hs
      rw [Le n hn]
      exact IGBlueprint.Lib.N27_1.CurveSplit.run_part0 G (τ01 n hn) hs
    have tn := ht n hn
    have ti : t n ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self tn
    have τpos : 0 < τ n := by
      refine lt_of_le_of_ne (τ01 n hn).1 fun e => ?_
      have : (L n).run 0 = (L n).run 1 := by
        rw [run 0 z01, run 1 o01, ← e, zero_mul, zero_mul]
      exact zero_ne_one ((Ll n hn).1 z01 o01 this)
    refine ⟨inj, ?_, ?_, ?_, mul_lt_of_lt_one_right τpos tn.2⟩
    · rw [← run _ ti]; exact e0.symm
    · have := e1
      rw [run 1 o01, mul_one] at this
      exact this
    · rw [im]
      apply Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩
        have s01 : s ∈ Icc (0 : ℝ) 1 := ⟨tn.1.trans hs.1, hs.2⟩
        exact ⟨τ n * s, ⟨mul_le_mul_of_nonneg_left hs.1 τpos.le, mul_le_of_le_one_right τpos.le hs.2⟩,
          (run s s01).symm⟩
      · rintro _ ⟨r, hr, rfl⟩
        have s1 : r / τ n ∈ Icc (t n) 1 :=
          ⟨(le_div_iff₀ τpos).2 (by rw [mul_comm]; exact hr.1), (div_le_one τpos).2 hr.2⟩
        refine ⟨r / τ n, s1, ?_⟩
        rw [run _ ⟨tn.1.trans s1.1, s1.2⟩, mul_div_cancel₀ _ τpos.ne']
  set T₀ := τ n0 * t n0 with hT0
  have start : G.run T₀ = P (J.force * Complex.I) := by
    rw [(piece n0 le_rfl).2.1, z0 n0 le_rfl]
  have T0m : T₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (τ01 n0 le_rfl).1 (ht n0 le_rfl).1,
      mul_le_one₀ (τ01 n0 le_rfl).2 (ht n0 le_rfl).1 (ht n0 le_rfl).2.le⟩
  have same : ∀ n, n0 ≤ n → τ n * t n = T₀ := by
    intro n hn
    have m : τ n * t n ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (τ01 n hn).1 (ht n hn).1, mul_le_one₀ (τ01 n hn).2 (ht n hn).1 (ht n hn).2.le⟩
    refine Gs m T0m ?_
    rw [(piece n hn).2.1, z0 n hn, start]
  have T01 : T₀ < 1 := lt_of_lt_of_le (piece n0 le_rfl).2.2.2.2 (τ01 n0 le_rfl).2
  have hT₀ : T₀ ∈ Ico (0 : ℝ) 1 := ⟨T0m.1, T01⟩
  -- a compact box of the closed strip of `J`
  have boxc : ∀ R : ℝ, IsCompact (Icc 0 J.modulus ×ℂ Icc (-R) R) := fun R =>
    IsCompact.reProdIm isCompact_Icc isCompact_Icc
  have boxm : ∀ (R : ℝ) (w : ℂ), w ∈ closedStrip J.modulus → |(Φc w).im| + M ≤ R →
      w ∈ Icc 0 J.modulus ×ℂ Icc (-R) R := by
    intro R w hw hR
    refine Complex.mem_reProdIm.2 ⟨hw, abs_le.1 ?_⟩
    have a := hM w hw
    have b := abs_sub_abs_le_abs_sub w.im (Φc w).im
    rw [abs_sub_comm] at b
    linarith
  have boxs : ∀ R : ℝ, Icc 0 J.modulus ×ℂ Icc (-R) R ⊆ closedStrip J.modulus := fun R w hw =>
    (Complex.mem_reProdIm.1 hw).1
  have far : ∀ x ∈ Ico (0 : ℝ) 1, ∃ N, n0 ≤ N ∧ ∀ n, N ≤ n → x < τ n := by
    intro x hx
    by_contra H
    push Not at H
    have fr : ∃ᶠ n in atTop, n ∈ {n : ℕ | n0 ≤ n ∧ τ n ≤ x} := by
      refine frequently_atTop.2 fun N => ?_
      obtain ⟨n, hn, le⟩ := H (max N n0) (le_max_right _ _)
      exact ⟨n, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn, le⟩
    haveI : (atTop ⊓ 𝓟 {n : ℕ | n0 ≤ n ∧ τ n ≤ x}).NeBot := frequently_mem_iff_neBot.1 fr
    set U : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {n : ℕ | n0 ≤ n ∧ τ n ≤ x}) with hU
    have Ule : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 {n : ℕ | n0 ≤ n ∧ τ n ≤ x} := Ultrafilter.of_le _
    have ev : ∀ᶠ n in (U : Filter ℕ), n0 ≤ n ∧ τ n ≤ x := le_principal_iff.1 (Ule.trans inf_le_right)
    have sub : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hx.2.le
    set K := γ '' Icc 0 x with hK
    have Kc : IsCompact K := isCompact_Icc.image_of_continuousOn (γc.mono sub)
    have Kre : ∀ w ∈ K, w.re < I.modulus := by
      rintro _ ⟨s, hs, rfl⟩
      exact early s ⟨hs.1, hs.2.trans_lt hx.2⟩
    obtain ⟨C, hC⟩ := Kc.isBounded.exists_norm_le
    have inK : ∀ n, n0 ≤ n → τ n ≤ x → Φc (z n 1) ∈ K := by
      intro n hn le
      have e : pt (Φc (z n 1)) = pt (γ (τ n)) := (piece n hn).2.2.1.trans (inC _ (τ01 n hn)).1
      rw [OnePoint.coe_injective e]
      exact mem_image_of_mem _ ⟨(τ01 n hn).1, le⟩
    have inS : ∀ᶠ n in (U : Filter ℕ), z n 1 ∈ Icc 0 J.modulus ×ℂ Icc (-(C+M)) (C+M) := by
      refine ev.mono fun n hn => boxm _ _ (zcl n hn.1 o01) ?_
      have := (Complex.abs_im_le_norm _).trans (hC _ (inK n hn.1 hn.2))
      linarith
    obtain ⟨a, aS, alim⟩ := (boxc (C+M)).ultrafilter_le_nhds' (U.map (fun n => z n 1)) inS
    have alim' : Tendsto (fun n => z n 1) (U : Filter ℕ) (𝓝 a) := alim
    have am : a ∈ closedStrip J.modulus := boxs _ aS
    have are : a.re = J.modulus := by
      have t1 : Tendsto (fun n => (z n 1).re) (U : Filter ℕ) (𝓝 a.re) :=
        (Complex.continuous_re.tendsto a).comp alim'
      have t2 : Tendsto (fun n : ℕ => J.modulus - 1/((n:ℝ)+1)) (U : Filter ℕ) (𝓝 (J.modulus - 0)) :=
        (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).mono_left (Ule.trans inf_le_left)
      rw [sub_zero] at t2
      exact tendsto_nhds_unique t1 (t2.congr' (ev.mono fun n hn => (Bre n hn.1).symm))
    have t3 : Tendsto (fun n => Φc (z n 1)) (U : Filter ℕ) (𝓝 (Φc a)) :=
      (hc.cont a am).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨alim', ev.mono fun n hn => zcl n hn.1 o01⟩)
    have : Φc a ∈ K := Kc.isClosed.mem_of_tendsto t3 (ev.mono fun n hn => inK n hn.1 hn.2)
    exact (Kre _ this).ne ((hc.edge a am).1 are)
  -- the lift before the end
  set W : Set ℂ := {w | ∃ n, n0 ≤ n ∧ w ∈ z n '' Icc (0 : ℝ) 1} with hW
  have longer : ∀ n m, n0 ≤ n → n0 ≤ m → (B n).Prefix (B m) → z n '' Icc (0 : ℝ) 1 ⊆ z m '' Icc (0 : ℝ) 1 := by
    rintro n m hn hm ⟨σ, hσ, e⟩ _ ⟨u, hu, rfl⟩
    refine ⟨σ * u, unitInterval.mul_mem hσ hu, ?_⟩
    show value ((B m).run (σ * u)) = value ((B n).run u)
    rw [← e, IGBlueprint.Lib.N27_1.CurveSplit.run_part0 (B m) hσ hu]
  have Wi : InjOn P W := by
    rintro w ⟨n, hn, hw⟩ w' ⟨m, hm, hw'⟩ e
    have both : ∃ k, n0 ≤ k ∧ w ∈ z k '' Icc (0 : ℝ) 1 ∧ w' ∈ z k '' Icc (0 : ℝ) 1 := by
      rcases nest (B n) (B m) (Bl n hn) (Bl m hm) with hp | hp
      · exact ⟨m, hm, longer n m hn hm hp hw, hw'⟩
      · exact ⟨n, hn, hw, longer m n hm hn hp hw'⟩
    obtain ⟨k, hk, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ := both
    rw [(piece k hk).1 ha hb e]
  set l₁ : ℝ → ℂ := fun s => Function.invFunOn P W (G.run s) with hl₁
  have at_ : ∀ n, n0 ≤ n → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, G.run s = P (z n u) → l₁ s = z n u := by
    intro n hn u hu s e
    show Function.invFunOn P W (G.run s) = z n u
    rw [e]
    exact Wi.leftInvOn_invFunOn ⟨n, hn, u, hu, rfl⟩
  have cover : ∀ n, n0 ≤ n → ∀ s ∈ Icc T₀ (τ n), ∃ u ∈ Icc (0 : ℝ) 1, l₁ s = z n u ∧ G.run s = P (z n u) := by
    intro n hn s hs
    have : G.run s ∈ (fun u => P (z n u)) '' Icc (0 : ℝ) 1 := by
      rw [(piece n hn).2.2.2.1, same n hn]
      exact mem_image_of_mem _ hs
    obtain ⟨u, hu, e⟩ := this
    exact ⟨u, hu, at_ n hn u hu s e.symm, e.symm⟩
  have inside : ∀ s ∈ Ico T₀ 1, l₁ s ∈ closedStrip J.modulus ∧ G.run s = P (l₁ s) := by
    intro s hs
    obtain ⟨N, hN, far'⟩ := far s ⟨T0m.1.trans hs.1, hs.2⟩
    obtain ⟨u, hu, e1, e2⟩ := cover N hN s ⟨hs.1, (far' N le_rfl).le⟩
    rw [e1]
    exact ⟨zcl N hN hu, e2⟩
  have lc : ContinuousOn l₁ (Ico T₀ 1) := by
    intro x hx
    obtain ⟨N, hN, far'⟩ := far x ⟨T0m.1.trans hx.1, hx.2⟩
    have xN := far' N le_rfl
    set S := Ico T₀ 1 ∩ Iic (τ N) with hS
    have maps : MapsTo l₁ S (z N '' Icc (0 : ℝ) 1) := by
      intro s hs
      obtain ⟨u, hu, e1, -⟩ := cover N hN s ⟨hs.1.1, hs.2⟩
      exact ⟨u, hu, e1.symm⟩
    have Zs : z N '' Icc (0 : ℝ) 1 ⊆ closedStrip J.modulus := (zcl N hN).image_subset
    have Gc : ContinuousOn (fun s => P (l₁ s)) S := by
      refine ((crun G).mono fun s hs => ?_).congr fun s hs => (inside s hs.1).2.symm
      exact ⟨T0m.1.trans hs.1.1, hs.1.2.le⟩
    have cS := cont_of_inj (isCompact_Icc.image_of_continuousOn (zc N hN)) (Pc.mono Zs)
      (Wi.mono (show z N '' Icc (0 : ℝ) 1 ⊆ W from fun w hw => ⟨N, hN, hw⟩)) maps Gc
    refine (cS x ⟨hx, xN.le⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds xN))
  -- the last point
  set F : Filter ℝ := 𝓝[Ico T₀ 1] 1 with hF
  haveI : F.NeBot := right_nhdsWithin_Ico_neBot T01
  have Fin_ : ∀ᶠ s in F, s ∈ Ico T₀ 1 := self_mem_nhdsWithin
  have γlim : Tendsto γ F (𝓝 (γ 1)) :=
    (γc 1 o01).mono_left (nhdsWithin_mono _ fun s hs => ⟨T0m.1.trans hs.1, hs.2.le⟩)
  set S := Icc 0 J.modulus ×ℂ Icc (-(|(γ 1).im| + 1 + M)) (|(γ 1).im| + 1 + M) with hSd
  have Φl : ∀ s ∈ Ico T₀ 1, Φc (l₁ s) = γ s := by
    intro s hs
    have e : pt (γ s) = pt (Φc (l₁ s)) :=
      (inC s ⟨T0m.1.trans hs.1, hs.2.le⟩).1.symm.trans (inside s hs).2
    exact (OnePoint.coe_injective e).symm
  have lS : ∀ᶠ s in F, l₁ s ∈ S := by
    have b : ∀ᶠ s in F, |(γ s).im| ≤ |(γ 1).im| + 1 := by
      have : Tendsto (fun s => |(γ s).im|) F (𝓝 |(γ 1).im|) :=
        ((Complex.continuous_im.tendsto _).comp γlim).abs
      exact (this.eventually_lt_const (lt_add_one _)).mono fun s hs => hs.le
    refine (Fin_.and b).mono fun s hs => boxm _ _ (inside s hs.1).1 ?_
    rw [Φl s hs.1]
    linarith [hs.2]
  have cluster : ∀ (L : Filter ℝ) [L.NeBot], L ≤ F → ∀ y ∈ S, Tendsto l₁ L (𝓝 y) →
      y.re = J.modulus ∧ Φc y = γ 1 := by
    intro L _ le y hy ty
    have ym : y ∈ closedStrip J.modulus := boxs _ hy
    have t1 : Tendsto (fun s => Φc (l₁ s)) L (𝓝 (Φc y)) :=
      (hc.cont y ym).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨ty, (Fin_.filter_mono le).mono fun s hs => (inside s hs).1⟩)
    have t2 : Tendsto (fun s => Φc (l₁ s)) L (𝓝 (γ 1)) :=
      (γlim.mono_left le).congr' ((Fin_.filter_mono le).mono fun s hs => (Φl s hs).symm)
    have e : Φc y = γ 1 := tendsto_nhds_unique t1 t2
    exact ⟨(hc.edge y ym).2 (by rw [e]; exact g1), e⟩
  obtain ⟨w1, w1S, w1lim⟩ := (boxc (|(γ 1).im| + 1 + M)).ultrafilter_le_nhds' ((Ultrafilter.of F).map l₁)
    (show ∀ᶠ s in (Ultrafilter.of F : Filter ℝ), l₁ s ∈ S from lS.filter_mono (Ultrafilter.of_le F))
  obtain ⟨w1re, w1v⟩ := cluster (Ultrafilter.of F : Filter ℝ) (Ultrafilter.of_le F) w1 w1S w1lim
  have w1m : w1 ∈ closedStrip J.modulus := boxs _ w1S
  have tail1 : Tendsto l₁ F (𝓝 w1) := by
    refine (boxc (|(γ 1).im| + 1 + M)).tendsto_nhds_of_unique_mapClusterPt lS fun y hy hcl => ?_
    set L : Filter ℝ := comap l₁ (𝓝 y) ⊓ F with hL
    haveI : L.NeBot := by
      have : (map l₁ L).NeBot := by
        rw [hL, Filter.push_pull']
        exact hcl
      exact Filter.NeBot.of_map this
    obtain ⟨yre, yv⟩ := cluster L inf_le_right y hy (tendsto_comap.mono_left inf_le_left)
    exact edge_inj g hc yre w1re (yv.trans w1v.symm)
  -- the lift on the whole interval
  set l : ℝ → ℂ := fun s => if s < 1 then l₁ s else w1 with hl
  have llt : ∀ s, s < 1 → l s = l₁ s := fun s hs => if_pos hs
  have lone : l 1 = w1 := if_neg (lt_irrefl 1)
  have lcont : ContinuousOn l (Icc T₀ 1) := by
    intro x hx
    rcases hx.2.lt_or_eq with x1 | x1
    · have a : ContinuousWithinAt l (Ico T₀ 1) x :=
        (lc x ⟨hx.1, x1⟩).congr (fun s hs => llt s hs.2) (llt x x1)
      refine a.mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds x1)))
        fun s hs => ⟨hs.1.1, hs.2⟩
    · rw [x1, ← Ico_insert_right T01.le, continuousWithinAt_insert_self]
      show Tendsto l F (𝓝 (l 1))
      rw [lone]
      exact tail1.congr' (Fin_.mono fun s hs => (llt s hs.2).symm)
  have stays : ∀ s ∈ Icc T₀ 1, l s ∈ closedStrip J.modulus ∧ G.run s = pt (Φc (l s)) := by
    intro s hs
    rcases hs.2.lt_or_eq with s1 | s1
    · rw [llt s s1]; exact inside s ⟨hs.1, s1⟩
    · rw [s1, lone, w1v]; exact ⟨w1m, (inC 1 o01).1⟩
  have l0 : l T₀ = J.force * Complex.I := by
    rw [llt T₀ T01, ← z0 n0 le_rfl]
    exact at_ n0 le_rfl 0 z01 T₀ (piece n0 le_rfl).2.1
  have tail := isTail_of_lift g hc Gs G1 Gft hT₀ lcont l0 stays
  set E : ℝ → Sph := fun s => pt (l (T₀ + (1 - T₀) * s)) with hE
  refine ⟨Curve.ofFun E, ?_, tail.1⟩
  refine ⟨tail.2.1, tail.2.2.1, tail.2.2.2.1, tail.2.2.2.2.1, tail.2.2.2.2.2, ?_⟩
  -- the field of `J`
  have d : 0 < 1 - T₀ := by linarith
  have am : MapsTo (fun s => T₀ + (1 - T₀) * s) (Icc (0 : ℝ) 1) (Icc T₀ 1) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have Ec : ContinuousOn E (Icc (0 : ℝ) 1) :=
    OnePoint.continuous_coe.comp_continuousOn
      (lcont.comp (by fun_prop : Continuous fun s : ℝ => T₀ + (1 - T₀) * s).continuousOn am)
  have Ei : InjOn E (Icc (0 : ℝ) 1) := by
    intro a ha b hb e
    have e' : l (T₀ + (1 - T₀) * a) = l (T₀ + (1 - T₀) * b) := OnePoint.coe_injective e
    have : G.run (T₀ + (1 - T₀) * a) = G.run (T₀ + (1 - T₀) * b) := by
      rw [(stays _ (am ha)).2, (stays _ (am hb)).2, e']
    have := Gs ⟨T0m.1.trans (am ha).1, (am ha).2⟩ ⟨T0m.1.trans (am hb).1, (am hb).2⟩ this
    exact mul_left_cancel₀ d.ne' (add_left_cancel this)
  obtain ⟨φ, hφ, φm, cut⟩ := piece_of Ec Ei
  have back : ∀ s ∈ Icc T₀ 1, (s - T₀)/(1 - T₀) ∈ Icc (0 : ℝ) 1 ∧ T₀ + (1 - T₀) * ((s - T₀)/(1 - T₀)) = s := by
    intro s hs
    refine ⟨⟨div_nonneg (by linarith [hs.1]) d.le, (div_le_one d).2 (by linarith [hs.2])⟩, ?_⟩
    rw [mul_div_cancel₀ _ d.ne']; ring
  refine follows_of_initial p J _ true _ fun x hx => ?_
  obtain ⟨s, hs, rfl⟩ := hφ.surj (Ico_subset_Icc_self hx)
  have s1 : s < 1 := by
    refine lt_of_le_of_ne hs.2 fun e => ?_
    have := hx.2
    rw [e, hφ.toClk.one] at this
    exact lt_irrefl _ this
  have a1 : T₀ + (1 - T₀) * s < 1 := by nlinarith
  obtain ⟨n, hn, far'⟩ := far _ ⟨T0m.1.trans (am hs).1, a1⟩
  have xn := far' n le_rfl
  have τn := τ01 n hn
  have Tτ : T₀ < τ n := by rw [← same n hn]; exact (piece n hn).2.2.2.2
  have τ1 : τ n < 1 := by
    refine lt_of_le_of_ne τn.2 fun e => ?_
    have e1 : pt (Φc (z n 1)) = pt (γ 1) := by
      have := (piece n hn).2.2.1
      rw [e] at this
      exact this.trans (inC 1 o01).1
    have re : (Φc (z n 1)).re = I.modulus := by rw [OnePoint.coe_injective e1]; exact g1
    exact (zC n hn 1 o01).2.2.ne ((hc.edge _ (zcl n hn o01)).2 re)
  obtain ⟨vm, ve⟩ := back (τ n) ⟨Tτ.le, τn.2⟩
  set v := (τ n - T₀)/(1 - T₀) with hv
  have vpos : 0 < v := div_pos (by linarith) d
  have sv : s < v := by
    rw [hv, lt_div_iff₀ d]; linarith
  have c0 : (B n).run 0 = E 0 := by
    show (B n).run 0 = pt (l (T₀ + (1 - T₀) * 0))
    rw [mul_zero, add_zero, l0, (zC n hn 0 z01).1, z0 n hn]
  have c1 : (B n).run 1 = E v := by
    show (B n).run 1 = pt (l (T₀ + (1 - T₀) * v))
    rw [ve, llt _ τ1, at_ n hn 1 o01 _ (piece n hn).2.2.1.symm, (zC n hn 1 o01).1]
  have ctr : (B n).run '' Icc (0 : ℝ) 1 ⊆ E '' Icc 0 v := by
    rintro _ ⟨u, hu, rfl⟩
    have : P (z n u) ∈ G.run '' Icc T₀ (τ n) := by
      rw [← same n hn, ← (piece n hn).2.2.2.1]
      exact ⟨u, hu, rfl⟩
    obtain ⟨r, hr, er⟩ := this
    have r1 : r < 1 := hr.2.trans_lt τ1
    obtain ⟨rm, re⟩ := back r ⟨hr.1, r1.le⟩
    refine ⟨_, ⟨rm.1, div_le_div_of_nonneg_right (by linarith [hr.2]) d.le⟩, ?_⟩
    show pt (l (T₀ + (1 - T₀) * ((r - T₀)/(1 - T₀)))) = (B n).run u
    rw [re, llt r r1, at_ n hn u hu r er, (zC n hn u hu).1]
  have cutn := cut (B n) (Bl n hn).1 v ⟨vpos, vm.2⟩ c0 c1 ctr
  exact ⟨φ v, φm hs vm sv, hφ.maps vm, by rw [cutn]; exact Bl n hn⟩

/-- **`TailGraph`** from `linesGiven` and `JExtends`. -/
theorem tailGraph_of (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hX : JExtends p) : TailGraph p := by
  intro I good s hs K hK
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1, ae_given hK lI.2.2.1,
    hX I good s hs K hK] with J hprob feq fgrow fpref fX
  intro hJm hJs hlaw hsep
  haveI := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have houter : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  have lJ := hL J hJm hsep
  have stopped : ∀ᵐ h ∂K J, ∀ n : ℕ, 1/((n:ℝ)+1) < J.modulus →
      ∃ B, J.lineBefore p (restrictField J.window h) true B ∧
        (∃ w, B.finish = pt w ∧ w.re = J.modulus - 1/((n:ℝ)+1)) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1/((n:ℝ)+1) < J.modulus
    · have base := lJ.2.1 true n hn
      rw [← hlaw.2] at base
      filter_upwards [ae_of_ae_map hlaw.1 base] with h u _
      obtain ⟨B, hB, hw, -⟩ := u
      exact ⟨B, hB, hw⟩
    · exact ae_of_all _ fun h h' => absurd h' hn
  have nestJ : ∀ᵐ h ∂K J, ∀ A B, J.lineBefore p (restrictField J.window h) true A →
      J.lineBefore p (restrictField J.window h) true B → A.Prefix B ∨ B.Prefix A := by
    have base := lJ.2.2.2.1
    rw [← hlaw.2] at base
    filter_upwards [ae_of_ae_map hlaw.1 base] with h u A B using u true A B
  filter_upwards [fpref, stopped, nestJ, fX hJm hJs hlaw hsep] with h pr st nest ext
  intro A T hA hg Φ hΦ l0 l1 G hG
  have grown : Grown I J A T Φ :=
    ⟨good.1, good.2.1, hJm, hsep, houter, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hg.1, hg.2.1, hΦ⟩
  obtain ⟨Φc, hc⟩ := phiBar I J A T Φ grown
  refine carry grown hc hG (fun n hn => ?_) nest
  obtain ⟨B, hB, hw⟩ := st n hn
  obtain ⟨A', hA', T₀, hT₀, e⟩ := ext A T hA hg Φ hΦ l0 l1 Φc hc B hB
  exact ⟨B, hB, hw, A', hA', pr true A' G hA' hG, T₀, hT₀, e⟩

/-- **`TailShape`** from `linesGiven` and `JExtends`. -/
theorem tailShape_of_jextends (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hX : JExtends p) : TailShape p := by
  intro I good s hs K hK
  filter_upwards [tailGraph_of p hL hX I good s hs K hK] with J t
  intro hm hs' hlaw hsep
  filter_upwards [t hm hs' hlaw hsep] with h t
  intro A T hA hg Φ hΦ l0 l1 G hG
  obtain ⟨H, hH, hcont⟩ := t A T hA hg Φ hΦ l0 l1 G hG
  exact ⟨H, hcont, hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1⟩

/-- **`SecondRemainder`** (line 2) from `linesGiven` and `JExtends`. -/
theorem secondRemainder_of_jextends (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hX : JExtends p) : SecondRemainder p := by
  intro I good s hs K hK
  filter_upwards [tailGraph_of p hL hX I good s hs K hK, graphBack_of p hL hX I good s hs K hK] with J t b
  intro hm hs' hlaw hsep
  have uniq : ∀ᵐ h ∂K J, ∀ A B, J.graphAt p (restrictField J.window h) true A →
      J.graphAt p (restrictField J.window h) true B → A = B := by
    have base := (hL J hm hsep).2.2.2.2.1
    rw [← hlaw.2] at base
    filter_upwards [ae_of_ae_map hlaw.1 base] with h u A B using u true A B
  filter_upwards [uniq, t hm hs' hlaw hsep, b hm hs' hlaw hsep] with h u t b
  intro A T hA hg Φ hΦ l0 l1
  refine ⟨t A T hA hg Φ hΦ l0 l1, fun H hH => ?_⟩
  obtain ⟨G, hG⟩ := b A T hA hg Φ hΦ l0 l1 H hH
  obtain ⟨H', hH', hc⟩ := t A T hA hg Φ hΦ l0 l1 G hG
  exact ⟨G, hG, u H' H hH' hH ▸ hc⟩

end IGBlueprint.Root79Back

