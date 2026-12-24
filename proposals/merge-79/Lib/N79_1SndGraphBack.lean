import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.N79_1SndLine2Root
import IGBlueprint.Lib.N79_1SndTailRoot
import IGBlueprint.Lib.N79_1SndRayBase
import IGBlueprint.Lib.N79_1SndPinch
import IGBlueprint.Lib.N79_1SndPhiBar
import IGBlueprint.Lib.N79_1SndRayCarried
import IGBlueprint.Lib.N79_1SndLift
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N27_1CurveSplit

/-! `GraphBack` (if line 2 of the grown cut lands, so does line 2 of the old cut) from one locality statement about stopped
lines, `JExtends`, and `linesGiven`. -/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Back

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2
  IGBlueprint.Root79Tail MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint.Lib.N62_7Fin
open scoped NNReal ENNReal Real Classical

/-- **Locality for stopped lines, from `J` to `I`.** Every stopped line 2 of the grown cut, read back by `Φ`, is the rest of
a stopped line 2 of the old cut. -/
def JExtends (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, Closes I J Φ Φc → ∀ B, J.lineBefore p (restrictField J.window h) true B →
    ∃ A, I.lineBefore p h true A ∧ ∃ T₀ ∈ Ico (0 : ℝ) 1, A.part T₀ 1 = B.map (fun q => pt (Φc (value q)))

/-! ### Curves -/

theorem crun (c : Curve) : ContinuousOn c.run (Icc (0 : ℝ) 1) :=
  (IGBlueprint.Lib.N17_2Window.continuous_run c).continuousOn

theorem part_part (H : Curve) {u a b : ℝ} (hu : u ∈ unitInterval) (ha : a ∈ unitInterval)
    (hb : b ∈ unitInterval) : (H.part 0 u).part a b = H.part (u*a) (u*b) := by
  refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun x => ?_
  have hx : a + (b-a)*(x : ℝ) ∈ unitInterval :=
    ⟨by nlinarith [ha.1, hb.1, x.2.1, x.2.2], by nlinarith [ha.2, hb.2, x.2.1, x.2.2]⟩
  rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 H hu hx]
  congr 1
  ring

/-- The curve of a path: its start, its end and its image are those of the path. -/
theorem ends_of {F : ℝ → Sph} (hF : ContinuousOn F (Icc (0 : ℝ) 1)) :
    (Curve.ofFun F).run 0 = F 0 ∧ (Curve.ofFun F).run 1 = F 1 ∧
      (Curve.ofFun F).run '' Icc (0 : ℝ) 1 = F '' Icc (0 : ℝ) 1 := by
  obtain ⟨φ, h⟩ := exists_clocked hF
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have := h.run 0 z
    rwa [h.toClk.zero] at this
  · have := h.run 1 o
    rwa [h.toClk.one] at this
  · apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, rfl⟩ := h.surj ht
      exact ⟨s, hs, (h.run s hs).symm⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨φ s, h.maps hs, h.run s hs⟩

/-- A simple curve which runs along an injective path from its start up to the time `v` is that piece of the path. -/
theorem eq_piece {c : Curve} (hc : c.Simple) {F : ℝ → Sph} (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hi : InjOn F (Icc (0 : ℝ) 1)) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) (h0 : c.run 0 = F 0) (h1 : c.run 1 = F v)
    (htr : c.run '' Icc (0 : ℝ) 1 ⊆ F '' Icc 0 v) : c = Curve.ofFun (fun x => F (v*x)) := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have sub : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hv.2
  set χ : ℝ → ℝ := fun x => Function.invFunOn F (Icc (0 : ℝ) 1) (c.run x) with hχ
  have at_ : ∀ x ∈ Icc (0 : ℝ) 1, χ x ∈ Icc 0 v ∧ F (χ x) = c.run x := by
    intro x hx
    obtain ⟨y, hy, e⟩ := htr (mem_image_of_mem _ hx)
    have : χ x = y := by
      show Function.invFunOn F (Icc (0 : ℝ) 1) (c.run x) = y
      rw [← e]; exact hi.leftInvOn_invFunOn (sub hy)
    rw [this]; exact ⟨hy, e⟩
  have χ0 : χ 0 = 0 := hi (sub (at_ 0 z).1) z ((at_ 0 z).2.trans h0)
  have χ1 : χ 1 = v := hi (sub (at_ 1 o).1) (sub ⟨hv.1.le, le_rfl⟩) ((at_ 1 o).2.trans h1)
  have χc : ContinuousOn χ (Icc (0 : ℝ) 1) := by
    intro x hx
    refine (isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
    · exact eventually_mem_nhdsWithin.mono fun s hs => sub (at_ s hs).1
    · intro y hy hcl
      set L : Filter ℝ := comap χ (𝓝 y) ⊓ 𝓝[Icc (0 : ℝ) 1] x with hL
      haveI : L.NeBot := by
        have : (map χ L).NeBot := by
          rw [hL, Filter.push_pull']
          exact hcl
        exact Filter.NeBot.of_map this
      have ly : Tendsto χ L (𝓝 y) := tendsto_comap.mono_left inf_le_left
      have inI : ∀ᶠ s in L, s ∈ Icc (0 : ℝ) 1 := (inf_le_right : L ≤ _) self_mem_nhdsWithin
      have a : Tendsto (fun s => F (χ s)) L (𝓝 (F y)) :=
        (hF y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ly, inI.mono fun s hs => sub (at_ s hs).1⟩)
      have b : Tendsto (fun s => F (χ s)) L (𝓝 (c.run x)) :=
        ((crun c x hx).mono_left (inf_le_right : L ≤ _)).congr' (inI.mono fun s hs => (at_ s hs).2.symm)
      exact hi hy (sub (at_ x hx).1) ((tendsto_nhds_unique a b).trans (at_ x hx).2.symm)
  have χi : InjOn χ (Icc (0 : ℝ) 1) := by
    intro a ha b hb e
    exact hc ha hb (by rw [← (at_ a ha).2, ← (at_ b hb).2, e])
  have χm : StrictMonoOn χ (Icc (0 : ℝ) 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by rw [χ0, χ1]; exact hv.1.le) χc χi
  have clk : Clk (fun x => χ x / v) := by
    refine ⟨fun a ha b hb hab => div_le_div_of_nonneg_right (χm.monotoneOn ha hb hab) hv.1.le, fun x hx => ?_,
      fun y hy => ?_⟩
    · exact ⟨div_nonneg (at_ x hx).1.1 hv.1.le, (div_le_one hv.1).2 (at_ x hx).1.2⟩
    · have mem : v*y ∈ Icc (χ 0) (χ 1) := by
        rw [χ0, χ1]
        exact ⟨mul_nonneg hv.1.le hy.1, mul_le_of_le_one_right hv.1.le hy.2⟩
      obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one χc mem
      exact ⟨x, hx, by show χ x / v = y; rw [e, mul_div_cancel_left₀ _ hv.1.ne']⟩
  have gc : ContinuousOn (fun x => F (v*x)) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_const.mul continuous_id).continuousOn fun x hx =>
      sub ⟨mul_nonneg hv.1.le hx.1, mul_le_of_le_one_right hv.1.le hx.2⟩
  calc c = Curve.ofFun c.run := (IGBlueprint.Lib.N62_7Fin.ofFun_run c).symm
    _ = Curve.ofFun (fun x => F (v*x)) := by
        refine ofFun_reparam gc clk fun x hx => ?_
        show F (v * (χ x / v)) = c.run x
        rw [mul_div_cancel₀ _ hv.1.ne']
        exact (at_ x hx).2

/-- The rest of a simple curve written as the curve of a path `F` which is constant on no interval. -/
theorem rest_of {A : Curve} (hA : A.Simple) {T₀ : ℝ} (hT : T₀ ∈ Ico (0 : ℝ) 1) {F : ℝ → Sph}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F c ≠ F a) (e : A.part T₀ 1 = Curve.ofFun F) :
    InjOn F (Icc (0 : ℝ) 1) ∧ F 0 = A.run T₀ ∧ F 1 = A.run 1 ∧ F '' Icc (0 : ℝ) 1 = A.run '' Icc T₀ 1 := by
  set G : ℝ → Sph := fun x => A.run (T₀ + (1-T₀)*x) with hG
  have d : 0 < 1 - T₀ := by linarith [hT.2]
  have am : MapsTo (fun x => T₀ + (1-T₀)*x) (Icc (0 : ℝ) 1) (Icc T₀ 1) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have sub : Icc T₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hT.1
  have Gc : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (crun A).comp (by fun_prop : Continuous fun x => T₀ + (1-T₀)*x).continuousOn fun x hx => sub (am hx)
  have Gi : InjOn G (Icc (0 : ℝ) 1) := by
    intro a ha b hb h
    exact mul_left_cancel₀ d.ne' (add_left_cancel (hA (sub (am ha)) (sub (am hb)) h))
  have e' : Curve.ofFun F = Curve.ofFun G := e.symm
  obtain ⟨f0, f1, fi⟩ := ends_of hF
  obtain ⟨g0, g1, gi⟩ := ends_of Gc
  have simple : (Curve.ofFun F).Simple := by
    rw [e']; exact (IGBlueprint.Lib.N79_1Lift.simple_ends Gc Gi).1
  obtain ⟨φ, h⟩ := exists_clocked hF
  have φm := h.strict hn
  refine ⟨fun a ha b hb hab => ?_, ?_, ?_, ?_⟩
  · refine φm.injOn ha hb (simple (h.maps ha) (h.maps hb) ?_)
    rw [h.run a ha, h.run b hb, hab]
  · rw [← f0, e', g0]
    show A.run (T₀ + (1-T₀)*0) = A.run T₀
    rw [mul_zero, add_zero]
  · rw [← f1, e', g1]
    show A.run (T₀ + (1-T₀)*1) = A.run 1
    congr 1; ring
  · rw [← fi, e', gi]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, am hx, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨(t - T₀)/(1-T₀), ⟨div_nonneg (by linarith [ht.1]) d.le, (div_le_one d).2 (by linarith [ht.2])⟩, ?_⟩
      show A.run (T₀ + (1-T₀)*((t-T₀)/(1-T₀))) = A.run t
      rw [mul_div_cancel₀ _ d.ne']; congr 1; ring

/-! ### The reading map along a curve of the grown strip -/

/-- A continuous path of the closed strip of `J` which stays off the outer edge and visits no point twice is not sent to a
point by `Φc` on any interval. -/
theorem not_const {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ)
    (hc : Closes I J Φ Φc) {z : ℝ → ℂ} {a b : ℝ} (hab : a < b) (zc : ContinuousOn z (Icc a b))
    (zi : InjOn z (Icc a b)) (zm : ∀ x ∈ Icc a b, (z x).re ∈ Ico 0 J.modulus) :
    ∃ c ∈ Icc a b, Φc (z c) ≠ Φc (z a) := by
  by_contra H
  push Not at H
  have RD := read_facts I J Φ g.markI g.markJ g.outer g.reads.1 g.reads.2.1
  by_cases hop : ∃ x ∈ Icc a b, 0 < (z x).re
  · obtain ⟨x, hx, px⟩ := hop
    have ev : ∀ᶠ y in 𝓝[Icc a b] x, 0 < (z y).re :=
      (Complex.continuous_re.tendsto (z x)).comp (zc x hx) |>.eventually_const_lt px
    have nb : (𝓝[Icc a b \ {x}] x).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      rcases lt_or_ge x b with h | h
      · have sub : Ioo x b ⊆ Icc a b \ {x} := fun y hy => ⟨⟨hx.1.trans hy.1.le, hy.2.le⟩, hy.1.ne'⟩
        refine closure_mono sub ?_
        rw [closure_Ioo h.ne]; exact ⟨le_rfl, h.le⟩
      · have ax : a < x := lt_of_lt_of_le hab h
        have sub : Ioo a x ⊆ Icc a b \ {x} := fun y hy => ⟨⟨hy.1.le, hy.2.le.trans hx.2⟩, hy.2.ne⟩
        refine closure_mono sub ?_
        rw [closure_Ioo ax.ne]; exact ⟨ax.le, le_rfl⟩
    obtain ⟨y, hy, hyI, hne⟩ := ((ev.filter_mono (nhdsWithin_mono _ sdiff_subset)).and
      (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[Icc a b \ {x}] x, y ∈ Icc a b \ {x})).exists
    have ox : z x ∈ J.openStrip := ⟨px, (zm x hx).2⟩
    have oy : z y ∈ J.openStrip := ⟨hy, (zm y hyI).2⟩
    have : z y = z x := RD.injOn oy ox (by rw [← hc.eq oy, ← hc.eq ox, H y hyI, H x hx])
    exact hne (zi hyI hx this)
  · push Not at hop
    have re0 : ∀ x ∈ Icc a b, (z x).re = 0 := fun x hx => le_antisymm (hop x hx) (zm x hx).1
    have ax : ∀ x ∈ Icc a b, (((z x).im : ℝ) : ℂ) * Complex.I = z x := by
      intro x hx
      apply Complex.ext <;> simp [re0 x hx]
    set y : ℝ → ℝ := fun x => (z x).im with hy
    have yc : ContinuousOn y (Icc a b) := Complex.continuous_im.comp_continuousOn zc
    have aI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have bI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have yne : y a ≠ y b := by
      intro e
      refine hab.ne (zi aI bI ?_)
      rw [← ax a aI, ← ax b bI]
      show ((y a : ℝ) : ℂ) * Complex.I = ((y b : ℝ) : ℂ) * Complex.I
      rw [e]
    set lo := min (y a) (y b) with hlo
    set hi := max (y a) (y b) with hhi
    have lh : lo < hi := min_lt_max.2 yne
    have img : Icc lo hi ⊆ y '' Icc a b := by
      have := intermediate_value_uIcc (f := y) (a := a) (b := b) (by rwa [uIcc_of_le hab.le])
      rwa [uIcc_of_le hab.le] at this
    have P : (0 : ℝ) < 2*π := by positivity
    set k : ℤ := ⌊(lo - J.driver)/(2*π)⌋ with hk
    have k1 : J.driver + k * (2*π) ≤ lo := by
      have := (le_div_iff₀ P).1 (Int.floor_le ((lo - J.driver)/(2*π)))
      rw [← hk] at this; linarith
    have k2 : lo < J.driver + k * (2*π) + 2*π := by
      have := (div_lt_iff₀ P).1 (Int.lt_floor_add_one ((lo - J.driver)/(2*π)))
      rw [← hk] at this; linarith
    set y2 := min hi (J.driver + k * (2*π) + 2*π) with hy2
    have l2 : lo < y2 := lt_min lh k2
    obtain ⟨x1, hx1, e1⟩ := img ⟨le_rfl, lh.le⟩
    obtain ⟨x2, hx2, e2⟩ := img ⟨l2.le, min_le_left _ _⟩
    have v : ∀ (x : ℝ) (hx : x ∈ Icc a b), Φc (((y x : ℝ) : ℂ) * Complex.I) = Φc (z a) := by
      intro x hx
      rw [show ((y x : ℝ) : ℂ) * Complex.I = z x from ax x hx]
      exact H x hx
    have same : Φc ((lo : ℂ) * Complex.I) = Φc ((y2 : ℂ) * Complex.I) := by
      rw [← e1, ← e2, v x1 hx1, v x2 hx2]
    exact l2.ne ((base_inj g hc).1 k ⟨k1, k2.le⟩ ⟨k1.trans l2.le, min_le_right _ _⟩ same)

/-! ### The root -/

/-- **The landed line of `I`**, from the landed line `H` of `J`, the stopped lines `B n` of `J` and, for each, a stopped
line of `I` which ends with it.  No probability. -/
theorem land {p : PairParameters} {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ)
    (hc : Closes I J Φ Φc) {h : Fld I.window} {H : Curve} (hH : J.graphAt p (restrictField J.window h) true H)
    (hB : ∀ n : ℕ, 1/((n:ℝ)+1) < J.modulus → ∃ B, J.lineBefore p (restrictField J.window h) true B ∧
      (∃ w, B.finish = pt w ∧ w.re = J.modulus - 1/((n:ℝ)+1)) ∧ B.Prefix H ∧
      ∃ A, I.lineBefore p h true A ∧ ∃ T₀ ∈ Ico (0 : ℝ) 1, A.part T₀ 1 = B.map (fun q => pt (Φc (value q))))
    (nest : ∀ A B, I.lineBefore p h true A → I.lineBefore p h true B → A.Prefix B ∨ B.Prefix A) :
    ∃ G, I.graphAt p h true G := by
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨Hs, H0, H1, Hft, Htr, -⟩ := hH
  -- the path of `H` in the strip of `J`
  set w : ℝ → ℂ := fun x => value (H.run x) with hw
  have inC : ∀ x ∈ Icc (0 : ℝ) 1, H.run x = pt (w x) ∧ (w x).re ∈ Icc 0 J.modulus := by
    intro x hx
    rcases Htr (mem_image_of_mem _ hx) with (⟨v, hv, e⟩ | ⟨v, hv, e⟩) | ⟨v, hv, e⟩ <;>
      (have wv : w x = v := by show value (H.run x) = v; rw [← e]; rfl) <;> rw [wv, ← e] <;>
      refine ⟨rfl, ?_⟩
    · exact Ioo_subset_Icc_self hv
    · rw [show v.re = 0 from hv]; exact ⟨le_rfl, mJ.le⟩
    · rw [show v.re = J.modulus from hv]; exact ⟨mJ.le, le_rfl⟩
  have early : ∀ x ∈ Ico (0 : ℝ) 1, (w x).re ∈ Ico 0 J.modulus := by
    intro x hx
    have x1 : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
    refine ⟨(inC x x1).2.1, lt_of_le_of_ne (inC x x1).2.2 fun e => ?_⟩
    have mem : H.run x ∈ J.oneEdge := by
      rw [(inC x x1).1]; exact ⟨_, e, rfl⟩
    have le : H.firstTime J.oneEdge ≤ x :=
      csInf_le ⟨0, fun y hy => by
        rcases hy with rfl | hy
        · exact zero_le_one
        · exact hy.1.1⟩ (mem_insert_of_mem _ ⟨x1, mem⟩)
    rw [Hft] at le
    exact hx.2.not_ge le
  have wc : ContinuousOn w (Icc (0 : ℝ) 1) := by
    intro x hx
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt := crun H x hx
    have e : ∀ s ∈ Icc (0 : ℝ) 1, H.run s = pt (w s) := fun s hs => (inC s hs).1
    rw [ContinuousWithinAt, e x hx] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => e s hs)
  have wi : InjOn w (Icc (0 : ℝ) 1) := by
    intro a ha b hb e
    exact Hs ha hb (by rw [(inC a ha).1, (inC b hb).1, e])
  set f : Sph → Sph := fun q => pt (Φc (value q)) with hf
  set q : ℝ → Sph := fun x => pt (Φc (w x)) with hq
  have qf : ∀ x, f (H.run x) = q x := fun x => rfl
  have qc : ContinuousOn q (Icc (0 : ℝ) 1) :=
    OnePoint.continuous_coe.comp_continuousOn (hc.cont.comp wc fun x hx => (inC x hx).2)
  have qre : ∀ x ∈ Ico (0 : ℝ) 1, (Φc (w x)).re ∈ Ico 0 I.modulus := by
    intro x hx
    have m := (inC x (Ico_subset_Icc_self hx)).2
    refine ⟨(hc.maps _ m).1, lt_of_le_of_ne (hc.maps _ m).2 fun e => ?_⟩
    exact (early x hx).2.ne ((hc.edge _ m).2 e)
  have q1 : (Φc (w 1)).re = I.modulus := by
    have m := (inC 1 o01).2
    refine (hc.edge _ m).1 ?_
    obtain ⟨v, hv, e⟩ := H1
    have : pt v = pt (w 1) := e.trans (inC 1 o01).1
    rw [← OnePoint.coe_injective this]; exact hv
  -- the stopped lines
  obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt mJ
  have small : ∀ n, n0 ≤ n → 1/((n:ℝ)+1) < J.modulus := fun n hn =>
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hn0
  have data : ∀ n, n0 ≤ n → ∃ u : ℝ, u ∈ Icc (0 : ℝ) 1 ∧ (w u).re = J.modulus - 1/((n:ℝ)+1) ∧
      ∃ A, I.lineBefore p h true A ∧ ∃ T₀ ∈ Ico (0 : ℝ) 1, A.part T₀ 1 =
        (H.part 0 u).map f := by
    intro n hn
    obtain ⟨B, -, ⟨v, hv, vre⟩, ⟨u, hu, e⟩, A', hA', T₀, hT₀, eq⟩ := hB n (small n hn)
    refine ⟨u, hu, ?_, A', hA', T₀, hT₀, by rw [e]; exact eq⟩
    have : B.finish = H.run u := by
      rw [← e]
      show (H.part 0 u).run 1 = H.run u
      rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 H hu o01, mul_one]
    have eq2 : pt v = pt (w u) := hv.symm.trans (this.trans (inC u hu).1)
    rw [← OnePoint.coe_injective eq2]; exact vre
  choose! u u01 ure L hL t ht heq using data
  have u1 : ∀ n, n0 ≤ n → u n < 1 := by
    intro n hn
    refine lt_of_le_of_ne (u01 n hn).2 fun e => ?_
    have a := ure n hn
    rw [e] at a
    have b : (w 1).re = J.modulus := by
      obtain ⟨v, hv, e'⟩ := H1
      have : pt v = pt (w 1) := e'.trans (inC 1 o01).1
      rw [← OnePoint.coe_injective this]; exact hv
    have : (0 : ℝ) < 1/((n:ℝ)+1) := by positivity
    linarith
  have far : ∀ x ∈ Ico (0 : ℝ) 1, ∃ N, n0 ≤ N ∧ ∀ n, N ≤ n → x < u n := by
    intro x hx
    have sub : Icc 0 x ⊆ Ico (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans_lt hx.2⟩
    obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hx.1)
      (Complex.continuous_re.comp_continuousOn (wc.mono (sub.trans Ico_subset_Icc_self)))
    have gap : 0 < J.modulus - (w y).re := sub_pos.2 (early y (sub hy)).2
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt gap
    refine ⟨max N n0, le_max_right _ _, fun n hn => ?_⟩
    have n0n : n0 ≤ n := (le_max_right _ _).trans hn
    by_contra hcon
    have mem : u n ∈ Icc 0 x := ⟨(u01 n n0n).1, not_lt.1 hcon⟩
    have le : (w (u n)).re ≤ (w y).re := hmax mem
    have : 1/((n:ℝ)+1) ≤ 1/((N:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ ((le_max_left _ _).trans hn))
    rw [ure n n0n] at le
    linarith
  have u0 : ∀ n, n0 ≤ n → 0 < u n := by
    intro n hn
    refine lt_of_le_of_ne (u01 n hn).1 fun e => ?_
    have a := ure n hn
    rw [← e] at a
    have b : (w 0).re = 0 := by
      have : pt (w 0) = pt ((J.force : ℂ) * Complex.I) := (inC 0 z01).1.symm.trans H0
      rw [OnePoint.coe_injective this]; simp
    have := small n hn
    linarith
  -- what each stopped line of `I` is made of
  have piece : ∀ n, n0 ≤ n →
      (∀ a ∈ Icc 0 (u n), ∀ b ∈ Icc 0 (u n), q a = q b → a = b) ∧ q 0 = (L n).run (t n) ∧
        q (u n) = (L n).run 1 ∧ (fun x => q (u n * x)) '' Icc (0 : ℝ) 1 = (L n).run '' Icc (t n) 1 := by
    intro n hn
    have um : MapsTo (fun x => u n * x) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun x hx =>
      ⟨mul_nonneg (u0 n hn).le hx.1, mul_le_one₀ (u01 n hn).2 hx.1 hx.2⟩
    have um' : ∀ x ∈ Icc (0 : ℝ) 1, u n * x ∈ Ico (0 : ℝ) 1 := fun x hx =>
      ⟨(um hx).1, (mul_le_of_le_one_right (u0 n hn).le hx.2).trans_lt (u1 n hn)⟩
    have Fc : ContinuousOn (fun x => q (u n * x)) (Icc (0 : ℝ) 1) :=
      qc.comp (continuous_const.mul continuous_id).continuousOn um
    have eF : (H.part 0 (u n)).map f = Curve.ofFun (fun x => q (u n * x)) := by
      refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun x => ?_
      show f ((H.part 0 (u n)).run x) = q (u n * x)
      rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 H (u01 n hn) x.2]
    have nc : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, q (u n * c) ≠ q (u n * a) := by
      intro a b a0 ab b1
      have sub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc a0 b1
      obtain ⟨c, hcm, ne⟩ := not_const g hc (z := fun x => w (u n * x)) ab
        ((wc.comp (continuous_const.mul continuous_id).continuousOn um).mono sub)
        (fun x hx y hy e => mul_left_cancel₀ (u0 n hn).ne' (wi (um (sub hx)) (um (sub hy)) e))
        (fun x hx => early _ (um' x (sub hx)))
      exact ⟨c, hcm, fun e => ne (OnePoint.coe_injective e)⟩
    obtain ⟨inj, e0, e1, im⟩ := rest_of (hL n hn).1 (ht n hn) Fc nc (by rw [← eF]; exact heq n hn)
    refine ⟨fun a ha b hb e => ?_, by simpa using e0, by simpa using e1, im⟩
    have un := u0 n hn
    have key : ∀ c ∈ Icc 0 (u n), c / u n ∈ Icc (0 : ℝ) 1 ∧ u n * (c / u n) = c := fun c hcm =>
      ⟨⟨div_nonneg hcm.1 un.le, (div_le_one un).2 hcm.2⟩, mul_div_cancel₀ _ un.ne'⟩
    have := inj (key a ha).1 (key b hb).1 (by
      show q (u n * (a / u n)) = q (u n * (b / u n))
      rw [(key a ha).2, (key b hb).2]; exact e)
    rw [← (key a ha).2, ← (key b hb).2, this]
  have qi : InjOn q (Icc (0 : ℝ) 1) := by
    have inner : ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1, q a = q b → a = b := by
      intro a ha b hb e
      obtain ⟨N, hN, far'⟩ := far (max a b) ⟨ha.1.trans (le_max_left _ _), max_lt ha.2 hb.2⟩
      have m := far' N le_rfl
      exact (piece N hN).1 a ⟨ha.1, (le_max_left _ _).trans m.le⟩ b ⟨hb.1, (le_max_right _ _).trans m.le⟩ e
    have last : ∀ a ∈ Ico (0 : ℝ) 1, q a ≠ q 1 := by
      intro a ha e
      have := congrArg Complex.re (OnePoint.coe_injective e)
      rw [q1] at this
      exact (qre a ha).2.ne this
    intro a ha b hb e
    rcases ha.2.lt_or_eq with a1 | a1 <;> rcases hb.2.lt_or_eq with b1 | b1
    · exact inner a ⟨ha.1, a1⟩ b ⟨hb.1, b1⟩ e
    · exact (last a ⟨ha.1, a1⟩ (b1 ▸ e)).elim
    · exact (last b ⟨hb.1, b1⟩ (a1 ▸ e.symm)).elim
    · rw [a1, b1]
  -- the common initial part
  set P := L n0 with hP
  set t0 := t n0 with ht0'
  have t00 : t0 ∈ Ico (0 : ℝ) 1 := ht n0 le_rfl
  have Pl := hL n0 le_rfl
  have qP : q 0 = P.run t0 := (piece n0 le_rfl).2.1
  have init : ∀ n, n0 ≤ n → (L n).run '' Icc 0 (t n) = P.run '' Icc 0 t0 := by
    intro n hn
    have Ln := hL n hn
    have tn := ht n hn
    have same : (L n).run (t n) = P.run t0 := (piece n hn).2.1.symm.trans qP
    have key : ∀ (X Y : Curve), Y.Simple → ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → X.run x = Y.run y →
        X.Prefix Y → X.run '' Icc 0 x = Y.run '' Icc 0 y := by
      rintro X Y hY x y hx hy e ⟨σ, hσ, rfl⟩
      have run : ∀ s ∈ Icc (0 : ℝ) 1, (Y.part 0 σ).run s = Y.run (σ * s) := fun s hs =>
        IGBlueprint.Lib.N27_1.CurveSplit.run_part0 Y hσ hs
      have m : σ * x ∈ Icc (0 : ℝ) 1 := unitInterval.mul_mem hσ hx
      have exy : σ * x = y := hY m hy ((run x hx).symm.trans e)
      apply Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩
        have s01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
        refine ⟨σ * s, ⟨mul_nonneg hσ.1 hs.1, exy ▸ mul_le_mul_of_nonneg_left hs.2 hσ.1⟩, (run s s01).symm⟩
      · rintro _ ⟨r, hr, rfl⟩
        rcases hσ.1.lt_or_eq with s0 | s0
        · have rs : r / σ ∈ Icc 0 x :=
            ⟨div_nonneg hr.1 s0.le, (div_le_iff₀ s0).2 (by rw [mul_comm, exy]; exact hr.2)⟩
          refine ⟨r / σ, rs, ?_⟩
          rw [run _ ⟨rs.1, rs.2.trans hx.2⟩, mul_div_cancel₀ _ s0.ne']
        · have y0 : y = 0 := by rw [← exy, ← s0, zero_mul]
          have r0 : r = 0 := le_antisymm (y0 ▸ hr.2) hr.1
          refine ⟨0, ⟨le_rfl, hx.1⟩, ?_⟩
          rw [run 0 z01, mul_zero, r0]
    have ti : t n ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self tn
    have t0i : t0 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self t00
    rcases nest (L n) P Ln Pl with hp | hp
    · exact key (L n) P Pl.1 (t n) t0 ti t0i same hp
    · exact (key P (L n) Ln.1 t0 (t n) t0i ti same.symm hp).symm
  -- the path of the line of `I`
  have d : 0 < 1 - t0 := by linarith [t00.2]
  set E : ℝ → Sph := fun s => if s ≤ t0 then P.run s else q ((s - t0)/(1 - t0)) with hE
  have E1 : ∀ s, s ≤ t0 → E s = P.run s := fun s hs => if_pos hs
  have E2 : ∀ s, t0 ≤ s → E s = q ((s - t0)/(1 - t0)) := by
    intro s hs
    rcases hs.lt_or_eq with h' | h'
    · exact if_neg (not_le.2 h')
    · rw [E1 s h'.ge, ← h', sub_self, zero_div, qP]
  have m2 : MapsTo (fun s => (s - t0)/(1 - t0)) (Icc t0 1) (Icc (0 : ℝ) 1) := fun s hs =>
    ⟨div_nonneg (by linarith [hs.1]) d.le, (div_le_one d).2 (by linarith [hs.2])⟩
  have Ec : ContinuousOn E (Icc (0 : ℝ) 1) := by
    rw [← Icc_union_Icc_eq_Icc t00.1 t00.2.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact ((crun P).mono (Icc_subset_Icc_right t00.2.le)).congr fun s hs => E1 s hs.2
    · refine (qc.comp (by fun_prop : Continuous fun s => (s - t0)/(1 - t0)).continuousOn m2).congr fun s hs => ?_
      exact E2 s hs.1
  have back : ∀ x ∈ Icc (0 : ℝ) 1, t0 ≤ t0 + (1 - t0)*x ∧ t0 + (1 - t0)*x ≤ 1 ∧ E (t0 + (1 - t0)*x) = q x := by
    intro x hx
    have a : t0 ≤ t0 + (1 - t0)*x := by nlinarith [hx.1]
    refine ⟨a, by nlinarith [hx.2], ?_⟩
    rw [E2 _ a, add_sub_cancel_left, mul_div_cancel_left₀ _ d.ne']
  have apart : ∀ s ∈ Icc 0 t0, ∀ x ∈ Ioo (0 : ℝ) 1, P.run s ≠ q x := by
    intro s hs x hx e
    obtain ⟨N, hN, far'⟩ := far x (Ioo_subset_Ico_self hx)
    have xu := far' N le_rfl
    have un := u0 N hN
    obtain ⟨s', hs', es⟩ : P.run s ∈ (L N).run '' Icc 0 (t N) := by
      rw [init N hN]; exact mem_image_of_mem _ hs
    have xd : x / u N ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1.le un.le, (div_le_one un).2 xu.le⟩
    obtain ⟨r, hr, er⟩ : q x ∈ (L N).run '' Icc (t N) 1 := by
      rw [← (piece N hN).2.2.2]
      exact ⟨_, xd, by show q (u N * (x / u N)) = q x; rw [mul_div_cancel₀ _ un.ne']⟩
    have tN := ht N hN
    have sr : s' = r := (hL N hN).1 ⟨hs'.1, hs'.2.trans tN.2.le⟩ ⟨tN.1.trans hr.1, hr.2⟩ (by rw [es, er, e])
    have rt : r = t N := le_antisymm (sr ▸ hs'.2) hr.1
    have : q x = q 0 := by rw [← er, rt, (piece N hN).2.1]
    exact hx.1.ne' (qi (Ioo_subset_Icc_self hx) z01 this)
  have Ei : InjOn E (Icc (0 : ℝ) 1) := by
    have cross : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ t0 → t0 < b → E a ≠ E b := by
      intro a ha b hb at0 bt0 e
      rw [E1 a at0, E2 b bt0.le] at e
      have xm := m2 ⟨bt0.le, hb.2⟩
      have x0 : 0 < (b - t0)/(1 - t0) := div_pos (by linarith) d
      rcases xm.2.lt_or_eq with x1 | x1
      · exact apart a ⟨ha.1, at0⟩ _ ⟨x0, x1⟩ e
      · simp only at x1
        rw [x1] at e
        have mem : P.run a ∈ P.trace := mem_image_of_mem _ ha
        rcases Pl.2.2.2.1 mem with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
        · have : v = Φc (w 1) := OnePoint.coe_injective (ev.trans e)
          exact hv.2.ne (this ▸ q1)
        · have : v = Φc (w 1) := OnePoint.coe_injective (ev.trans e)
          have a0 : v.re = 0 := hv
          rw [this, q1] at a0
          exact mI.ne' a0
    intro a ha b hb e
    rcases le_or_gt a t0 with a0 | a0 <;> rcases le_or_gt b t0 with b0 | b0
    · rw [E1 a a0, E1 b b0] at e
      exact Pl.1 ha hb e
    · exact (cross a ha b hb a0 b0 e).elim
    · exact (cross b hb a ha b0 a0 e.symm).elim
    · rw [E2 a a0.le, E2 b b0.le] at e
      have := qi (m2 ⟨a0.le, ha.2⟩) (m2 ⟨b0.le, hb.2⟩) e
      have := (div_left_inj' d.ne').1 this
      linarith
  obtain ⟨Gs, G0, G1, -, Gft⟩ := IGBlueprint.Lib.N79_1Lift.simple_ends Ec Ei
  set G := Curve.ofFun E with hG
  have E0 : E 0 = P.run 0 := E1 0 t00.1
  have Eone : E 1 = q 1 := by
    rw [E2 1 t00.2.le, div_self d.ne']
  have Estrip : ∀ s ∈ Ico (0 : ℝ) 1, ∃ v : ℂ, E s = pt v ∧ v.re ∈ Ico 0 I.modulus := by
    intro s hs
    rcases le_or_gt s t0 with s0 | s0
    · rw [E1 s s0]
      rcases Pl.2.2.2.1 (mem_image_of_mem _ (Ico_subset_Icc_self hs)) with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
      · exact ⟨v, ev.symm, hv.1.le, hv.2⟩
      · refine ⟨v, ev.symm, ?_⟩
        rw [show v.re = 0 from hv]; exact ⟨le_rfl, mI⟩
    · rw [E2 s s0.le]
      have x1 : (s - t0)/(1 - t0) < 1 := (div_lt_one d).2 (by linarith [hs.2])
      exact ⟨_, rfl, qre _ ⟨(m2 ⟨s0.le, hs.2.le⟩).1, x1⟩⟩
  have Elast : E 1 ∈ I.oneEdge := by
    rw [Eone]; exact ⟨_, q1, rfl⟩
  have only : ∀ s ∈ Icc (0 : ℝ) 1, E s ∈ I.oneEdge → s = 1 := by
    intro s hs ⟨v, hv, e⟩
    rcases hs.2.lt_or_eq with s1 | s1
    · obtain ⟨v', e', hv'⟩ := Estrip s ⟨hs.1, s1⟩
      have : v = v' := OnePoint.coe_injective (e.trans e')
      exact (hv'.2.ne (this ▸ hv)).elim
    · exact s1
  have Gtr : G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge := by
    intro z hz
    have hz' : z ∈ E '' Icc (0 : ℝ) 1 := by rw [← (ends_of Ec).2.2]; exact hz
    obtain ⟨s, hs, rfl⟩ := hz'
    rcases hs.2.lt_or_eq with s1 | s1
    · obtain ⟨v, e, hv⟩ := Estrip s ⟨hs.1, s1⟩
      rcases hv.1.lt_or_eq with h0 | h0
      · exact Or.inl (Or.inl ⟨v, ⟨h0, hv.2⟩, e.symm⟩)
      · exact Or.inl (Or.inr ⟨v, h0.symm, e.symm⟩)
    · rw [s1]; exact Or.inr Elast
  obtain ⟨φ, hφ⟩ := exists_clocked Ec
  have φm : StrictMonoOn φ (Icc (0 : ℝ) 1) := by
    refine hφ.strict fun a b a0 ab b1 => ⟨b, ⟨ab.le, le_rfl⟩, fun e => ?_⟩
    exact ab.ne' (Ei ⟨a0.trans ab.le, b1⟩ ⟨a0, ab.le.trans b1⟩ e)
  -- every point before the end lies on a stopped line of `I` which is an initial part of `G`
  have initial : ∀ x ∈ Ico (0 : ℝ) 1, ∃ τ : ℝ, x < τ ∧ τ ∈ Icc (0 : ℝ) 1 ∧ I.lineBefore p h true (G.part 0 τ) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := hφ.surj (Ico_subset_Icc_self hx)
    have s1 : s < 1 := by
      refine lt_of_le_of_ne hs.2 fun e => ?_
      have := hx.2
      rw [e, hφ.toClk.one] at this
      exact lt_irrefl _ this
    set x0 := max 0 ((s - t0)/(1 - t0)) with hx0
    have x01 : x0 < 1 := max_lt one_pos ((div_lt_one d).2 (by linarith))
    obtain ⟨n, hn, far'⟩ := far x0 ⟨le_max_left _ _, x01⟩
    have xu := far' n le_rfl
    have un := u0 n hn
    have unI := u01 n hn
    set v := t0 + (1 - t0)*u n with hv
    have bv := back (u n) unI
    have vI : v ∈ Ioc (0 : ℝ) 1 := ⟨by nlinarith [t00.1], bv.2.1⟩
    have sv : s < v := by
      have : (s - t0)/(1 - t0) < u n := (le_max_right _ _).trans_lt xu
      rw [div_lt_iff₀ d] at this
      rw [hv]; linarith
    have vm : v ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self vI
    have Ln := hL n hn
    have tn := ht n hn
    have pn := piece n hn
    have c1 : (L n) = Curve.ofFun (fun y => E (v*y)) := by
      refine eq_piece Ln.1 Ec Ei vI ?_ ?_ ?_
      · rw [E0]; exact Ln.2.1.trans Pl.2.1.symm
      · rw [← pn.2.2.1]; exact bv.2.2.symm
      · rintro _ ⟨r, hr, rfl⟩
        rcases le_or_gt r (t n) with rt | rt
        · have mem : (L n).run r ∈ P.run '' Icc 0 t0 := by
            rw [← init n hn]; exact mem_image_of_mem _ ⟨hr.1, rt⟩
          obtain ⟨s', hs', e⟩ := mem
          refine ⟨s', ⟨hs'.1, hs'.2.trans ?_⟩, (E1 s' hs'.2).trans e⟩
          rw [hv]; nlinarith [unI.1]
        · have mem : (L n).run r ∈ (fun y => q (u n * y)) '' Icc (0 : ℝ) 1 := by
            rw [pn.2.2.2]; exact mem_image_of_mem _ ⟨rt.le, hr.2⟩
          obtain ⟨y, hy, e⟩ := mem
          have b := back (u n * y) (unitInterval.mul_mem unI hy)
          refine ⟨t0 + (1 - t0)*(u n * y), ⟨t00.1.trans b.1, ?_⟩, b.2.2.trans e⟩
          have : u n * y ≤ u n := mul_le_of_le_one_right unI.1 hy.2
          rw [hv]; nlinarith
    have φv : φ v ∈ Icc (0 : ℝ) 1 := hφ.maps vm
    have vpos : 0 < φ v := by
      have := φm z01 vm vI.1
      rwa [hφ.toClk.zero] at this
    have c2 : G.part 0 (φ v) = Curve.ofFun (fun y => E (v*y)) := by
      have run : ∀ y ∈ Icc (0 : ℝ) 1, (G.part 0 (φ v)).run y = G.run (φ v * y) := fun y hy =>
        IGBlueprint.Lib.N27_1.CurveSplit.run_part0 G φv hy
      have simple : (G.part 0 (φ v)).Simple := by
        intro a ha b hb e
        rw [run a ha, run b hb] at e
        exact mul_left_cancel₀ vpos.ne'
          (Gs (unitInterval.mul_mem φv ha) (unitInterval.mul_mem φv hb) e)
      refine eq_piece simple Ec Ei vI ?_ ?_ ?_
      · rw [run 0 z01, mul_zero]; exact G0
      · rw [run 1 o01, mul_one]; exact hφ.run v vm
      · rintro _ ⟨a, ha, rfl⟩
        rw [run a ha]
        have mem : φ v * a ∈ Icc (φ 0) (φ v) := by
          rw [hφ.toClk.zero]
          exact ⟨mul_nonneg vpos.le ha.1, mul_le_of_le_one_right vpos.le ha.2⟩
        obtain ⟨r, hr, e⟩ := intermediate_value_Icc vm.1
          (hφ.cont.mono (Icc_subset_Icc_right vm.2)) mem
        refine ⟨r, hr, ?_⟩
        rw [← e]; exact (hφ.run r ⟨hr.1, hr.2.trans vm.2⟩).symm
    exact ⟨φ v, φm hs vm sv, φv, by rw [c2, ← c1]; exact Ln⟩
  refine ⟨G, Gs, ?_, ?_, ?_, Gtr, ?_, ?_⟩
  · show G.run 0 = I.start true
    exact G0.trans (E0.trans Pl.2.1)
  · show G.run 1 ∈ I.oneEdge
    exact (show G.run 1 = E 1 from G1) ▸ Elast
  · exact Gft _ only Elast
  · intro x hx hstrip
    obtain ⟨τ, xτ, τI, line⟩ := initial x ⟨hx.1.le, hx.2⟩
    have τ0 : 0 < τ := hx.1.trans xτ
    have y01 : x/τ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx.1 τ0, (div_lt_one τ0).2 xτ⟩
    have run : (G.part 0 τ).run (x/τ) = G.run x := by
      rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 G τI (Ioo_subset_Icc_self y01), mul_div_cancel₀ _ τ0.ne']
    have F := ((follows_iff p I h true _).1 line.2.2.2.2).1 (x/τ) y01 (by rw [run]; exact hstrip)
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
    have F := ((follows_iff p I h true _).1 line.2.2.2.2).2 (x/τ) y01 (by rw [run]; exact hbase)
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

/-- **`GraphBack`** from `linesGiven` and `JExtends`. -/
theorem graphBack_of (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hX : JExtends p) : GraphBack p := by
  intro I good s hs K hK
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1, ae_given hK lI.2.2.2.1,
    hX I good s hs K hK] with J hprob feq fgrow fnest fX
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
  have prefJ : ∀ᵐ h ∂K J, ∀ B G, J.lineBefore p (restrictField J.window h) true B →
      J.graphAt p (restrictField J.window h) true G → B.Prefix G := by
    have base := lJ.2.2.1
    rw [← hlaw.2] at base
    filter_upwards [ae_of_ae_map hlaw.1 base] with h u B G using u true B G
  filter_upwards [fnest, stopped, prefJ, fX hJm hJs hlaw hsep] with h nest st pr ext
  intro A T hA hg Φ hΦ l0 l1 H hH
  have grown : Grown I J A T Φ :=
    ⟨good.1, good.2.1, hJm, hsep, houter, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hg.1, hg.2.1, hΦ⟩
  obtain ⟨Φc, hc⟩ := phiBar I J A T Φ grown
  refine land grown hc hH (fun n hn => ?_) (nest true)
  obtain ⟨B, hB, hw⟩ := st n hn
  exact ⟨B, hB, hw, pr B H hB hH, ext A T hA hg Φ hΦ l0 l1 Φc hc B hB⟩

end IGBlueprint.Root79Back

