import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N79_1Dkr01
import IGBlueprint.Lib.N79_1Dkr02
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr05
import IGBlueprint.Lib.N79_1Dkr06
import IGBlueprint.Lib.N79_1Dkr07
import IGBlueprint.Lib.N79_1Dkr08

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 7914 to 8475. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_FullFromStopped

section RemainderPart
set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical
set_option autoImplicit false

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! The proof of `FullFromStopped`. Nothing above this line is changed. -/
section FullStoppedProof

noncomputable section

namespace IGBlueprint.FullStopped
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Remainder
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_congr ofFun_reparam ofFun_run)
open IGBlueprint.RefRoot
open scoped NNReal ENNReal Real Classical

theorem clk_inv {k : ℝ → ℝ} (kk : Clk k) (ks : StrictMonoOn k (Icc 0 1)) :
    ∃ ki : ℝ → ℝ, Clk ki ∧ ∀ x ∈ Icc (0 : ℝ) 1, k (ki x) = x := by
  set ki : ℝ → ℝ := fun x => Function.invFunOn k (Icc 0 1) x with hki
  have spec : ∀ x ∈ Icc (0 : ℝ) 1, ki x ∈ Icc (0 : ℝ) 1 ∧ k (ki x) = x := by
    intro x hx
    have h := kk.surj hx
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  refine ⟨ki, ⟨fun x hx y hy h => ?_, fun x hx => (spec x hx).1, fun t ht => ?_⟩, fun x hx => (spec x hx).2⟩
  · refine (ks.le_iff_le (spec x hx).1 (spec y hy).1).1 ?_
    rw [(spec x hx).2, (spec y hy).2]; exact h
  · exact ⟨k t, kk.maps ht, ks.injOn (spec _ (kk.maps ht)).1 ht (spec _ (kk.maps ht)).2⟩

theorem clk_of {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) (hm : MonotoneOn f (Icc 0 1)) (h0 : f 0 = 0)
    (h1 : f 1 = 1) : Clk f := by
  have zer : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨hm, fun x hx => ?_, fun t ht => ?_⟩
  · exact ⟨h0 ▸ hm zer hx hx.1, h1 ▸ hm hx one hx.2⟩
  · exact intermediate_value_Icc zero_le_one hc (by rw [h0, h1]; exact ht)

/-- the first direction of the gluing: a graph of `J` is the continuation of a graph of `I` -/
theorem dir_two (p : PairParameters) (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer)
    (h : Fld I.window) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (LI : LinesAt p I h)
    (LJ : LinesAt p J (restrictField J.window h))
    (hstop : ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ T₁ ∈ Ioo T 1,
      ∃ T₂ ∈ Ico T₁ 1, ∃ B : Curve, J.lineBefore p (restrictField J.window h) false B ∧
        phys J B = phys I (A.part T T₂) ∧ interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} = ∅)
    (hA : I.lineBefore p h false A) (gr : GrownAt I A T J) (hR : Reads I (A.part 0 T) J Φ)
    (H : Curve) (hH : J.graphAt p (restrictField J.window h) false H) :
    ∃ G, I.graphAt p h false G ∧ Continues I J Φ G H := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  set h' := restrictField J.window h with hh'
  obtain ⟨L1, -, L3, -⟩ := LI
  obtain ⟨-, L2, -, -⟩ := LJ
  obtain ⟨η, ηc, ηi, ηco, ηlt, η1, η0⟩ := graph_coord p J hJ h' H hH
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zer : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hT : T ∈ Ioo (0 : ℝ) 1 := gr.1
  have hTm : T ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hT
  obtain ⟨Ψ, ⟨cΨ, ΨO, ΨS, Ψd⟩, ΨΦ⟩ := reading I J hI hJ A hA.2.1 hA.2.2.2.1 T hT Φ hR
  obtain ⟨aco, ac⟩ := coord I hI A hA.2.2.2.1
  set a : ℝ → ℂ := fun t => value (A.run t) with ha
  have aT : Ψ (η 0) = a T := by
    have e : pt (Ψ (η 0)) = pt (a T) := by
      rw [η0, Ψd]; exact (aco T hTm).1
    exact OnePoint.coe_injective e
  have ηS : ∀ t ∈ Ico (0 : ℝ) 1, (η t).re ∈ Ico 0 J.modulus := fun t ht =>
    ⟨(ηco t (Ico_subset_Icc_self ht)).2.1, ηlt t ht⟩
  obtain ⟨m0, hm0, bound⟩ := re_bound I hm A hA.2.2.2.1
  have am0 : ∀ t ∈ Icc (0 : ℝ) 1, (a t).re ≤ m0 := by
    intro t ht
    obtain ⟨w, e, -, h2⟩ := bound t ht
    simp only [ha, e, IGBlueprint.Lib.N79_2.value_pt]; exact h2
  -- initial parts of the line of `J` are read on stopped lines of `I`
  have claim : ∀ μs < (1 : ℝ), ∃ μ ∈ Ioo μs 1, ∃ An : Curve, ∃ lam T₂ : ℝ, ∃ k : ℝ → ℝ,
      I.lineBefore p h false An ∧ lam ∈ Ioo (0 : ℝ) 1 ∧ An.part 0 lam = A ∧ T₂ ∈ Ioo (lam * T) 1 ∧
      Clk k ∧ StrictMonoOn k (Icc 0 1) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, value (An.run (lam * T + (T₂ - lam * T) * v)) = Ψ (η (μ * k v)) := by
    intro μs hμs
    set ν := max μs 0 with hν
    have ν1 : ν < 1 := max_lt hμs one_pos
    have ν0 : 0 ≤ ν := le_max_right _ _
    have sub : Icc 0 ν ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ν1.le
    obtain ⟨z, hz, top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ν0)
      (Complex.continuous_re.comp_continuousOn (ηc.mono sub))
    set c := (η z).re with hc
    have cm : c < J.modulus := ηlt z ⟨hz.1, hz.2.trans_lt ν1⟩
    obtain ⟨c', hc', low⟩ := read_low I J hI hJ Ψ cΨ ΨO ΨS c cm
    set d := I.modulus - max c' m0 with hd
    have d0 : 0 < d := sub_pos.2 (max_lt hc' hm0)
    set e := min d I.modulus / 2 with he
    have e0 : 0 < e := by rw [he]; exact half_pos (lt_min d0 hm)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt e0
    set r : ℝ := 1 / ((n : ℝ) + 1) with hr
    have r0 : 0 < r := by rw [hr]; positivity
    have rd : 2 * r < d := by
      have : e ≤ d / 2 := by rw [he]; exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      linarith
    have rm : r < I.modulus := by
      have : e ≤ I.modulus / 2 := by rw [he]; exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith
    have m0r : m0 < I.modulus - r := by
      have := le_max_right c' m0
      linarith
    have c'r : c' < I.modulus - 2 * r := by
      have := le_max_left c' m0
      linarith
    obtain ⟨An, lbn, ⟨w, wf, wr⟩, -⟩ := L1 n rm
    obtain ⟨anco, anc⟩ := coord I hI An lbn.2.2.2.1
    set an : ℝ → ℂ := fun t => value (An.run t) with han
    have an1 : (an 1).re = I.modulus - r := by
      have : an 1 = w := by
        show value (An.run 1) = w
        rw [show An.run 1 = pt w from wf, IGBlueprint.Lib.N79_2.value_pt]
      rw [this]; exact wr
    have pre : A.Prefix An := by
      rcases L3 A An hA lbn with c1 | ⟨x, hx, ex⟩
      · exact c1
      · exfalso
        have run : An.run 1 = A.run x := by
          rw [← ex]; exact IGBlueprint.Lib.N47_3Fin.run_part_one A 0 x
        have : an 1 = a x := by simp only [han, ha, run]
        have h1 := am0 x hx
        rw [← this, an1] at h1
        linarith
    obtain ⟨lam, hlam, elam⟩ := pre
    have Afin : A.run 1 = An.run lam := by
      rw [← elam]; exact IGBlueprint.Lib.N47_3Fin.run_part_one An 0 lam
    have lam1 : lam < 1 := by
      refine lt_of_le_of_ne hlam.2 fun e1 => ?_
      have : a 1 = an 1 := by simp only [han, ha, Afin, e1]
      have h1 := am0 1 one
      rw [this, an1] at h1
      linarith
    have lam0 : 0 < lam := by
      refine lt_of_le_of_ne hlam.1 fun e1 => ?_
      have a0 : A.run 0 = An.run 0 := by
        rw [← elam]; exact IGBlueprint.Lib.N47_3Fin.run_part_zero An 0 lam
      exact zero_ne_one (hA.1 zer one (by rw [a0, Afin, ← e1]))
    set T' := lam * T with hT'
    have T'0 : 0 < T' := mul_pos lam0 hT.1
    have T'1 : T' < 1 := (mul_lt_of_lt_one_right lam0 hT.2).trans lam1
    have AT : A.part 0 T = An.part 0 T' := by
      rw [← elam, part_of_prefix An hlam le_rfl hT.1.le hT.2.le, mul_zero]
    have ATrun : A.run T = An.run T' :=
      (IGBlueprint.Lib.N47_3Fin.run_part_one A 0 T).symm.trans
        ((congrArg (fun c : Curve => c.run 1) AT).trans (IGBlueprint.Lib.N47_3Fin.run_part_one An 0 T'))
    have gr' : GrownAt I An T' J := by
      refine ⟨⟨T'0, T'1⟩, ?_⟩
      rw [← AT]; exact gr.2
    obtain ⟨T₁, hT₁, far⟩ : ∃ T₁ ∈ Ioo T' 1, ∀ t ∈ Icc T₁ 1, I.modulus - 2 * r < (an t).re := by
      have cc : ContinuousWithinAt (fun t => (an t).re) (Icc 0 1) 1 :=
        (Complex.continuous_re.comp_continuousOn anc) 1 one
      have ev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1, I.modulus - 2 * r < (an t).re :=
        cc.eventually (lt_mem_nhds (by show I.modulus - 2 * r < (an 1).re; rw [an1]; linarith))
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 ev
      set T₁ := max ((1 + T') / 2) (1 - ε / 2) with hT₁
      have a1 : (1 + T') / 2 ≤ T₁ := le_max_left _ _
      have a2 : 1 - ε / 2 ≤ T₁ := le_max_right _ _
      have a3 : T₁ < 1 := max_lt (by linarith) (by linarith)
      refine ⟨T₁, ⟨by linarith, a3⟩, fun t ht => hb ⟨?_, ?_, ht.2⟩⟩
      · rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      · linarith [ht.1]
    obtain ⟨T₂, hT₂, B, lbB, eB, thin⟩ := hstop An T' lbn gr' T₁ hT₁
    have T'2 : T' < T₂ := hT₁.1.trans_le hT₂.1
    have mt : MapsTo (fun v => T' + (T₂ - T') * v) (Icc (0 : ℝ) 1) (Icc 0 1) := by
      intro v hv
      have h1 := mul_nonneg (sub_nonneg.2 T'2.le) hv.1
      have h2 := mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.2 T'2.le)
      exact ⟨by linarith, by linarith [mul_one (T₂ - T'), hT₂.2]⟩
    set G' : ℝ → ℂ := fun v => an (T' + (T₂ - T') * v) with hG'
    have G'c : ContinuousOn G' (Icc 0 1) :=
      anc.comp (by fun_prop : Continuous fun v : ℝ => T' + (T₂ - T') * v).continuousOn mt
    have G'i : InjOn G' (Icc 0 1) := by
      intro x hx y hy e1
      have : An.run (T' + (T₂ - T') * x) = An.run (T' + (T₂ - T') * y) := by
        rw [(anco _ (mt hx)).1, (anco _ (mt hy)).1]; exact congrArg pt e1
      have := lbn.1 (mt hx) (mt hy) this
      exact mul_left_cancel₀ (sub_pos.2 T'2).ne' (by linarith)
    have G'm : ∀ v ∈ Icc (0 : ℝ) 1, (G' v).re ∈ Ico 0 I.modulus := fun v hv => (anco _ (mt hv)).2
    have eq : phys J B = Curve.ofFun fun v => I.logPoint (G' v) := by
      rw [eB, part_coord An an anc (fun t ht => (anco t ht).1) T'0.le T'2.le hT₂.2.le]
      exact phys_ofFun I hI G' G'c fun v hv => Ico_subset_Icc_self (G'm v hv)
    have h0 : G' 0 = Ψ (value B.start) := by
      have e1 : value B.start = η 0 := by
        rw [η0, lbB.2.1]; exact IGBlueprint.Lib.N79_2.value_pt _
      rw [e1, aT]
      simp only [hG', mul_zero, add_zero, han, ha, ATrun]
    obtain ⟨k, kk, ks, ek⟩ := lift_line I J hI hJ Ψ cΨ ΨO (fun w hw => (ΨS w hw).2) B lbB.1 lbB.2.2.2.1 thin
      G' G'c G'i G'm eq h0
    obtain ⟨μ, hμ, eμ⟩ := L2 B H lbB hH
    have run : ∀ x ∈ Icc (0 : ℝ) 1, B.run x = H.run (μ * x) := by
      intro x hx
      rw [← eμ]; exact IGBlueprint.Lib.N27_1.CurveSplit.run_part0 H hμ hx
    have μm : ∀ x ∈ Icc (0 : ℝ) 1, μ * x ∈ Icc (0 : ℝ) 1 := fun x hx =>
      ⟨mul_nonneg hμ.1 hx.1, mul_le_one₀ hμ.2 hx.1 hx.2⟩
    have val : ∀ x ∈ Icc (0 : ℝ) 1, value (B.run x) = η (μ * x) := by
      intro x hx
      rw [run x hx, (ηco _ (μm x hx)).1, IGBlueprint.Lib.N79_2.value_pt]
    have μ1 : μ < 1 := by
      refine lt_of_le_of_ne hμ.2 fun e1 => ?_
      obtain ⟨u, hu, eu⟩ := lbB.2.2.1
      have : pt u = pt (η 1) := by
        rw [← (ηco 1 one).1]
        have := run 1 one
        rw [e1, one_mul] at this
        rw [← this]; exact eu
      rw [OnePoint.coe_injective this] at hu
      exact hu.2.ne η1
    have eqv : ∀ v ∈ Icc (0 : ℝ) 1, G' v = Ψ (η (μ * k v)) := by
      intro v hv
      rw [ek v hv, val _ (kk.maps hv)]
    have μν : ν < μ := by
      refine not_le.1 fun c1 => ?_
      have k1 : k 1 = 1 := kk.one
      have e1 := eqv 1 one
      rw [k1, mul_one] at e1
      have μmem : μ ∈ Icc 0 ν := ⟨hμ.1, c1⟩
      have h1 : (η μ).re ∈ Icc 0 c := ⟨(ηco μ hμ).2.1, top μmem⟩
      have h2 := low (η μ) h1
      rw [← e1] at h2
      have h3 := far T₂ ⟨hT₂.1, hT₂.2.le⟩
      have e2 : G' 1 = an T₂ := by
        show an (T' + (T₂ - T') * 1) = an T₂
        congr 1; ring
      rw [e2] at h2
      linarith
    exact ⟨μ, ⟨(le_max_left _ _).trans_lt μν, μ1⟩, An, lam, T₂, k, lbn, ⟨lam0, lam1⟩, elam, ⟨T'2, hT₂.2⟩,
      kk, ks, eqv⟩
  -- the continuation read in `I`
  set y : ℝ := (η 1).im with hy
  have η1e : η 1 = J.modulus + y * Complex.I := by
    apply Complex.ext <;> simp [η1, hy]
  obtain ⟨y₁, -, lim⟩ := read_edge I J hI hJ ho Φ hR.1 hR.2.1 hR.2.2.1 y
  set Q : ℝ → ℂ := fun t => if t < 1 then Ψ (η t) else I.modulus + y₁ * Complex.I with hQ
  have Qlt : ∀ t < (1 : ℝ), Q t = Ψ (η t) := fun t ht => by simp only [hQ, if_pos ht]
  have Q1 : Q 1 = I.modulus + y₁ * Complex.I := by simp only [hQ, lt_irrefl, if_false]
  have Q1re : (Q 1).re = I.modulus := by rw [Q1]; simp
  have Qm : ∀ t ∈ Ico (0 : ℝ) 1, (Q t).re ∈ Ico 0 I.modulus := by
    intro t ht
    rw [Qlt t ht.2]; exact (ΨS _ (ηS t ht)).1
  have Qc : ContinuousOn Q (Icc 0 1) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with s1 | s1
    · have c1 : ContinuousOn (fun t => Ψ (η t)) (Ico 0 1) :=
        cΨ.comp (ηc.mono Ico_subset_Icc_self) fun t ht => ηS t ht
      have near : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] s, x < 1 :=
        (gt_mem_nhds s1).filter_mono nhdsWithin_le_nhds
      have c2 : ContinuousWithinAt (fun t => Ψ (η t)) (Icc 0 1) s := by
        refine (c1 s ⟨hs.1, s1⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [near, self_mem_nhdsWithin] with x x1 x2
        exact ⟨x2.1, x1⟩
      refine c2.congr_of_eventuallyEq (near.mono fun x hx => Qlt x hx) (Qlt s s1)
    · subst s1
      have e1 : Icc (0 : ℝ) 1 = insert 1 (Ico 0 1) := (Ico_insert_right zero_le_one).symm
      rw [e1, continuousWithinAt_insert_self]
      show Tendsto Q (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 (Q 1))
      rw [Q1]
      have ηt : Tendsto η (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 (J.modulus + y * Complex.I)) := by
        rw [← η1e]; exact (ηc 1 one).mono Ico_subset_Icc_self
      have pos : ∀ᶠ t in 𝓝[Ico (0 : ℝ) 1] 1, η t ∈ J.openStrip := by
        have cc : Tendsto (fun t => (η t).re) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 J.modulus) := by
          have := (Complex.continuous_re.tendsto _).comp ηt
          have e2 : ((J.modulus : ℂ) + y * Complex.I).re = J.modulus := by simp
          rwa [e2] at this
        filter_upwards [cc.eventually (lt_mem_nhds hmJ), self_mem_nhdsWithin] with t t1 t2
        exact ⟨t1, ηlt t t2⟩
      have ηo : Tendsto η (𝓝[Ico (0 : ℝ) 1] 1) (𝓝[J.openStrip] (J.modulus + y * Complex.I)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ηt pos
      refine (lim.comp ηo).congr' ?_
      filter_upwards [pos, self_mem_nhdsWithin] with t t1 t2
      show Φ (η t) = Q t
      rw [Qlt t t2.2, ΨΦ t1]
  have Q0 : Q 0 = a T := by rw [Qlt 0 one_pos, aT]
  -- on a part of the line of `J` the reading is the stopped line of `I`
  have on : ∀ (μ lam T₂ : ℝ) (An : Curve) (k : ℝ → ℝ), 0 < μ → μ < 1 → Clk k → T₂ ∈ Ioo (lam * T) 1 →
      (∀ v ∈ Icc (0 : ℝ) 1, value (An.run (lam * T + (T₂ - lam * T) * v)) = Ψ (η (μ * k v))) →
      ∀ t ∈ Icc (0 : ℝ) μ, ∃ v ∈ Icc (0 : ℝ) 1, μ * k v = t ∧
        Q t = value (An.run (lam * T + (T₂ - lam * T) * v)) := by
    intro μ lam T₂ An k μ0 μ1 kk _ ek t ht
    have xm : t / μ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 μ0.le, (div_le_one μ0).2 ht.2⟩
    obtain ⟨v, hv, ev⟩ := kk.surj xm
    have e1 : μ * k v = t := by rw [ev, mul_div_cancel₀ _ μ0.ne']
    refine ⟨v, hv, e1, ?_⟩
    rw [Qlt t (ht.2.trans_lt μ1), ek v hv, e1]
  have Ascale : ∀ (An : Curve) (lam : ℝ), lam ∈ Ioo (0 : ℝ) 1 → An.part 0 lam = A →
      ∀ τ ∈ Icc (0 : ℝ) 1, a τ = value (An.run (lam * τ)) := by
    intro An lam hlam elam τ hτ
    have : A.run τ = An.run (lam * τ) := by
      rw [← elam]
      exact IGBlueprint.Lib.N27_1.CurveSplit.run_part0 An (Ioo_subset_Icc_self hlam) hτ
    simp only [ha, this]
  have inj_an : ∀ An : Curve, I.lineBefore p h false An →
      InjOn (fun t => value (An.run t)) (Icc 0 1) := by
    intro An lbn x hx y hy e1
    obtain ⟨anco, -⟩ := coord I hI An lbn.2.2.2.1
    refine lbn.1 hx hy ?_
    rw [(anco x hx).1, (anco y hy).1]
    exact congrArg pt e1
  have level : ∀ lam T₂ v : ℝ, lam ∈ Ioo (0 : ℝ) 1 → T₂ ∈ Ioo (lam * T) 1 → v ∈ Icc (0 : ℝ) 1 →
      lam * T + (T₂ - lam * T) * v ∈ Icc (0 : ℝ) 1 := by
    intro lam T₂ v hlam hT₂ hv
    have h0 := mul_nonneg hlam.1.le hT.1.le
    have h1 := mul_nonneg (sub_nonneg.2 hT₂.1.le) hv.1
    have h2 := mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.2 hT₂.1.le)
    exact ⟨by linarith, by linarith [mul_one (T₂ - lam * T), hT₂.2]⟩
  have Qi : ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, Q t = Q t' → t = t' := by
    intro t ht t' ht' e1
    obtain ⟨μ, hμ, An, lam, T₂, k, lbn, hlam, -, hT₂, kk, -, ek⟩ := claim (max t t') (max_lt ht.2 ht'.2)
    have μ0 : 0 < μ := (ht.1.trans (le_max_left _ _)).trans_lt hμ.1
    obtain ⟨v, hv, ev, qv⟩ := on μ lam T₂ An k μ0 hμ.2 kk hT₂ ek t ⟨ht.1, (le_max_left _ _).trans hμ.1.le⟩
    obtain ⟨v', hv', ev', qv'⟩ := on μ lam T₂ An k μ0 hμ.2 kk hT₂ ek t' ⟨ht'.1, (le_max_right _ _).trans hμ.1.le⟩
    have := inj_an An lbn (level lam T₂ v hlam hT₂ hv) (level lam T₂ v' hlam hT₂ hv')
      (qv.symm.trans (e1.trans qv'))
    have vv : v = v' := mul_left_cancel₀ (sub_pos.2 hT₂.1).ne' (by linarith)
    rw [← ev, ← ev', vv]
  have meet : ∀ τ ∈ Icc (0 : ℝ) T, ∀ t ∈ Ico (0 : ℝ) 1, a τ = Q t → t = 0 := by
    intro τ hτ t ht e1
    obtain ⟨μ, hμ, An, lam, T₂, k, lbn, hlam, elam, hT₂, kk, -, ek⟩ := claim t ht.2
    have μ0 : 0 < μ := ht.1.trans_lt hμ.1
    obtain ⟨v, hv, ev, qv⟩ := on μ lam T₂ An k μ0 hμ.2 kk hT₂ ek t ⟨ht.1, hμ.1.le⟩
    have τm : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hT.2.le⟩
    have lm : lam * τ ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hlam.1.le τm.1, mul_le_one₀ hlam.2.le τm.1 τm.2⟩
    have := inj_an An lbn lm (level lam T₂ v hlam hT₂ hv)
      ((Ascale An lam hlam elam τ τm).symm.trans (e1.trans qv))
    have le : lam * τ ≤ lam * T := mul_le_mul_of_nonneg_left hτ.2 hlam.1.le
    have v0 : v = 0 := by
      refine le_antisymm (not_lt.1 fun c1 => ?_) hv.1
      have := mul_pos (sub_pos.2 hT₂.1) c1
      linarith
    have k0 : k 0 = 0 := kk.zero
    rw [← ev, v0, k0, mul_zero]
  -- the line
  set F : ℝ → ℂ := fun s => a (T * min (2 * s) 1) + Q (max (2 * s - 1) 0) - Q 0 with hF
  have Flow : ∀ s ≤ (1 / 2 : ℝ), F s = a (2 * s * T) := by
    intro s hs
    have m1 : min (2 * s) 1 = 2 * s := min_eq_left (by linarith)
    have m2 : max (2 * s - 1) 0 = 0 := max_eq_right (by linarith)
    simp only [hF, m1, m2, add_sub_cancel_right]
    rw [mul_comm]
  have Fhigh : ∀ s : ℝ, 1 / 2 ≤ s → F s = Q (2 * s - 1) := by
    intro s hs
    have m1 : min (2 * s) 1 = 1 := min_eq_right (by linarith)
    have m2 : max (2 * s - 1) 0 = 2 * s - 1 := max_eq_left (by linarith)
    simp only [hF, m1, m2, mul_one]
    rw [Q0]; ring
  have F1 : F 1 = Q 1 := by
    rw [Fhigh 1 (by norm_num)]; norm_num
  have F1re : (F 1).re = I.modulus := by rw [F1, Q1re]
  have lowm : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → 2 * s * T ∈ Icc (0 : ℝ) T := by
    intro s hs c1
    exact ⟨mul_nonneg (by linarith [hs.1]) hT.1.le, mul_le_of_le_one_left hT.1.le (by linarith)⟩
  have Tsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hT.2.le
  have Fm : ∀ s ∈ Ico (0 : ℝ) 1, (F s).re ∈ Ico 0 I.modulus := by
    intro s hs
    rcases le_or_gt s (1 / 2) with c1 | c1
    · rw [Flow s c1]; exact (aco _ (Tsub (lowm s (Ico_subset_Icc_self hs) c1))).2
    · rw [Fhigh s c1.le]
      exact Qm _ ⟨by linarith, by linarith [hs.2]⟩
  have Fc : ContinuousOn F (Icc 0 1) := by
    refine ((ac.comp (by fun_prop : Continuous fun s : ℝ => T * min (2 * s) 1).continuousOn ?_).add
      (Qc.comp (by fun_prop : Continuous fun s : ℝ => max (2 * s - 1) 0).continuousOn ?_)).sub
      continuousOn_const
    · intro s hs
      have m1 : 0 ≤ min (2 * s) 1 := le_min (by linarith [hs.1]) zero_le_one
      exact ⟨mul_nonneg hT.1.le m1, mul_le_one₀ hT.2.le m1 (min_le_right _ _)⟩
    · intro s hs
      exact ⟨le_max_right _ _, max_le (by linarith [hs.2]) zero_le_one⟩
  have Fi : InjOn F (Icc 0 1) := by
    have mixed : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → ∀ s' ∈ Icc (0 : ℝ) 1, 1 / 2 < s' → F s ≠ F s' := by
      intro s hs c1 s' hs' c2 e1
      rw [Flow s c1, Fhigh s' c2.le] at e1
      have τm := lowm s hs c1
      rcases lt_or_eq_of_le hs'.2 with s1 | s1
      · have := meet _ τm (2 * s' - 1) ⟨by linarith, by linarith⟩ e1
        linarith
      · have h1 := (aco _ (Tsub τm)).2.2
        have h2 : (a (2 * s * T)).re = I.modulus := by
          rw [e1, s1]; norm_num; exact Q1re
        exact h1.ne h2
    intro x hx z hz e1
    rcases le_or_gt x (1 / 2) with c1 | c1 <;> rcases le_or_gt z (1 / 2) with c2 | c2
    · rw [Flow x c1, Flow z c2] at e1
      have hx' := Tsub (lowm x hx c1)
      have hz' := Tsub (lowm z hz c2)
      have : A.run (2 * x * T) = A.run (2 * z * T) := by
        rw [(aco _ hx').1, (aco _ hz').1]; exact congrArg pt e1
      have := mul_right_cancel₀ hT.1.ne' (hA.1 hx' hz' this)
      linarith
    · exact absurd e1 (mixed x hx c1 z hz c2)
    · exact absurd e1.symm (mixed z hz c2 x hx c1)
    · rw [Fhigh x c1.le, Fhigh z c2.le] at e1
      have ux : 2 * x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
      have uz : 2 * z - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hz.2]⟩
      have : 2 * x - 1 = 2 * z - 1 := by
        rcases lt_or_eq_of_le ux.2 with x1 | x1 <;> rcases lt_or_eq_of_le uz.2 with z1 | z1
        · exact Qi _ ⟨ux.1, x1⟩ _ ⟨uz.1, z1⟩ e1
        · have := (Qm _ ⟨ux.1, x1⟩).2
          rw [e1, z1, Q1re] at this
          exact absurd this (lt_irrefl _)
        · have := (Qm _ ⟨uz.1, z1⟩).2
          rw [← e1, x1, Q1re] at this
          exact absurd this (lt_irrefl _)
        · rw [x1, z1]
      linarith
  have F0 : F 0 = I.driver * Complex.I := by
    have h1 : F 0 = a 0 := by
      rw [Flow 0 (by norm_num)]; simp
    rw [h1]
    show value (A.run 0) = _
    rw [show A.run 0 = pt ((I.driver : ℂ) * Complex.I) from hA.2.1, IGBlueprint.Lib.N79_2.value_pt]
  have cpF : ContinuousOn (fun s => pt (F s)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn Fc
  obtain ⟨φ, hφ, φs⟩ := drawn cpF fun x hx z hz e1 => Fi hx hz (OnePoint.coe_injective e1)
  have parts : ∀ s₀ < (1 : ℝ), ∃ s ∈ Ioo s₀ 1, 0 < s ∧
      I.follows p h false (Curve.ofFun fun r => pt (F (s * r))) := by
    intro s₀ hs₀
    set s₁ := max s₀ 0 with hs₁
    have s11 : s₁ < 1 := max_lt hs₀ one_pos
    have s10 : 0 ≤ s₁ := le_max_right _ _
    obtain ⟨μ, hμ, An, lam, T₂, k, lbn, hlam, elam, hT₂, kk, ks, ek⟩ :=
      claim (max (2 * s₁ - 1) 0) (max_lt (by linarith) one_pos)
    have μ0 : 0 < μ := (le_max_right _ _).trans_lt hμ.1
    have μs : 2 * s₁ - 1 < μ := (le_max_left _ _).trans_lt hμ.1
    set s := (1 + μ) / 2 with hs
    have s1s : s₁ < s := by rw [hs]; linarith
    have s1 : s < 1 := by rw [hs]; linarith [hμ.2]
    have s0 : 0 < s := s10.trans_lt s1s
    refine ⟨s, ⟨(le_max_left _ _).trans_lt s1s, s1⟩, s0, ?_⟩
    obtain ⟨anco, -⟩ := coord I hI An lbn.2.2.2.1
    obtain ⟨ki, kik, kie⟩ := clk_inv kk ks
    have ki0 : ki 0 = 0 := kik.zero
    have ki1 : ki 1 = 1 := kik.one
    set T' := lam * T with hT'
    have T'0 : 0 < T' := mul_pos hlam.1 hT.1
    have T20 : 0 < T₂ := T'0.trans hT₂.1
    have dpos : 0 ≤ T₂ - T' := sub_nonneg.2 hT₂.1.le
    set u : ℝ → ℝ := fun r => max (2 * (s * r) - 1) 0 / μ with hu
    have um : MapsTo u (Icc (0 : ℝ) 1) (Icc 0 1) := by
      intro r hr
      refine ⟨div_nonneg (le_max_right _ _) μ0.le, (div_le_one μ0).2 (max_le ?_ μ0.le)⟩
      have := mul_le_of_le_one_right s0.le hr.2
      have e2 : 2 * s - 1 = μ := by rw [hs]; ring
      linarith
    set κ : ℝ → ℝ := fun r => T' * min (2 * (s * r)) 1 + (T₂ - T') * ki (u r) with hκ
    have κc : ContinuousOn κ (Icc 0 1) := by
      refine ((by fun_prop : Continuous fun r : ℝ => T' * min (2 * (s * r)) 1).continuousOn).add
        (continuousOn_const.mul (kik.cont.comp ?_ um))
      exact (by simp only [hu]; fun_prop : Continuous u).continuousOn
    have κm : MonotoneOn κ (Icc 0 1) := by
      intro x hx z hz xz
      have h1 : s * x ≤ s * z := mul_le_mul_of_nonneg_left xz s0.le
      have h2 : u x ≤ u z := by
        simp only [hu]
        exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) μ0.le
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min (by linarith) le_rfl) T'0.le)
        (mul_le_mul_of_nonneg_left (kik.mono (um hx) (um hz) h2) dpos)
    have κ0 : κ 0 = 0 := by
      have e2 : u 0 = 0 := by
        simp only [hu, mul_zero, zero_sub]
        rw [max_eq_right (by norm_num), zero_div]
      simp only [hκ, e2, ki0, mul_zero, add_zero]
      rw [min_eq_left zero_le_one, mul_zero]
    have κ1 : κ 1 = T₂ := by
      have e2 : 2 * (s * 1) - 1 = μ := by rw [hs]; ring
      have e3 : u 1 = 1 := by
        simp only [hu]
        rw [e2, max_eq_left μ0.le, div_self μ0.ne']
      have e4 : min (2 * (s * 1)) 1 = 1 := min_eq_right (by linarith)
      simp only [hκ, e3, e4, ki1]
      ring
    have κr : ∀ r ∈ Icc (0 : ℝ) 1, κ r ∈ Icc (0 : ℝ) T₂ := by
      intro r hr
      exact ⟨κ0 ▸ κm zer hr hr.1, κ1 ▸ κm hr one hr.2⟩
    have Fκ : ∀ r ∈ Icc (0 : ℝ) 1, F (s * r) = value (An.run (κ r)) := by
      intro r hr
      have srm : s * r ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg s0.le hr.1, (mul_le_of_le_one_right s0.le hr.2).trans s1.le⟩
      rcases le_or_gt (s * r) (1 / 2) with c1 | c1
      · have e2 : u r = 0 := by
          simp only [hu]
          rw [max_eq_right (by linarith), zero_div]
        have e3 : κ r = lam * (2 * (s * r) * T) := by
          simp only [hκ, e2, ki0, mul_zero, add_zero]
          rw [min_eq_left (by linarith), hT']; ring
        rw [Flow _ c1, e3]
        exact Ascale An lam hlam elam _ (Tsub (lowm _ srm c1))
      · have le : 2 * (s * r) - 1 ≤ μ := by
          have := mul_le_of_le_one_right s0.le hr.2
          have e2 : 2 * s - 1 = μ := by rw [hs]; ring
          linarith
        have e2 : u r = (2 * (s * r) - 1) / μ := by
          simp only [hu]
          rw [max_eq_left (by linarith)]
        have e3 : κ r = T' + (T₂ - T') * ki (u r) := by
          simp only [hκ]
          rw [min_eq_right (by linarith), mul_one]
        have uu := um hr
        have e4 : μ * k (ki (u r)) = 2 * (s * r) - 1 := by
          rw [kie _ uu, e2, mul_div_cancel₀ _ μ0.ne']
        rw [Fhigh _ c1.le, Qlt _ (le.trans_lt hμ.2), e3, ek _ (kik.maps uu), e4]
    have m01 : ∀ r ∈ Icc (0 : ℝ) 1, κ r ∈ Icc (0 : ℝ) 1 := fun r hr =>
      ⟨(κr r hr).1, (κr r hr).2.trans hT₂.2.le⟩
    have clk : Clk fun r => κ r / T₂ := by
      refine clk_of (κc.div_const _) (fun x hx z hz xz => div_le_div_of_nonneg_right (κm hx hz xz) T20.le) ?_ ?_
      · show κ 0 / T₂ = 0
        rw [κ0, zero_div]
      · show κ 1 / T₂ = 1
        rw [κ1, div_self T20.ne']
    have cg : ContinuousOn (fun r => An.run (T₂ * r)) (Icc 0 1) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run An).comp (continuous_const.mul continuous_id)).continuousOn
    have e : (Curve.ofFun fun r => pt (F (s * r))) = An.part 0 T₂ := by
      have h1 := ofFun_reparam (g := fun r => An.run (T₂ * r)) (f := fun r => pt (F (s * r))) cg clk
        fun r hr => by
          show An.run (T₂ * (κ r / T₂)) = pt (F (s * r))
          rw [mul_div_cancel₀ _ T20.ne', (anco _ (m01 r hr)).1, Fκ r hr]
      rw [h1]
      show _ = Curve.ofFun fun r => An.run (0 + (T₂ - 0) * r)
      simp only [sub_zero, zero_add]
    rw [e]
    exact follows_prefix p I h false An lbn.2.2.2.2 T20 hT₂.2.le
  have graph : I.graphAt p h false (Curve.ofFun fun s => pt (F s)) :=
    graph_of p I hI h F Fc Fi Fm F1re F0 φ hφ φs parts
  -- it goes on as `H`
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have φ1 : φ 1 = 1 := hφ.toClk.one
  have T₀1 : φ (1 / 2) < 1 := lt_of_lt_of_eq (φs half one (by norm_num)) φ1
  refine ⟨_, graph, ⟨φ (1 / 2), ⟨(hφ.maps half).1, T₀1⟩, ?_⟩, ?_⟩
  · have tail : (Curve.ofFun fun s => pt (F s)).part (φ (1 / 2)) 1 = Curve.ofFun fun r => pt (Q r) := by
      have h1 := part_at hφ (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl
      rw [φ1] at h1
      rw [h1]
      have mt : MapsTo (fun r : ℝ => 1 / 2 + (1 - 1 / 2) * r) (Icc 0 1) (Icc 0 1) := by
        intro r hr
        constructor <;> linarith [hr.1, hr.2]
      have cg : ContinuousOn (fun r => pt (Q r)) (Icc 0 1) :=
        OnePoint.continuous_coe.comp_continuousOn Qc
      refine ofFun_congr cg fun r hr => ?_
      show pt (Q r) = pt (F (1 / 2 + (1 - 1 / 2) * r))
      have e1 : 2 * (1 / 2 + (1 - 1 / 2) * r) - 1 = r := by ring
      rw [Fhigh _ (by linarith [hr.1]), e1]
    have mQ : ∀ s ∈ Icc (0 : ℝ) 1, (Q s).re ∈ Icc 0 I.modulus := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with s1 | s1
      · exact Ico_subset_Icc_self (Qm s ⟨hs.1, s1⟩)
      · rw [s1, Q1re]; exact ⟨hm.le, le_rfl⟩
    have mη : ∀ s ∈ Icc (0 : ℝ) 1, (η s).re ∈ Icc 0 J.modulus := fun s hs => (ηco s hs).2
    have eH : phys J H = Curve.ofFun fun s => J.logPoint (η s) := by
      have e1 : H = Curve.ofFun fun s => pt (η s) := by
        conv_lhs => rw [← ofFun_run H]
        exact ofFun_congr (IGBlueprint.Lib.N17_2Window.continuous_run H).continuousOn (fun s hs => (ηco s hs).1)
          |>.symm
      conv_lhs => rw [e1]
      exact phys_ofFun J hJ η ηc mη
    rw [eH, tail, phys_ofFun I hI Q Qc mQ]
    have cJ : ContinuousOn (fun s => J.logPoint (η s)) (Icc 0 1) :=
      (IGBlueprint.QGrow.strip_facts J hJ).cont.comp ηc fun s hs => mη s hs
    have cI : ContinuousOn (fun s => I.logPoint (Q s)) (Icc 0 1) :=
      (IGBlueprint.QGrow.strip_facts I hI).cont.comp Qc fun s hs => mQ s hs
    have inner : EqOn (fun s => J.logPoint (η s)) (fun s => I.logPoint (Q s)) (Ico 0 1) := by
      intro s hs
      show J.logPoint (η s) = I.logPoint (Q s)
      rw [Qlt s hs.2, (ΨS _ (ηS s hs)).2]
    have all : EqOn (fun s => J.logPoint (η s)) (fun s => I.logPoint (Q s)) (Icc 0 1) :=
      inner.of_subset_closure cJ cI Ico_subset_Icc_self (by rw [closure_Ico zero_ne_one])
    exact ofFun_congr cI fun s hs => (all hs).symm
  · have vH : value H.finish = J.modulus + y * Complex.I := by
      have e1 : H.finish = pt (η 1) := (ηco 1 one).1
      rw [e1, IGBlueprint.Lib.N79_2.value_pt, η1e]
    have vG : value (Curve.ofFun fun s => pt (F s)).finish = I.modulus + y₁ * Complex.I := by
      have e1 : (Curve.ofFun fun s => pt (F s)).finish = pt (F 1) := hφ.finish
      rw [e1, IGBlueprint.Lib.N79_2.value_pt, F1, Q1]
    rw [vH, vG]
    exact lim

theorem fullFromStopped_holds (p : PairParameters) : IGBlueprint.RefRoot.FullFromStopped p := by
  intro I J A T Φ h hI _ hJ _ ho LI LJ hstop hA gr hR
  exact ⟨dir_one p I J hI hJ ho h A T Φ LI LJ hstop hA gr hR,
    dir_two p I J hI hJ ho h A T Φ LI LJ hstop hA gr hR⟩

end IGBlueprint.FullStopped

end

end FullStoppedProof

end

end

end

end RemainderPart

end Part_FullFromStopped

end
