import IGBlueprint.S21Entrance
import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N34_2_AnglesLaw
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N21_1DiskKernelsAll
import IGBlueprint.Lib.N21_2AssemblyRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

/-! Card 33: the angle processes of an inward survey have the law of the entrance angles. -/

namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib

/-- Push the second variable of a conditional law forward. -/
theorem given_snd_map {Ω X Y Y' : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Y'] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) {g : Y → Y'} (hg : Measurable g) :
    Given P F (fun x => g (G x)) (fun z => (K z).map g) := by
  refine ⟨h.1, hg.comp_aemeasurable h.2.1,
    (Measure.measurable_map g hg).comp_aemeasurable h.2.2.1, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h.2.2.2.1] with z hz
    exact (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 hz
  · have h1 := h.2.2.2.2 A (g ⁻¹' B) hA (hg hB)
    simp only [Measure.map_apply hg hB]
    exact h1

/-- Condition on less, when the lost part is a measurable function of what is kept. -/
theorem given_retract {Ω X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace X'] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) {pr : X → X'} {Φ : X' → X}
    (hpr : Measurable pr) (hΦ : Measurable Φ) (he : ∀ x, Φ (pr (F x)) = F x) :
    Given P (fun x => pr (F x)) G (fun q => K (Φ q)) := by
  have hF' : AEMeasurable (fun x => pr (F x)) P := hpr.comp_aemeasurable h.1
  have hmap : (P.map (fun x => pr (F x))).map Φ = P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hF']
    exact Measure.map_congr (ae_of_all _ he)
  have hK : AEMeasurable K ((P.map (fun x => pr (F x))).map Φ) := by
    rw [hmap]
    exact h.2.2.1
  refine ⟨hF', h.2.1, hK.comp_measurable hΦ, ?_, fun A B hA hB => ?_⟩
  · have h1 : ∀ᵐ z ∂(P.map (fun x => pr (F x))).map Φ, IsProbabilityMeasure (K z) := by
      rw [hmap]
      exact h.2.2.2.1
    exact ae_of_ae_map hΦ.aemeasurable h1
  · have h1 := h.2.2.2.2 (pr ⁻¹' A) B (hpr hA) hB
    simp only [he]
    exact h1

theorem diskKernels_fst {q b C : ℝ} {L : CircleWord → Measure DiskPair}
    (hL : DiskKernels q b C L) {a : CircleWord} (ha : a.ordered) :
    (L a).map Prod.fst = radial q (b / Real.sqrt q) a :=
  (hL.2 a ha).1.1

theorem cis_neg_fracTurn_local (x : ℝ) : cis (-fracTurn x) = cis (-x) := by
  have h := N21_3.cis_fracTurn' x
  unfold cis at h ⊢
  push_cast
  rw [neg_mul, neg_mul, Complex.exp_neg, Complex.exp_neg, h]

/-- The survey side: card 32 gives the radial kernels at every level. -/
theorem sideData_survey {Ω : Type} [MeasurableSpace Ω] (p : Seed) (hq : 0 < p.q) (C : ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → Inward) (hc : ∀ᵐ x ∂P, (e x).chain)
    (hfix : ∀ s : ℝ, ∃ Y : Ω → Radial × ModField punctured p.r,
      (∀ x, ∃ c : ℝ, (Y x).1 = ⟨fun t => (e x).w (s + t) + c,
        fun i t => if i = 0 then (e x).v (s + t) + c else 0, ⊤⟩) ∧
      Given P
        (fun x u => (cis (-(e x).w (min u s)), (e x).w (min u s) - (e x).v (min u s))) Y
        (fun z => (diskK p.q p.b C (CircleWord.reciprocal (-(z s).1.arg)
          (-(z s).1.arg - (z s).2) p.ρ)).map (diskReduction p.r))) :
    SideData p P (fun x s => -(e x).w s) (fun x s => (e x).w s - (e x).v s) := by
  refine ⟨?_, fun s => ?_⟩
  · filter_upwards [hc] with x hx
    have h1 := continuousOn_univ.1 hx.2.1.1
    have h2 := continuousOn_univ.1 hx.2.1.2.1
    exact ⟨h1.neg, h1.sub h2⟩
  obtain ⟨Y, hY, hG⟩ := hfix s
  refine ⟨ℝ → ℂ × ℝ, inferInstance,
    fun x u => (cis (-(e x).w (min u s)), (e x).w (min u s) - (e x).v (min u s)),
    fun x => (Y x).1, fun z => -(z s).1.arg, fun z => (z s).2,
    (Complex.measurable_arg.comp (measurable_fst.comp (measurable_pi_apply s))).neg,
    measurable_snd.comp (measurable_pi_apply s), ?_, ?_⟩
  · have h2 := given_snd_map hG (g := Prod.fst) measurable_fst
    have hχ : ∀ᵐ x ∂P, (e x).w (min s s) - (e x).v (min s s) ∈ Icc (0 : ℝ) (2 * π) := by
      filter_upwards [hc] with x hx
      rw [min_self]
      exact (hx.2.1.2.2 s (mem_univ s)).1
    have hz := (ae_map_iff (p := fun z : ℝ → ℂ × ℝ => (z s).2 ∈ Icc (0 : ℝ) (2 * π)) hG.1
      ((measurable_snd.comp (measurable_pi_apply s)) measurableSet_Icc)).2 hχ
    refine N20_0.given_kernel_congr h2 ?_
    filter_upwards [hz] with z hz
    have hd : Measurable (diskReduction p.r) := N21_2.measurable_diskReduction p
    rw [Measure.map_map measurable_fst hd]
    exact diskKernels_fst (C := C)
      (Classical.epsilon_spec (N21_1Pair.exists_diskKernels_all p.q p.b C hq))
      (ordered_recip hz)
  · filter_upwards [hc] with x hx
    have hχ := (hx.2.1.2.2 s (mem_univ s)).1
    simp only [min_self]
    refine ⟨hχ, trivial, ?_, fun t => ?_⟩
    · refine N20_0.coe_eq_of_cis_eq ?_
      change cis (-fracTurn (-(e x).w s)) = cis (- -(e x).w s)
      exact cis_neg_fracTurn_local _
    · obtain ⟨c, hcY⟩ := hY x
      rw [hcY]
      simp only [NNReal.coe_zero, add_zero, if_pos]
      exact ⟨by ring, by ring⟩

/-- The entrance side. -/
theorem sideData_entrance (p : Seed) (hp : p.good) :
    IsProbabilityMeasure (entrance p) ∧
    SideData p (entrance p) (fun x s => x.1.U s) (fun x s => x.1.X s) := by
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  haveI : IsProbabilityMeasure (entrance p) := hE.2.1.1
  refine ⟨inferInstance, ?_⟩
  have hray : ∀ᵐ x ∂entrance p, x.1.generated ∧ Continuous x.1.X ∧ x.1.normalized :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hE.1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1)
  obtain ⟨L, hL, hR⟩ := hE.2.2.2
  refine ⟨?_, fun s => ?_⟩
  · filter_upwards [hray] with x hx
    exact ⟨(N20_0.continuous_of_generated hx.1).1, hx.2.1⟩
  have hG := hR (fun _ => s) (N21_3.recordStop_const (entrance p) s)
  let word : (ℝ → ℂ × ℝ × ℂ) → CircleWord := fun q =>
    CircleWord.reciprocal (-(q s).1.arg) (-(q s).1.arg - (q s).2.1) p.ρ
  have hθm : Measurable fun q : ℝ → ℂ × ℝ × ℂ => -(q s).1.arg :=
    (Complex.measurable_arg.comp (measurable_fst.comp (measurable_pi_apply s))).neg
  have hχm : Measurable fun q : ℝ → ℂ × ℝ × ℂ => (q s).2.1 :=
    (measurable_fst.comp measurable_snd).comp (measurable_pi_apply s)
  have hword : Measurable word :=
    (N21_3.measurable_reciprocal p.ρ).comp (hθm.prodMk (hθm.sub hχm))
  have h1 := given_retract (given_snd_map hG (g := Prod.fst) measurable_fst)
    (pr := fun z => z.2.1) (Φ := fun q => (s, q, word q))
    (measurable_fst.comp measurable_snd)
    (measurable_const.prodMk (measurable_id.prodMk hword)) (fun x => by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change CircleWord.reciprocal (-(cis (x.1.U (min s s))).arg)
        (-(cis (x.1.U (min s s))).arg - x.1.X (min s s)) p.ρ = x.1.initial p.ρ s
      rw [min_self]
      rfl)
  refine ⟨ℝ → ℂ × ℝ × ℂ, inferInstance, fun x => x.1.past s, fun x => x.1.inward s,
    fun q => -(q s).1.arg, fun q => (q s).2.1, hθm, hχm, ?_, ?_⟩
  · have hχ : ∀ᵐ x ∂entrance p, x.1.X (min s s) ∈ Icc (0 : ℝ) (2 * π) := by
      filter_upwards [hray] with x hx
      rw [min_self]
      exact ((hx.1 s).2.2.2 s le_rfl).1
    have hz := (ae_map_iff
      (p := fun q : ℝ → ℂ × ℝ × ℂ => (q s).2.1 ∈ Icc (0 : ℝ) (2 * π)) h1.1
      (hχm measurableSet_Icc)).2 hχ
    refine N20_0.given_kernel_congr h1 ?_
    filter_upwards [hz] with q hq
    change ((L (word q)).map (diskReduction p.r)).map Prod.fst = _
    have hd : Measurable (diskReduction p.r) := N21_2.measurable_diskReduction p
    rw [Measure.map_map measurable_fst hd]
    exact diskKernels_fst hL (ordered_recip hq)
  · filter_upwards [hray] with x hx
    have hχ := ((hx.1 s).2.2.2 s le_rfl).1
    change x.1.X (min s s) ∈ Icc (0 : ℝ) (2 * π) ∧ x.1.X (min s s) = x.1.X s ∧
      ((-(cis (x.1.U (min s s))).arg : ℝ) : AddCircle fullTurn) =
        ((-x.1.U s : ℝ) : AddCircle fullTurn) ∧ _
    rw [min_self]
    refine ⟨hχ, rfl, N20_0.coe_eq_of_cis_eq (cis_neg_fracTurn_local _), fun t => ?_⟩
    change (x.1.w s - (x.1.U (s + t) - x.1.U s)) - (x.1.w s - (x.1.U (s + (0 : ℝ≥0)) - x.1.U s)) = _ ∧
      (x.1.w s - (x.1.U (s + t) - x.1.U s) - x.1.X (s + t)) -
        (x.1.w s - (x.1.U (s + (0 : ℝ≥0)) - x.1.U s) - x.1.X (s + (0 : ℝ≥0))) = _
    simp only [NNReal.coe_zero, add_zero]
    exact ⟨by ring, by ring⟩

/-- Card 33 from the conclusion of card 32. -/
theorem angles_of_fixed {Ω : Type} [MeasurableSpace Ω] (p : Seed) (hp : p.good) (hK : 4 < p.q)
    (C : ℝ) (P : Measure Ω) (h : Ω → WPField p.r) (hlaw : HasLawOn P h (wpField p.r))
    (e : Ω → Inward) (hc : ∀ᵐ x ∂P, (e x).chain)
    (hfix : ∀ s : ℝ, ∃ Y : Ω → Radial × ModField punctured p.r,
      (∀ x, ∃ c : ℝ, (Y x).1 = ⟨fun t => (e x).w (s + t) + c,
        fun i t => if i = 0 then (e x).v (s + t) + c else 0, ⊤⟩) ∧
      Given P
        (fun x u => (cis (-(e x).w (min u s)), (e x).w (min u s) - (e x).v (min u s))) Y
        (fun z => (diskK p.q p.b C (CircleWord.reciprocal (-(z s).1.arg)
          (-(z s).1.arg - (z s).2) p.ρ)).map (diskReduction p.r))) :
    HasLawOn P (fun x => (fun s => -(e x).w s + (fracTurn (-(e x).w 0) + (e x).w 0),
      fun s => (e x).w s - (e x).v s)) ((entrance p).map (fun x => (x.1.U, x.1.X))) := by
  have hq : 0 < p.q := lt_trans (by norm_num) hK
  obtain ⟨hJ, hside2⟩ := sideData_entrance p hp
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  haveI : IsProbabilityMeasure (wpField p.r) := by
    rw [← hE.1.2]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hJ
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hlaw.1).1 (by rw [hlaw.2]; infer_instance)
  have hside1 := sideData_survey p hq C P e hc hfix
  have h1 := sideData_law_eq hp hside1 hside2
  have hray : ∀ᵐ x ∂entrance p, x.1.normalized :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hE.1.1.symm ▸ ((N21_3.rayLaw_planeLaw p hp).2.1.mono fun _ h => h.2.2))
  have hnorm : (fun x : PlanePair p =>
        (fun t => fracTurn (x.1.U 0) + x.1.U t - x.1.U 0, x.1.X))
      =ᵐ[entrance p] fun x => (x.1.U, x.1.X) := by
    filter_upwards [hray] with x hx
    have h0 : fracTurn (x.1.U 0) = x.1.U 0 := hx.symm
    refine Prod.ext (funext fun t => ?_) rfl
    simp only
    rw [h0]
    ring
  have hfun : (fun x => (fun s => -(e x).w s + (fracTurn (-(e x).w 0) + (e x).w 0),
        fun s => (e x).w s - (e x).v s)) =
      fun x => (fun t => fracTurn (-(e x).w 0) + -(e x).w t - -(e x).w 0,
        fun s => (e x).w s - (e x).v s) := by
    funext x
    refine Prod.ext (funext fun t => ?_) rfl
    ring
  rw [hfun]
  exact ⟨h1.1, h1.2.trans (Measure.map_congr hnorm)⟩

end IGBlueprint.Lib.N34_2
