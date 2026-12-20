import IGBlueprint.Lib.N29_4ObservedShift
import IGBlueprint.Lib.N29_4ShiftFormula

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The constant shift has a measurable version at each strictly positive
original time. The read uses the observed driver, the geometric marks
and the conditional means of a countable family of high bumps. -/
theorem shift_measurable_positive {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {M : ChordMeans Ω} {h : Ω → HField} (hm : IsMeanProcess P F X h M)
    (hc : GreenBrackets P F X M) {S : Ω → Set ℝ≥0} {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ}
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ (X x).capContinuous (V x) ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) (e x) (M x t))
    (hV : ∀ u t : ℝ≥0, ∀ B, MeasurableSet B →
        Known P (F t) {x | ∃ s ≤ t, (X x).lastAt u s ∧ V x s ∈ B})
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ Z : Ω → ℝ, Measurable[F t] Z ∧ e =ᵐ[P] Z := by
  obtain ⟨v,hv,hve⟩ := rightEnd_driver_measurable_version hX hA (hs.mono fun _ hx => hx.2.1) hV ht
  let r := fun n : ℕ => (n:ℝ)+2
  let φ := fun n : ℕ => highBump (r n) (by dsimp [r]; have := Nat.cast_nonneg (α := ℝ) n; linarith)
  let μ := fun n => P[(fun x => h x (φ n)) | F t]
  let Z := fun x => limUnder atTop fun n => observedShift (X x) q w b t (v x) (μ n x) (r n)
  have hZm : Measurable[F t] Z := by
    have hstep (n : ℕ) : StronglyMeasurable[F t] (fun x => observedShift (X x) q w b t (v x) (μ n x) (r n)) :=
      (measurable_observedShift hA q w b t (r n) hv stronglyMeasurable_condExp.measurable).stronglyMeasurable
    exact (@StronglyMeasurable.limUnder ℕ Ω ℝ (F t) _ _ atTop _ _ _ _ hstep).measurable
  refine ⟨Z,hZm,?_⟩
  have hmc : ∀ᵐ x ∂P, ∀ n : ℕ, ContinuousOn (fun u => M x u (φ n))
      {u | (u : WithTop ℝ≥0) < (X x).lifetime (φ n) (φ n)} := ae_all_iff.2 fun n => (hc.1 (φ n)).1
  have hcond : ∀ᵐ x ∂P, ∀ n : ℕ, (X x).survives (φ n) t → M x t (φ n) = μ n x :=
    ae_all_iff.2 fun n => hm t (φ n)
  filter_upwards [hX,hs,hve,hmc,hcond] with x hx hS hVx hC hM
  obtain ⟨R,hR⟩ := (N29_3.isCompact_image hx.1 t).isBounded.subset_closedBall (0 : ℂ)
  let B := max R 1+1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right R 1]
  have htrack : (X x).track t ⊆ ball 0 B := hR.trans (closedBall_subset_ball (by dsimp [B]; linarith [le_max_left R 1]))
  have hHull : fillH ((X x).track t) ⊆ closedBall 0 B :=
    fillH_subset_closedBall_zero (closure_minimal (htrack.trans ball_subset_closedBall) isClosed_closedBall)
  have hev : (fun n : ℕ => observedShift (X x) q w b t (v x) (μ n x) (r n)) =ᶠ[atTop] (fun _ => e x) := by
    filter_upwards [eventually_gt_atTop (⌈8*B+2⌉₊ : ℕ)] with n hn
    have hr : 8*B+2 < r n := by
      dsimp [r]
      have h1 : (8*B+2) ≤ (⌈8*B+2⌉₊:ℝ) := Nat.le_ceil _
      have h2 : (⌈8*B+2⌉₊:ℝ) < n := by exact_mod_cast hn
      linarith
    have hread := dense_high_mean hx hw b (e x) hS.1 (capContinuous_continuous hx hS.2.1)
      hS.2.2 hB hr htrack (hC n)
    have hsurv : (X x).survives (φ n) t := (GFF.tsupport_bumpFun_subset zero_lt_one).trans
      (highBump_survives hx hB hHull hr le_rfl)
    have hμ := (hM n hsurv).symm.trans hread
    rw [←hVx,hμ]
    exact observedShift_eq hx hq hw b ht (V x t) (e x) hB hHull hr
  exact ((tendsto_const_nhds (x := e x)).congr' hev.symm).limUnder_eq.symm

/-- A scalar with measurable versions at all strictly positive times of a
right-continuous filtration has a measurable version at time zero. -/
theorem measurable_initial_of_positive_versions {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (hF : F.IsRightContinuous) {e : Ω → ℝ}
    (he : ∀ t : ℝ≥0, 0 < t → ∃ Z : Ω → ℝ, Measurable[F t] Z ∧ e =ᵐ[P] Z) :
    ∃ Z : Ω → ℝ, Measurable[F 0] Z ∧ e =ᵐ[P] Z := by
  let t := fun n : ℕ => (1 : ℝ≥0)/((n:ℝ≥0)+1)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hlim : Tendsto t atTop (𝓝 0) := by
    rw [←NNReal.tendsto_coe]
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
  choose Z hZm hZe using fun n => he (t n) (ht n)
  let Z' := fun x => limUnder atTop fun n => Z n x
  have hZ (s : ℝ≥0) (hs : 0 < s) : Measurable[F s] Z' := by
    let Y := fun n x => if t n ≤ s then Z n x else 0
    have hYm (n : ℕ) : StronglyMeasurable[F s] (Y n) := by
      dsimp [Y]
      split_ifs with h
      · exact ((hZm n).mono (F.mono h) le_rfl).stronglyMeasurable
      · exact stronglyMeasurable_const
    have hlimE : ∀ᶠ n in atTop, t n ≤ s := (hlim.eventually (Iio_mem_nhds hs)).mono fun n hn => hn.le
    have hEq : Z' = fun x => limUnder atTop fun n => Y n x := by
      funext x
      unfold Z' limUnder
      congr 1
      apply Filter.map_congr
      filter_upwards [hlimE] with n hn
      simp [Y,hn]
    rw [hEq]
    exact (@StronglyMeasurable.limUnder ℕ Ω ℝ (F s) _ _ atTop _ _ _ _ hYm).measurable
  refine ⟨Z',?_,?_⟩
  · intro B hB
    apply Filtration.IsRightContinuous.measurableSet
    rw [Filtration.rightCont_eq]
    exact MeasurableSpace.measurableSet_iInf.2 fun s => MeasurableSpace.measurableSet_iInf.2 fun hs => hZ s hs hB
  · filter_upwards [ae_all_iff.2 hZe] with x hx
    exact ((tendsto_const_nhds (x := e x)).congr (fun n => hx n)).limUnder_eq.symm

end IGBlueprint.Lib.N29_4
