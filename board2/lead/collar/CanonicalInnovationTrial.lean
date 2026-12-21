import IGBlueprint.Lib.N4_1ProtectedControlsRead
import IGBlueprint.Lib.N4_1ProtectedChartDrift
import IGBlueprint.Lib.N4_1StoppedReads

/-! Continuous scalar reads of a protected original driver give adapted
continuous stopped processes, including the true endpoint. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

def clampRead {Ω : Type} (σ : Ω → ℝ≥0) (Y : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Y (min t (σ ω):ℝ≥0) ω

structure StoppedScalarRead {Ω : Type} {mΩ : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 mΩ) (σ : Ω → ℝ≥0) (Y : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 Y
  continuous : ∀ ω, Continuous (Y · ω)
  frozen : ∀ t ω, Y t ω=Y (min t (σ ω)) ω

theorem stopped_scalar_of_prefix {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω:WithTop ℝ≥0)))
    {Y : ℝ → Ω → ℝ} (hm : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t≤σ ω}.indicator (Y t)))
    (hc : ∀ ω, ContinuousOn (Y · ω) (Icc 0 (σ ω:ℝ))) :
    StoppedScalarRead 𝓕 σ (clampRead σ Y) := by
  refine ⟨(adapted_stopped_reads hσ hm (fun ω => (hc ω).comp NNReal.continuous_coe.continuousOn
    (fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩))).stronglyAdapted,?_,?_⟩
  · intro ω
    exact (hc ω).comp_continuous (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
      (fun t => ⟨(min t (σ ω)).coe_nonneg,NNReal.coe_le_coe.2 (min_le_right _ _)⟩)
  · intro t ω
    simp [clampRead]

set_option maxHeartbeats 500000 in
theorem protected_stopped_controls {Ω ι : Type} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → ℝ}
    (hW : Adapted 𝓕 (fun t : ℝ≥0 => W t))
    (hWc : ∀ ω, Continuous (W · ω)) (hW0 : ∀ ω, W 0 ω=0)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω:WithTop ℝ≥0)))
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ∀ ω, ProtectedChartGeometry (W · ω) (σ ω) a l r K φ)
    {X : ℝ → Ω → ι → ℝ} (hXm : ∀ i, Adapted 𝓕 (fun t : ℝ≥0 => fun ω => X t ω i))
    (hXc : ∀ ω i, Continuous (fun u => X u ω i))
    (hXI : ∀ ω i u, u∈Icc 0 (σ ω:ℝ) → X u ω i∈Icc (gmap (W · ω) u l).re (gmap (W · ω) u r).re)
    {R : ℝ → Ω → ℝ} (hRm : Adapted 𝓕 (fun t : ℝ≥0 => R t))
    (hRc : ∀ ω, ContinuousOn (R · ω) (Icc 0 (σ ω:ℝ)))
    (q : ℝ) (b : ι → ℝ) :
    let F := fun u : ℝ => fun ω => canonicalChart a K (fun t => W t ω) u.toNNReal
    let D := clampRead σ (fun u ω => (deriv (F u ω) (W u ω)).re)
    let E := clampRead σ (fun u ω => (deriv (deriv (F u ω)) (W u ω)).re)
    let U := clampRead σ (fun u ω => (F u ω (W u ω)).re)
    let V := fun i => clampRead σ (fun u ω => (F u ω (X u ω i)).re)
    let C := clampRead σ (fun u ω => chartDrift q b (F u ω) (W u ω) (fun i => (X u ω i:ℂ)) (R u ω))
    StoppedScalarRead 𝓕 σ D ∧ StoppedScalarRead 𝓕 σ E ∧
    StoppedScalarRead 𝓕 σ U ∧ (∀ i, StoppedScalarRead 𝓕 σ (V i)) ∧
    StoppedScalarRead 𝓕 σ C := by
  intro F D E U V C
  have hG (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | t≤σ ω} := by
    simpa only [WithTop.coe_le_coe] using hσ.measurableSet_ge t
  have hreads (t : ℝ≥0) := adapted_protected_controls hW hWc hW0 (hG t) ha hl hr hra hK hφ
    (fun ω _ => p ω) (fun ω hω => hω) (fun i => hXm i t) hXc
    (fun ω _ => hXI ω) (hRm t) q b
  have hcont (ω : Ω) := (p ω).clock_read (hWc ω) (hW0 ω) hl hr hra hK hφ
  have hD : StoppedScalarRead 𝓕 σ D := stopped_scalar_of_prefix hσ
    (fun t => by simpa only [F,Real.toNNReal_coe] using (hreads t).2.2.1) (fun ω => (hcont ω).1)
  have hE : StoppedScalarRead 𝓕 σ E := stopped_scalar_of_prefix hσ
    (fun t => by
      have h := @measurable_indicator_re Ω (𝓕 t) _ _ (hreads t).2.2.2.1
      simpa only [F,Real.toNNReal_coe] using h) (fun ω => (hcont ω).2.1)
  have hU : StoppedScalarRead 𝓕 σ U := stopped_scalar_of_prefix hσ
    (fun t => by simpa only [F,Real.toNNReal_coe] using (hreads t).1) (fun ω => (hcont ω).2.2.1)
  have hV (i : ι) : StoppedScalarRead 𝓕 σ (V i) := stopped_scalar_of_prefix hσ
    (fun t => by simpa only [F,Real.toNNReal_coe] using (hreads t).2.1 i)
    (fun ω => ((p ω).contact (hWc ω) (hW0 ω) hl hr hra hK hφ (hXc ω i) (hXI ω i)).2.2.2)
  have hC : StoppedScalarRead 𝓕 σ C := stopped_scalar_of_prefix hσ
    (fun t => by simpa only [F,Real.toNNReal_coe] using (hreads t).2.2.2.2)
    (fun ω => (p ω).drift_continuous (hWc ω) (hW0 ω) hl hr hra hK hφ (hXc ω) (hXI ω) q b (hRc ω))
  exact ⟨hD,hE,hU,hV,hC⟩

end IGBlueprint.Lib.N4_1

/-! The image Brownian innovation is read from finitely many stopped
scalar chart observations and their initial values. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω ι : Type} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}

def imageInnovation (q : ℝ) (b : ι → ℝ) (U : ℝ≥0 → Ω → ℝ)
    (V : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (U t ω-U 0 ω-∑ i,(-b i/2)*(V i t ω-V i 0 ω))/Real.sqrt q

theorem stopped_imageInnovation {U : ℝ≥0 → Ω → ℝ} {V : ι → ℝ≥0 → Ω → ℝ}
    (hU : StoppedScalarRead 𝓕 σ U) (hV : ∀ i, StoppedScalarRead 𝓕 σ (V i))
    (q : ℝ) (b : ι → ℝ) :
    StoppedScalarRead 𝓕 σ (imageInnovation q b U V) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    have h0 : Measurable[𝓕 t] (U 0) := (hU.adapted 0).measurable.mono (𝓕.mono (bot_le : (0:ℝ≥0)≤t)) le_rfl
    have hV0 (i : ι) : Measurable[𝓕 t] (V i 0) :=
      ((hV i).adapted 0).measurable.mono (𝓕.mono (bot_le : (0:ℝ≥0)≤t)) le_rfl
    exact (((hU.adapted t).measurable.sub h0).sub (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (((hV i).adapted t).measurable.sub (hV0 i)))).div_const _ |>.stronglyMeasurable
  · intro ω
    exact (((hU.continuous ω).sub continuous_const).sub (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((hV i).continuous ω).sub continuous_const))).div_const _
  · intro t ω
    unfold imageInnovation
    rw [hU.frozen t ω]
    simp_rw [fun i => (hV i).frozen t ω]

@[simp] theorem imageInnovation_zero (q : ℝ) (b : ι → ℝ) (U : ℝ≥0 → Ω → ℝ)
    (V : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) : imageInnovation q b U V 0 ω=0 := by simp [imageInnovation]

theorem StoppedScalarRead.inv_of_ne {Y : ℝ≥0 → Ω → ℝ} (h : StoppedScalarRead 𝓕 σ Y)
    (hne : ∀ t ω, Y t ω≠0) : StoppedScalarRead 𝓕 σ (fun t ω => (Y t ω)⁻¹) :=
  ⟨fun t => ((h.adapted t).measurable.inv).stronglyMeasurable,
    fun ω => (h.continuous ω).inv₀ (fun t => hne t ω),fun t ω => congrArg Inv.inv (h.frozen t ω)⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.stopped_imageInnovation
#print axioms IGBlueprint.Lib.N4_1.StoppedScalarRead.inv_of_ne
