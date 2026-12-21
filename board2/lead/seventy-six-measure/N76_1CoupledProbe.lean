import IGBlueprint.Lib.N76_1BumpScale
import IGBlueprint.Lib.N76_1ProbeMass
import IGBlueprint.Lib.N76_1GaussianVariance

/-! Couple the actual target smoothing measures by the same unit circle
point and same unit bump displacement. This provides the exact
probability marginals and the pointwise transport bound required by the
logarithmic energy comparison. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Metric QuantumZipper GaussianLQG
open scoped ENNReal

namespace IGBlueprint.Lib.N76_1CoupledProbe

open N76_1BumpScale N76_1CircleRead N76_1TargetSmooth N76_1TargetDensity N76_1ProbeMass

/-- Independent common unit bump displacement and unit angle. -/
def base : Measure (ℂ × ℂ) := (weight volume (scaledBump 1)).prod (circleUnif 0 1)

/-- Read one smoothed image circle using the common source angle. -/
def probe (M : ℂ→ℂ) (s : ℝ) (p : ℂ × ℂ) : ℂ := M p.2+s • p.1

theorem measurable_probe {M : ℂ→ℂ} (hM : Measurable M) (s : ℝ) : Measurable (probe M s) :=
  (hM.comp measurable_snd).add (measurable_fst.const_smul s)

theorem base_probability : IsProbabilityMeasure base := by
  letI : IsProbabilityMeasure (weight volume (scaledBump 1)) := bump_probability one_pos
  unfold base
  infer_instance

/-- The physical law of each coordinate is exactly the target-smoothed
smooth density of the image-circle probability. -/
theorem probe_law {M : ℂ→ℂ} (hM : Measurable M) {s : ℝ} (hs : 0 < s) :
    base.map (probe M s)=weight volume (targetKernel s ((circleUnif 0 1).map M)) := by
  letI : IsProbabilityMeasure (weight volume (scaledBump 1)) := bump_probability one_pos
  let μ := (circleUnif 0 1).map M
  letI : IsProbabilityMeasure μ := inferInstance
  let ν := weight volume (scaledBump s)
  letI : IsProbabilityMeasure ν := bump_probability hs
  rw [←target_density hs μ,Measure.conv_comm μ ν,Measure.conv]
  change base.map (probe M s)=((weight volume (scaledBump s)).prod ((circleUnif 0 1).map M)).map (fun p : ℂ × ℂ=>p.1+p.2)
  rw [show (fun p : ℂ × ℂ=>p.1+p.2)=Prod.fst+Prod.snd from rfl,
    ←bump_scale_law hs,Measure.map_prod_map _ _ (measurable_const_smul s) hM,
    Measure.map_map (measurable_fst.add measurable_snd) ((measurable_const_smul s).prodMap hM)]
  congr 1
  funext p
  simp [probe,Function.comp_def,Prod.map,add_comm]

/-- The pointwise coupling bound holds almost everywhere under the common
base probability, including the same translation of both circles. -/
theorem ae_probe_distance {M N : ℂ→ℂ} {s t D : ℝ}
    (h : ∀ z : ℂ,‖z‖=1→‖M z-N z‖+|s-t|≤D) :
    ∀ᵐ p∂base,‖probe M s p-probe N t p‖≤D := by
  letI : IsProbabilityMeasure (weight volume (scaledBump 1)) := bump_probability one_pos
  have h1 := (Measure.quasiMeasurePreserving_fst (μ:=weight volume (scaledBump 1)) (ν:=circleUnif 0 1)).ae unit_bump_ae
  have h2 := (Measure.quasiMeasurePreserving_snd (μ:=weight volume (scaledBump 1)) (ν:=circleUnif 0 1)).ae
    (show ∀ᵐ z∂circleUnif 0 1,‖z‖=1 by simpa using CircleMV.ae_circleUnif 0 1)
  filter_upwards [h1,h2] with p hp hq
  change ‖p.1‖≤1 at hp
  change ‖p.2‖=1 at hq
  have he : (M p.2+s • p.1)-(N p.2+t • p.1)=(M p.2-N p.2)+(s-t) • p.1 := by rw [sub_smul];abel
  unfold probe
  rw [he]
  calc
    _ ≤ ‖M p.2-N p.2‖+‖(s-t) • p.1‖ := norm_add_le _ _
    _ ≤ ‖M p.2-N p.2‖+|s-t| := by rw [norm_smul,Real.norm_eq_abs]; nlinarith [abs_nonneg (s-t)]
    _ ≤ D := h _ hq

/-- Both exact smoothed densities are realized by one transport coupling. -/
theorem exists_probe_coupling {M N : ℂ→ℂ} (hM : Measurable M) (hN : Measurable N)
    {s t D : ℝ} (hs : 0 < s) (ht : 0<t)
    (h : ∀ z : ℂ,‖z‖=1→‖M z-N z‖+|s-t|≤D) :
    ∃ P : Measure (ℂ × ℂ),P.map Prod.fst=weight volume (targetKernel s ((circleUnif 0 1).map M)) ∧
      P.map Prod.snd=weight volume (targetKernel t ((circleUnif 0 1).map N)) ∧
      P {p | D<‖p.1-p.2‖}=0 := by
  let F : ℂ × ℂ→ℂ × ℂ := fun p=>(probe M s p,probe N t p)
  have hF : Measurable F := (measurable_probe hM s).prodMk (measurable_probe hN t)
  refine ⟨base.map F,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hF]
    exact probe_law hM hs
  · rw [Measure.map_map measurable_snd hF]
    exact probe_law hN ht
  · have hm : MeasurableSet {p : ℂ × ℂ | D<‖p.1-p.2‖} :=
      measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).norm
    rw [Measure.map_apply hF hm]
    exact measure_eq_zero_iff_ae_notMem.2 ((ae_probe_distance h).mono fun p hp=>not_lt_of_ge hp)

end IGBlueprint.Lib.N76_1CoupledProbe

#print axioms IGBlueprint.Lib.N76_1CoupledProbe.base
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.probe
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.measurable_probe
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.base_probability
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.probe_law
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.ae_probe_distance
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.exists_probe_coupling
