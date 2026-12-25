import IGBlueprint.Lib.N22_1MdualSmooth
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N21_3Center
import IGBlueprint.Lib.N21_3Fixed
import IGBlueprint.Lib.N21_2FinKoebe
import IGBlueprint.Lib.N21_2FinWP
import IGBlueprint.Lib.N21_2FinFiber
import IGBlueprint.Lib.N22_1MdualHol
import IGBlueprint.Lib.N22_1FinIdx
import IGBlueprint.Lib.N26_1GeometricRead

/-!
# The mean of a plane ray at infinity

The mean of an exterior domain has an explicit value at infinity, so the multiple of the
period by which a field differs from it is read measurably from tests far away.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N21_2
  IGBlueprint.Lib.N26_1 LQGMetric

/-- The value at infinity of the mean. -/
def meanTop (e : PlaneRay) (p : Seed) (s : ℝ) : ℝ :=
  p.C - 1 / Real.sqrt p.q * (-e.U s) - p.ρ / (2 * Real.sqrt p.q) * (-(e.U s + e.X s)) +
    (p.b * s - π * p.σ)

theorem tendsto_extMean {e : PlaneRay} (hg : e.generated) (p : Seed) (s : ℝ) :
    Tendsto (e.extMean p s) (cocompact ℂ) (𝓝 (meanTop e p s)) := by
  have hf := IGBlueprint.Lib.N21_2Fin.rd hg s
  have h1 : Tendsto ((e.lifted p.ρ s).harmonic p.q p.C) (𝓝 0)
      (𝓝 ((e.lifted p.ρ s).harmonic p.q p.C 0)) := by
    have e1 : (e.lifted p.ρ s).harmonic p.q p.C = fun z : ℂ =>
        p.C - (-e.U s + p.ρ * -e.V s / 2) / Real.sqrt p.q -
          2 / Real.sqrt p.q * (1 - z * cis (- -e.U s)).arg -
          p.ρ / Real.sqrt p.q * (1 - z * cis (- -e.V s)).arg := by
      funext z
      exact IGBlueprint.Lib.N21_2Fin.harmonic_recip _ _ _ _ _ _
    rw [e1]
    have h2 : ∀ c : ℂ, ContinuousAt (fun z : ℂ => (1 - z * c).arg) 0 := by
      intro c
      have h3 : (1 - (0 : ℂ) * c) ∈ Complex.slitPlane := by
        rw [zero_mul, sub_zero]
        exact Complex.one_mem_slitPlane
      exact ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => 1 - z * c)
        (Complex.continuousAt_arg h3) (by fun_prop)
    exact (((continuousAt_const.sub (continuousAt_const.mul (h2 _))).sub
      (continuousAt_const.mul (h2 _)))).tendsto
  have h4 := (h1.comp (IGBlueprint.Lib.N21_3.tendsto_jCoord hf)).add
    (IGBlueprint.Lib.N21_3.tendsto_chartTerm hf p)
  have h5 : (e.lifted p.ρ s).harmonic p.q p.C 0 + (p.b * s - π * p.σ) = meanTop e p s := by
    unfold PlaneRay.lifted meanTop
    rw [IGBlueprint.Lib.N21_3.harmonic_reciprocal_zero]
    rfl
  rw [h5] at h4
  exact h4

/-- Bumps of mass one which leave every compact set. -/
def farBump (k : ℕ) : ContDiffBump ((k : ℝ) : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

def farTest (k : ℕ) : PlaneTest where
  toFun := (farBump k).normed volume
  contDiff' := (farBump k).contDiff_normed
  hasCompactSupport' := (farBump k).hasCompactSupport_normed
  tsupport_subset' := fun _ _ => trivial

theorem farTest_apply (k : ℕ) (z : ℂ) : farTest k z = (farBump k).normed volume z := rfl

theorem mass_farTest (k : ℕ) : mass (farTest k) = 1 := (farBump k).integral_normed

theorem eventually_farTest {S : Set ℂ} (hS : ∀ᶠ z in cocompact ℂ, z ∈ S) :
    ∀ᶠ k in atTop, tsupport (farTest k) ⊆ S := by
  obtain ⟨K, hK, hKS⟩ := mem_cocompact.1 hS
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (R + 2)] with k hk
  intro z hz
  have h1 : z ∈ Metric.closedBall ((k : ℝ) : ℂ) 2 := by
    have h2 : tsupport (farTest k) = Metric.closedBall ((k : ℝ) : ℂ) 2 :=
      (farBump k).tsupport_normed_eq
    rwa [h2] at hz
  refine hKS fun hzK => ?_
  have h3 := hR hzK
  rw [Metric.mem_closedBall] at h1 h3
  have h4 := dist_triangle ((k : ℝ) : ℂ) z 0
  rw [dist_comm ((k : ℝ) : ℂ) z] at h4
  have h5 : dist ((k : ℝ) : ℂ) 0 = k := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  linarith

/-- The mean against the far bumps tends to its value at infinity. -/
theorem tendsto_mean_far {e : PlaneRay} (hg : e.generated) (p : Seed) (s : ℝ) :
    (∀ᶠ k in atTop, tsupport (farTest k) ⊆ e.outside s) ∧
    (∀ᶠ k in atTop, Integrable fun z => e.mean p s z * farTest k z) ∧
    Tendsto (fun k => ∫ z, e.mean p s z * farTest k z) atTop (𝓝 (meanTop e p s)) := by
  have hf := IGBlueprint.Lib.N21_2Fin.rd hg s
  have hfar : ∀ᶠ z in cocompact ℂ, z ∈ e.exterior s :=
    IGBlueprint.Lib.N22_1Mdual.ext_far hf
  have hO : IsOpen (e.exterior s) := IGBlueprint.Lib.N21_2Fin.isOpen_exterior hg s
  have hcont : ContinuousOn (e.extMean p s) (e.exterior s) :=
    IGBlueprint.Lib.N21_2Fin.contOn_extMean hg p (W := ⟨_, hO⟩) subset_rfl
  have hint : ∀ k, tsupport (farTest k) ⊆ e.exterior s →
      Integrable fun z => e.extMean p s z * farTest k z := by
    intro k hk
    have h1 : Continuous fun z => e.extMean p s z * farTest k z := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport (farTest k)
      · exact (hcont.continuousAt (hO.mem_nhds (hk hz))).mul (farTest k).continuous.continuousAt
      · have h2 : (fun z => e.extMean p s z * farTest k z) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
          rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
        exact continuousAt_const.congr h2.symm
    exact h1.integrable_of_hasCompactSupport (farTest k).hasCompactSupport.mul_left
  have heq : ∀ k, tsupport (farTest k) ⊆ e.exterior s →
      (fun z => e.mean p s z * farTest k z) = fun z => e.extMean p s z * farTest k z := by
    intro k hk
    funext z
    by_cases hz : z ∈ tsupport (farTest k)
    · have h1 : e.mean p s z = e.extMean p s z := ite_eq_left (hk hz)
      rw [h1]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_farTest hfar] with k hk
    exact hk.trans (IGBlueprint.Lib.N22_1Mdual.ext_subset_out e s)
  · filter_upwards [eventually_farTest hfar] with k hk
    rw [heq k hk]
    exact hint k hk
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ z in cocompact ℂ, z ∈ e.exterior s ∧
        dist (e.extMean p s z) (meanTop e p s) < ε / 2 :=
      hfar.and (Metric.tendsto_nhds.1 (tendsto_extMean hg p s) _ (half_pos hε))
    filter_upwards [eventually_farTest (S := {z | z ∈ e.exterior s ∧
      dist (e.extMean p s z) (meanTop e p s) < ε / 2}) h1] with k hk
    have hk' : tsupport (farTest k) ⊆ e.exterior s := fun z hz => (hk hz).1
    have hb : Integrable fun z => farTest k z := (farBump k).integrable_normed
    have h2 : (∫ z, e.mean p s z * farTest k z) - meanTop e p s =
        ∫ z, (e.extMean p s z - meanTop e p s) * farTest k z := by
      have h3 : ∫ z, meanTop e p s * farTest k z = meanTop e p s := by
        rw [integral_const_mul]
        have h4 : ∫ z, farTest k z = 1 := mass_farTest k
        rw [h4, mul_one]
      rw [heq k hk']
      conv_lhs => arg 2; rw [← h3]
      rw [← integral_sub (hint k hk') (hb.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    have h5 : ‖∫ z, (e.extMean p s z - meanTop e p s) * farTest k z‖ ≤
        ∫ z, ε / 2 * farTest k z := by
      refine norm_integral_le_of_norm_le (hb.const_mul _) (Eventually.of_forall fun z => ?_)
      have h6 : 0 ≤ farTest k z := (farBump k).nonneg_normed z
      rw [norm_mul, Real.norm_of_nonneg h6]
      by_cases hz : z ∈ tsupport (farTest k)
      · exact mul_le_mul_of_nonneg_right (le_of_lt (by
          rw [← dist_eq_norm]; exact (hk hz).2)) h6
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
    have h7 : ∫ z, ε / 2 * farTest k z = ε / 2 := by
      rw [integral_const_mul]
      have h4 : ∫ z, farTest k z = 1 := mass_farTest k
      rw [h4, mul_one]
    rw [Real.dist_eq, h2, ← Real.norm_eq_abs]
    exact lt_of_le_of_lt (h5.trans h7.le) (half_lt_self hε)

/-- The value at infinity of a continuous ray at a random time is measurable. -/
theorem measurable_meanTop {α : Type} [MeasurableSpace α] {F : α → PlaneRay}
    (hF : Measurable F) (hc : ∀ a, F a ∈ planeCont) {t : α → ℝ} (ht : Measurable t)
    (p : Seed) : Measurable fun a => meanTop (F a) p (t a) := by
  have hU : Measurable fun q : ℝ × α => (F q.2).U q.1 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun s a => (F a).U s) (fun a => (hc a).1.1)
      fun s => (((IGBlueprint.Lib.N21_2Fin.measurable_rayU s).comp hF)).stronglyMeasurable).measurable
  have hX : Measurable fun q : ℝ × α => (F q.2).X q.1 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun s a => (F a).X s) (fun a => (hc a).2)
      fun s => (((IGBlueprint.Lib.N21_2Fin.measurable_rayX s).comp hF)).stronglyMeasurable).measurable
  have hm : Measurable fun a => (t a, a) := ht.prodMk measurable_id
  have h1 : Measurable fun a => (F a).U (t a) := hU.comp hm
  have h2 : Measurable fun a => (F a).X (t a) := hX.comp hm
  unfold meanTop
  exact ((measurable_const.sub (measurable_const.mul h1.neg)).sub
    (measurable_const.mul (h1.add h2).neg)).add ((measurable_const.mul ht).sub measurable_const)

/-- A field which is the mean plus a multiple of `r` near infinity shows the multiple. -/
theorem tendsto_far {e : PlaneRay} (hg : e.generated) (p : Seed) (s r : ℝ)
    (M : PlaneField) (j : ℤ)
    (hM : Represents M (e.outside s) fun z => e.mean p s z + j * r) :
    Tendsto (fun k => M (farTest k) - meanTop e p s) atTop (𝓝 (r * j)) := by
  obtain ⟨hsub, hint, hlim⟩ := tendsto_mean_far hg p s
  have h1 : Tendsto (fun k => (∫ z, e.mean p s z * farTest k z) + j * r - meanTop e p s)
      atTop (𝓝 (r * j)) := by
    have h2 := (hlim.add_const (j * r)).sub_const (meanTop e p s)
    have h3 : meanTop e p s + j * r - meanTop e p s = r * j := by ring
    rwa [h3] at h2
  refine h1.congr' ?_
  filter_upwards [hsub, hint] with k hk hik
  have h4 : M (farTest k) = ∫ z, (e.mean p s z + j * r) * farTest k z := hM _ hk
  have h5 : ∫ z, (e.mean p s z + j * r) * farTest k z =
      (∫ z, e.mean p s z * farTest k z) + j * r := by
    have h6 : ∫ z, farTest k z = 1 := mass_farTest k
    have hb : Integrable fun z => farTest k z := (farBump k).integrable_normed
    simp only [add_mul]
    rw [integral_add hik (hb.const_mul _), integral_const_mul, h6, mul_one]
  rw [h4, h5]

/-- The stopped ray without its lift has a value at infinity lower by the index. -/
theorem meanTop_noLift (e : PlaneRay) (p : Seed) (hq : 0 < p.q) (s : ℝ) :
    meanTop (e.noLift s) p s = meanTop e p s + ((-e.index s : ℤ) : ℝ) * p.r := by
  have h := IGBlueprint.Lib.N26_1.noLift_eq_absolute_addIndex e s
  have hsq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  rw [h]
  unfold meanTop PlaneRay.addIndex PlaneRay.absolute Seed.r IGBlueprint.lam InteractingSLE.sleLambda
  simp only [Function.comp_apply, min_self, fullTurn]
  field_simp
  ring

end IGBlueprint.PrintedP5
