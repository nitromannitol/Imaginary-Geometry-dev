import IGBlueprint.Lib.N3_2ZhanComparator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N3_2
open InteractingSLE

/-- Once the first gap is bounded below by m, the force-force gap cannot
collapse at finite time: its exact ordinary drift gives an exponential
lower bound. -/
theorem intermediate_gap_difference_bound {X D : ℝ→ℝ} {m T : ℝ} (hm : 0<m) (hT : 0≤T)
    (hX : ContinuousOn X (Icc 0 T)) (hD : ContinuousOn D (Icc 0 T))
    (hXpos : ∀ t∈Icc (0:ℝ) T,m≤X t) (hDnonneg : ∀ t∈Icc (0:ℝ) T,0≤D t)
    (hDeq : ∀ t∈Icc (0:ℝ) T,D t=D 0+∫ s in (0:ℝ)..t,-2*D s/(X s*(X s+D s))) :
    ∀ t∈Icc (0:ℝ) T,D 0*Real.exp (-(2/m^2)*t)≤D t := by
  let c := 2/m^2
  let A := fun t : ℝ=>D 0*Real.exp (-c*t)
  let f := fun t : ℝ=>-c*A t
  let g := fun t : ℝ=>-2*D t/(X t*(X t+D t))
  have hc : 0≤c := by positivity
  have hcA : Continuous A := by unfold A; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have hgc : ContinuousOn g (Icc 0 T) := by
    unfold g
    exact (continuousOn_const.mul hD).div (hX.mul (hX.add hD)) (fun t ht=>
      mul_ne_zero (hm.trans_le (hXpos t ht)).ne' (by linarith [hXpos t ht,hDnonneg t ht]))
  have hi : IntervalIntegrable g volume 0 T := hgc.intervalIntegrable_of_Icc hT
  have hAeq (t : ℝ) (ht : 0≤t) : A t=A 0+∫ s in (0:ℝ)..t,f s := by
    have hd (s : ℝ) : HasDerivAt A (f s) s := by
      unfold A f
      have h := ((Real.hasDerivAt_exp (-c*s)).comp s ((hasDerivAt_id s).const_mul (-c))).const_mul (D 0)
      exact h.congr_deriv (by dsimp [A,Function.comp_def]; ring)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcA.continuousOn (fun s hs=>hd s) (hf.intervalIntegrable _ _)
    rw [he]; ring
  have hA0 : A 0=D 0 := by simp [A]
  apply Bessel.le_of_sub_eq_integral hcA.continuousOn hD (hf.intervalIntegrable _ _) hi hA0.le
  · intro t ht
    rw [hAeq t ht.1,hDeq t ht,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      ((hgc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)]
    ring
  · exact Eventually.of_forall fun t ht hlt=>by
      have hden : 0<X t*(X t+D t) := mul_pos (hm.trans_le (hXpos t ht)) (by linarith [hXpos t ht,hDnonneg t ht])
      have hden' : m^2≤X t*(X t+D t) := by
        have h1 := mul_le_mul (hXpos t ht) (show m≤X t+D t by linarith [hXpos t ht,hDnonneg t ht]) hm.le (hm.trans_le (hXpos t ht)).le
        nlinarith only [h1]
      have hcoef : 2/(X t*(X t+D t))≤c := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden'
      change -c*A t≤-2*D t/(X t*(X t+D t))
      have h1 := mul_le_mul_of_nonneg_left hlt.le hc
      have h2 := mul_le_mul_of_nonneg_right hcoef (hDnonneg t ht)
      rw [show -2*D t/(X t*(X t+D t))=-(2/(X t*(X t+D t))*D t) by ring]
      linarith only [h1,h2]

/-- The difference never increases on a collision-free interval. -/
theorem intermediate_gap_difference_upper {X D : ℝ→ℝ} {T : ℝ} (hT : 0≤T)
    (hX : ContinuousOn X (Icc 0 T)) (hD : ContinuousOn D (Icc 0 T))
    (hXpos : ∀ t∈Icc (0:ℝ) T,0<X t) (hDpos : ∀ t∈Icc (0:ℝ) T,0≤D t)
    (hDeq : ∀ t∈Icc (0:ℝ) T,D t=D 0+∫ s in (0:ℝ)..t,-2*D s/(X s*(X s+D s))) :
    ∀ t∈Icc (0:ℝ) T,D t≤D 0 := by
  intro t ht
  rw [hDeq t ht,add_le_iff_nonpos_right]
  rw [intervalIntegral.integral_of_le ht.1]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsT := Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hs)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hDpos s hsT]) (mul_nonneg (hXpos s hsT).le (by linarith [hXpos s hsT,hDpos s hsT]))

end IGBlueprint.Lib.N3_2
