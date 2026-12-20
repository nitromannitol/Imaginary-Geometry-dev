import IGBlueprint.Lib.N4_1AmbientClockCross
import IGBlueprint.Lib.N2_2Act

/-! Identify the integrals in the two capacity clocks by their tested
cross bracket. This works directly with the blueprint's stopped
moving-average sums. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

open N2_2Ito InteractingSLE.Ito.GenCont
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} [Approximable F P]
  {X Y D : ℝ≥0 → Ω → ℝ} {τ η : Ω → ℝ≥0∞}

/-- The image stochastic integral has the old-clock cross bracket
with coefficient (d,pcirc s). The deterministic substitution
hypotheses read only the actual positive speed clock and its mixed
bracket density. -/
theorem ambient_clock_integral_hasCross
    (hX : Martingale X F P) (hY : Martingale Y F P)
    (hXY : Martingale (fun r ω => X r ω*Y r ω-D r ω) F P)
    (hXc : ∀ ω, Continuous (X · ω)) (hYc : ∀ ω, Continuous (Y · ω))
    (hDc : ∀ ω, Continuous (D · ω))
    {K : ℝ} (hK : 0 ≤ K) (hXK : ∀ r ω, |X r ω| ≤ K)
    {T : ℝ≥0} (hXf : ∀ r ω, X (min r T) ω = X r ω)
    (hYf : ∀ r ω, Y (min r T) ω = Y r ω)
    {a : ℝ≥0 → Ω → ℝ≥0}
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hab : ∀ u, ∃ R, ∀ ω, a u ω ≤ R)
    {N : ℝ≥0} (haN : ∀ ω, T ≤ a N ω)
    (hy : IsSqMart (samplingFiltration ha ham) P (readAt Y a) (clockA η))
    {p q : Ω → ℝ → ℝ} {L : ℝ}
    (hp : IsIntegrand (samplingFiltration ha ham) p L)
    {J : Ω → ℝ} (hJ : MemLp J 2 P)
    (hJL : Tendsto (fun n => eLpNorm (predSum (readAt Y a) p n-J) 2 P) atTop (𝓝 0))
    (hstop : ∀ r ω, driftT q τ (min r T) ω = driftT q τ r ω)
    (hsub : ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T → ∀ (c : Ω → ℝ), Measurable c →
      ∀ C ≥ 0, (∀ ω, |c ω| ≤ C) →
      ∃ θ : Ω → ℝ → ℝ, (∀ r ω, c ω*(D (min (a r ω) t) ω-D (min (a r ω) s) ω) = driftT θ η r ω) ∧
        (∀ ω b, IntegrableOn (θ ω) (Ioc 0 b)) ∧ (∀ r, Integrable (driftT θ η r) P) ∧
        (∀ ω, MemLp (θ ω) 2 (volume.restrict (below η ω ∩ Ioi 0))) ∧
        (∃ B : ℝ, ∀ ω, ∫ u in below η ω ∩ Ioi 0, θ ω u^2 ≤ B) ∧
        (∀ ω, (∫ u in below η ω ∩ Ioi 0, p ω u*θ ω u) =
          c ω*(driftT q τ t ω-driftT q τ s ω))) :
    HasCross F P J X q τ := by
  intro s t hst c hc C hC
  by_cases hs : s ≤ T
  · let t' := min t T
    have hst' : s ≤ t' := le_min hst hs
    have ht'T : t' ≤ T := min_le_right _ _
    have hC0 : 0 ≤ C := (abs_nonneg (c (Classical.choice (nonempty_of_isProbabilityMeasure P)))).trans (hC _)
    obtain ⟨θ,hθread,hθint,hθdrift,hθL,⟨B,hθB⟩,hθsub⟩ :=
      hsub hst' ht'T c (hc.mono (F.le s)).measurable C hC0 hC
    have hcross := ambient_hasCross_sampled_cut hX hY hXY hXc hYc hDc hK hXK hst' ht'T
      hYf hc hC0 hC ha ham hab (N := N) (fun ω => ht'T.trans (haN ω)) hy hθread
    have hZ : MemLp (fun ω => c ω*(X t' ω-X s ω)) 2 P := MemLp.of_bound
      ((hc.mono (F.le s)).aestronglyMeasurable.mul
        (((hX.1 t').mono (F.le t')).aestronglyMeasurable.sub ((hX.1 s).mono (F.le s)).aestronglyMeasurable))
      (C*(2*K)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hC ω) ((abs_sub _ _).trans (by linarith [hXK t' ω,hXK s ω]))
          (abs_nonneg _) hC0)
    have h := integral_mul_ilim hy hp hJL hJ hZ hcross hθint hθdrift hθL hθB
    simp_rw [hθsub] at h
    rw [show (fun ω => c ω*(X t' ω-X s ω)*J ω) = fun ω => c ω*(J ω*(X t ω-X s ω)) from
      funext fun ω => by rw [show X t' ω = X t ω from hXf t ω]; ring] at h
    simp_rw [show ∀ ω, driftT q τ t' ω = driftT q τ t ω from hstop t] at h
    exact h
  · have hTs : T ≤ s := le_of_not_ge hs
    have hTt : T ≤ t := hTs.trans hst
    have heX (ω : Ω) : X t ω = X s ω := by
      rw [← hXf t ω,← hXf s ω,min_eq_right hTt,min_eq_right hTs]
    have heD (ω : Ω) : driftT q τ t ω = driftT q τ s ω := by
      rw [← hstop t ω,← hstop s ω,min_eq_right hTt,min_eq_right hTs]
    simp [heX,heD]

/-- Equality of actual stopped moving-average stochastic integral
limits follows from the common-clock cross bracket and Green-energy
change of variable. -/
theorem ambient_clock_integral_eq
    (hx : IsSqMart F P X (clockA τ)) {a : ℝ≥0 → Ω → ℝ≥0}
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0))) (ham : ∀ ω, Monotone (a · ω))
    (hy : IsSqMart (samplingFiltration ha ham) P (readAt Y a) (clockA η))
    (hτ : Measurable τ) (hη : Measurable η)
    {q p : Ω → ℝ → ℝ} {K L : ℝ} (hq : IsIntegrand F q K)
    (hp : IsIntegrand (samplingFiltration ha ham) p L)
    {I J : Ω → ℝ} (hI : MemLp I 2 P) (hJ : MemLp J 2 P)
    (hIL : Tendsto (fun n => eLpNorm (predSum X q n-I) 2 P) atTop (𝓝 0))
    (hJL : Tendsto (fun n => eLpNorm (predSum (readAt Y a) p n-J) 2 P) atTop (𝓝 0))
    (hcross : HasCross F P J X q τ)
    (hθ : ∀ ω b, IntegrableOn (q ω) (Ioc 0 b)) (hD : ∀ t, Integrable (driftT q τ t) P)
    (henergy : ∀ ω, (∫ u in below τ ω ∩ Ioi 0, q ω u^2) =
      ∫ u in below η ω ∩ Ioi 0, p ω u^2) : I =ᵐ[P] J := by
  have hν := integral_sq_ilim hx hτ hq hIL hI
  have hμ := integral_sq_ilim hy hη hp hJL hJ
  have hcross' := integral_mul_ilim hx hq hIL hI hJ hcross hθ hD
    (fun ω => memLp_restrict_Ioi (hq.memLp ω) (below τ ω)) (K' := K)
    (fun ω => (setIntegral_mono_set (hq.memLp ω).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ inter_subset_right)).trans (hq.bound ω))
  have heq : (∫ ω, J ω*I ω ∂P) = ∫ ω, I ω^2 ∂P := by
    rw [hcross',hν]
    simp only [pow_two]
  have heq' : (∫ ω, J ω^2 ∂P) = ∫ ω, I ω^2 ∂P := by
    rw [hμ,hν]
    simp_rw [henergy]
  have hsq : ∫ ω, (I ω-J ω)^2 ∂P = 0 := by
    have he : (fun ω => (I ω-J ω)^2) = fun ω => I ω^2+J ω^2-2*(J ω*I ω) :=
      funext fun ω => by ring
    have hsum : Integrable (fun ω => I ω^2+J ω^2) P := hI.integrable_sq.add hJ.integrable_sq
    have hprod : Integrable (fun ω => 2*(J ω*I ω)) P := (hJ.integrable_mul hI).const_mul 2
    rw [he,integral_sub hsum hprod,
      integral_add hI.integrable_sq hJ.integrable_sq,integral_const_mul,heq,heq']
    ring
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (I ω-J ω))
    (hI.sub hJ).integrable_sq).1 hsq
  exact hz.mono fun ω hω => sub_eq_zero.1 (by simpa using hω)

end IGBlueprint.Lib.N4_1
