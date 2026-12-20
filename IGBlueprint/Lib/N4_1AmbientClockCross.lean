import IGBlueprint.Lib.N4_1AmbientMartingaleCut
import InteractingSLE.Spec.Ito.GenCvTimeChange

/-! Sample the actual mixed martingale at the inverse capacity clock.
The tested cross bracket of an old predictable increment and the image
Brownian motion is the old bracket read at the new clock. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

open N2_2Ito InteractingSLE.Ito.GenCont
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} [Approximable F P]
  {X Y D : ℝ≥0 → Ω → ℝ}

/-- Optional sampling of the bracket of an elementary old-clock
integral. The deterministic cross density in the new capacity is supplied
by substitution in the actual clock integral. -/
theorem ambient_hasCross_sampled_cut
    (hX : Martingale X F P) (hY : Martingale Y F P)
    (hXY : Martingale (fun r ω => X r ω*Y r ω-D r ω) F P)
    (hXc : ∀ ω, Continuous (X · ω)) (hYc : ∀ ω, Continuous (Y · ω))
    (hDc : ∀ ω, Continuous (D · ω))
    {K : ℝ} (hK : 0 ≤ K) (hXK : ∀ r ω, |X r ω| ≤ K)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (hYf : ∀ r ω, Y (min r T) ω = Y r ω)
    {c : Ω → ℝ} (hc : StronglyMeasurable[F s] c) {C : ℝ} (hC : 0 ≤ C)
    (hcC : ∀ ω, |c ω| ≤ C)
    {a : ℝ≥0 → Ω → ℝ≥0}
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hab : ∀ u, ∃ R, ∀ ω, a u ω ≤ R)
    {N : ℝ≥0} (haN : ∀ ω, t ≤ a N ω)
    {τ : Ω → ℝ≥0∞} {θ : Ω → ℝ → ℝ}
    (hy : IsSqMart (samplingFiltration ha ham) P (readAt Y a) (clockA τ))
    (hread : ∀ r ω, c ω * (D (min (a r ω) t) ω-D (min (a r ω) s) ω) = driftT θ τ r ω) :
    HasCross (samplingFiltration ha ham) P (fun ω => c ω*(X t ω-X s ω))
      (readAt Y a) θ τ := by
  let M := ambientMartCut X c s t
  let L := fun r ω => M r ω*Y r ω-c ω*(D (min r t) ω-D (min r s) ω)
  have hm : Martingale M F P := martingale_ambientMartCut hX hst hc hcC
  have hL : Martingale L F P := martingale_ambientMartCut_cross hX hY hXY hK hXK hst htT hYf hc hC hcC
  have hMc (ω : Ω) : Continuous (M · ω) :=
    continuous_const.mul (((hXc ω).comp (continuous_id.min continuous_const)).sub
      ((hXc ω).comp (continuous_id.min continuous_const)))
  have hLc (ω : Ω) : Continuous (L · ω) :=
    ((hMc ω).mul (hYc ω)).sub (continuous_const.mul (((hDc ω).comp
      (continuous_id.min continuous_const)).sub ((hDc ω).comp (continuous_id.min continuous_const))))
  have hm' := martingale_readAt hm hMc ha ham hab
  have hL' := martingale_readAt hL hLc ha ham hab
  have hMN (r : ℝ≥0) (hr : N ≤ r) : readAt M a r = fun ω => c ω*(X t ω-X s ω) := by
    funext ω
    have ht : t ≤ a r ω := (haN ω).trans (ham ω hr)
    simp [M,ambientMartCut,readAt,min_eq_right ht,min_eq_right (hst.trans ht)]
  have hb (r : ℝ≥0) : ∀ᵐ ω ∂P, |readAt M a r ω| ≤ C*(2*K) := ae_of_all _ fun ω => by
    change |c ω*(X (min (a r ω) t) ω-X (min (a r ω) s) ω)| ≤ _
    rw [abs_mul]
    have ht := hXK (min (a r ω) t) ω
    have hs := hXK (min (a r ω) s) ω
    exact mul_le_mul (hcC ω) ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hC
  intro i j hij b hbm Cb hbC
  have h := integral_mul_cross hy hm' hb
    (N := N) (fun r hr => EventuallyEq.of_eq ((hMN r hr).trans (hMN N le_rfl).symm)) hL'
    (D := driftT θ τ) (fun r => ae_of_all _ fun ω => by
      change readAt L a r ω = readAt M a r ω * readAt Y a r ω - driftT θ τ r ω
      unfold readAt L
      rw [hread]) hij hbm hbC
  rw [hMN N le_rfl] at h
  exact h

end IGBlueprint.Lib.N4_1
