import IGBlueprint.Lib.N21_3CenterReal
import IGBlueprint.Lib.N22_1CutContinuity

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- The completed real center on the original capacity clock. -/
def extendedCenter (p : Seed) (e : PlaneRay) (T : ℝ) (β : ℝ→ℝ) (t : ℝ) : ℝ :=
  centerValue e p (min t T)+β t-β (min t T)

/-- Continue the actual stopped gap by its independent canonical
strong solution from the exit gap. -/
def extendedGap (e : PlaneRay) (T : ℝ) (Z : Angle) (t : ℝ) : ℝ :=
  if t≤T then e.X t else Z (t-T).toNNReal

/-- Reconstruct the unwrapped driver from the center and gap, using
the exact seed-dependent linear center relation. -/
def extendedDriver (p : Seed) (N X : ℝ→ℝ) (t : ℝ) : ℝ :=
  (N t-p.C-uu p*X t-p.b*t+π*p.σ)/(cc p+uu p)

theorem continuous_extendedCenter (p : Seed) {e : PlaneRay}
    (hU : Continuous e.U) (hX : Continuous e.X) (T : ℝ) {β : ℝ→ℝ} (hβ : Continuous β) :
    Continuous (extendedCenter p e T β) := by
  have hc : Continuous (centerValue e p) := by
    have he : centerValue e p=fun t=>p.C+cc p*e.U t+uu p*(e.U t+e.X t)+p.b*t-π*p.σ := by
      funext t
      exact centerValue_explicit p e t
    rw [he]
    fun_prop
  exact ((hc.comp (continuous_id.min continuous_const)).add hβ).sub
    (hβ.comp (continuous_id.min continuous_const))

theorem continuous_extendedGap {e : PlaneRay} {T : ℝ} {Z : Angle}
    (hX : Continuous e.X) (hZ : Continuous Z) (h₀ : Z 0=e.X T) :
    Continuous (extendedGap e T Z) := by
  unfold extendedGap
  apply Continuous.if_le hX
    (hZ.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))) continuous_id continuous_const
  intro t ht
  change t=T at ht
  subst t
  change e.X T=Z (T-T).toNNReal
  simpa only [sub_self,Real.toNNReal_zero] using h₀.symm

theorem continuous_extendedDriver (p : Seed) {N X : ℝ→ℝ}
    (hN : Continuous N) (hX : Continuous X) : Continuous (extendedDriver p N X) := by
  unfold extendedDriver
  fun_prop

/-- Every extended angle agrees with the actual stopped angle through
the exit, including the endpoint. -/
theorem extended_angles_prefix (p : Seed) (hp : p.good) (e : PlaneRay) (T : ℝ)
    (β : ℝ→ℝ) (Z : Angle) {t : ℝ} (ht : t≤T) :
    extendedDriver p (extendedCenter p e T β) (extendedGap e T Z) t=e.U t ∧
      extendedGap e T Z t=e.X t := by
  have hd := (dd_pos p hp).ne'
  refine ⟨?_,if_pos ht⟩
  simp only [extendedDriver,extendedCenter,extendedGap,min_eq_left ht,if_pos ht,add_sub_cancel_right,
    centerValue_explicit,PlaneRay.V]
  field_simp [hd]
  ring

end IGBlueprint.Lib.N22_1
