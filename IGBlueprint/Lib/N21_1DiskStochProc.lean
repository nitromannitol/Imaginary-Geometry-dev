import IGBlueprint.Lib.N21_1DiskIlimBound
import IGBlueprint.Lib.SemimartExit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- A predictable coefficient multiplying the martingale increment on
one deterministic time block gives a continuous-time martingale. -/
theorem martingale_radial_block {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (hMc : ∀ ω,Continuous (M · ω)) {s t : ℝ≥0} (hst : s ≤ t)
    {c : Ω → ℝ} (hc : StronglyMeasurable[F s] c) {K : ℝ} (hb : ∀ ω,|c ω| ≤ K) :
    Martingale (fun u ω => c ω*(M (min u t) ω-M (min u s) ω)) F P := by
  have hstop (v : ℝ≥0) : Martingale (fun u ω => M (min u v) ω) F P :=
    Semimart.martingale_stopE hM hMc (isStoppingTime_const F v)
  let D (u : ℝ≥0) (ω : Ω) := M (min u t) ω-M (min u s) ω
  have hD : Martingale D F P := (hstop t).sub (hstop s)
  have hzero {u : ℝ≥0} (hu : u ≤ s) : D u=0 := by
    funext ω
    simp [D,min_eq_left hu,min_eq_left (hu.trans hst)]
  let Y (u : ℝ≥0) : Ω → ℝ := c*D u
  have hyzero {u : ℝ≥0} (hu : u ≤ s) : Y u=0 := by simp [Y,hzero hu]
  have hI (u : ℝ≥0) : Integrable (Y u) P := by
    have hi := (hD.integrable u).mul_bdd (c := K) (hc.mono (F.le s)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hb ω)
    exact hi.congr (ae_of_all _ fun ω => by simp [Y,mul_comm])
  have hY : Martingale Y F P := by
    refine ⟨fun u => ?_,fun u v huv => ?_⟩
    · by_cases hu : u ≤ s
      · rw [hyzero hu]
        exact stronglyMeasurable_zero
      · exact (hc.mono (F.mono (not_le.1 hu).le)).mul (hD.stronglyAdapted u)
    · have hpull {u v : ℝ≥0} (hu : s ≤ u) (huv : u ≤ v) : P[Y v | F u]=ᵐ[P] Y u := by
        have h := condExp_mul_of_stronglyMeasurable_left (hc.mono (F.mono hu)) (hI v) (hD.integrable v)
        exact h.trans ((EventuallyEq.refl (ae P) c).mul (hD.2 u v huv))
      by_cases hu : s ≤ u
      · exact hpull hu huv
      · have hus : u ≤ s := (not_le.1 hu).le
        by_cases hv : v ≤ s
        · rw [hyzero hv,hyzero hus,condExp_zero]
        · have hsv : s ≤ v := (not_le.1 hv).le
          have hh := hpull le_rfl hsv
          rw [hyzero le_rfl] at hh
          calc P[Y v | F u] =ᵐ[P] P[P[Y v | F s] | F u] := (condExp_condExp_of_le (F.mono hus) (F.le s)).symm
            _ =ᵐ[P] P[0 | F u] := condExp_congr_ae hh
            _ =ᵐ[P] Y u := by rw [hyzero hus,condExp_zero]
  exact hY

/-- The block-average predictable sums as a continuous-time process. -/
def diskPredProcess (B : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (g : Ω → ℝ → ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  IGBlueprint.Lib.N2_2Ito.predSum (stoppedProcess B (fun ω => min (t:WithTop ℝ≥0) (τ ω))) g n ω

end IGBlueprint.Lib.N21_1Pair
