import IGBlueprint.Lib.N20_0GapPullback
import IGBlueprint.Lib.ChartRad

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- Cutting an integrated gap solution preserves zero endpoint occupation and
local integrability of both reciprocal distances. -/
theorem noCollisionTime_shift {X : Angle} (hX : ∀ u, noCollisionTime X u) (s t : ℝ≥0) :
    noCollisionTime (fun u => X (s + u)) t := by
  have h := hX (s + t)
  have ha : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) ((s : ℝ) + t)),
      X u.toNNReal ∈ Ioo 0 (2 * π) := by simpa only [NNReal.coe_add] using h.1
  have hb := ChartRad.ae_shift s t.2 ha
  refine ⟨(ae_restrict_iff' measurableSet_Icc).2 ?_,
    ChartRad.intervalIntegrable_shift (f := fun u => (X u)⁻¹) s t.2
      (by simpa only [NNReal.coe_add] using h.2.1),
    ChartRad.intervalIntegrable_shift (f := fun u => (2 * π - X u)⁻¹) s t.2
      (by simpa only [NNReal.coe_add] using h.2.2)⟩
  filter_upwards [hb] with v hv hvt
  have hv₀ : 0 ≤ v := hvt.1
  have he : (v + (s : ℝ)).toNNReal = s + v.toNNReal := by
    have hleft := Real.toNNReal_add hv₀ s.2
    have hright : (s : ℝ).toNNReal = s := Real.toNNReal_coe
    exact hleft.trans ((congrArg (fun u : ℝ≥0 => v.toNNReal + u) hright).trans (add_comm _ _))
  simpa only [he] using hv hvt

/-- The integrated gap equation restarts on every deterministic cut, with noise
increment taken relative to that cut. -/
theorem gapEq_shift {q ρ μ : ℝ} {B X : Angle} (hX : GapEq q ρ μ B X)
    (s : ℝ≥0) : GapEq q ρ μ (fun u => B (s + u) - B s) (fun u => X (s + u)) := by
  have hn (t : ℝ≥0) := (hX.2.2 t).2.1
  have hi (t : ℝ≥0) := GapContraction.intervalIntegrable_cot hX.1 (hn t)
  refine ⟨hX.1.comp (continuous_const.add continuous_id), ?_, fun t => ⟨(hX.2.2 (s + t)).1,
    noCollisionTime_shift hn s t, ?_⟩⟩
  · simpa only [add_zero] using (hX.2.2 s).1
  · have h := (hX.2.2 (s + t)).2.2
    have hs := (hX.2.2 s).2.2
    have htn : (t : ℝ).toNNReal = t := Real.toNNReal_coe
    have he₀ := ChartRad.cotInt_split (r := (t : ℝ)) hi s t.2
    have he : cotInt X (s + t) = cotInt X s + cotInt (fun u => X (s + u)) t := by
      simpa only [cotInt, htn] using he₀
    rw [he, NNReal.coe_add] at h
    simp only [add_zero]
    rw [h, hs]
    ring

/-- Gap equations at the original finite starting times supply all the shifted
comparisons in the pullback family. -/
theorem gapPullbackFamily_of_starts {q ρ μ : ℝ} {B : ℝ → ℝ} {X : ℕ → ℝ → ℝ}
    (h : ∀ n : ℕ,
      GapEq q ρ μ (fun u : ℝ≥0 => B (-(n : ℝ) + u) - B (-(n : ℝ)))
        (fun u : ℝ≥0 => X n (-(n : ℝ) + u))) : GapPullbackFamily q ρ μ B X := by
  intro n s hs
  let t := (s + (n : ℝ)).toNNReal
  have hu : (t : ℝ) = s + (n : ℝ) := Real.coe_toNNReal _ (by linarith)
  have ht : -(n : ℝ) + (t : ℝ) = s := by
    rw [hu]
    ring
  have he (u : ℝ≥0) : -(n : ℝ) + (↑(t + u) : ℝ) = s + (u : ℝ) := by
    rw [NNReal.coe_add, ← add_assoc, ht]
  have hB : (fun u : ℝ≥0 =>
      (B (-(n : ℝ) + (↑(t + u) : ℝ)) - B (-(n : ℝ))) -
        (B (-(n : ℝ) + (t : ℝ)) - B (-(n : ℝ)))) = (fun u : ℝ≥0 => B (s + (u : ℝ)) - B s) := by
    funext u
    rw [he, ht]
    ring
  have hX : (fun u : ℝ≥0 => X n (-(n : ℝ) + (↑(t + u) : ℝ))) =
      (fun u : ℝ≥0 => X n (s + (u : ℝ))) :=
    funext fun u => congrArg (X n) (he u)
  have hr := gapEq_shift (h n) t
  exact hB ▸ hX ▸ hr

end IGBlueprint.Lib.N20_0
