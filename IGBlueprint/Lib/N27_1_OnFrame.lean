import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1RefSucc
import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.S22

/-! Node 27.1, piece 15a: the reference trial probabilities diverge along a fitting frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open RefLaw RefScale RefSucc CollarRef
open InteractingSLE.Chart (pullField)

namespace Items
namespace Diverge
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j : ℕ} {r : Rc} {c : Frame d.b} {S : Set WallSample}

-- 15a
theorem onFrame (hk : flowing k) (hv : d.valid k) (hp : d.prepared k j p)
    (hc : d.goodFrame k p r c) (hS : MeasurableSet S)
    (hs : 0 < wallLaw k d.e S) :
    ∀ᵐ x ∂p.R r, ∑' n, refSucc k d.e S trialDisk (c.scaled n x.1) = ∞ := by
  obtain ⟨hfits, hac⟩ := hc
  obtain ⟨hρ, -, -, -, -, -, -, hxs, hys, hcol, -, -, -⟩ := hfits
  set mb : ℝ := d.e.sign * lam k with hmb
  set f : Fld hWin → ℝ≥0∞ := refSucc k d.e S trialDisk with hf
  have hspec := refSucc_spec n22_1 hk d.e S trialDisk
  have h3 : Tendsto (fun n => |c.xs n| + 3 * c.ys n) atTop (𝓝 0) := by
    simpa using hxs.abs.add (hys.const_mul 3)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually (eventually_lt_nhds hρ))
  have hys' : Tendsto (fun n => c.ys (n + N)) atTop (𝓝 0) := hys.comp (tendsto_add_atTop_nat N)
  have hM : ∀ w ∈ trialDisk, w.im < 3 := fun w hw =>
    lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_im_le_norm w)) (mem_ball_zero_iff.1 hw.2)
  have hc0 : ∫⁻ T, f T ∂gffLaw hWin (fun _ => mb) ≠ 0 := by
    rw [hf, hmb, lintegral_refSucc n22_1 hk]
    exact hs.ne'
  have hae := ae_tsum_ref mb (xs := fun n => c.xs (n + N)) (ys := fun n => c.ys (n + N))
    (fun n => c.pos (n + N)) hys' hM hspec.1 hspec.2.1 hc0
  have hsub : ∀ n, (affChart (c.xs (n + N)) (c.ys (n + N))).2.1 '' trialDisk ⊆ halfDisk c.ρ := by
    rintro n _ ⟨w, hw, rfl⟩
    have hy := c.pos (n + N)
    refine ⟨?_, ?_⟩
    · have h1 := im_affChart (c.xs (n + N)) (c.ys (n + N)) w
      show 0 < ((affChart (c.xs (n + N)) (c.ys (n + N))).2.1 w).im
      rw [h1]
      exact mul_pos hy hw.1
    · rw [mem_ball_zero_iff]
      have h1 : ‖(affChart (c.xs (n + N)) (c.ys (n + N))).2.1 w‖ ≤
          |c.xs (n + N)| + c.ys (n + N) * ‖w‖ := by
        show ‖(c.xs (n + N) : ℂ) + (c.ys (n + N) : ℂ) * w‖ ≤ _
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hy]
      have h2 : ‖w‖ ≤ 3 := (mem_ball_zero_iff.1 hw.2).le
      have h4 := mul_le_mul_of_nonneg_left h2 hy.le
      have h5 := hN (n + N) (Nat.le_add_left N n)
      linarith
  set g : ℕ → Fld hWin → ℝ≥0∞ := fun n T =>
    f (pullField (isConformal_affChart (c.xs (n + N)) (c.pos (n + N))) T) with hg
  have hgm : ∀ n, Measurable[nearFld (halfDisk c.ρ)] (g n) := fun n =>
    (refMean_affChart mb (x := c.xs (n + N)) (c.pos (n + N)) hspec.1).1.mono
      (CollarLaw.nearFld_mono (hsub n)) le_rfl
  have hsum : Measurable[nearFld (halfDisk c.ρ)] fun T => ∑' n, g n T :=
    by
      letI : MeasurableSpace (Fld hWin) := nearFld (halfDisk c.ρ)
      exact Measurable.tsum hgm
  set B : Set (Fld hWin) := {T | ∑' n, g n T ≠ ∞} with hB
  have hBm : MeasurableSet[nearFld (halfDisk c.ρ)] B :=
    (hsum (measurableSet_singleton ∞)).compl
  have hB0 : gffLaw hWin (fun _ => mb) B = 0 := ae_iff.1 hae
  have hle := nearFld_le (halfDisk c.ρ)
  have h1 : (gffLaw hWin (fun _ => mb)).trim hle B = 0 := by
    rw [trim_measurableSet_eq hle hBm]
    exact hB0
  have h2 := hac h1
  rw [trim_measurableSet_eq _ hBm] at h2
  have hm : Measurable (c.col ∘ Prod.fst : Input d.b → Fld hWin) := hcol.comp measurable_fst
  rw [Measure.map_apply hm (hle _ hBm)] at h2
  refine ae_iff.2 (measure_mono_null (fun x hx => ?_) h2)
  show ∑' n, g n (c.col x.1) ≠ ∞
  intro htop
  apply hx
  have h5 : ∑' n, g n (c.col x.1) ≤ ∑' n, f (c.scaled n x.1) :=
    ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N)
      (fun n => f (c.scaled n x.1))
  rw [htop] at h5
  exact top_le_iff.1 h5

end Diverge
end Items
end IGBlueprint.Lib.N27_1.Q025
