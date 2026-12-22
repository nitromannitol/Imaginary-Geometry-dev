import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1RefScale

/-! The scaled frame fields avoid reference-null sets (Node 27.1, piece 12e). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open RefLaw RefScale
open InteractingSLE.Chart (pullField)

namespace Items

namespace Transfer

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {j : ℕ} {p : d.Plan}

theorem frameNull (hk : flowing k) (hv : d.valid k) (hp : d.prepared k j p)
    {r : Rc} {c : Frame d.b} (hc : d.goodFrame k p r c) :
    ∀ᶠ n in atTop, ∀ A, MeasurableSet[nearFld trialDisk] A →
      (gffLaw hWin (fun _ => d.e.sign * lam k)) A = 0 →
      ∀ᵐ x ∂p.R r, c.scaled n x.1 ∉ A := by
  obtain ⟨⟨hρ, -, -, -, -, -, -, hxs, hys, hcol, -⟩, hac⟩ := hc
  have hlim : Tendsto (fun n => |c.xs n| + c.ys n * 3) atTop (𝓝 0) := by
    have h := hxs.abs.add (hys.mul_const 3)
    simpa using h
  filter_upwards [hlim.eventually (eventually_lt_nhds hρ)] with n hn A hA hA0
  have hconf := isConformal_affChart (c.xs n) (c.pos n)
  have hsub : (affChart (c.xs n) (c.ys n)).2.1 '' trialDisk ⊆ halfDisk c.ρ := by
    rintro _ ⟨w, ⟨hwH, hwb⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have h1 : ((affChart (c.xs n) (c.ys n)).2.1 w) ∈ QuantumZipper.H := by
        rw [← image_affChart (x := c.xs n) (c.pos n)]
        exact ⟨w, hwH, rfl⟩
      exact h1
    · rw [mem_ball, dist_zero_right]
      change ‖(c.xs n : ℂ) + (c.ys n : ℂ) * w‖ < c.ρ
      rw [mem_ball, dist_zero_right] at hwb
      refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt ?_ hn)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (c.pos n)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hwb.le (c.pos n).le)
  set B : Set (Fld hWin) := pullField hconf ⁻¹' A with hB
  have hBm : MeasurableSet[nearFld (halfDisk c.ρ)] B := by
    have h1 : MeasurableSet[nearFld ((affChart (c.xs n) (c.ys n)).2.1 '' trialDisk)] B :=
      measurable_pullField_near hconf trialDisk hA
    have h2 : nearFld ((affChart (c.xs n) (c.ys n)).2.1 '' trialDisk) ≤
        nearFld (halfDisk c.ρ) :=
      iSup₂_le fun ψ hψ => le_iSup₂_of_le (f := fun (φ : TestOn hWin)
        (_ : ∀ x, x ∉ halfDisk c.ρ → φ x = 0) =>
        MeasurableSpace.comap (fun T : Fld hWin => T φ) inferInstance) ψ
        (fun x hx => hψ x fun h => hx (hsub h)) le_rfl
    exact h2 _ h1
  have hB0 : gffLaw hWin (fun _ => d.e.sign * lam k) B = 0 := by
    have hA' : MeasurableSet A := nearFld_le _ _ hA
    have h := map_pullField_gffLaw_const hconf (image_affChart (c.pos n)) (d.e.sign * lam k)
    rw [hB, ← Measure.map_apply (measurable_pullField hconf) hA', h]
    exact hA0
  have hR := nearFld_le (halfDisk c.ρ)
  have hmap : (p.R r).map (c.col ∘ Prod.fst) B = 0 := by
    have h0 : (gffLaw hWin (fun _ => d.e.sign * lam k)).trim hR B = 0 := by
      rw [trim_measurableSet_eq hR hBm]
      exact hB0
    have h1 := hac h0
    rwa [trim_measurableSet_eq hR hBm] at h1
  have hm : Measurable (c.col ∘ (Prod.fst : Input d.b → Fld d.b.U)) := hcol.comp measurable_fst
  rw [Measure.map_apply hm (hR _ hBm)] at hmap
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hmap
  exact not_not.1 hx

end Transfer
end Items
end IGBlueprint.Lib.N27_1.Q025
