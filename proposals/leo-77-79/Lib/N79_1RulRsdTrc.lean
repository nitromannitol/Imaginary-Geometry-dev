import IGBlueprint.Lib.N46_3FinRdXTrc
import IGBlueprint.Lib.N59_2FinTest
import IGBlueprint.RealReadings

/-!
# Node 79.1, `SidesStep`: a boundary value is a trace

`tr_of_bv`: a field of a half disk with the constant boundary value `v` on the diameter (`boundaryValue`, node 59.2) has the trace `v` in the sense of `Tr`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N26_6
open IGBlueprint.Lib.N46_3Fin.RdX (Tr tb den den_spec)
open N25_5BankTests

theorem tr_of_bv {r v : ℝ} (hr : 0 < r) {g : Fld (hCap r)} (h : boundaryValue g (Ioo (-r) r) v) : Tr r (fun _ => v) g := by
  intro j
  obtain ⟨hs, ρ, hρ, hρr, hsup⟩ := den_spec hr j
  set F : ℂ → ℝ := fun z => den r j z.re * bb z.im with hF
  set K : Set ℂ := Icc (-ρ) ρ ×ℂ Icc (1 / 2 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hz : ∀ z ∉ K, F z = 0 := fun z hz => by
    by_cases h1 : z.re ∈ Icc (-ρ) ρ
    · have h2 : z.im ∉ Ioo (1 / 2 : ℝ) 1 := fun h2 => hz ⟨h1, Ioo_subset_Icc_self h2⟩
      simp only [hF, bb_spec.2.1 _ h2, mul_zero]
    · have h2 : den r j z.re = 0 := image_eq_zero_of_notMem_tsupport fun h2 => h1 (Ioo_subset_Icc_self (hsup h2))
      simp only [hF, h2, zero_mul]
  have hFs : tsupport F ⊆ K := closure_minimal (fun z hz' => by by_contra h1; exact hz' (hz z h1)) hKc.isClosed
  let Φ : PlaneTest := ⟨F, (hs.comp Complex.reCLM.contDiff).mul (bb_spec.1.comp Complex.imCLM.contDiff),
    hKc.of_isClosed_subset (isClosed_tsupport _) hFs, subset_univ _⟩
  have hthin : ∀ n, thinTest Φ n = fun z => den r j z.re * (2 : ℝ) ^ n * bumpIn (Ioo (1 / 2) 1) ((2 : ℝ) ^ n * z.im) := fun n => by
    funext z
    show (2 : ℝ) ^ n * F ((z.re : ℂ) + (((2 : ℝ) ^ n * z.im : ℝ) : ℂ) * Complex.I) = _
    have e1 : ((z.re : ℂ) + (((2 : ℝ) ^ n * z.im : ℝ) : ℂ) * Complex.I).re = z.re := by
      rw [Complex.add_re, Complex.re_ofReal_mul]; simp
    have e2 : ((z.re : ℂ) + (((2 : ℝ) ^ n * z.im : ℝ) : ℂ) * Complex.I).im = (2 : ℝ) ^ n * z.im := by
      rw [Complex.add_im, Complex.im_ofReal_mul]; simp
    simp only [hF, e1, e2]
    show _ = den r j z.re * (2 : ℝ) ^ n * bb ((2 : ℝ) ^ n * z.im)
    ring
  obtain ⟨h1, h2⟩ := h K hKc (fun z hz' => show 0 < z.im from lt_of_lt_of_le (by norm_num) hz'.2.1)
    (by rintro _ ⟨z, hz', rfl⟩; exact ⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩) (fun _ => Φ) (fun _ => hFs) ⟨_, fun _ => le_rfl⟩
  refine h2.congr' ?_
  filter_upwards [h1] with n hn
  have e1 : tb r j n = asTest (hCap r) (thinTest Φ n) := by rw [hthin n]; rfl
  rw [e1]
  have e2 : against (fun _ => v) (asTest (hCap r) (thinTest Φ n)) = v * ∫ z : ℂ, Φ z := by
    show ∫ z, v * asTest (hCap r) (thinTest Φ n) z = _
    rw [integral_congr_ae (Eventually.of_forall fun z => congrArg (v * ·) (N59_2Fin.asTest_thin hn z)), N59_2Fin.integral_thin_mul Φ n fun _ => v,
      integral_const_mul]
  rw [e2]

end IGBlueprint.Lib.N79_1Rul.Rsd
