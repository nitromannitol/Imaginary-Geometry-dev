import IGBlueprint.Lib.N48_3FinKrm
import IGBlueprint.Lib.N48_2FinPul
import IGBlueprint.Lib.N29_8FinLog
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_2FinLevel

/-!
# Node 48.3, `KernStep`: a test in the chart of the half path

`chart_test`: a test in the exterior is pushed by the mapping-out function to a test of the half-plane; the field in the chart is evaluated
at the pushed test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_4Fin (Gf Lf Kf ext_eq mapOut canon hull argDeriv_eq)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_conf Gf_Fi Fi_Gf ext_open)
open IGBlueprint.Lib.N21_2Fin (IsPush exists_push deriv_ne_of_conf)

/-- A test as a test of a smaller window. -/
def rs {U V : Window} (φ : Test U) (h : tsupport φ ⊆ points V) : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩

theorem points_win {S : Set ℂ} (h : IsOpen S) : points (win S) = S := h.interior_eq

variable {x : HalfPath} {t : ℝ≥0} {K : ℝ}

theorem arg_cont (hx : x.valid) (t : ℝ≥0) : ContinuousOn (x.argDeriv t) (x.exterior t) := by
  have h1 : ContinuousOn (fun z => (Lf x t z).im) (x.exterior t) := by
    rw [ext_eq hx]; exact Complex.continuous_im.comp_continuousOn (canon hx t).1.1.continuousOn
  exact h1.congr fun z hz => argDeriv_eq hx t hz

/-- **A test in the chart.** -/
theorem chart_test (hx : x.valid) {V : Window} (hV : points V ⊆ x.exterior t) (φ : HTest) (hφ : tsupport φ ⊆ points V) :
    ∃ φ' : HTest, (∀ β : ℂ → ℝ, ContinuousOn β (points V) → ∀ T : HField, pullAdd V (Gf x t) β T (rs φ hφ) = T φ' + ∫ z, β z * φ z) ∧
      (∀ u : ℂ → ℝ, ∫ y, u y * φ' y = ∫ z, u (Gf x t z) * φ z) ∧
      (∀ h : HField, pullAdd hWin (Fi x t) (fun z => -chi K * -x.argDeriv t (Fi x t z)) h φ' = h φ + chi K * ∫ z, x.argDeriv t z * φ z) ∧
      greenCov H φ' φ' = greenCov (x.exterior t) φ φ := by
  have hE : x.exterior t = QuantumZipper.H \ Kf x t := ext_eq hx t
  have hop := ext_open hx t
  have hg := mapOut hx t
  have hd : DifferentiableOn ℂ (Gf x t) (x.exterior t) := by rw [hE]; exact hg.1.1
  have hb : BijOn (Gf x t) (x.exterior t) H := by rw [hE]; exact hg.1.2
  have hF : BijOn (Fi x t) H (x.exterior t) := by rw [hE]; exact (Fi_conf hx t).2
  obtain ⟨φ', hp, -⟩ := exists_push (U := hWin) (hd.mono hV) (hb.injOn.mono hV) (fun z hz => hb.mapsTo (hV hz)) (rs φ hφ)
  have hO : points (win (x.exterior t)) = x.exterior t := points_win hop
  -- the push on the whole exterior
  have hp' : IsPush (Gf x t) (win (x.exterior t)) φ φ' := by
    constructor
    · intro y hy
      exact hp.off y fun ⟨z, hz, e⟩ => hy ⟨z, by rw [hO]; exact hV hz, e⟩
    · intro z hz
      rw [hO] at hz
      by_cases hzV : z ∈ points V
      · exact hp.val z hzV
      · have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzV (hφ h)
        rw [h1, hp.off _ fun ⟨w, hw, e⟩ => hzV (hb.injOn (hV hw) hz e ▸ hw), zero_mul]
  have hi : IsPush (Fi x t) hWin φ' φ := hp'.inv (by rw [hO]; exact hd) (by rw [hO]; exact hb.injOn)
    (fun z hz => by
      rw [hO] at hz
      exact image_eq_zero_of_notMem_tsupport fun h => hz (hV (hφ h)))
    (fun y hy => by
      by_contra h
      exact hy (φ'.zero_on_compl h)) (by rw [hO, hb.image_eq]; exact subset_rfl)
    (fun z hz => by rw [hO, hE] at hz; exact Fi_Gf hx hz)
  have hFd : DifferentiableOn ℂ (Fi x t) (points hWin) := (Fi_conf hx t).1
  have hFm : MapsTo (Fi x t) (points hWin) (points hWin) := fun y hy => by
    have := hF.mapsTo hy; rw [hE] at this; exact this.1
  refine ⟨φ', fun β hβ T => ?_, fun u => ?_, fun h => ?_, ?_⟩
  · exact hp.apply (U := hWin) (hd.mono hV) (hb.injOn.mono hV) (fun z hz => hb.mapsTo (hV hz)) hβ T
  · exact hp.integral (U := hWin) (hd.mono hV) (hb.injOn.mono hV) (fun z hz => hb.mapsTo (hV hz)) u
  · have hc : ContinuousOn (fun z => -chi K * -x.argDeriv t (Fi x t z)) (points hWin) :=
      continuousOn_const.mul (((arg_cont hx t).comp hFd.continuousOn hF.mapsTo).neg)
    rw [hi.apply hFd hF.injOn hFm hc h]
    congr 1
    have h1 := hp.integral (U := hWin) (hd.mono hV) (hb.injOn.mono hV) (fun z hz => hb.mapsTo (hV hz)) (fun y => -chi K * -x.argDeriv t (Fi x t y))
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show -chi K * -x.argDeriv t (Fi x t (Gf x t z)) * φ z = chi K * (x.argDeriv t z * φ z)
    by_cases hz : z ∈ tsupport φ
    · rw [Fi_Gf hx (by rw [← hE]; exact hV (hφ hz))]; ring
    · rw [image_eq_zero_of_notMem_tsupport hz]; ring
  · have h1 := N24_3Fin.green_push (U := hWin) (V := win (x.exterior t)) (g := Gf x t) (by rw [hO]; exact hd) (by rw [hO]; exact hb)
      (K := ∅) (K' := ∅) isClosed_empty isClosed_empty (fun _ _ => Iff.rfl) (φ₁ := rs φ (by rw [hO]; exact hφ.trans hV))
      (φ₂ := rs φ (by rw [hO]; exact hφ.trans hV)) hp' hp'
    rw [sdiff_empty, sdiff_empty] at h1
    refine h1.trans ?_
    show greenCov (points (win (x.exterior t))) φ φ = _
    rw [hO]

/-- The characters of the law of a word. -/
theorem steps_char {b : Steps} (hb : b.valid) (φ : HTest) (c : ℝ) :
    ∫ T, cis (-T φ - c) ∂b.law = charGaussian (-(∫ z, b.mean z * φ z) - c) (greenCov H φ φ) := by
  have hm := N25_6Fin.mean_spec hb
  have hG : GFF b.law id b.mean := N25_2.gff_gffLaw N4_1.hWin_adm' (N37_3Cy.locInt_harmH hm.1)
  have h1 := N26_1Fin.gff_char N4_1.hWin_adm' hG (-φ)
  have e1 : ∀ T : HField, cis (-T φ - c) = cis (T (-φ)) * cis (-c) := fun T => by
    rw [← N42_1Fin.cis_add, map_neg]; rfl
  have e2 : ∫ z, b.mean z * (-φ) z = -∫ z, b.mean z * φ z := by
    rw [← integral_neg]; congr 1; funext z; show _ * -φ z = _; ring
  have e3 : greenCov H (-φ : HTest) (-φ : HTest) = greenCov H φ φ := IGBlueprint.Lib.N21_2Fin.greenCov_neg _ _
  simp only [e1]
  rw [integral_mul_const, show ∫ T : HField, cis (T (-φ)) ∂b.law = _ from h1, e2, N27_3K1.charG_eq, N27_3K1.charG_eq (_ - c), sub_eq_add_neg _ c,
    N42_1Fin.cis_add]
  rw [show greenCov (points hWin) (-φ : HTest) (-φ : HTest) = greenCov H φ φ from e3]
  ring

end IGBlueprint.Lib.N48_3Fin
