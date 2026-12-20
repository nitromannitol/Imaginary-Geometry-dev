import IGBlueprint.Lib.N21_1DiskLogFlow
import IGBlueprint.Lib.N21_1DiskMean
import IGBlueprint.Lib.N21_1PairCutWord

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew

/-- Cutting a word preserves its full signed total and insertion strength. -/
theorem cutWord_total (r : Radial) (a : CircleWord) (s : ℝ≥0) : (r.atCut a s).total=a.total := by
  unfold CircleWord.total
  rw [← Equiv.sum_comp (cutLabel r a s)]
  simp only [Function.comp_apply,cutLabel_ρ]

theorem cutWord_strength (r : Radial) (a : CircleWord) (s : ℝ≥0) (q : ℝ) :
    (r.atCut a s).strength q=a.strength q := by simp only [CircleWord.strength,cutWord_total]

/-- The normalized forward derivative logarithm and the inverse
logarithm cancel exactly on the original disk sheet. -/
theorem radial_logDeriv_inverse_cancel {r : Radial} (hc : Continuous r.W) (s : ℝ≥0) {z : ℂ} (hz : z∈D) :
    logDeriv (r.dom s) (r.g s) s (r.inv s z) = -logDeriv D (r.inv s) (-(s:ℝ)) z := by
  have hW := contW hc s
  obtain ⟨hl,hl0,hle⟩ := radialMap_logDeriv_spec hW
  obtain ⟨hd,hd0,hde⟩ := radialInv_logDeriv_spec hW
  have hi := RadGen.invOn_radial hW
  have hbij := RadGen.bijOn_radialInv hW
  let l := logDeriv (r.dom s) (r.g s) s
  let d := logDeriv D (r.inv s) (-(s:ℝ))
  have h₁ : ContinuousOn (l ∘ r.inv s) D := hl.continuousOn.comp (radialInv_differentiableOn hW).continuousOn hbij.mapsTo
  have h₂ : ContinuousOn (fun z => -d z) D := hd.continuousOn.neg
  have he (x : ℂ) (hx : x∈D) : Complex.exp ((l ∘ r.inv s) x)=Complex.exp (-d x) := by
    rw [Function.comp_apply,show Complex.exp (l (r.inv s x))=deriv (r.g s) (r.inv s x) from hle _ (hbij.mapsTo hx),
      Complex.exp_neg,show Complex.exp (d x)=deriv (r.inv s) x from hde _ hx]
    change deriv (radialMap r.W s) (radialInv r.W s x) = (deriv (radialInv r.W s) x)⁻¹
    rw [(radialMap_deriv_inverse hW (hbij.mapsTo hx)).deriv]
    change (deriv (r.inv s) (r.g s (r.inv s x)))⁻¹=(deriv (r.inv s) x)⁻¹
    rw [show r.g s (r.inv s x)=x from hi.1 hx]
  have h0 : (l ∘ r.inv s) 0= -d 0 := by
    rw [Function.comp_apply,show r.inv s 0=0 from radialInv_zero hW,show l 0=((s:ℝ):ℂ) from hl0,
      show d 0=Complex.ofReal (-(s:ℝ)) from hd0,Complex.ofReal_neg,neg_neg]
  exact eq_of_exp_eq_on_D h₁ h₂ he h0 z hz

/-- The normalized quotient logarithms also cancel, including the
base-point limit at zero. -/
theorem radial_logRatio_inverse_cancel {r : Radial} (hc : Continuous r.W) (s : ℝ≥0) {z : ℂ} (hz : z∈D) :
    logRatio (r.dom s) (r.g s) s (r.inv s z) = -logRatio D (r.inv s) (-(s:ℝ)) z := by
  have hW := contW hc s
  obtain ⟨hl,hl0,hle⟩ := radialMap_logRatio_spec hW
  obtain ⟨hd,hd0,hde⟩ := logRatio_radialInv hW
  have hi := RadGen.invOn_radial hW
  have hbij := RadGen.bijOn_radialInv hW
  let l := logRatio (r.dom s) (r.g s) s
  let d := logRatio D (r.inv s) (-(s:ℝ))
  have h₁ : ContinuousOn (l ∘ r.inv s) D := hl.continuousOn.comp (radialInv_differentiableOn hW).continuousOn hbij.mapsTo
  have h₂ : ContinuousOn (fun z => -d z) D := hd.continuousOn.neg
  have h0 : (l ∘ r.inv s) 0= -d 0 := by
    rw [Function.comp_apply,show r.inv s 0=0 from radialInv_zero hW,show l 0=((s:ℝ):ℂ) from hl0,
      show d 0=Complex.ofReal (-(s:ℝ)) from hd0,Complex.ofReal_neg,neg_neg]
  have he (x : ℂ) (hx : x∈D) : Complex.exp ((l ∘ r.inv s) x)=Complex.exp (-d x) := by
    by_cases hx0 : x=0
    · subst x;rw [h0]
    have hinv0 : r.inv s x≠0 := by
      intro hh
      apply hx0
      rw [← show r.g s (r.inv s x)=x from hi.1 hx,hh]
      exact RadGen.radialMap_zero hW
    rw [Function.comp_apply,show Complex.exp (l (r.inv s x))=
      (if r.inv s x=0 then deriv (r.g s) 0 else r.g s (r.inv s x)/r.inv s x) from hle _ (hbij.mapsTo hx),
      Complex.exp_neg,show Complex.exp (d x)=(if x=0 then deriv (r.inv s) 0 else r.inv s x/x) from hde _ hx,
      if_neg hx0,if_neg hinv0,show r.g s (r.inv s x)=x from hi.1 hx,inv_div]
  exact eq_of_exp_eq_on_D h₁ h₂ he h0 z hz

/-- Recharting the actual survivor mean with the frozen logarithmic
insertion exactly restores the harmonic mean of the cut word. -/
theorem radial_rechart_mean {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b C : ℝ)
    (s : ℝ≥0) {z : ℂ} (hz : z∈D) :
    r.survivorMean a q b C s (r.inv s z)+
      a.strength q*(logRatio D (r.inv s) (-(s:ℝ)) z).im-
      chi q*(logDeriv D (r.inv s) (-(s:ℝ)) z).im+
      b*(logRatio D (r.inv s) (-(s:ℝ)) z).re = (r.atCut a s).harmonic q C z := by
  have he : r.g s (r.inv s z)=z := (RadGen.invOn_radial (contW hc s)).1 hz
  unfold Radial.survivorMean
  rw [he,radial_logRatio_inverse_cancel hc s hz,radial_logDeriv_inverse_cancel hc s hz]
  simp only [Complex.neg_im,Complex.neg_re]
  ring

end IGBlueprint.Lib.N21_1Pair
