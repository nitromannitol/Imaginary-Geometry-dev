import IGBlueprint.Lib.N24_4ScalePair
import IGBlueprint.Lib.N24_4Green

/-! For each transient sample the covariance of two annular tests tends
to zero, with the cut sent to infinity first and then the dilation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open InteractingSLE.FlowDilate

theorem scale_green {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    {f g : ℂ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (h0 : 0 ∉ tsupport f)
    (hg : Continuous g) (hl : HasCompactSupport g) (h0' : 0 ∉ tsupport g)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m : ℕ in atTop, |zeroGFFTestCov (e.outside m) f
      (fun z => (r n)⁻¹ ^ 2 * g (aff (r n)⁻¹ 0 z))| < ε := by
  have hn : 0 ∉ tsupport (-f) := by simpa only [tsupport,Function.support_neg] using h0
  have hn' : 0 ∉ tsupport (-g) := by simpa only [tsupport,Function.support_neg] using h0'
  have hd : 0 < ε / 4 := by positivity
  filter_upwards [scale_pair he ht hf hk h0 hg hl h0' hr hlim hd,
    scale_pair he ht hf hk h0 hg.neg hl.neg hn' hr hlim hd,
    scale_pair he ht hf.neg hk.neg hn hg hl h0' hr hlim hd,
    scale_pair he ht hf.neg hk.neg hn hg.neg hl.neg hn' hr hlim hd] with n h₁ h₂ h₃ h₄
  filter_upwards [h₁,h₂,h₃,h₄] with m hpp hpn hnp hnn
  let v := fun z => (r n)⁻¹ ^ 2 * g (aff (r n)⁻¹ 0 z)
  have hv : (fun z => (r n)⁻¹ ^ 2 * (-g) (aff (r n)⁻¹ 0 z)) = -v := by
    funext z
    simp [v]
  rw [hv] at hpn hnn
  have bound {a b c d : ℝ} (ha : |a| < ε / 4) (hb : |b| < ε / 4)
      (hc : |c| < ε / 4) (hd : |d| < ε / 4) : |a-b-c+d| < ε := by
    rw [abs_lt] at ha hb hc hd ⊢
    constructor <;> linarith
  exact bound hpp hpn hnp hnn

theorem green_push_late {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    {φ ψ : PlaneTest} (hφ : 0 ∉ tsupport (φ : ℂ → ℝ)) (hψ : 0 ∉ tsupport (ψ : ℂ → ℝ))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    (hp : ∀ n, (Real.exp (d n) : ℂ) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m : ℕ in atTop,
      |greenCov (e.outside m) φ (N24_5.push (hp n) ψ)| < ε := by
  simp_rw [push_aff,Real.exp_neg]
  exact scale_green he ht φ.continuous φ.hasCompactSupport hφ ψ.continuous
    ψ.hasCompactSupport hψ (fun n => Real.exp_pos (d n)) (Real.tendsto_exp_atTop.comp hd) hε

end IGBlueprint.Lib.N24_4
