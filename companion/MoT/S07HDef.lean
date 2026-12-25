import IGBlueprint.Lib.N76_1FinRefl
import MoT.Anc7Def

/-!
# Words for the disk identity (text §7, Lemma 7.2, "the finite-duration identity", 7.8)

All times are reverse times `t` of the inward curve (`Anc7Def`).
* `revFlow a s t` is the map `g_{s,t}` of the current disk at the time `s` into the current disk at the time `t`.
* `pulledMean γ w a s t` is the mean `eq:kernelmean` at the time `t`, read in the frame of the time `s` with the term `Q log|g'|`.
* `pulledKer a s t` is the free kernel of the disk at the time `t`, read in the frame of the time `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint
open scoped NNReal Real

namespace MoT.S07H

/-- **The reverse flow `g_{s,t}`**, `s ≤ t`: the inverse radial map of the inward piece of the ray between the two cuts. It solves
`∂_t g = -g 𝒫(g/U_t)`, `g_{s,s} = id` (`S07H.revFlow_ode`, `S07H.revFlow_unique`), so it is a function of the driving point alone.
With `PlaneRay.generated` it is `Φ_t⁻¹ ∘ Φ_s`. -/
def revFlow (a : PlaneRay) (s t : ℝ) : ℂ → ℂ := (a.inward (-t)).inv (t - s).toNNReal

/-- The mean `m_t ∘ g_{s,t} + Q log|g_{s,t}'|`, with `r = w + 2`. -/
def pulledMean (γ w : ℝ) (a : PlaneRay) (s t : ℝ) (z : ℂ) : ℝ :=
  Anc6.Frame.disk.mean γ (w + 2) (Anc7.rayTip a t) (Anc7.rayForce a t) (revFlow a s t z) + corr γ (revFlow a s t) z

/-- The kernel `K_𝔻(g_{s,t}(z), g_{s,t}(z'))`. -/
def pulledKer (a : PlaneRay) (s t : ℝ) (z z' : ℂ) : ℝ := S03F1.kerD (revFlow a s t z) (revFlow a s t z')

/-- The tested mean `M_t(φ)`. -/
def meanAt (γ w : ℝ) (a : PlaneRay) (s t : ℝ) (φ : ℂ → ℝ) : ℝ := ∫ z, pulledMean γ w a s t z * φ z

/-- The tested variance `C_t(φ)`. -/
def varAt (a : PlaneRay) (s t : ℝ) (φ : ℂ → ℝ) : ℝ := S03F1.pair (pulledKer a s t) φ φ

end MoT.S07H
