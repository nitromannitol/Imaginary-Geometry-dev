import IGBlueprint.Lib.N3_2ZhanFieldJets
import InteractingSLE.Spec.ZhanGT4.DualSeedChain
import InteractingSLE.Spec.ZhanGT4.ItoField

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N3_2

/-- Removing the integrated drift from the actual free driver shifts
all spatial jets, and adds exactly the first-order drift term to the
one-sided time derivative. This is the logarithmic Brownian generator
used in the field Itô formula. -/
theorem shifted_intermediate_log_jets {L Lx Lxx Lxxx Lt : ℝ→ℝ→ℝ}
    {d : ℝ→ℝ} {I : Set ℝ} {t x k l : ℝ}
    (hD : HasDerivWithinAt d l I t)
    (h₁ : HasDerivAt (L t) (Lx t (x+d t)) (x+d t))
    (h₂ : HasDerivAt (Lx t) (Lxx t (x+d t)) (x+d t))
    (h₃ : HasDerivAt (Lxx t) (Lxxx t (x+d t)) (x+d t))
    (hT : HasDerivWithinAt (fun s=>L s (x+d t)) (Lt t (x+d t)) I t)
    (hLocal : ∀ᶠ p in 𝓝[I] t×ˢ𝓝 (x+d t),
      HasDerivAt (L p.1) (Lx p.1 p.2) p.2)
    (hCont : Tendsto (fun p : ℝ×ℝ=>Lx p.1 p.2) (𝓝[I] t×ˢ𝓝 (x+d t))
      (𝓝 (Lx t (x+d t))))
    (hGen : Lt t (x+d t)+l*Lx t (x+d t)+k/2*(Lxx t (x+d t)+(Lx t (x+d t))^2)=0) :
    let f := fun s y=>L s (y+d s)
    let fx := fun s y=>Lx s (y+d s)
    let fxx := fun s y=>Lxx s (y+d s)
    let fxxx := fun s y=>Lxxx s (y+d s)
    let ft := fun s y=>Lt s (y+d s)+l*Lx s (y+d s)
    HasDerivAt (f t) (fx t x) x ∧
      HasDerivAt (fx t) (fxx t x) x ∧
      HasDerivAt (fxx t) (fxxx t x) x ∧
      HasDerivWithinAt (fun s=>f s x) (ft t x) I t ∧
      ft t x+k/2*(fxx t x+(fx t x)^2)=0 := by
  intro f fx fxx fxxx ft
  have hId := (hasDerivAt_id x).add_const (d t)
  have hmove := hasDerivWithinAt_comp_of_partial hT (hD.const_add x) hLocal hCont
  exact ⟨by simpa [f,fx,Function.comp_def] using h₁.comp x hId,
    by simpa [fx,fxx,Function.comp_def] using h₂.comp x hId,
    by simpa [fxx,fxxx,Function.comp_def] using h₃.comp x hId,
    by simpa [f,ft,mul_comm l] using hmove,hGen⟩

end IGBlueprint.Lib.N3_2
