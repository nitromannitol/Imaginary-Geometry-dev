import IGBlueprint.Lib.N3_2ZhanTwoViewDensity
import InteractingSLE.Spec.ZhanGT4.DualWidth

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- Every actual corner factor is independent of the chosen
extension horizon of its frozen image chain. The declaration
includes the full Schwarzian integral, so the same density field
can be used on every member of the countable rectangle family. -/
theorem intermediate_corner_width {W : ℝ→ℝ} {A : Set ℂ} {φ : ℂ→ℂ}
    {T T' : ℝ} {a W' b W'' : ℝ→ℝ}
    (ha : OwnData W A φ T a W') (hb : OwnData W A φ T' b W'')
    {s : ℝ} (hs : s∈Icc (0:ℝ) (min T T')) (V : ℝ→ℝ) (ζ ζ₀ : ℝ) :
    intermediateCornerAt W W' a V φ ζ ζ₀ s=intermediateCornerAt W W'' b V φ ζ ζ₀ s := by
  have hext := OwnData.ownExt_congr ha hb hs
  have hfwd : fwdMap W' (a s)=fwdMap W'' (b s) := by
    funext z
    rw [←OwnData.eqOn_clock ha hb hs]
    exact Ito.fwdMap_congr_of_eqOn_of_le (OwnData.eqOn_imgDriver ha hb hs) le_rfl
  have himg (c : ℝ) : frzImg W' a c s=frzImg W'' b c s := by
    unfold frzImg
    rw [hfwd,OwnData.W'_clock_eq ha hb hs]
  have himgD (c : ℝ) : frzImgD W' a c s=frzImgD W'' b c s := by
    unfold frzImgD
    rw [hfwd]
  have hlog : frzLogF W W' a φ s=frzLogF W W'' b φ s := by
    unfold frzLogF
    refine intervalIntegral.integral_congr fun u hu=>?_ 
    rw [uIcc_of_le hs.1] at hu
    unfold frzRate frzA
    rw [OwnData.ownExt_congr ha hb ⟨hu.1,hu.2.trans hs.2⟩]
  unfold intermediateCornerAt frzA
  simp only [hext,himg,himgD,hlog]

/-- One canonical pointwise density, with deterministic unit axes.
The arbitrary image-chain selection is immaterial on the actual
protected positive rectangles by `intermediate_corner_width`. -/
def intermediateTwoTimeDensity (k ρ p : ℝ) (W₁ W₂ V₁ V₂ P₁ P₂ : ℝ→ℝ) (s t : ℝ) : ℝ :=
  if s≤0∨t≤0 then 1 else
    let a := (imgSelD W₁ W₂ s t).1
    let U := (imgSelD W₁ W₂ s t).2
    let d := intermediateCornerAt W₁ U a V₁ (frzChart W₂ t) (V₂ t) (W₂ t) s
    let r₁ := intermediateOneFactor k ρ |W₁ s-V₁ s| |W₁ s-P₁ s| |V₁ s-P₁ s|
      (deriv (fwdMap W₁ s) p).re
    let r₂ := intermediateOneFactor k ρ |W₂ t-V₂ t| |W₂ t-P₂ t| |V₂ t-P₂ t|
      (deriv (fwdMap W₂ t) 0).re
    cornerDensity k ρ p r₁ r₂ d

theorem intermediateTwoTimeDensity_axis₁ (k ρ p : ℝ) (W₁ W₂ V₁ V₂ P₁ P₂ : ℝ→ℝ) (t : ℝ) :
    intermediateTwoTimeDensity k ρ p W₁ W₂ V₁ V₂ P₁ P₂ 0 t=1 := by
  simp [intermediateTwoTimeDensity]

theorem intermediateTwoTimeDensity_axis₂ (k ρ p : ℝ) (W₁ W₂ V₁ V₂ P₁ P₂ : ℝ→ℝ) (s : ℝ) :
    intermediateTwoTimeDensity k ρ p W₁ W₂ V₁ V₂ P₁ P₂ s 0=1 := by
  simp [intermediateTwoTimeDensity]

end IGBlueprint.Lib.N3_2
