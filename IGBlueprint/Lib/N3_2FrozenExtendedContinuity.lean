import IGBlueprint.Lib.N3_2ProtectedDensityBounds
import InteractingSLE.Spec.ZhanGT4.DualSeedRemoteRegularity

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The actual corner data in a fixed frozen chart are continuous
through the own seed's entrance. The second seed's slope is read
from its positive fixed gap, and thus has the same continuity
without any hypothesis on a two-time family of inverse charts. -/
theorem frozen_extended_corner_continuous {W U a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ}
    {T ζ ζ₀ : ℝ} {V : ℝ→ℝ}
    (h : OwnData W K φ T a U) (hV : ContinuousOn V (Icc 0 T))
    {r : ℝ} (hr : 0<r)
    (hclearW : ∀ x∈Icc 0 T,Disjoint (ball (W x:ℂ) r) ((fun z=>fwdMap W x z+W x) '' K))
    (hclearV : ∀ x∈Icc 0 T,Disjoint (ball (V x:ℂ) r) ((fun z=>fwdMap W x z+W x) '' K))
    {v v₀ : ℝ→ℂ} (hv : IsForwardSol U (ζ:ℂ) (a T) v)
    (hv₀ : IsForwardSol U (ζ₀:ℂ) (a T) v₀) (hζ : ζ<ζ₀)
    {k ρ p : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {r₁ : ℝ→ℝ} {r₂ : ℝ} (hr₁ : ContinuousOn r₁ (Icc 0 T))
    (hpos : ∀ x∈Icc 0 T,
      let d := intermediateCornerAt W U a V φ ζ ζ₀ x
      d.A≤d.B ∧ d.B<d.C ∧ d.C<d.O ∧
      0<d.A1 ∧ 0<d.B1 ∧ 0<d.C1 ∧ 0<d.O1 ∧
      0<dslope (fun z : ℝ=>(ownExt W U a φ x z).re) (W x) (V x)) :
    let d (x : ℝ) := intermediateCornerAt W U a V φ ζ ζ₀ x
    let L₁ (x : ℝ) := dslope (fun z : ℝ=>(ownExt W U a φ x z).re) (W x) (V x)
    let L₂ (x : ℝ) := ((d x).O-(d x).C)/(ζ₀-ζ)
    ContinuousOn (fun x=>cornerDensityExt k ρ p (r₁ x) r₂ (L₁ x) (L₂ x) (d x)) (Icc 0 T) := by
  intro d L₁ L₂
  have hA : ContinuousOn (fun x=>(d x).A) (Icc 0 T) := h.continuousOn_frzA 0
  have hA1 : ContinuousOn (fun x=>(d x).A1) (Icc 0 T) := h.continuousOn_frzA 1
  have hB : ContinuousOn (fun x=>(d x).B) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn (h.continuousOn_iterDeriv_moving hr hV hclearV 0)
  have hB1 : ContinuousOn (fun x=>(d x).B1) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn (h.continuousOn_iterDeriv_moving hr hV hclearV 1)
  have hC : ContinuousOn (fun x=>(d x).C) (Icc 0 T) :=
    fun x hx=>(h.hasDerivWithinAt_frzImg hv hx).continuousWithinAt
  have hO : ContinuousOn (fun x=>(d x).O) (Icc 0 T) :=
    fun x hx=>(h.hasDerivWithinAt_frzImg hv₀ hx).continuousWithinAt
  have hC1 : ContinuousOn (fun x=>(d x).C1) (Icc 0 T) :=
    fun x hx=>(h.hasDerivWithinAt_frzImgD hv hx).continuousWithinAt
  have hO1 : ContinuousOn (fun x=>(d x).O1) (Icc 0 T) :=
    fun x hx=>(h.hasDerivWithinAt_frzImgD hv₀ hx).continuousWithinAt
  have hF : ContinuousOn (fun x=>(d x).logF) (Icc 0 T) :=
    fun x hx=>(h.hasDerivWithinAt_frzLogF hx).continuousWithinAt
  have hBC (x : ℝ) (hx : x∈Icc 0 T) : (d x).B-(d x).C≠0 :=
    sub_ne_zero.2 (hpos x hx).2.1.ne
  have hAO (x : ℝ) (hx : x∈Icc 0 T) : (d x).A-(d x).O≠0 :=
    sub_ne_zero.2 ((hpos x hx).1.trans_lt ((hpos x hx).2.1.trans (hpos x hx).2.2.1)).ne
  have hAC (x : ℝ) (hx : x∈Icc 0 T) : (d x).A-(d x).C≠0 :=
    sub_ne_zero.2 ((hpos x hx).1.trans_lt (hpos x hx).2.1).ne
  have hOB (x : ℝ) (hx : x∈Icc 0 T) : (d x).O-(d x).B≠0 :=
    sub_ne_zero.2 ((hpos x hx).2.1.trans (hpos x hx).2.2.1).ne'
  have hD : ContinuousOn (fun x=>(d x).det) (Icc 0 T) :=
    (hB1.mul hC1).div ((hB.sub hC).pow 2) (fun x hx=>pow_ne_zero _ (hBC x hx))
  have hN : ContinuousOn (fun x=>(d x).noise) (Icc 0 T) :=
    (hA1.mul hO1).div ((hA.sub hO).pow 2) (fun x hx=>pow_ne_zero _ (hAO x hx))
  have hR : ContinuousOn (fun x=>(d x).cross) (Icc 0 T) :=
    ((hA.sub hB).mul (hO.sub hC)).div ((hA.sub hC).mul (hO.sub hB))
      (fun x hx=>mul_ne_zero (hAC x hx) (hOB x hx))
  have hE : ContinuousOn (fun x=>|((d x).A-(d x).C)*((d x).O-(d x).B)|) (Icc 0 T) :=
    ((hA.sub hC).mul (hO.sub hB)).abs
  have hL₁ : ContinuousOn L₁ (Icc 0 T) :=
    h.continuousOn_dslope_moving hr h.cont.continuousOn hV hclearW hclearV
  have hL₂ : ContinuousOn L₂ (Icc 0 T) := (hO.sub hC).div_const _
  unfold cornerDensityExt
  apply intermediateDensityExt_continuousOn hk hk4 hρ hr₁ continuousOn_const hD hR hN
    (Real.continuous_exp.comp_continuousOn hF) hE hL₁ hL₂
  · intro x hx
    obtain ⟨-, -, -, hA,hB,hC,hO,-⟩ := hpos x hx
    unfold IntermediateCorner.det
    exact div_pos (mul_pos hB hC) (sq_pos_of_ne_zero (hBC x hx))
  · intro x hx
    obtain ⟨hAB,hBC,hCO,-⟩ := hpos x hx
    have hcross := intermediate_crossRatio_bounds hAB hBC hCO.le
    have he : (d x).cross=(((d x).B-(d x).A)*((d x).O-(d x).C))/
        (((d x).C-(d x).A)*((d x).O-(d x).B)) := by
      unfold IntermediateCorner.cross intermediateCross
      rw [show (d x).A-(d x).B= -((d x).B-(d x).A) by ring,
        show (d x).A-(d x).C= -((d x).C-(d x).A) by ring]
      ring
    exact he ▸ hcross
  · intro x hx
    obtain ⟨-, -, -, hA,hB,hC,hO,-⟩ := hpos x hx
    unfold IntermediateCorner.noise
    exact div_pos (mul_pos hA hO) (sq_pos_of_ne_zero (hAO x hx))
  · exact fun _ _=>Real.exp_pos _
  · exact fun x hx=>abs_pos.2 (mul_ne_zero (hAC x hx) (hOB x hx))
  · exact fun x hx=>(hpos x hx).2.2.2.2.2.2.2
  · intro x hx
    exact div_pos (sub_pos.2 (hpos x hx).2.2.1) (sub_pos.2 hζ)

end IGBlueprint.Lib.N3_2
