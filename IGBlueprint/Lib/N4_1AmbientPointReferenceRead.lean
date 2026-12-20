import IGBlueprint.Lib.N4_1AmbientReferenceActiveDilation
import IGBlueprint.Lib.N4_1AmbientReferenceActiveRead
import IGBlueprint.Lib.N4_1AmbientPointTargetRead

/-! The actual corrected point target on successful observation is
read from the common normalized reference driver and the original
active mean. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Adapt N2_2Integrand N61_1 Sec7.Dilation
variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {q : ℝ} {w v : Word} {X X' : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {σ S : Ω → ℝ≥0} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} {Z : Ω → Y} {E : Set Ω}

set_option maxHeartbeats 1000000 in
theorem ambient_point_reference_read {c : ℝ≥0} (hc : c≠0)
    (hW : ∀ ω, Continuous (X ω).W)
    (hE : Evolves q v P F (Stage.toDrive ∘ X') B)
    (hg : ∀ ω, (X' ω).toDrive.frozen v)
    (hS : ∀ ω, 0<S ω ∧ (S ω:ℝ≥0∞)≤(X' ω).life)
    (hread : ∀ᵐ ω ∂P, ω∈E →
      R (Z ω)=(((S ω/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c (X' ω)).W (min t (S ω/c))))
    {J : Set ℂ} {ψ : ℂ → ℂ} (hJH : J⊆H) (hψH : MapsTo ψ J H) (a₀ : ℂ → ℝ) :
    ∀ᵐ ω ∂P, ω∈E → ∀ z∈J,
      ambientPointTarget q w v (drvW X) (drvW X') (drvL w X) (drvR w X)
        (drvL v X') (drvR v X') σ S J ψ a₀ (ω,z) =
      if z∉fwdHull (Ito.rpath (X ω).W) (σ ω) then
        ambientReferenceActiveMean q (wdil (√(c:ℝ))⁻¹ v) R (Z ω) (ψ z/(√(c:ℝ):ℂ))-
        ambientActiveMean q w (drvW X) (drvL w X) (drvR w X) σ ω z-chi q*a₀ z
      else 0 := by
  let Y' (ω : Ω) := sdil c (X' ω)
  let v' := wdil (√(c:ℝ))⁻¹ v
  let S' (ω : Ω) := S ω/c
  have hE' : Evolves q v' P (dilFiltration c F) (Stage.toDrive ∘ Y') (dilProc c B) := evolves_sdil hc hE
  have hg' (ω : Ω) : (Y' ω).toDrive.frozen v' := frozen_sdil hc (hg ω)
  have hcpos : 0<c := pos_iff_ne_zero.2 hc
  have hSpos (ω : Ω) : 0<S' ω := div_pos (hS ω).1 hcpos
  have hSle (ω : Ω) : (S' ω:ℝ≥0∞)≤(Y' ω).life := by
    change ((S ω/c:ℝ≥0):ℝ≥0∞)≤(X' ω).life/(c:ℝ≥0∞)
    rw [ENNReal.coe_div hc]
    exact ENNReal.div_le_div_right (hS ω).2 _
  filter_upwards [hread,hE'.2.2.2.2.2] with ω hr hp hω z hz
  have hread' := ambient_reference_active_read (z:=ψ z/(√(c:ℝ):ℂ)) ω (Z ω) (hr hω) hp
    (hg' ω).1 (fun i => (hg' ω).2.1 .left i) (fun i => (hg' ω).2.1 .right i) (hSpos ω) (hSle ω)
  have hψ : ψ z/(√(c:ℝ):ℂ)∈H := by
    change 0<(ψ z/(√(c:ℝ):ℂ)).im
    rw [div_eq_mul_inv,←ofReal_inv,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add]
    exact mul_pos (show 0<(ψ z).im from hψH hz) (inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 hcpos)))
  have hScale := ambient_reference_active_dilation (X:=X') (σ:=S) (q:=q) (w:=v) hc ω (hg ω).1 (hψH hz)
  rw [ambient_point_target_read ω (hW ω) hz (hJH hz)]
  have hRef := (hScale.symm.trans (hread' hψ))
  by_cases h : z∈fwdHull (Ito.rpath (X ω).W) (σ ω)
  · have hh : ω∉{ω' | z∉fwdHull (Ito.rpath (drvW X · ω')) (σ ω')} := fun hn => hn h
    rw [indicator_of_notMem hh,if_neg (not_not_intro h)]
  · have hh : ω∈{ω' | z∉fwdHull (Ito.rpath (drvW X · ω')) (σ ω')} := h
    rw [indicator_of_mem hh,if_pos h]
    change ambientActiveMean q v (drvW X') (drvL v X') (drvR v X') S ω (ψ z)-_ -_= _
    rw [hRef]

end IGBlueprint.Lib.N4_1
