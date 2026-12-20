import IGBlueprint.Lib.N21_3GapPhysical
import IGBlueprint.Lib.N21_3AngleReg

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real NNReal
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

def angleDen (θ ε : ℝ) : ℝ := Real.sqrt ((1-Real.cos θ+ε)*(1+Real.cos θ-ε))
def angleNoise (c θ ε : ℝ) : ℝ := (-Real.sin θ/c)/angleDen θ ε
def angleGen (c d b θ ε : ℝ) : ℝ :=
  (d/c*(1+Real.cos θ)+Real.cos θ/(2*c^2)+b/c*Real.sin θ)/angleDen θ ε+
    (1/2)*(ε-Real.cos θ)/(angleDen θ ε)^3*(-Real.sin θ/c)^2

theorem angleDen_zero (θ : ℝ) : angleDen θ 0=|Real.sin θ| := by
  unfold angleDen
  rw [add_zero,sub_zero,show (1-Real.cos θ)*(1+Real.cos θ)=Real.sin θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ],Real.sqrt_sq_eq_abs]

theorem angleNoise_limit {c θ ζ : ℝ} (hc : 0<c) (hs : Real.sin θ≠0) (hζ : Real.sin θ=ζ*|Real.sin θ|)
    {ε : ℕ→ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n=>angleNoise c θ (ε n)) atTop (𝓝 (-ζ/c)) := by
  have hcont : Continuous (angleDen θ) := by unfold angleDen;fun_prop
  have hden := hcont.continuousAt.tendsto.comp hε
  have hh := (tendsto_const_nhds (x:= -Real.sin θ/c)).div hden (by rw [angleDen_zero];exact abs_ne_zero.2 hs)
  have he : (-Real.sin θ/c)/angleDen θ 0= -ζ/c := by
    rw [angleDen_zero]
    have hz : Real.sin θ/|Real.sin θ|=ζ := (div_eq_iff (abs_ne_zero.2 hs)).2 hζ
    calc (-Real.sin θ/c)/|Real.sin θ|= -(Real.sin θ/|Real.sin θ|)/c := by ring
      _ = _ := by rw [hz]
  rw [he] at hh
  exact hh.congr (fun n=>rfl)

theorem angleGen_limit {c d b θ ζ : ℝ} (hc : 0<c) (hs : Real.sin θ≠0)
    (hζ : Real.sin θ=ζ*|Real.sin θ|) (hζsq : ζ^2=1) (hhalf : Real.sin (θ/2)≠0)
    {ε : ℕ→ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n=>angleGen c d b θ (ε n)) atTop (𝓝 (ζ*(d/c*Real.cot (θ/2)+b/c))) := by
  have hcont : ContinuousAt (angleGen c d b θ) 0 := by
    unfold angleGen
    have hden : Continuous (angleDen θ) := by unfold angleDen;fun_prop
    have hz : angleDen θ 0≠0 := by rw [angleDen_zero];exact abs_ne_zero.2 hs
    exact (continuousAt_const.div hden.continuousAt hz).add
      (((continuousAt_const.mul (continuous_id.sub continuous_const).continuousAt).div
          (hden.continuousAt.pow 3) (pow_ne_zero _ hz)).mul continuousAt_const)
  have hh := hcont.tendsto.comp hε
  have he : angleGen c d b θ 0=ζ*(d/c*Real.cot (θ/2)+b/c) := by
    unfold angleGen
    rw [angleDen_zero,zero_sub]
    have hsc := sin_mul_cot_half hhalf
    rw [div_pow,neg_sq,← sq_abs (Real.sin θ)]
    have he : (d/c*(1+Real.cos θ)+Real.cos θ/(2*c^2)+b/c*Real.sin θ)/|Real.sin θ|+
        (1/2)*(-Real.cos θ)/|Real.sin θ|^3*(|Real.sin θ|^2/c^2)=
        (d/c*(1+Real.cos θ)+b/c*Real.sin θ)/|Real.sin θ| := by
      field_simp [hc.ne',abs_ne_zero.2 hs]
      ring
    rw [he,← hsc]
    have hz : Real.sin θ/|Real.sin θ|=ζ := (div_eq_iff (abs_ne_zero.2 hs)).2 hζ
    calc _ = (Real.sin θ/|Real.sin θ|)*(d/c*Real.cot (θ/2)+b/c) := by ring
      _ = _ := by rw [hz]
  rw [he] at hh
  exact hh.congr (fun n=>rfl)

end IGBlueprint.Lib.N21_3
