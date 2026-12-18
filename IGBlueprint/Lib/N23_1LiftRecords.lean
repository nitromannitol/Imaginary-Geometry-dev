import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.N23_1RadialContact
import IGBlueprint.Lib.N21_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib SW

/-- Cotangent reads the reverse order of angles within a single
open half turn. -/
theorem cot_lt_cot_iff_of_pos {a b : ℝ} (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) :
    Real.cot a < Real.cot b ↔ b < a := by
  have hlt (x y : ℝ) (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) (hxy : x < y) : Real.cot y < Real.cot x := by
    have hsx := Real.sin_pos_of_mem_Ioo hx
    have hsy := Real.sin_pos_of_mem_Ioo hy
    have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hxy) (by linarith [hx.1,hy.2] : y-x < π)
    have h := ChartPath.cot_sub_cot hsx.ne' hsy.ne'
    linarith [div_pos hs (mul_pos hsx hsy)]
  refine ⟨?_,hlt b a hb ha⟩
  intro h
  by_contra! hn
  rcases hn.lt_or_eq with hlt' | he
  · exact (not_lt_of_ge (hlt a b ha hb hlt').le) h
  · exact (lt_irrefl _ (he ▸ h))

/-- The normalized cover tip has nonnegative imaginary part. -/
theorem radialCoverTip_im_nonneg {W : Angle} {t : ℝ≥0} (hW : Continuous W) (hg : diskGenerated W t) :
    0 ≤ (radialCoverTip W t).im :=
  (radialCoverInv_spec hW hg).2.2.1 (show 0 ≤ (W t : ℂ).im by simp)

/-- A real lifted contact is an actual circle contact, with angle equal
to the real coordinate on the normalized lift. -/
theorem radialTip_eq_cis_of_cover_real {W : Angle} {t : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W t) (ht : (radialCoverTip W t).im = 0) :
    radialTip W t = cis (radialCoverTip W t).re := by
  have he : radialCoverTip W t = ((radialCoverTip W t).re : ℂ) :=
    Complex.ext (by simp) (by simpa using ht)
  rw [←radialCoverTip_exp hW hg,he,cis,mul_comm,Complex.ofReal_re]

/-- The strict one-force record geometry in real coordinates of the
normalized short logarithmic cover. The force read on each side is
its actual initial lift in that direction from the driver. -/
theorem radialCoverTip_contact_order {W : Angle} {T : ℝ≥0} {pole y g : ℝ} {k : ℤ}
    (hW : Continuous W) (hgeom : RadialWindowGeometry W pole y g T)
    (hy : y ∈ Icc (π/2) (3*π/2)) (hpole : pole = W 0+y+2*π*k)
    (hgap : g ∈ Icc 0 (2*π))
    (hsmall : ∀ t ≤ T, |(radialCoverTip W t).re-W 0| < π/4) :
    InjOn (radialCoverTip W) (Iic T) ∧
    ∃ s : Side, ∀ t : ℝ≥0, 0 < t → t ≤ T → (radialCoverTip W t).im = 0 →
      s.sign*(s.select (W 0+g-2*π) (W 0+g)) < s.sign*(radialCoverTip W t).re ∧
      ∀ v < t, (radialCoverTip W v).im = 0 → s.sign*(radialCoverTip W v).re < s.sign*(radialCoverTip W t).re := by
  obtain ⟨hg,hinj,-,s,hs,hrec⟩ := hgeom
  have hgen (r : ℝ≥0) (hr : r ≤ T) : diskGenerated W r := hg r (NNReal.coe_le_coe.2 hr)
  let α : ℝ≥0 → ℝ := fun t => (W 0+y-(radialCoverTip W t).re)/2
  have hα (t : ℝ≥0) (ht : t ≤ T) : α t ∈ Ioo 0 π := by
    obtain ⟨h1,h2⟩ := abs_lt.1 (hsmall t ht)
    dsimp [α]
    constructor <;> linarith [hy.1,hy.2,Real.pi_pos]
  have hcisPole : cis pole = cis (W 0+y) := by
    calc cis pole = cis (pole-2*π*k) := (N21_1.cis_sub_int pole k).symm
      _ = cis (W 0+y) := by rw [hpole]; congr 1; ring
  have hread (t : ℝ≥0) (ht : t ≤ T) (hreal : (radialCoverTip W t).im = 0) :
      (cay (cis pole) (radialTip W t)).re = Real.cot (α t) := by
    rw [hcisPole,radialTip_eq_cis_of_cover_real hW (hgen t ht) hreal,
      cay_cis (Real.sin_pos_of_mem_Ioo (hα t ht)).ne',Complex.ofReal_re]
  have hcircle (t : ℝ≥0) (ht : t ≤ T) (hreal : (radialCoverTip W t).im = 0) : radialTip W t ∈ circle := by
    rw [radialTip_eq_cis_of_cover_real hW (hgen t ht) hreal]
    exact mem_sphere_zero_iff_norm.2 (norm_cis _)
  refine ⟨?_,s,?_⟩
  · intro r hr t ht he
    exact hinj (NNReal.coe_le_coe.2 hr) (NNReal.coe_le_coe.2 ht) (by
      rw [←radialCoverTip_exp hW (hgen r hr),←radialCoverTip_exp hW (hgen t ht),he])
  intro t ht0 ht hreal
  obtain ⟨hf,hprior⟩ := hrec t ht0 (NNReal.coe_le_coe.2 ht) (hcircle t ht hreal)
  rw [hread t ht hreal] at hf
  constructor
  · cases s with
    | right =>
      change 0 < 1*Real.sin ((y-g)/2) at hs
      have hforce : (y-g)/2 ∈ Ioo 0 π := by
        refine ⟨?_,by linarith [hy.2,hgap.1,Real.pi_pos]⟩
        by_contra! hn
        have hh := Real.sin_nonpos_of_nonpos_of_neg_pi_le hn (by linarith [hy.1,hgap.2,Real.pi_pos])
        linarith
      change 1*Real.cot ((y-g)/2) < 1*Real.cot (α t) at hf
      have h := (cot_lt_cot_iff_of_pos hforce (hα t ht)).1 (by linarith)
      change 1*(W 0+g) < 1*(radialCoverTip W t).re
      dsimp [α] at h
      linarith
    | left =>
      change 0 < (-1)*Real.sin ((y-g)/2) at hs
      have hforce : (y-g)/2+π ∈ Ioo 0 π := by
        refine ⟨by linarith [hy.1,hgap.2,Real.pi_pos],?_⟩
        by_contra! hn
        have hh := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ (y-g)/2)
          (by linarith [hy.2,hgap.1,Real.pi_pos])
        linarith
      have hc : Real.cot ((y-g)/2+π) = Real.cot ((y-g)/2) := by
        rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin,Real.cos_add_pi,Real.sin_add_pi,neg_div_neg_eq]
      change (-1)*Real.cot ((y-g)/2) < (-1)*Real.cot (α t) at hf
      rw [←hc] at hf
      have h := (cot_lt_cot_iff_of_pos (hα t ht) hforce).1 (by linarith)
      change (-1)*(W 0+g-2*π) < (-1)*(radialCoverTip W t).re
      dsimp [α] at h
      linarith
  · intro v hv hvr
    have hvT := hv.le.trans ht
    have h := hprior v hv (hcircle v hvT hvr)
    rw [hread v hvT hvr,hread t ht hreal] at h
    cases s with
    | right =>
      change 1*Real.cot (α v) < 1*Real.cot (α t) at h
      have hh := (cot_lt_cot_iff_of_pos (hα v hvT) (hα t ht)).1 (by linarith)
      dsimp [α] at hh
      change 1*(radialCoverTip W v).re < 1*(radialCoverTip W t).re
      linarith
    | left =>
      change (-1)*Real.cot (α v) < (-1)*Real.cot (α t) at h
      have hh := (cot_lt_cot_iff_of_pos (hα t ht) (hα v hvT)).1 (by linarith)
      dsimp [α] at hh
      change (-1)*(radialCoverTip W v).re < (-1)*(radialCoverTip W t).re
      linarith

end IGBlueprint.Lib.N23_1
