import IGBlueprint.Lib.N3_2Free
import IGBlueprint.Lib.N3_2Slit

/-! The positive shore is the seam of the two copies of the half-plane.
Reflection identifies the normalized chart with a slit-plane self-map. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N3_2
open IGBlueprint QuantumZipper.CA

variable {c : Curve} {p : Pocket} (hp : N9_8.ispec c 1 p)

include hp in
theorem positive_side : p.side = .right :=
  N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by norm_num [Side.sign])

include hp in
theorem real_positive {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, 0 < y ∧ p.chart (realPt x) = realPt y := by
  have h : x ∈ p.side.ray := by rw [positive_side hp];simpa [Side.ray,Side.sign]
  obtain ⟨y,hy,he⟩ := hp.1.2.2.2.2.2.1 ⟨realPt x,⟨x,h,rfl⟩,rfl⟩
  rw [positive_side hp] at hy
  exact ⟨y,by simpa [Side.ray,Side.sign] using hy,he.symm⟩

include hp in
theorem upper_positive {z : ℂ} (hz : 0 < z.im) :
    0 < (localCoord p.chart z).im ∧ p.chart (pt z) = pt (localCoord p.chart z) := by
  have h := (N6_6Region.dom_in hp.1
    (hp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo (N6_6.pt_mem_half hz))).1
  have e := N17_2Chart.chart_pt (fun a =>
    N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp.1 a).1) hp.1.2.2.2.2.1 hz
  rw [e] at h
  exact ⟨N6_6.mem_of_pt_mem_half h,e⟩

include hp in
theorem upper_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (localCoord p.chart) z :=
  hp.1.2.2.2.2.1.1.1.1.2.2.2.2 z (N6_6.pt_mem_half hz)
    (by rw [(upper_positive hp hz).2];exact OnePoint.coe_ne_infty _)

include hp in
theorem reflect_mem : MapsTo (schwarzReflect (localCoord p.chart))
    Complex.slitPlane Complex.slitPlane := by
  intro z hz
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  unfold schwarzReflect
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [if_neg h.not_ge]
    have hm := (upper_positive hp (z := conj z) (by simpa using h)).1
    exact Or.inr (by rw [Complex.conj_im];exact (neg_lt_zero.2 hm).ne)
  · have hx := hz.resolve_right (not_ne_iff.2 h)
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)
    obtain ⟨y,hy,he⟩ := real_positive hp hx
    rw [if_pos h.ge,e]
    left
    change 0 < (value (p.chart (realPt z.re))).re
    rw [he]
    exact hy
  · rw [if_pos h.le]
    exact Or.inr (upper_positive hp h).1.ne'

include hp in
theorem reflect_diff (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (schwarzReflect (localCoord p.chart)) z := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h₁ := (upper_diff hp (z := conj z) (by simpa using h)).conj_conj
    rw [Complex.conj_conj] at h₁
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (show z ∈ {w : ℂ | w.im < 0} from h)] with w hw
    simp [schwarzReflect,not_le.mpr (show w.im < 0 from hw)]
  · have hx := (Complex.mem_slitPlane_iff.1 hz).resolve_right (not_ne_iff.2 h)
    have hx' : z.re ∈ p.side.ray := by rw [positive_side hp];simpa [Side.ray,Side.sign]
    have h₁ := (N6_6.base_conformal hp.1 hx').differentiableOn_schwarzReflect
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)
    exact h₁.differentiableAt (isOpen_ball.mem_nhds (by
      simpa [mem_ball,dist_eq_norm,show z - (z.re : ℂ) = 0 from sub_eq_zero.2 e] using
        (abs_pos.mpr hx.ne')))
  · refine (upper_diff hp h).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show z ∈ {w : ℂ | 0 < w.im} from h)] with w hw
    simp [schwarzReflect,le_of_lt (show 0 < w.im from hw)]

include hp in
theorem reflect_one : schwarzReflect (localCoord p.chart) 1 = 1 := by
  have he := hp.2.2.1
  rw [positive_side hp] at he
  have he' : p.chart (pt 1) = pt 1 := by simpa [Side.sign,realPt] using he
  simp only [schwarzReflect,Complex.one_im,le_refl,if_true,localCoord,Function.comp_apply,he']
  rfl

include hp in
theorem disk_self : N3_1.SelfProp (padChart (schwarzReflect (localCoord p.chart))) := by
  refine padChart_self (reflect_diff hp) (reflect_mem hp) (reflect_one hp) ?_
  have hr := N6_6.base_conformal hp.1 (u := 1) (by
    rw [positive_side hp];norm_num [Side.ray,Side.sign])
  have hd := hr.deriv_schwarzReflect_pos (y := 1) (mem_ball_self (by norm_num))
  rw [Complex.ofReal_one] at hd
  exact ⟨_,hd.2,Complex.ext (by simp) (by simpa using hd.1)⟩

end IGBlueprint.Lib.N3_2
