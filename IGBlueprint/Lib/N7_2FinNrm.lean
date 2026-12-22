import IGBlueprint.Lib.N7_2FinDet

/-!
# Node 7.2: the side derivatives and side ratios of an avoided shore

`Nrm c s`: the incident pocket of `c` at the unit point of the shore `s` covers the whole shore, its
inverse chart `gS c s` is a positive increasing map of the shore. For every point `x` of the shore
the pocket `incident c x` is a dilation of that pocket, so `sideD c x` and `sideRatio c x y` are read
off `gS c s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_6P IGBlueprint.Lib.N6_6Pocket

/-- The inverse chart of a shore. -/
def gS (c : Curve) (s : Side) : ℝ → ℝ := (pk c s).realInv

/-- The shore pocket covers the shore. -/
structure Nrm (c : Curve) (s : Side) : Prop where
  spec : N9_8.ispec c s.sign (pk c s)
  inv : ∀ x ∈ s.ray, gS c s x ∈ s.ray ∧ (pk c s).chart (realPt (gS c s x)) = realPt x
  mono : ∀ x ∈ s.ray, ∀ y ∈ s.ray, |x| < |y| → |gS c s x| < |gS c s y|
  chart0 : (pk c s).chart (realPt 0) = realPt 0
  exit : (pk c s).chart pole = pole

theorem abs_ray {s : Side} {x : ℝ} (hx : x ∈ s.ray) : |x| = s.sign * x := by
  have h : 0 < s.sign * x := hx
  cases s <;> simp only [Side.sign] at h ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem ray_ne {s : Side} {x : ℝ} (hx : x ∈ s.ray) : x ≠ 0 := by
  rintro rfl; simp [Side.ray] at hx

theorem Shore.nrm {a : Stage} {s : Side} (h : Shore a s) : Nrm a.path s where
  spec := h.spec
  inv x hx := by
    obtain ⟨h1, h2⟩ := h.inv hx
    refine ⟨h1, ?_⟩
    have := (N4_5ZE.base_pt h.of (h.mem h1)).1
    rw [h2] at this
    exact this
  mono x hx y hy hxy := by
    obtain ⟨h1, h2⟩ := h.inv hx
    obtain ⟨h3, h4⟩ := h.inv hy
    have hm := h.mono
    rw [abs_ray hx, abs_ray hy] at hxy
    show |(pk a.path s).realInv x| < |(pk a.path s).realInv y|
    rw [abs_ray h1, abs_ray h3]
    cases s
    · have : y < x := by simp only [Side.sign] at hxy; linarith
      rw [← h2, ← h4, hm.lt_iff_lt h3 h1] at this
      simp only [Side.sign]; linarith
    · have : x < y := by simp only [Side.sign] at hxy; linarith
      rw [← h2, ← h4, hm.lt_iff_lt h1 h3] at this
      simp only [Side.sign]; linarith
  chart0 := h.chart_zero
  exit := h.exit

variable {c : Curve} {s : Side}

theorem Nrm.of (h : Nrm c s) : (pk c s).ofChord c := h.spec.1

theorem Nrm.zero (h : Nrm c s) : gS c s 0 = 0 := N6_6.realInv_of_chart h.of h.chart0

theorem Nrm.side (h : Nrm c s) : (pk c s).side = s :=
  N6_6.side_eq_of_sign (y := s.sign) (N6_6.ispec_sign h.spec) (Shore.sign_mem s)

theorem Nrm.hasDeriv (h : Nrm c s) {x : ℝ} (hx : x ∈ s.ray) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (gS c s) d x := by
  obtain ⟨h1, h2⟩ := h.inv x hx
  obtain ⟨d, hd, -, h3⟩ := N6_6.realDerivatives h.of (u := gS c s x) (by rw [h.side]; exact h1) h2
  exact ⟨d⁻¹, inv_pos.2 hd, h3⟩

theorem Nrm.der (h : Nrm c s) {x : ℝ} (hx : x ∈ s.ray) : 0 < deriv (gS c s) x := by
  obtain ⟨d, hd, h1⟩ := h.hasDeriv hx
  rwa [h1.deriv]

/-- A dilated pocket, normalized at `x`. -/
theorem exists_dil {p : Pocket} (hp : p.ofChord c) {t x : ℝ}
    (ht : 0 < p.side.sign * t) (hpt : p.chart (realPt t) = realPt x) :
    ∃ q, N9_8.ispec c x q ∧ EqOn q.chart (fun z => p.chart (dilation (p.side.sign * t) z))
      (closure half) := by
  set s := p.side with hsdef
  have hU : onSphere p.dom ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    exact N4_5.pt_mem_half (N9_8.dom_subset hp hz).1
  obtain ⟨h0, h01, h1, hcomp, hchart, hbase, hdisj, hbank, hsimp, -⟩ := hp
  have hr : 0 < s.sign * t := ht
  have hch := stripChart_cut (r := s.sign * t) hchart hr
  have hb : cut p.chart (s.sign * t) '' s.physicalRay = p.base := by
    rw [image_cut hr]; rfl
  have hreal : ∀ u ∈ s.ray, ∃ y : ℝ, cut p.chart (s.sign * t) (realPt u) = realPt y := by
    intro u hu
    have hm : cut p.chart (s.sign * t) (realPt u) ∈ p.base := hb ▸ mem_image_of_mem _ ⟨u, hu, rfl⟩
    obtain ⟨y, -, hy⟩ := hbase hm
    exact ⟨y, hy.symm⟩
  obtain ⟨a, ha, hlim⟩ := N4_5.exists_calibrated hch hU hreal
  have hn : cut p.chart (s.sign * t) (realPt s.sign) = realPt x := by
    rw [cut_eq (N9_8.realPt_mem_closure_half _), N61_1.dilation_realPt,
      show s.sign * t * s.sign = t by rw [mul_comm, ← mul_assoc, sign_mul_self, one_mul]]
    exact hpt
  have hsign : s.sign ∈ s.ray := Shore.sign_mem s
  classical
  refine ⟨⟨s, p.first, p.last, p.dom, cut p.chart (s.sign * t),
    fun z => if z ∈ IGBlueprint.H then a z else 0⟩,
    ⟨⟨h0, h01, h1, hcomp, hch, ?_, ?_, ?_, hsimp, ?_⟩, ?_, hn, fun z hz => cut_off hz,
    fun z hz => by simp [hz]⟩, fun z hz => cut_eq hz⟩
  · show cut p.chart (s.sign * t) '' s.physicalRay ⊆ s.physicalRay
    rw [hb]; exact hbase
  · show Disjoint (cut p.chart (s.sign * t) '' s.physicalRay) c.trace
    rw [hb]; exact hdisj
  · show cut p.chart (s.sign * t) '' s.opp.physicalRay = (c.part p.first p.last).openTrace
    rw [image_cut hr]
    exact hbank
  · refine ⟨⟨ha.1.congr fun z hz => by simp [hz], fun z hz => ?_⟩, fun y hy => (hlim y hy).congr' ?_⟩
    · show ArgOf (if z ∈ IGBlueprint.H then a z else 0) _
      simp only [hz, ↓reduceIte]
      exact ha.2 z hz
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp [hz]
  · exact ⟨realPt s.sign, ⟨s.sign, hsign, rfl⟩, hn⟩

/-- **The inverse chart at any point of the shore.** -/
theorem Nrm.inc (h : Nrm c s) {x : ℝ} (hx : x ∈ s.ray) :
    N9_8.ispec c x (incident c x) ∧
      ∀ y ∈ s.ray, (incident c x).realInv y = gS c s y / |gS c s x| := by
  obtain ⟨h1, h2⟩ := h.inv x hx
  have hr : (0 : ℝ) < (pk c s).side.sign * gS c s x := by rw [h.side]; exact h1
  obtain ⟨q, hq, hE⟩ := exists_dil h.of hr h2
  have hi := N9_8.incident_spec ⟨q, hq⟩
  refine ⟨hi, fun y hy => ?_⟩
  obtain ⟨h3, h4⟩ := h.inv y hy
  have hr' : (0 : ℝ) < |gS c s x| := abs_pos.2 (ray_ne h1)
  rw [show (pk c s).side.sign * gS c s x = |gS c s x| by rw [h.side, abs_ray h1]] at hE
  refine N6_6.realInv_of_chart hi.1 ?_
  rw [N6_6.ispec_chart_eq hi hq (N9_8.realPt_mem_closure_half _),
    hE (N9_8.realPt_mem_closure_half _)]
  simp only [N61_1.dilation_realPt]
  rw [mul_div_cancel₀ _ hr'.ne', h4]

theorem ray_open (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (by fun_prop)

theorem Nrm.rEq (h : Nrm c s) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) :
    sideRatio c x y = |gS c s x| / |gS c s y| := by
  have h1 := (h.inc hy).2
  have hy' : |gS c s y| ≠ 0 := abs_ne_zero.2 (ray_ne (h.inv y hy).1)
  show |(incident c y).realInv x / (incident c y).realInv y| = _
  rw [h1 x hx, h1 y hy, div_div_div_cancel_right₀ hy', abs_div]

/-- **The side derivative of an avoided shore.** -/
theorem Nrm.dEq (h : Nrm c s) {x : ℝ} (hx : x ∈ s.ray) :
    sideD c x = |x| * deriv (gS c s) x / |gS c s x| := by
  obtain ⟨h0, h1⟩ := h.inc hx
  have hx' : |gS c s x| ≠ 0 := abs_ne_zero.2 (ray_ne (h.inv x hx).1)
  have he : (incident c x).realInv =ᶠ[𝓝 x] fun y => gS c s y / |gS c s x| :=
    Filter.eventuallyEq_of_mem ((ray_open s).mem_nhds hx) h1
  rw [N6_6.sideD_eq h0, he.deriv_eq, h1 x hx, deriv_div_const, ← mul_div_assoc,
    div_div_div_cancel_right₀ hx', abs_div, abs_mul, abs_of_pos (h.der hx)]

theorem Nrm.sideD_pos (h : Nrm c s) {x : ℝ} (hx : x ∈ s.ray) : 0 < sideD c x := by
  rw [h.dEq hx]
  exact div_pos (mul_pos (abs_pos.2 (ray_ne hx)) (h.der hx)) (abs_pos.2 (ray_ne (h.inv x hx).1))

theorem Nrm.ratio (h : Nrm c s) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (hxy : |x| < |y|) :
    0 < 1 - sideRatio c x y := by
  rw [h.rEq hx hy, sub_pos, div_lt_one (abs_pos.2 (ray_ne (h.inv y hy).1))]
  exact h.mono x hx y hy hxy

theorem Nrm.log_der (h : Nrm c s) {x : ℝ} (hx : x ∈ s.ray) :
    Real.log (deriv (gS c s) x) = Real.log (sideD c x) + Real.log |gS c s x| -
      Real.log |x| := by
  have h1 := abs_pos.2 (ray_ne hx)
  have h2 := abs_pos.2 (ray_ne (h.inv x hx).1)
  have h3 := h.der hx
  rw [h.dEq hx, Real.log_div (mul_pos h1 h3).ne' h2.ne', Real.log_mul h1.ne' h3.ne']
  ring

/-- The gap between two marks. -/
theorem Nrm.log_gap (h : Nrm c s) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (hxy : |x| < |y|) :
    Real.log (gS c s x - gS c s y) = Real.log |gS c s y| +
      Real.log (1 - sideRatio c x y) := by
  have h2 := abs_pos.2 (ray_ne (h.inv y hy).1)
  have h3 := h.ratio hx hy hxy
  rw [← Real.log_mul h2.ne' h3.ne', h.rEq hx hy, mul_sub, mul_one, mul_div_cancel₀ _ h2.ne',
    ← Real.log_abs (gS c s x - gS c s y)]
  congr 1
  have h4 := h.mono x hx y hy hxy
  rw [abs_ray (h.inv x hx).1, abs_ray (h.inv y hy).1] at h4 ⊢
  cases s <;> simp only [Side.sign] at h4 ⊢
  · rw [abs_of_pos (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

end IGBlueprint.Lib.N7_2Fin
