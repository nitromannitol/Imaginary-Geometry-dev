import IGBlueprint.Lib.N64_7FinOff

/-!
# Node 64.7: a point which is not in the past has no lift inside the joined band, the end of the proof (deterministic)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (disk_closed front_rim)
open IGBlueprint.Lib.N57_2Fin (wp lc ph liftC wp_inj wp_wc wc_wp wp_ne wp_closure wp_cont wp_half half_wc half_ne disk_open disk_conn band_closed)
open IGBlueprint.Fusion (inclusion X old oldBanks)
open IGBlueprint.Fusion (Y)
open IGBlueprint.Lib.N66_3Fin (dk dk_half dk_ne dk_out lapS)

variable {d : Fusion} {r' : Radial}

/-- The lap in the logarithmic coordinate. -/
theorem lap_mem {s : Side} {x : ℝ} (hx : x ∈ Icc (gate s - 2 * π) (gate s)) : wp (x : ℂ) ∈ lapS s := by
  rw [N66_3Fin.lapS_eq]
  have hp := Real.two_pi_pos
  cases s
  · have h1 : gate .left = 2 * π := rfl
    rw [h1] at hx
    refine ⟨-(x / (2 * π)), ⟨?_, ?_⟩, ?_⟩
    · rw [neg_le_neg_iff, div_le_one hp]; exact hx.2
    · rw [neg_nonpos]; exact div_nonneg (by linarith [hx.1]) hp.le
    · show wp ((((-1 : ℝ) * (2 * π * -(x / (2 * π)))) : ℝ) : ℂ) = _
      congr 2; field_simp
  · have h1 : gate .right = 0 := rfl
    rw [h1] at hx
    refine ⟨x / (2 * π), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hp]; linarith [hx.1]
    · exact div_nonpos_of_nonpos_of_nonneg hx.2 hp.le
    · show wp ((((1 : ℝ) * (2 * π * (x / (2 * π)))) : ℝ) : ℂ) = _
      congr 2; field_simp

namespace Ctx

variable (c : Ctx d r')
include c

/-- The path and the lap are on the old path and its continuation. -/
theorem ye_mem {e : ℂ} (he : e ∈ Ye (Fusion.side d) r') : wp e ∈ closure half ∧ inclusion d (wp e) ∈ (joined d).closed := by
  rcases he with ⟨v, rfl⟩ | ⟨x, hx, rfl⟩
  · refine ⟨wp_closure (N57_2Fin.lc_im c.gen v), c.closedX ?_⟩
    rw [N66_3Fin.X_trace c.base]; exact Or.inr ⟨_, c.mem' v, rfl⟩
  · refine ⟨wp_closure (by simp), c.closedX ?_⟩
    rw [N66_3Fin.X_trace c.base]
    have h1 : inclusion d (wp (x : ℂ)) ∈ inclusion d '' lapS (Fusion.side d) := ⟨_, lap_mem hx, rfl⟩
    rw [← N66_3Fin.lap_trace c.base, ← c.base.glue.2.2.1.2.2.2.2.2.2.2.2.2] at h1
    exact Or.inl h1.1

theorem ye_turn {e : ℂ} (he : e ∈ Ye (Fusion.side d) r') {k : ℤ} (hk : k ≠ 0) : inclusion d (dk k (wp e)) ∉ (joined d).occupied := by
  obtain ⟨h1, h2⟩ := c.ye_mem he
  rw [c.inc_dk h1 (wp_ne _)]
  exact c.turn_off h2 (c.inc_ne h1 (wp_ne _)) hk

/-- **A point which is not in the past has no lift inside the joined band.** -/
theorem dn_off (hR : N64_8Fin.Rough (Fusion.r d)) {z : ℂ} (hD : Dn (Fusion.side d) r' z) {q : Sph} (hq : q ∈ half) (e : coverOut Complex.I q = pt z) :
    inclusion d q ∉ (joined d).occupied := by
  obtain ⟨U, t, x₀, ε, -, hUc, hU, hzU, hI, hoff, hε, hB, hl, hr⟩ := hD
  intro hocc
  obtain ⟨C, hC, hqC⟩ := mem_iUnion₂.1 hocc
  have hall := c.all_lift hUc hU hI hoff hC hq (e ▸ hzU) hqC
  obtain ⟨n, hn⟩ := c.half_ball hU hI hoff hC hall hε fun y hy => hB y hy.1 hy.2
  have hCo : C.U ⊆ (joined d).occupied := fun x hx => mem_iUnion₂.2 ⟨C, hC, hx⟩
  -- one side of the force point is on the edge
  obtain ⟨a, b, hab, ha, hb, hside⟩ : ∃ a b : ℝ, a < b ∧ x₀ - ε ≤ a ∧ b ≤ x₀ + ε ∧ ∀ y : ℝ, a < y → y < b → Fl d r' t n y ∉ (joined d).occupied := by
    by_cases h0 : n = 0
    · refine ⟨x₀, x₀ + ε, by linarith, by linarith, le_rfl, fun y h1 h2 => ?_⟩
      have h3 := c.ye_turn (hr y h1 h2) one_ne_zero
      have h4 : dk 1 (wp (ph r'.W t y - 2 * π)) = dk n (wp (ph r'.W t y)) := by
        rw [dk_wp, dk_wp, h0]; congr 1; push_cast; ring
      rw [h4] at h3; exact h3
    · exact ⟨x₀ - ε, x₀, by linarith, le_rfl, by linarith, fun y h1 h2 => c.ye_turn (hl y h1 h2) h0⟩
  have hHb : ∀ y : ℝ, a < y → y < b → |y - x₀| < ε := fun y h1 h2 => by rw [abs_lt]; constructor <;> linarith
  have hreal : ∀ y : ℝ, (0:ℝ) ≤ ((y : ℝ) : ℂ).im := fun y => by simp
  have hfr : ∀ y : ℝ, a < y → y < b → Fl d r' t n y ∈ frontier C.U := fun y h1 h2 => by
    rw [(disk_open hC).frontier_eq]
    refine ⟨?_, fun h => hside y h1 h2 (hCo h)⟩
    have h3 : (y : ℂ) ∈ closure (Hb x₀ ε) := by
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun k => (y : ℂ) + (((ε - |y - x₀|) / 2 * (1 / ((k:ℝ) + 1)) : ℝ) : ℂ) * Complex.I, fun k => ?_, ?_⟩
      · have h4 : 0 < (ε - |y - x₀|) / 2 := by linarith [hHb y h1 h2]
        have h5 : 0 < 1 / ((k:ℝ) + 1) := by positivity
        have h6 : 1 / ((k:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
        refine ⟨by rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re]; exact mul_pos h4 h5, ?_⟩
        rw [show (y : ℂ) + (((ε - |y - x₀|) / 2 * (1 / ((k:ℝ) + 1)) : ℝ) : ℂ) * Complex.I - x₀
          = ((y - x₀ : ℝ) : ℂ) + (((ε - |y - x₀|) / 2 * (1 / ((k:ℝ) + 1)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos h4 h5)]
        nlinarith
      · have h4 : Tendsto (fun k : ℕ => (ε - |y - x₀|) / 2 * (1 / ((k:ℝ) + 1))) atTop (𝓝 ((ε - |y - x₀|) / 2 * 0)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
        rw [mul_zero] at h4
        have h5 := ((Complex.continuous_ofReal.tendsto 0).comp h4).mul_const Complex.I
        have h6 := (tendsto_const_nhds (x := (y : ℂ)) (f := (atTop : Filter ℕ))).add h5
        simpa using h6
    have h7 : ContinuousWithinAt (Fl d r' t n) (Hb x₀ ε) y := (c.fl_cont y (hreal y)).mono fun w hw => hw.1.le
    exact closure_mono (image_subset_iff.2 fun w hw => hn w hw) (h7.mem_closure_image h3)
  -- a point of this side in the open edge
  obtain ⟨-, -, -, f, hf, hfb⟩ := id hC
  obtain ⟨m₁, hm₁, k₁⟩ := c.fl_ne (t := t) (n := n) hab (f pole)
  have h1 : ∀ᶠ w in 𝓝[{y : ℂ | 0 ≤ y.im}] (m₁ : ℂ), Fl d r' t n w ≠ f pole := (c.fl_cont m₁ (hreal m₁)).eventually_ne k₁
  obtain ⟨δ₁, hδ₁, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set δ₂ := min δ₁ (min (m₁ - a) (b - m₁)) with hδ₂
  have hδ₂0 : 0 < δ₂ := lt_min hδ₁ (lt_min (by linarith [hm₁.1]) (by linarith [hm₁.2]))
  have l1 : δ₂ ≤ δ₁ := min_le_left _ _
  have l2 : δ₂ ≤ m₁ - a := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : δ₂ ≤ b - m₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨y₀, hy₀, k₂⟩ := c.fl_ne (t := t) (n := n) (a := m₁ - δ₂) (b := m₁ + δ₂) (by linarith) (f (pt 0))
  set δ := δ₂ - |y₀ - m₁| with hδd
  have hym : |y₀ - m₁| < δ₂ := by rw [abs_lt]; constructor <;> linarith [hy₀.1, hy₀.2]
  have hδ : 0 < δ := by linarith
  have hball : ∀ w ∈ ball (y₀ : ℂ) δ, ‖w - m₁‖ < δ₂ := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    calc ‖w - m₁‖ = ‖(w - y₀) + ((y₀ - m₁ : ℝ) : ℂ)‖ := by congr 1; push_cast; ring
      _ ≤ ‖w - y₀‖ + |y₀ - m₁| := (norm_add_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
      _ < δ₂ := by linarith
  have hre : ∀ w ∈ ball (y₀ : ℂ) δ, w.im = 0 → a < w.re ∧ w.re < b := fun w hw _ => by
    have h3 := (Complex.abs_re_le_norm (w - m₁)).trans_lt (hball w hw)
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h3
    constructor <;> linarith [h3.1, h3.2]
  have hbx : ∀ w ∈ ball (y₀ : ℂ) δ, ‖w - x₀‖ < ε := fun w hw => by
    have h3 := hball w hw
    have h4 : |m₁ - x₀| ≤ ε - δ₂ := by rw [abs_le]; constructor <;> linarith
    calc ‖w - x₀‖ = ‖(w - m₁) + ((m₁ - x₀ : ℝ) : ℂ)‖ := by congr 1; push_cast; ring
      _ ≤ ‖w - m₁‖ + |m₁ - x₀| := (norm_add_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
      _ < ε := by linarith
  have hyab : a < y₀ ∧ y₀ < b := by simpa using hre (y₀ : ℂ) (mem_ball_self hδ) (by simp)
  have hyf := hfr y₀ hyab.1 hyab.2
  rw [(N38_1Fin.frontier_strip hf).1] at hyf
  obtain ⟨k, hk, hk'⟩ := hyf
  have hm0 : (y₀ : ℂ) ∈ ball (y₀ : ℂ) δ := mem_ball_self hδ
  have hpole : ∀ w ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ, Fl d r' t n w ≠ f pole := fun w hw =>
    h2 ⟨by rw [mem_ball, dist_eq_norm]; exact (hball w hw.2).trans_le l1, hw.1⟩
  rcases N17_2Far.frontier_half_cases hk with rfl | ⟨τ₀, rfl⟩
  · exact hpole _ ⟨hreal y₀, hm0⟩ hk'.symm
  have hτ : τ₀ ≠ 0 := by rintro rfl; exact k₂ (by rw [← hk']; congr 1)
  have hbH : ∀ w ∈ QuantumZipper.H ∩ ball (y₀ : ℂ) δ, w ∈ Hb x₀ ε := fun w hw => ⟨hw.1, hbx w hw.2⟩
  have hCh : C.U ⊆ half := hCo.trans c.occ_half
  -- the half ball covers one side of the edge
  obtain ⟨O, hO, hO1, hO2⟩ := cover_side (Φ := Fl d r' t n) hf (fun h => N17_2Comp.pole_not_mem_half (hCh h)) hδ
    (c.fl_cont.mono fun w hw => hw.1) (fun w hw => ⟨hn w (hbH w hw), by
      have h5 : ∀ v ∈ QuantumZipper.H, value (Fl d r' t n v) = localCoord (inclusion d) (-(ph r'.W t v + 2 * π * n)⁻¹) := fun v hv => by
        have h6 : ph r'.W t v + 2 * π * n ≠ 0 := fun h => by
          have h7 := congrArg Complex.im h
          have h8 := N57_2Fin.ph_pos (T := t) c.gen (show 0 < v.im from hv)
          simp at h7; linarith
        show value (inclusion d (dk n (wp (ph r'.W t v)))) = value (inclusion d (pt _))
        rw [dk_wp]
        congr 2
        exact N59_2Fin.exchange_of_ne h6
      have h6 : 0 < (ph r'.W t w + 2 * π * n).im := by simpa using N57_2Fin.ph_pos (T := t) c.gen (show 0 < w.im from hw.1)
      have h7 : ph r'.W t w + 2 * π * n ≠ 0 := fun h => by rw [h] at h6; simp at h6
      have h8 : 0 < (-(ph r'.W t w + 2 * π * n)⁻¹).im := by
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]; exact div_pos h6 (Complex.normSq_pos.2 h7)
      have hH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
      have h9 : DifferentiableAt ℂ (ph r'.W t) w := (N57_2Fin.ph_diff c.gen w hw.1).differentiableAt (hH.mem_nhds hw.1)
      have h10 : DifferentiableAt ℂ (localCoord (inclusion d)) (-(ph r'.W t w + 2 * π * n)⁻¹) :=
        (c.base.emb.2.2.2.2.2.2.2.1 _ h8).differentiableAt (hH.mem_nhds h8)
      have h11 : DifferentiableAt ℂ (fun v => -(ph r'.W t v + 2 * π * n)⁻¹) w := ((h9.add_const _).inv h7).neg
      refine (h10.comp w h11).congr_of_eventuallyEq ?_
      filter_upwards [hH.mem_nhds hw.1] with v hv using h5 v hv⟩)
    (fun v hv w hw h => N57_2Fin.ph_injOn c.gen hv.1 hw.1 (c.fl_eq (le_of_lt (show 0 < v.im from hv.1)) (le_of_lt (show 0 < w.im from hw.1)) h))
    (fun w hw h => by
      obtain ⟨h3, h4⟩ := hre w hw h
      have h5 : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [h5]; exact hfr _ h3 h4)
    (fun w hw h => hpole w hw (h.trans hf.1.2.2.symm)) (τ₀ := τ₀) hk'.symm
  -- near the edge the band is on one side
  obtain ⟨s, hs⟩ : ∃ s : Side, realPt τ₀ ∈ s.physicalRay := by
    rcases hτ.lt_or_gt with h3 | h3
    · exact ⟨.left, τ₀, by show 0 < (-1:ℝ) * τ₀; linarith, rfl⟩
    · exact ⟨.right, τ₀, by show 0 < (1:ℝ) * τ₀; linarith, rfl⟩
  have hedge : f (realPt τ₀) ∈ ((joined d).across C s).openTrace := by rw [← hfb s]; exact ⟨_, hs, rfl⟩
  obtain ⟨O₂, hO₂, hp₂, hsub⟩ := c.weak.near_edge hC hedge
  have hpX : f (realPt τ₀) ∈ (X d).trace := c.rimX (front_rim hC (by rw [(N38_1Fin.frontier_strip hf).1]; exact ⟨_, hk, rfl⟩))
  have hpF : f (realPt τ₀) = Fl d r' t n y₀ := hk'
  rcases c.trace₀ hpX with h3 | ⟨v₀, hv₀⟩
  · exact c.inc_ne (c.fl_arg (hreal y₀)) (wp_ne _) (hpF.symm.trans h3)
  refine arc_rough c.good.run.gen hR c.good.pos c.good.start hf (hO.inter hO₂) ⟨hpF ▸ hO1, hp₂⟩ hv₀ fun s hs => ?_
  have hsX : wp (lc (Fusion.r d) s) ∈ (X d).trace := by rw [c.lift₀]; exact N67_2Fin.lift_mem c.good.run.whole c.good.run.gen s
  have h4 : wp (lc (Fusion.r d) s) ∈ closure C.U := hsub ⟨c.closedX hsX, hs.2⟩
  rw [(disk_open hC).frontier_eq]
  refine ⟨h4, fun h5 => ?_⟩
  obtain ⟨w, hw, h6⟩ := hO2 ⟨hs.1, h5⟩
  have h7 := hbH w hw
  refine (c.offX hU hI hoff (c.fl_arg (t := t) (n := n) h7.1.le) (by rw [fl_out]; exact hB w h7.1 h7.2)).2 ?_
  rw [show inclusion d (dk n (wp (ph r'.W t w))) = _ from h6]; exact hsX

end Ctx

end IGBlueprint.Lib.N64_7Fin
