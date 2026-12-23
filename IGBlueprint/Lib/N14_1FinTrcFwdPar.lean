import IGBlueprint.Lib.N14_1FinTrcFwdShf
import IGBlueprint.Lib.N14_1FinTrcFwdCut

/-!
# The gate lemma: the partition

The region of a chord `d` beyond the cut `h [-1, 1]`, with one gate of a fixed size next to the cut, is a valid partition of node 11.1 (`part_valid`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N11_1Wid (Gate.clear' Partition.valid')
open QuantumZipper (H)

variable {d : ChordData} {h e : SphereMap} {a : ℝ}

/-- The coordinates `w` of a point of the gate. -/
def wd (a : ℝ) (z : ℂ) : ℂ := Wh a ⟨a * z.re, z.im⟩

/-- The gate next to the cut. -/
def gt (a : ℝ) (e : SphereMap) : Gate := fun z => e (pt (J (wd a z)))

/-- The width of the gate up to the wall. -/
def tw (a : ℝ) : ℝ := 4 * π * a

/-- The part beyond the cut with one gate. -/
def part (d : ChordData) (e : SphereMap) (a : ℝ) : Partition 1 := ⟨d, (e ∘ shS (tw a)) ∘ exchange, fun _ => gt a e⟩

theorem wd_norm (a : ℝ) (z : ℂ) : ‖wd a z‖ = Real.exp (tw a - π * a * z.re) := by
  unfold wd tw; rw [Wh_norm]; congr 1; ring

theorem wd_mem (ha : 0 < a) {z : ℂ} (hz : z ∈ withRails) : wd a z ∈ Ex :=
  Wh_mem (by show a * z.re ≤ 4 * a; nlinarith [(abs_lt.1 hz.1).2]) hz.2

theorem wd_one (ha : 0 < a) {z : ℂ} (hz : z ∈ withRails) : 1 < ‖wd a z‖ ∧ ‖wd a z‖ < Real.exp (2 * tw a) := by
  have h1 := abs_lt.1 hz.1
  have h2 : 0 < π * a := mul_pos Real.pi_pos ha
  rw [wd_norm]
  refine ⟨Real.one_lt_exp_iff.2 ?_, Real.exp_lt_exp.2 ?_⟩ <;> unfold tw <;> nlinarith

theorem wd_cont (a : ℝ) : Continuous (wd a) := by
  have h1 : Continuous (Wh a) := by unfold Wh; fun_prop
  refine h1.comp ?_
  simp only [Complex.mk_eq_add_mul_I]; fun_prop

theorem wd_inj (ha : 0 < a) : InjOn (wd a) withRails := by
  intro z hz v hv h1
  have h2 := congrArg norm h1
  rw [wd_norm, wd_norm, Real.exp_eq_exp] at h2
  have h3 : z.re = v.re := by
    have : 0 < π * a := mul_pos Real.pi_pos ha
    nlinarith
  have h4 : ∀ y : ℂ, (wd a y).re = -(Real.exp (tw a - π * a * y.re) * Real.cos (π * y.im)) := fun y => by
    unfold wd Wh tw
    rw [Complex.neg_re, Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    rw [show π * (4 * 0 + 0 * a - y.im) = -(π * y.im) by ring, Real.cos_neg]
    congr 3; ring
  have h5 := congrArg Complex.re h1
  rw [h4, h4, h3] at h5
  have h6 : Real.cos (π * z.im) = Real.cos (π * v.im) := mul_left_cancel₀ (Real.exp_pos _).ne' (neg_injective h5)
  have h7 : ∀ y ∈ withRails, π * y.im ∈ Icc 0 π := fun y hy =>
    ⟨mul_nonneg Real.pi_pos.le hy.2.1, by nlinarith [hy.2.2, Real.pi_pos]⟩
  exact Complex.ext h3 (mul_left_cancel₀ Real.pi_pos.ne' (Real.injOn_cos (h7 z hz) (h7 v hv) h6))

theorem Beyond.cap (hb : Beyond d h e) (hi : InjOn e (closure half)) : Cap e where
  cht := ⟨hb.sem.cont, hi, hb.sem.up, hb.sem.diff⟩
  cut := hb.cut
  bank := hb.bank
  top := by rw [hb.top]; exact real_not 0

theorem gate_mem (ha : 0 < a) {z : ℂ} (hz : z ∈ withRails) : pt (J (wd a z)) ∈ closure half := closed_pt (J_up (wd_mem ha hz))

/-- The rails in the coordinate `w`. -/
theorem wd_rail (ha : 0 < a) {z : ℂ} (hz : z ∈ withRails) (hr : z ∉ rect) : ∃ x : ℝ, 1 ≤ |x| ∧ J (wd a z) = x := by
  have h1 : z.im = 0 ∨ z.im = 1 := by
    by_contra hn
    push Not at hn
    exact hr ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm hn.1), lt_of_le_of_ne hz.2.2 hn.2⟩
  have h2 : (wd a z).im = 0 := by
    unfold wd; rw [Wh_im]
    rcases h1 with h1 | h1 <;> simp [h1]
  have h3 : wd a z = ((wd a z).re : ℂ) := Complex.ext rfl (by simp [h2])
  rw [h3]
  refine J_real ?_
  have := (wd_mem ha hz).1
  rwa [h3, Complex.norm_real, Real.norm_eq_abs] at this

theorem wd_rect (ha : 0 < a) {z : ℂ} (hz : z ∈ rect) : 0 < (J (wd a z)).im := by
  have hz' : z ∈ withRails := ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  refine (J_pos (wd_mem ha hz')).2 ⟨(wd_one ha hz').1, ?_⟩
  unfold wd; rw [Wh_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.2.1) (by nlinarith [hz.2.2, Real.pi_pos]))

/-- The image of the middle line of the gate. -/
theorem wall_eq (ha : 0 < a) (e : SphereMap) : gt a e '' transverse = (e ∘ shS (tw a)) '' Ct := by
  have hT : 0 < tw a := by unfold tw; positivity
  rw [image_comp]
  have key : (fun z => pt (J (wd a z))) '' transverse = shS (tw a) '' Ct := by
    ext p
    constructor
    · rintro ⟨z, ⟨hz, h0⟩, rfl⟩
      rw [shS_ct hT.le (J_up (wd_mem ha hz)), R_J (wd_mem ha hz), wd_norm, h0]; simp
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have h0 : 0 ≤ (Sh (tw a) x).im := Sh_up hT.le (by simp)
      have h1 := (shS_ct hT.le h0).1 ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      set w := R (Sh (tw a) x) with hw
      have hm : w ∈ Ex := R_mem h0
      have h2 := Complex.arg_nonneg_iff.2 hm.2
      have h3 := Complex.arg_le_pi w
      have hπ := Real.pi_pos
      refine ⟨⟨0, 1 - w.arg / π⟩, ⟨⟨by norm_num, ?_, ?_⟩, rfl⟩, ?_⟩
      · show 0 ≤ 1 - w.arg / π
        rw [sub_nonneg, div_le_one hπ]; exact h3
      · show 1 - w.arg / π ≤ 1
        have := div_nonneg h2 hπ.le
        linarith
      · have h4 : wd a ⟨0, 1 - w.arg / π⟩ = w := by
          unfold wd Wh
          have h5 : (π : ℂ) * (4 * a - (⟨a * 0, 1 - w.arg / π⟩ : ℂ)) = ((tw a : ℝ) : ℂ) + (-(π * Complex.I) + w.arg * Complex.I) := by
            have hπ' : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
            rw [Complex.mk_eq_add_mul_I]; unfold tw; push_cast; field_simp; ring
          rw [h5, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, ← h1]
          conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
          norm_num
        show pt (J (wd a _)) = shS (tw a) (realPt x)
        rw [h4, hw, J_R]; rfl
  rw [← key, image_image]; rfl

theorem part_wall (ha : 0 < a) (d : ChordData) (e : SphereMap) : (part d e a).wall = (e ∘ shS (tw a)) '' Ct := by
  unfold Partition.wall
  exact (iUnion_const (gt a e '' transverse)).trans (wall_eq ha e)

theorem part_common (d : ChordData) (e : SphereMap) : (part d e a).common = (e ∘ shS (tw a)) '' half := by
  show ((e ∘ shS (tw a)) ∘ exchange) '' half = _
  rw [image_comp]
  congr 1
  refine Subset.antisymm (N17_2Raw.mapsTo_exchange_half.image_subset) fun p hp => ?_
  exact ⟨exchange p, N17_2Raw.mapsTo_exchange_half hp, N3_2.exchange_exchange p⟩

theorem gt_cont (ha : 0 < a) (hc : ContinuousOn e (closure half)) : ContinuousOn (gt a e) withRails := by
  refine hc.comp (OnePoint.continuous_coe.comp_continuousOn ?_) fun z hz => gate_mem ha hz
  exact (((wd_cont a).continuousOn).add ((wd_cont a).continuousOn.inv₀ fun z _ => Wh_ne a _)).div_const 2

theorem cht_ext {m : SphereMap} (h : Cht m) : Extended m half (m '' half) := by
  have h1 : IsConnected (half : Set Sph) :=
    ⟨⟨_, Complex.I, show (0 : ℝ) < Complex.I.im by simp, rfl⟩, (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn⟩
  refine ⟨⟨⟨isOpen_half, h1⟩, ⟨h.isOpen_image, h1.image m (h.cont.mono subset_closure)⟩, ⟨mapsTo_image _ _, h.inj.mono subset_closure, subset_rfl⟩,
    h.cont.mono subset_closure, fun z hz _ => ?_⟩, h.cont⟩
  have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
  exact (h.diff z hz').differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz')

/-- **The partition is valid.** -/
theorem part_valid {N : ℕ} {B δ r : ℝ} (hb : Beyond d h e) (hi : InjOn e (closure half)) (hN : d.bounded N B) (ha : 0 < a) (ha1 : a ≤ 1)
    (hδ : min δ 1 ≤ a) (hr : Real.exp (2 * tw a) - 1 ≤ r)
    (hm : ∀ x q : ℝ, 1 ≤ |x| → |q| ≤ 1 → |x - q| < r → e (realPt x) ≠ pole ∧ ∀ m ∈ d.w.marks, e (realPt x) ≠ realPt m)
    (hc : δ ≤ ‖deriv (localCoord h ∘ Th a) mid‖ / ‖(localCoord h ∘ Th a) mid‖) : Partition.valid' (part d e a) N B δ := by
  have hE := hb.cap hi
  have hT : 0 < tw a := by unfold tw; positivity
  have hS := hE.shift hT
  have hsub : ∀ {z}, z ∈ rect → z ∈ withRails := fun hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  refine ⟨hb.good, hN, fun _ => ⟨gt_cont ha hE.cht.cont, ?_, ?_, ?_, a, ⟨hδ, ha1⟩, ha, ?_, ?_⟩, fun i j hij => absurd (Subsingleton.elim i j) hij, ?_, ?_, ?_⟩
  · intro z hz v hv h1
    have h2 := OnePoint.coe_injective (hE.cht.inj (gate_mem ha hz) (gate_mem ha hv) h1)
    exact wd_inj ha hz hv (J_inj (wd_mem ha hz) (wd_mem ha hv) h2)
  · exact fun z hz => hE.cht.up ⟨_, wd_rect ha hz, rfl⟩
  · -- the rails
    rintro z ⟨hz, hz'⟩
    obtain ⟨x, hx, e1⟩ := wd_rail ha hz hz'
    obtain ⟨q, hq, h2⟩ := J_near (wd_mem ha hz)
    have h3 : |x - q| < r := by
      rw [e1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
      linarith [(wd_one ha hz).2]
    obtain ⟨h4, h5⟩ := hm x q hx hq h3
    have e2 : gt a e z = e (realPt x) := by show e (pt (J (wd a z))) = _; rw [e1]; rfl
    show ∃ s : Side, ∃ y ∈ s.ray, gt a e z = realPt y ∧ y ∉ d.w.marks
    rw [e2]
    rcases half_cases (hE.cht.maps (real_closed x)) with h6 | h6 | ⟨y, h6⟩
    · exact absurd h6 (hE.bank x hx)
    · exact absurd h6 h4
    · have hy : y ≠ 0 := by
        rintro rfl
        have := hE.cht.inj (real_closed x) N1_1.pole_mem_closure_half (h6.trans hb.top.symm)
        exact OnePoint.coe_ne_infty _ this
      rcases hy.lt_or_gt with h7 | h7
      · exact ⟨.left, y, by show 0 < Side.sign .left * y; simp [Side.sign, h7], h6, fun h8 => h5 y h8 h6⟩
      · exact ⟨.right, y, by show 0 < Side.sign .right * y; simp [Side.sign, h7], h6, fun h8 => h5 y h8 h6⟩
  · -- the gate is holomorphic
    have hEq : EqOn (value ∘ gt a e ∘ stretch a) (localCoord e ∘ Th a) {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1} := fun z _ => by
      show value (e (pt (J (Wh a ⟨a * (z.re / a), z.im⟩)))) = _
      rw [mul_div_cancel₀ _ ha.ne']; rfl
    refine DifferentiableOn.congr ?_ hEq
    intro z hz
    have hz1 : (⟨z.re / a, z.im⟩ : ℂ) ∈ rect := ⟨by
      show |z.re / a| < 4
      rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]; exact hz.1, hz.2⟩
    have h1 : 0 < (Th a z).im := by
      have := wd_rect ha hz1
      unfold wd at this
      rwa [show (⟨a * (⟨z.re / a, z.im⟩ : ℂ).re, (⟨z.re / a, z.im⟩ : ℂ).im⟩ : ℂ) = z from
        Complex.ext (mul_div_cancel₀ _ ha.ne') rfl] at this
    exact ((hE.cht.diff _ h1).differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1)).comp z
      (Th_deriv a z).differentiableAt |>.differentiableWithinAt
  · -- the centre
    have hEq : value ∘ d.f ∘ gt a e ∘ stretch a =ᶠ[𝓝 rCenter] localCoord h ∘ Th a := by
      have h0 : ∀ᶠ z : ℂ in 𝓝 rCenter, |z.re| < 4 * a ∧ z.im ∈ Ioo (0 : ℝ) 1 := by
        refine ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
          (isOpen_Ioo.preimage Complex.continuous_im)).mem_nhds ⟨?_, ?_⟩
        · show |rCenter.re| < 4 * a; simp [rCenter, ha]
        · show rCenter.im ∈ Ioo (0 : ℝ) 1; norm_num [rCenter]
      filter_upwards [h0] with z hz
      show value (d.f (e (pt (J (Wh a ⟨a * (z.re / a), z.im⟩))))) = _
      rw [mul_div_cancel₀ _ ha.ne', hb.eq _ (closed_pt (J_up (Wh_mem ((le_abs_self _).trans hz.1.le) ⟨hz.2.1.le, hz.2.2.le⟩)))]; rfl
    show δ ≤ ‖deriv (value ∘ d.f ∘ gt a e ∘ stretch a) rCenter‖ / ‖(value ∘ d.f ∘ gt a e ∘ stretch a) rCenter‖
    rw [hEq.deriv_eq, hEq.self_of_nhds]
    exact hc
  · -- the chart of the common part
    have hX : Cht exchange := N9_3Fin.cht_exchange
    have h0 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
    refine ⟨⟨cht_ext (hS.cht.comp hX), ?_, rfl⟩, (hS.cht.comp hX).inj⟩
    · show (e ∘ shS (tw a)) (exchange (pt 0)) = pt 0
      rw [h0]; exact hb.top
  · rw [part_wall ha, part_common]; exact hS.comp
  · -- the common side
    intro _ z hz
    have hz' := hsub hz
    rw [part_common, image_comp]
    show e (pt (J (wd a z))) ∈ _ ↔ _
    have h1 := wd_rect ha hz
    have h2 : e (pt (J (wd a z))) ∈ e '' (shS (tw a) '' half) ↔ pt (J (wd a z)) ∈ shS (tw a) '' half :=
      ⟨fun ⟨p, hp, e1⟩ => hE.cht.inj ((shS_cht hT).maps.image_subset (image_mono subset_closure hp)) (closed_pt h1.le) e1 ▸ hp, mem_image_of_mem e⟩
    rw [h2]
    have h3 : z.re < 0 ↔ Real.exp (tw a) < ‖wd a z‖ := by
      have : 0 < π * a := mul_pos Real.pi_pos ha
      rw [wd_norm, Real.exp_lt_exp]
      constructor <;> intro <;> nlinarith
    rw [h3]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, e1⟩
      have := ((Sh_pos hT (le_of_lt hv)).1 hv).2
      rwa [OnePoint.coe_injective e1, R_J (wd_mem ha hz')] at this
    · intro h4
      obtain ⟨p, hp, e1⟩ := (shS_image hT.le h1.le).2 (by rw [R_J (wd_mem ha hz')]; exact h4.le)
      induction p using OnePoint.rec with
      | infty => exact absurd e1.symm (OnePoint.coe_ne_infty _)
      | coe v =>
        have hv := N6_3Fin.closure_half_coe hp
        have e2 : Sh (tw a) v = J (wd a z) := OnePoint.coe_injective e1
        refine ⟨pt v, ⟨v, (Sh_pos hT hv).2 ?_, rfl⟩, e1⟩
        rw [e2, R_J (wd_mem ha hz')]; exact ⟨h1, h4⟩

end IGBlueprint.Lib.N14_1FinTrcFwd
