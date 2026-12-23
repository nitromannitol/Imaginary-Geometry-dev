import IGBlueprint.Lib.N79_1MkfFinRul
import IGBlueprint.Lib.N79_1ForceSide

/-!
# The second line of node 79.1 and the tip mark: the rule of contacts at every time

`MidEvent`: the rule of `N79_1MkfFinRul` on rational windows, a measurable event. `window_or`: a contact which is seen at an allowed place from a time
shortly before is, read from the time 0, in the open turn below the mark, or it repeats an earlier point of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Mkf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N21_1Pair RadSew

/-! ### The event on rational windows -/

/-- Positive at the allowed places of a contact. -/
def room (K x₀ x₁ x₂ t : ℝ) : ℝ :=
  min (min (t + π) (π - t)) (max (min t (max (x₁ - t) (t - (x₂ + K)))) (min (-t) (max (t - (x₁ - 2 * π)) (x₀ - 2 * π - K - t))))

theorem room_pos_iff (K x₀ x₁ x₂ t : ℝ) : 0 < room K x₀ x₁ x₂ t ↔ Mid K x₀ x₁ x₂ t := by
  unfold room Mid
  simp only [lt_min_iff, lt_max_iff, sub_pos, neg_pos, neg_lt_iff_pos_add, and_assoc]

def margin (K x₀ x₁ x₂ : ℝ) (z : ℂ) : ℝ := max |z.im| (room K x₀ x₁ x₂ z.re)

theorem continuous_margin (K : ℝ) : Continuous fun p : ℝ × ℝ × ℝ × ℂ => margin K p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold margin room; fun_prop

/-- Contacts on short calm windows are at allowed places, on rational times; `e₀, e₁, e₂` are the offsets of the marks. -/
def MidEvent (K e₀ e₁ e₂ : ℝ) : Set Radial :=
  {r | ∀ d b : ℚ, 0 < b → b < d → (d : ℝ) < 1/65536 → r ∈ Calm d → ∃ n : ℕ, ∀ t : ℚ, (t : ℝ) ∈ Icc (b : ℝ) d →
    1/((n : ℝ)+1) ≤ margin K (r.V 0 0 + e₀ - r.W 0) (r.V 1 0 + e₁ - r.W 0) (r.V 2 0 + e₂ - r.W 0) (liftZ (t : ℝ).toNNReal r.W)}

variable {r : Radial} {K e₀ e₁ e₂ : ℝ}

theorem measurableSet_midEvent (K e₀ e₁ e₂ : ℝ) : MeasurableSet (MidEvent K e₀ e₁ e₂) := by
  have hz (t : ℝ≥0) : Measurable fun r : Radial => liftZ t r.W := (measurable_liftZ _).comp N20_1R.measurable_W
  have hx (j : ℕ) (e : ℝ) : Measurable fun r : Radial => r.V j 0 + e - r.W 0 :=
    ((measurable_force j 0).add_const e).sub (measurable_driver 0)
  have h1 (d : ℚ) : MeasurableSet (Calm d) := by
    have : Calm d = ⋂ u : ℚ, ⋂ (_ : (u : ℝ) ∈ Icc (0 : ℝ) d),
        {r : Radial | |r.W (u : ℝ).toNNReal - r.W 0| ≤ 1/128} := by
      ext r; simp only [Calm, mem_ofPred_eq, mem_iInter]
    rw [this]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      measurableSet_le (((measurable_driver _).sub (measurable_driver _)).abs) measurable_const
  have he : MidEvent K e₀ e₁ e₂ = ⋂ d : ℚ, ⋂ b : ℚ, ⋂ (_ : 0 < b), ⋂ (_ : b < d), ⋂ (_ : (d : ℝ) < 1/65536),
      ((Calm d)ᶜ ∪ ⋃ n : ℕ, ⋂ t : ℚ, ⋂ (_ : (t : ℝ) ∈ Icc (b : ℝ) d),
        {r : Radial | 1/((n : ℝ)+1) ≤ margin K (r.V 0 0 + e₀ - r.W 0) (r.V 1 0 + e₁ - r.W 0) (r.V 2 0 + e₂ - r.W 0)
          (liftZ (t : ℝ).toNNReal r.W)}) := by
    ext r
    simp only [MidEvent, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion, imp_iff_not_or]
  rw [he]
  refine MeasurableSet.iInter fun d => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (h1 d).compl.union (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun t =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const ?_)
  exact (continuous_margin K).measurable.comp ((hx 0 e₀).prodMk ((hx 1 e₁).prodMk ((hx 2 e₂).prodMk (hz _))))

/-- The rule on all short windows gives the event. -/
theorem mem_midEvent (hA : AllGen r.W)
    (h : ∀ δ : ℝ≥0, (δ : ℝ) < 1/65536 → (∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) → ∀ u : ℝ≥0, 0 < u → u ≤ δ → ∀ c : ℝ,
      radialCoverTip r.W u = c → Mid K (r.V 0 0 + e₀ - r.W 0) (r.V 1 0 + e₁ - r.W 0) (r.V 2 0 + e₂ - r.W 0) (c - r.W 0)) :
    r ∈ MidEvent K e₀ e₁ e₂ := by
  intro d b hb hbd hdl hc
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hbd' : (b : ℝ) < d := by exact_mod_cast hbd
  have hdc : ((d : ℝ).toNNReal : ℝ) = d := Real.coe_toNNReal _ (hb'.trans hbd').le
  have h2 := h _ (by rw [hdc]; exact hdl) (calm_all hA (hb.trans hbd) hc)
  let G : ℝ → ℝ := fun t => margin K (r.V 0 0 + e₀ - r.W 0) (r.V 1 0 + e₁ - r.W 0) (r.V 2 0 + e₂ - r.W 0)
    (radialCoverTip r.W t.toNNReal - r.W 0)
  have hG : Continuous G := (continuous_margin K).comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
    (((continuous_coverTip hA).comp continuous_real_toNNReal).sub continuous_const))))
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hbd'.le) hG.continuousOn
  have hpos : 0 < G m := by
    by_contra! hle
    have h3 : |(radialCoverTip r.W m.toNNReal - r.W 0).im| ≤ 0 := (le_max_left _ _).trans hle
    have h4 := (le_max_right |(radialCoverTip r.W m.toNNReal - r.W 0).im| _).trans hle
    have him : (radialCoverTip r.W m.toNNReal).im = 0 := by
      have := abs_nonpos_iff.1 h3
      simpa using this
    have h6 := h2 m.toNNReal (Real.toNNReal_pos.2 (hb'.trans_le hm.1)) (Real.toNNReal_le_toNNReal hm.2)
      (radialCoverTip r.W m.toNNReal).re (Complex.ext (by simp) (by simpa using him))
    have h7 := (room_pos_iff _ _ _ _ _).2 h6
    simp only [Complex.sub_re, Complex.ofReal_re] at h4
    exact absurd h4 (not_le.2 h7)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  refine ⟨n, fun t ht => ?_⟩
  rw [liftZ_eq hA]
  exact hn.le.trans (hmin ht)

/-- The event gives the rule on rational windows. -/
theorem mid_of_mem (hA : AllGen r.W) (h : r ∈ MidEvent K e₀ e₁ e₂) {d : ℚ} (hdl : (d : ℝ) < 1/65536)
    (hosc : ∀ u ≤ (d : ℝ).toNNReal, |r.W u - r.W 0| ≤ 1/128) {u : ℝ≥0} (hu0 : 0 < u) (hu : (u : ℝ) < d) {c : ℝ}
    (hc : radialCoverTip r.W u = c) :
    Mid K (r.V 0 0 + e₀ - r.W 0) (r.V 1 0 + e₁ - r.W 0) (r.V 2 0 + e₂ - r.W 0) (c - r.W 0) := by
  have hu0' : (0 : ℝ) < u := NNReal.coe_pos.2 hu0
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hu0'
  have hbd : (b : ℝ) < d := hb2.trans hu
  obtain ⟨n, hn⟩ := h d b (by exact_mod_cast hb1) (by exact_mod_cast hbd) hdl fun u hu => hosc _ (Real.toNNReal_le_toNNReal hu.2)
  have hL := (continuous_coverTip hA).comp continuous_real_toNNReal
  have h3 := abs_window_ge (a := b) (b := d)
    (f := fun t : ℝ => margin K (r.V 0 0 + e₀ - r.W 0) (r.V 1 0 + e₁ - r.W 0) (r.V 2 0 + e₂ - r.W 0) (radialCoverTip r.W t.toNNReal - r.W 0))
    ((continuous_margin K).comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk (hL.sub continuous_const)))))
    hbd (m := 1/((n : ℝ)+1)) (fun t ht => by have := hn t ht; rwa [liftZ_eq hA] at this) (t := u) ⟨hb2.le, hu.le⟩
  have hpos : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
  simp only [Real.toNNReal_coe, hc, margin, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_self, abs_zero] at h3
  refine (room_pos_iff _ _ _ _ _).1 ?_
  rcases le_max_iff.1 h3 with h7 | h7
  · linarith
  · exact hpos.trans_le h7

/-! ### From the window back to the time 0 -/

variable {W X₀ X₁ X₂ : Angle}

/-- A contact is real, seen from an earlier time. -/
theorem im_of_contact (hA : AllGen W) {s t : ℝ≥0} (hst : s ≤ t) (him : (radialCoverTip W t).im = 0) : (radialCoverTip (shiftW W s) (t - s)).im = 0 := by
  rw [tip_step s t hst]
  refine back_real_of_circle hA ?_ hst
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), show radialCoverTip W t = (((radialCoverTip W t).re : ℝ) : ℂ) from Complex.ext (by simp) (by simpa using him)]
  show _ ∈ sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **A contact is in the window or repeated**, for one path: `s` is a time shortly before `t`, seen from which the contact is at an allowed place. -/
theorem window_or (hA : AllGen W) (h0 : ForceEq W X₀) (h1 : ForceEq W X₁) (h2 : ForceEq W X₂) (hz0 : X₀ 0 = 0) (hz2 : X₂ 0 = 2 * π)
    (hz1 : X₁ 0 ∈ Icc 0 (2 * π)) (hK : 0 ≤ K) {s t : ℝ≥0} (hst : s ≤ t) {y : ℝ} (hy : radialCoverTip (shiftW W s) (t - s) = y)
    (hm : Mid K (X₀ s) (X₁ s) (X₂ s) (y - W s)) :
    (∃ c : ℝ, radialCoverTip W t = c ∧ c ∈ Ioo (W 0 + X₁ 0 - 2 * π) (W 0 + X₁ 0)) ∨ (∃ s' ≤ s, radialCoverTip W t = radialCoverTip W s') ∨
      (K < π ∧ ∃ s' ≤ s, radialCoverTip W t = radialCoverTip W s' + 2 * π ∨ radialCoverTip W t = radialCoverTip W s' - 2 * π) := by
  have hpi := Real.pi_pos
  have e : radialCoverTip W t = radialCoverInv W s y := by rw [coverTip_step hA hst, hy]
  have hdeck : radialCoverInv W s ((y + 2 * π : ℝ) : ℂ) = radialCoverTip W t + 2 * π := by
    have := (radialCoverInv_spec hA.cont (hA.gen0 s)).2.2.2.2.2.2 (y : ℂ) 1
    rw [e]
    push_cast at this ⊢
    simpa using this
  obtain ⟨a1, a2, ⟨b0, b1 | b1⟩ | ⟨b0, b1 | b1⟩⟩ := hm
  · rcases N79_1ForceSide.side_low hA h1 (t := s) (θ := y) (by linarith) (by linarith) with ⟨s', c1, c2⟩ | ⟨a, c1, c2, c3⟩
    · exact Or.inr (Or.inl ⟨s', c1, by rw [e, c2]⟩)
    · exact Or.inl ⟨a, by rw [e, c3], by linarith [hz1.2], c2⟩
  · rcases N79_1ForceSide.side_high hA h2 (t := s) (θ := y) (by linarith) (by linarith) with ⟨s', c1, c2⟩ | ⟨a, c1, c2, c3⟩
    · exact Or.inr (Or.inr ⟨by linarith [(h2.mem s).1], s', c1, Or.inl (by rw [e, c2])⟩)
    · linarith
  · rcases N79_1ForceSide.side_high hA h1 (t := s) (θ := y + 2 * π) (by linarith) (by linarith) with ⟨s', c1, c2⟩ | ⟨a, c1, c2, c3⟩
    · rw [hdeck] at c2
      exact Or.inr (Or.inl ⟨s', c1, add_right_cancel c2⟩)
    · rw [hdeck] at c3
      exact Or.inl ⟨a - 2 * π, by push_cast; rw [← c3]; ring, by linarith, by linarith [hz1.1]⟩
  · rcases N79_1ForceSide.side_low hA h0 (t := s) (θ := y + 2 * π) (by linarith) (by linarith) with ⟨s', c1, c2⟩ | ⟨a, c1, c2, c3⟩
    · rw [hdeck] at c2
      exact Or.inr (Or.inr ⟨by linarith [(h0.mem s).2], s', c1, Or.inr (by rw [← c2]; ring)⟩)
    · linarith

/-- Shortly before a time `t > 0` there is a rational time from which the path is calm up to a rational time after `t`. -/
theorem exists_calm (hW : Continuous W) {t : ℝ≥0} (ht : 0 < t) :
    ∃ s d : ℚ, (s : ℝ).toNNReal < t ∧ ((t - (s : ℝ).toNNReal : ℝ≥0) : ℝ) < d ∧ (d : ℝ) < 1/65536 ∧
      ∀ u ≤ (d : ℝ).toNNReal, |W ((s : ℝ).toNNReal + u) - W ((s : ℝ).toNNReal + 0)| ≤ 1/128 := by
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t+1)).uniformContinuousOn_of_continuous hW.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (1/128) (by norm_num)
  set τ : ℝ := min δ (1/65536) with hτ
  have hτ0 : 0 < τ := lt_min hδ (by norm_num)
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show max 0 ((t : ℝ) - τ) < t from max_lt ht' (by linarith))
  have hs0 := (le_max_left _ _).trans_lt hs1
  have hs3 := (le_max_right _ _).trans_lt hs1
  have hsc : ((s : ℝ).toNNReal : ℝ) = s := Real.coe_toNNReal _ hs0.le
  have hst : (s : ℝ).toNNReal < t := by rw [← NNReal.coe_lt_coe, hsc]; exact hs2
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show (t : ℝ) - s < τ by linarith)
  refine ⟨s, d, hst, by rw [NNReal.coe_sub hst.le, hsc]; exact hd1, hd2.trans_le (min_le_right _ _), fun u hu => ?_⟩
  have hu' : (u : ℝ) ≤ d := by rw [← Real.coe_toNNReal (d : ℝ) (by linarith)]; exact NNReal.coe_le_coe.2 hu
  have hd3 : (d : ℝ) < 1/65536 := hd2.trans_le (min_le_right _ _)
  have hu1 : u ≤ 1 := NNReal.coe_le_coe.1 (by rw [NNReal.coe_one]; linarith)
  have h := hδc ((s : ℝ).toNNReal + u) ⟨zero_le, add_le_add hst.le hu1⟩ (s : ℝ).toNNReal ⟨zero_le, hst.le.trans (by simp)⟩ (by
    rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg u.coe_nonneg]
    linarith [hd2.trans_le (min_le_left δ (1/65536))])
  rw [Real.dist_eq] at h
  rw [add_zero]
  exact h.le

end IGBlueprint.Lib.N79_1Mkf
