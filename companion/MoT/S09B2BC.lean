import MoT.S09B2BA
import MoT.S09D2E
import MoT.S05M4D

/-!
# Piece 9b2b, part C: one sample of the coupling; convergence of the area-one charts (`12-inward.tex` lines 66 to 85)

`outH` is the half-plane outside the unit disk, the part `x > 0` of the strip. `Close`: beyond the cut the fields `K j` are the field `f`, seen from `-D j`,
plus a continuous correction which is at most `B j e^{-(x-1)}`; the area up to `x = 1`, and the middle part, tend to zero. Then the charts in which the unit
half-disk has area one converge on every test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc S09D2

variable {γ : ℝ}

def outH : Window := win {z | 0 < z.im ∧ 1 < ‖z‖}

theorem points_out : points outH = {z : ℂ | 0 < z.im ∧ 1 < ‖z‖} :=
  ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_const continuous_norm)).interior_eq

theorem mem_out {z : ℂ} : z ∈ points outH ↔ 0 < z.im ∧ 1 < ‖z‖ := by rw [points_out]; rfl

theorem out_le : outH ≤ hWin := fun _ hz => (mem_out.1 hz).1

/-! ## The area beyond the cut -/

/-- The area of `K` beyond the cut, if there `K = g + w`. -/
theorem area_out (hγ : γ ∈ Ioo 0 2) {K g : HField} (H : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ K) (qArea γ K))
    (hg : Sk03.AreaGood γ g) {w : ℂ → ℝ} (hw : ContinuousOn w (points outH))
    (e : restrictField outH K = restrictField outH g + regular outH w) {S : Set ℂ} (hS : MeasurableSet S) (hSo : S ⊆ points outH) :
    qArea γ K S = ∫⁻ z in S, ENNReal.ofReal (Real.exp (γ * w z)) ∂qArea γ g := by
  obtain ⟨g1, g2⟩ := S03A4.area_chart hγ hg (S03S2.conf_incl out_le)
  rw [S03S2.chg_incl γ out_le] at g1 g2
  obtain ⟨a1, a2⟩ := S03A2M.area_add hγ g1 hw
  have h1 := S03A4.area_local out_le le_rfl H a1.lim (by rw [Lib.N21_2.restrictField_self, e])
  have h2 := congrArg (fun m : Measure ℂ => m S) h1
  simp only [Measure.restrict_apply hS, inter_eq_left.2 hSo] at h2
  have h3 : (qArea γ (restrictField outH g)).restrict S = (qArea γ g).restrict S := by
    ext T hT
    rw [Measure.restrict_apply hT, Measure.restrict_apply hT, g2 _ (inter_subset_right.trans hSo) (hT.inter hS), image_id]
  rw [h2, a2, withDensity_apply _ hS, h3]

theorem area_out_le (hγ : γ ∈ Ioo 0 2) {K g : HField} (H : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ K) (qArea γ K))
    (hg : Sk03.AreaGood γ g) {w : ℂ → ℝ} (hw : ContinuousOn w (points outH))
    (e : restrictField outH K = restrictField outH g + regular outH w) {S : Set ℂ} (hS : MeasurableSet S) (hSo : S ⊆ points outH) {M : ℝ}
    (hM : ∀ z ∈ S, |w z| ≤ M) : qArea γ K S ≤ ENNReal.ofReal (Real.exp (γ * M)) * qArea γ g S ∧
      ENNReal.ofReal (Real.exp (-(γ * M))) * qArea γ g S ≤ qArea γ K S := by
  rw [area_out hγ H hg hw e hS hSo, ← setLIntegral_const S, ← setLIntegral_const S]
  refine ⟨setLIntegral_mono' hS fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_), setLIntegral_mono' hS fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)⟩
  · exact mul_le_mul_of_nonneg_left (abs_le.1 (hM z hz)).2 hγ.1.le
  · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (abs_le.1 (hM z hz)).1 hγ.1.le

/-! ## One sample -/

structure Close (γ : ℝ) (f : HField) (K : ℕ → HField) (D B : ℕ → ℝ) (w : ℕ → ℂ → ℝ) : Prop where
  good : Sk03.AreaGood γ f
  grows : Sk04.Grows fun x => qArea γ f (Metric.ball 0 x)
  lim : ∀ j, QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ (K j)) (qArea γ (K j))
  far : Tendsto D atTop atTop
  nonneg : ∀ j, 0 ≤ B j
  cont : ∀ j, ContinuousOn (w j) (points outH)
  bd : ∀ j, ∀ z ∈ points outH, Real.exp 1 ≤ ‖z‖ → |w j z| ≤ B j * (Real.exp 1 / ‖z‖)
  agree : ∀ᶠ j in atTop, restrictField outH (K j) = restrictField outH (dl γ (Real.exp (-D j)) f) + regular outH (w j)
  small : Tendsto (fun j => qArea γ (K j) (Metric.closedBall 0 (Real.exp 1))) atTop (𝓝 0)
  mid : Tendsto (fun j => ENNReal.ofReal (Real.exp (γ * B j)) * qArea γ f (Metric.ball 0 (Real.exp (-D j / 2)))) atTop (𝓝 0)
  tail : Tendsto (fun j => B j * Real.exp (-D j / 2)) atTop (𝓝 0)

variable {f : HField} {K : ℕ → HField} {D B : ℕ → ℝ} {w : ℕ → ℂ → ℝ}

/-- The bound of the correction in the second half. -/
def del (D B : ℕ → ℝ) (j : ℕ) : ℝ := Real.exp 1 * (B j * Real.exp (-D j / 2))

theorem Close.del_lim (N : Close γ f K D B w) : Tendsto (del D B) atTop (𝓝 0) := by
  have := N.tail.const_mul (Real.exp 1)
  rwa [mul_zero] at this

theorem Close.bd_del (N : Close γ f K D B w) {j : ℕ} (hD : 2 ≤ D j) {z : ℂ} (hz : 0 < z.im) (h : Real.exp (D j / 2) ≤ ‖z‖) : |w j z| ≤ del D B j := by
  have h1 : Real.exp 1 ≤ ‖z‖ := (Real.exp_le_exp.2 (by linarith)).trans h
  have h2 : (1 : ℝ) < ‖z‖ := (Real.one_lt_exp_iff.2 one_pos).trans_le h1
  refine (N.bd j z (mem_out.2 ⟨hz, h2⟩) h1).trans ?_
  have h3 : Real.exp 1 / ‖z‖ ≤ Real.exp 1 * Real.exp (-D j / 2) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h
  refine (mul_le_mul_of_nonneg_left h3 (N.nonneg j)).trans (le_of_eq ?_)
  unfold del; ring

theorem Close.good_dl (N : Close γ f K D B w) (hγ : γ ∈ Ioo 0 2) (j : ℕ) : Sk03.AreaGood γ (dl γ (Real.exp (-D j)) f) :=
  (S03A4.area_chart hγ N.good (conf_mul_half (Real.exp_pos _))).1

theorem Close.ball_dl (N : Close γ f K D B w) (hγ : γ ∈ Ioo 0 2) (j : ℕ) (r : ℝ) :
    qArea γ (dl γ (Real.exp (-D j)) f) (Metric.ball 0 (Real.exp (D j) * r)) = qArea γ f (Metric.ball 0 r) := by
  rw [(area_dl (rule_of_good hγ N.good) (Real.exp_pos _)).2, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The half-annuli. -/
def ann (a b : ℝ) : Set ℂ := {z | 0 < z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ < b}

theorem measurableSet_ann (a b : ℝ) : MeasurableSet (ann a b) :=
  (measurableSet_lt measurable_const Complex.measurable_im).inter ((measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const))

/-- The two bounds of the area of a half-disk. -/
theorem Close.two_bounds (N : Close γ f K D B w) (hγ : γ ∈ Ioo 0 2) {r : ℝ} : ∀ᶠ j in atTop, 
    qArea γ (K j) (Metric.ball 0 (Real.exp (D j) * r)) ≤ qArea γ (K j) (Metric.closedBall 0 (Real.exp 1)) +
      ENNReal.ofReal (Real.exp (γ * B j)) * qArea γ f (Metric.ball 0 (Real.exp (-D j / 2))) + ENNReal.ofReal (Real.exp (γ * del D B j)) * qArea γ f (Metric.ball 0 r) ∧
    ENNReal.ofReal (Real.exp (-(γ * del D B j))) * (qArea γ f (Metric.ball 0 r) - qArea γ f (Metric.ball 0 (Real.exp (-D j / 2)))) ≤
      qArea γ (K j) (Metric.ball 0 (Real.exp (D j) * r)) := by
  filter_upwards [N.agree, N.far.eventually_ge_atTop 2] with j hj hD
  have e1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hh : Real.exp 1 ≤ Real.exp (D j / 2) := Real.exp_le_exp.2 (by linarith)
  have hhalf : Real.exp (D j) * Real.exp (-D j / 2) = Real.exp (D j / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hg := N.good_dl hγ j
  have b0 := N.ball_dl hγ j (Real.exp (-D j / 2))
  rw [hhalf] at b0
  have b1 := N.ball_dl hγ j r
  have o1 : ∀ a b, Real.exp 1 ≤ a → ann a b ⊆ points outH := fun a b ha z hz => mem_out.2 ⟨hz.1, e1.trans_le (ha.trans hz.2.1)⟩
  obtain ⟨u1, -⟩ := area_out_le hγ (N.lim j) hg (N.cont j) hj (measurableSet_ann _ (Real.exp (D j / 2))) (o1 _ _ le_rfl) (M := B j) fun z hz => by
    refine (N.bd j z (o1 _ _ le_rfl hz) hz.2.1).trans (mul_le_of_le_one_right (N.nonneg j) ?_)
    exact (div_le_one ((Real.exp_pos 1).trans_le hz.2.1)).2 hz.2.1
  obtain ⟨u2, l2⟩ := area_out_le hγ (N.lim j) hg (N.cont j) hj (measurableSet_ann _ (Real.exp (D j) * r)) (o1 (Real.exp (D j / 2)) _ hh) (M := del D B j)
    fun z hz => N.bd_del hD hz.1 hz.2.1
  have sub : ∀ a b, ann a b ⊆ Metric.ball 0 b := fun a b z hz => mem_ball_zero_iff.2 hz.2.2
  constructor
  · rw [qArea_inter]
    have cov : Metric.ball 0 (Real.exp (D j) * r) ∩ points hWin ⊆ Metric.closedBall 0 (Real.exp 1) ∪ ann (Real.exp 1) (Real.exp (D j / 2)) ∪
        ann (Real.exp (D j / 2)) (Real.exp (D j) * r) := by
      rintro z ⟨h1, h2⟩
      rw [mem_ball_zero_iff] at h1
      rcases le_or_gt ‖z‖ (Real.exp 1) with h | h
      · exact Or.inl (Or.inl (mem_closedBall_zero_iff.2 h))
      · rcases lt_or_ge ‖z‖ (Real.exp (D j / 2)) with h' | h'
        · exact Or.inl (Or.inr ⟨h2, h.le, h'⟩)
        · exact Or.inr ⟨h2, h', h1⟩
    refine (measure_mono cov).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl (u1.trans ?_))) (u2.trans ?_)))
    · exact mul_le_mul_right ((measure_mono (sub _ _)).trans b0.le) _
    · exact mul_le_mul_right ((measure_mono (sub _ _)).trans b1.le) _
  · refine le_trans (mul_le_mul_right ?_ _) (l2.trans (measure_mono (sub _ _)))
    rw [← b1, ← b0, tsub_le_iff_right]
    rw [qArea_inter]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro z ⟨h1, h2⟩
    rcases lt_or_ge ‖z‖ (Real.exp (D j / 2)) with h' | h'
    · exact Or.inr (mem_ball_zero_iff.2 h')
    · exact Or.inl ⟨h2, h', mem_ball_zero_iff.1 h1⟩

/-- **The areas of the half-disks converge.** -/
theorem Close.area_lim (N : Close γ f K D B w) (hγ : γ ∈ Ioo 0 2) (r : ℝ) :
    Tendsto (fun j => qArea γ (K j) (Metric.ball 0 (Real.exp (D j) * r))) atTop (𝓝 (qArea γ f (Metric.ball 0 r))) := by
  have hr := (N.grows.fin r).ne
  have d1 : ∀ σ : ℝ, Tendsto (fun j => ENNReal.ofReal (Real.exp (σ * (γ * del D B j)))) atTop (𝓝 1) := fun σ => by
    have := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ((N.del_lim.const_mul γ).const_mul σ))
    simpa using this
  have hz : Tendsto (fun j => Real.exp (-D j / 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall fun j => Real.exp_pos _⟩
    exact (tendsto_neg_atTop_atBot.comp N.far).atBot_div_const two_pos
  have h0 := N.grows.zero.comp hz
  have up := (N.small.add N.mid).add (ENNReal.Tendsto.mul_const (d1 1) (Or.inr hr) (b := qArea γ f (Metric.ball 0 r)))
  have lo := ENNReal.Tendsto.mul (d1 (-1)) (Or.inl one_ne_zero)
    (ENNReal.Tendsto.sub (tendsto_const_nhds (x := qArea γ f (Metric.ball 0 r)) (f := atTop)) h0 (Or.inl hr)) (Or.inr ENNReal.one_ne_top)
  simp only [add_zero, zero_add, one_mul, tsub_zero, neg_mul] at up lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ((N.two_bounds hγ).mono fun j h => h.2) ((N.two_bounds hγ).mono fun j h => h.1)

theorem Close.sphere_zero (N : Close γ f K D B w) (hγ : γ ∈ Ioo 0 2) : ∀ᶠ j in atTop, ∀ ρ, Real.exp (D j / 2) ≤ ρ → qArea γ (K j) (Metric.sphere 0 ρ) = 0 := by
  filter_upwards [N.agree, N.far.eventually_ge_atTop 2] with j hj hD ρ hρ
  have hh : (1 : ℝ) < ρ := (Real.one_lt_exp_iff.2 (by linarith)).trans_le hρ
  have hS : MeasurableSet (Metric.sphere (0 : ℂ) ρ ∩ points hWin) := Metric.isClosed_sphere.measurableSet.inter hWin.isOpen.measurableSet
  have hm : ∀ z ∈ Metric.sphere (0 : ℂ) ρ ∩ points hWin, 0 < z.im ∧ ‖z‖ = ρ := fun z hz => ⟨hz.2, mem_sphere_zero_iff_norm.1 hz.1⟩
  rw [qArea_inter, ← nonpos_iff_eq_zero]
  refine (area_out_le hγ (N.lim j) (N.good_dl hγ j) (N.cont j) hj hS (fun z hz => mem_out.2 ⟨(hm z hz).1, (hm z hz).2 ▸ hh⟩) (M := del D B j)
    fun z hz => N.bd_del hD (hm z hz).1 ((hm z hz).2 ▸ hρ)).1.trans (le_of_eq ?_)
  have h1 := sphere_null (μ := qArea γ (dl γ (Real.exp (-D j)) f)) (r := ρ) ?_ (one_pos.trans hh)
  · rw [measure_mono_null inter_subset_left h1, mul_zero]
  · have e : ∀ x, qArea γ (dl γ (Real.exp (-D j)) f) (Metric.ball 0 x) = qArea γ f (Metric.ball 0 (Real.exp (-D j) * x)) :=
      (area_dl (rule_of_good hγ N.good) (Real.exp_pos _)).2
    have hp := Real.exp_pos (-D j)
    simp only [e]
    refine ⟨fun x => N.grows.fin _, N.grows.cont.comp (by fun_prop) fun x hx => mul_pos hp hx, fun x hx y hy h => N.grows.mono (mul_pos hp hx) (mul_pos hp hy) (mul_lt_mul_of_pos_left h hp),
      N.grows.zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩), N.grows.top.comp (tendsto_id.const_mul_atTop hp)⟩
    · have : Tendsto (fun x => Real.exp (-D j) * x) (𝓝 0) (𝓝 (Real.exp (-D j) * 0)) := (continuous_const_mul _).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos hp hx

/-- **The scale of area one converges.** -/
theorem Close.scale (N : Close γ f K D B w) (hγ : γ ∈ Ioo 0 2) : ∃ s, 0 < s ∧ scaleOf (fun a => qArea γ f (Metric.ball 0 a)) ⊤ 1 = s ∧
    Tendsto (fun j => scaleOf (fun a => qArea γ (K j) (Metric.ball 0 a)) ⊤ 1 / Real.exp (D j)) atTop (𝓝 s) := by
  have hR := S05M4.isRoot_scaleOf (S05M4.root_grows N.grows one_pos ENNReal.one_lt_top)
  refine ⟨_, hR.pos, rfl, ?_⟩
  set s := scaleOf (fun a => qArea γ f (Metric.ball 0 a)) ⊤ 1
  have hs : 0 < s := hR.pos
  refine scale_lim N.grows.mono hR.pos hR.eq (fun k x y h => measure_mono (Metric.ball_subset_ball h)) (fun j => Real.exp_pos _) ?_ fun x _ => N.area_lim hγ x
  have hz : Tendsto (fun j => Real.exp (-D j / 2)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp N.far).atBot_div_const two_pos)
  filter_upwards [N.sphere_zero hγ, (N.area_lim hγ (2 * s)).eventually (gt_mem_nhds (N.grows.fin (2 * s))), hz.eventually (gt_mem_nhds (half_pos hs))] with j h1 h2 h3 x hx
  refine cont_at h2 (mul_lt_mul_of_pos_left hx.2 (Real.exp_pos _)) (h1 _ ?_)
  have hhalf : Real.exp (D j) * Real.exp (-D j / 2) = Real.exp (D j / 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [← hhalf]
  exact mul_le_mul_of_nonneg_left (h3.le.trans hx.1.le) (Real.exp_pos _).le

end MoT.S09B2B
