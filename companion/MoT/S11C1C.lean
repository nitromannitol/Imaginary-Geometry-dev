import MoT.S11TA
import MoT.S11ZA2D

/-!
# 11.C2, part C: lengths in charts, and the scale of the zoom at a large height

One field `h` whose length on the edge `E` follows all charts (`EdgeRule`), has no atoms, is positive on open sets and finite on intervals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11C1

open Anc

variable {γ : ℝ} {E I : Set ℝ} {h : HField}

theorem regular_zero_add (h : HField) : h + regular hWin (fun _ => (0 : ℝ)) = h := by rw [Lib.N25_2.regular_zero, add_zero]

/-- The rule of the length without an addition. -/
theorem rule0 (H : EdgeRule γ hWin E h) {ψ : ℂ → ℂ} {g : ℝ → ℝ} (hψ : EdgeChart ψ hWin hWin I E g) {B : Set ℝ} (hB : B ⊆ I)
    (hBm : MeasurableSet B) : qLenOn γ I (chg γ hWin ψ h) B = qLenOn γ E h (g '' B) := by
  have h1 := (H (fun _ => 0) continuousOn_const hWin ψ I g hψ).2.2 B hB hBm
  rw [regular_zero_add] at h1
  simpa [edgeLen_half] using h1

theorem flat (hI : IsOpen I) : FlatEdge hWin I := ⟨hI, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

theorem conf_aff {ε : ℝ} (hε : 0 < ε) (x : ℝ) : Conf (fun z : ℂ => x + ε * z) hWin hWin where
  diff := by fun_prop
  inj := fun z _ z' _ e => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') (add_left_cancel e)
  maps z hz := by
    show 0 < ((x : ℂ) + ε * z).im
    have : 0 < z.im := hz
    simpa using mul_pos hε this

/-- Affine charts. -/
theorem chart_aff {ε : ℝ} (hε : 0 < ε) (x : ℝ) (hI : IsOpen I) (hE : ∀ v ∈ I, x + ε * v ∈ E) :
    EdgeChart (fun z : ℂ => x + ε * z) hWin hWin I E fun v => x + ε * v := by
  refine ⟨conf_aff hε x, flat hI, fun v hv => ⟨hE v hv, ?_⟩⟩
  have h1 : Continuous fun z : ℂ => (x : ℂ) + ε * z := by fun_prop
  have h2 := (h1.tendsto (v : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  simpa using h2

/-- The zoom at `x` in one affine chart. -/
theorem zoom_aff (γ x : ℝ) {ε : ℝ} (hε : 0 < ε) (b : ℝ) (h : HField) :
    rescale γ ε b (atRoot γ x h) = shift (chg γ hWin (fun z : ℂ => x + ε * z) h) b := by
  have c1 : Conf (fun z : ℂ => z + (x : ℂ)) hWin hWin := by
    have := conf_aff one_pos x
    simpa [add_comm] using this
  unfold rescale atRoot
  rw [chg_comp γ c1 (conf_mul_half hε)]
  congr 2
  funext z
  show (ε : ℂ) * z + x = x + ε * z
  ring

/-- Lengths in the zoom at `x`. -/
theorem zoom_len (H : EdgeRule γ hWin E h) {x ε : ℝ} (hε : 0 < ε) (b : ℝ) (hI : IsOpen I) (hE : ∀ v ∈ I, x + ε * v ∈ E)
    {B : Set ℝ} (hB : B ⊆ I) (hBm : MeasurableSet B) :
    qLenOn γ I (rescale γ ε b (atRoot γ x h)) B =
      ENNReal.ofReal (Real.exp (γ / 2 * b)) * qLenOn γ E h ((fun v => x + ε * v) '' B) := by
  rw [zoom_aff γ x hε, S11T.qLenOn_shift hI, Measure.smul_apply, smul_eq_mul, rule0 H (chart_aff hε x hI hE) hB hBm]

/-- What is used of a length `ν` on the edge `E`. -/
structure Fine (E : Set ℝ) (ν : Measure ℝ) : Prop where
  atom : ∀ x, ν {x} = 0
  fin : ∀ x x', ν (Icc x x') < ⊤
  pos : ∀ x x', x < x' → Ioo x x' ⊆ E → 0 < ν (Ioo x x')

variable {ν : Measure ℝ}

theorem Fine.of (hd : diffuseSupport E ν) (hf : ∀ x x', ν (Icc x x') < ⊤) : Fine E ν :=
  ⟨hd.1, hf, fun _ _ hx hE => hd.2 _ hE isOpen_Ioo (nonempty_Ioo.2 hx)⟩

/-- The part of the side `s` of `x` at distance at most `a`. -/
def arc (s : Side) (x a : ℝ) : Set ℝ := {v | 0 < s.sign * (v - x) ∧ s.sign * (v - x) ≤ a}

theorem arc_left (x a : ℝ) : arc .left x a = Ico (x - a) x := by
  ext v; simp only [arc, Side.sign, mem_ofPred_eq, mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem arc_right (x a : ℝ) : arc .right x a = Ioc x (x + a) := by
  ext v; simp only [arc, Side.sign, mem_ofPred_eq, mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem measurableSet_arc (s : Side) (x a : ℝ) : MeasurableSet (arc s x a) := by
  cases s
  · rw [arc_left]; exact measurableSet_Ico
  · rw [arc_right]; exact measurableSet_Ioc

theorem Fine.prim (H : Fine E ν) : ∃ F : ℝ → ℝ, Continuous F ∧ ∀ c d, c ≤ d → ν (Ioc c d) = ENNReal.ofReal (F d - F c) := by
  have : NullSingletonClass ν := ⟨H.atom⟩
  have hi : ∀ a b, IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) ν a b := fun a b => by
    rw [intervalIntegrable_iff]
    exact integrableOn_const ((measure_mono Ioc_subset_Icc_self).trans_lt (H.fin (min a b) (max a b))).ne
  refine ⟨fun d => ∫ _ in (0 : ℝ)..d, (1 : ℝ) ∂ν, intervalIntegral.continuous_primitive hi 0, fun c d hcd => ?_⟩
  rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _), intervalIntegral.integral_of_le hcd, setIntegral_const, smul_eq_mul,
    mul_one, Measure.real, ENNReal.ofReal_toReal ((measure_mono Ioc_subset_Icc_self).trans_lt (H.fin c d)).ne]

theorem Fine.co (H : Fine E ν) (c d : ℝ) : ν (Ico c d) = ν (Ioc c d) := by
  have : NullSingletonClass ν := ⟨H.atom⟩
  exact measure_congr (Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm)

/-- The size of the arc is continuous in its length. -/
theorem Fine.cont (H : Fine E ν) (s : Side) (x : ℝ) : ContinuousOn (fun a => ν (arc s x a)) (Ici 0) := by
  obtain ⟨F, hF, hν⟩ := H.prim
  cases s
  · refine ContinuousOn.congr (f := fun a => ENNReal.ofReal (F x - F (x - a))) (Continuous.continuousOn ?_) fun a ha => ?_
    · exact ENNReal.continuous_ofReal.comp (continuous_const.sub (hF.comp (continuous_const.sub continuous_id)))
    · have ha : 0 ≤ a := ha
      show ν (arc .left x a) = _
      rw [arc_left, H.co, hν _ _ (by linarith)]
  · refine ContinuousOn.congr (f := fun a => ENNReal.ofReal (F (x + a) - F x)) (Continuous.continuousOn ?_) fun a ha => ?_
    · exact ENNReal.continuous_ofReal.comp ((hF.comp (continuous_const.add continuous_id)).sub continuous_const)
    · have ha : 0 ≤ a := ha
      show ν (arc .right x a) = _
      rw [arc_right, hν _ _ (by linarith)]

/-- Half-open intervals of positive length in the edge. -/
theorem Fine.lt_left (H : Fine E ν) {c c' d : ℝ} (hc : c < c') (hd : c' ≤ d) (hE : Ioo c c' ⊆ E) : ν (Ico c' d) < ν (Ico c d) := by
  have e : ν (Ico c d) = ν (Ico c c') + ν (Ico c' d) := by
    rw [← measure_union (Set.disjoint_left.2 fun v h1 h2 => absurd h1.2 (not_lt.2 h2.1)) measurableSet_Ico, Ico_union_Ico_eq_Ico hc.le hd]
  rw [e]
  rw [add_comm]
  exact ENNReal.lt_add_right ((measure_mono Ico_subset_Icc_self).trans_lt (H.fin _ _)).ne
    ((H.pos _ _ hc hE).trans_le (measure_mono Ioo_subset_Ico_self)).ne'

theorem Fine.lt_right (H : Fine E ν) {c d d' : ℝ} (hd : c ≤ d) (hc : d < d') (hE : Ioo d d' ⊆ E) : ν (Ioc c d) < ν (Ioc c d') := by
  have e : ν (Ioc c d') = ν (Ioc d d') + ν (Ioc c d) := by
    rw [← measure_union (Set.disjoint_left.2 fun v h1 h2 => absurd h1.1 (not_lt.2 h2.2)) measurableSet_Ioc, union_comm,
      Ioc_union_Ioc_eq_Ioc hd hc.le]
  rw [e]
  rw [add_comm]
  exact ENNReal.lt_add_right ((measure_mono Ioc_subset_Icc_self).trans_lt (H.fin _ _)).ne
    ((H.pos _ _ hc hE).trans_le (measure_mono Ioo_subset_Ioc_self)).ne'

theorem Fine.mono (H : Fine E ν) (s : Side) {x r : ℝ} (hE : ∀ v, v ≠ 0 → |v| < r → x + v ∈ E) :
    StrictMonoOn (fun a => ν (arc s x a)) (Ico 0 r) := by
  intro a ha a' ha' haa
  cases s
  · simp only [arc_left]
    refine H.lt_left (by linarith) (by linarith [ha.1]) fun v hv => ?_
    have := hE (v - x) (by linarith [hv.2, ha.1] : v - x < 0).ne (abs_lt.2 ⟨by linarith [hv.1, ha'.2], by linarith [hv.2, ha.1, ha'.1, ha'.2]⟩)
    simpa using this
  · simp only [arc_right]
    refine H.lt_right (by linarith [ha.1]) (by linarith) fun v hv => ?_
    have := hE (v - x) (by linarith [hv.1, ha.1] : 0 < v - x).ne' (abs_lt.2 ⟨by linarith [hv.1, ha.1, ha'.2], by linarith [hv.2, ha'.2]⟩)
    simpa using this

theorem level_tendsto (hγ : 0 < γ) : Tendsto (fun b : ℝ => ENNReal.ofReal (Real.exp (-(γ / 2) * b))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => -(γ / 2) * b) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
  have := (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp h1)
  rwa [ENNReal.ofReal_zero] at this

/-- **The scale at a large height**: it is below the radius of the gauge, and the arc has the length `e^{-γb/2}` before the zoom. -/
theorem scale_spec (hγ : 0 < γ) (H : EdgeRule γ hWin E h) (hν : Fine E (qLenOn γ E h)) (s : Side) {x r : ℝ} (hr : 0 < r)
    (hE : ∀ v, v ≠ 0 → |v| < r → x + v ∈ E) :
    ∀ᶠ b in atTop, 0 < zoomScale γ (.len s) r b (atRoot γ x h) ∧ zoomScale γ (.len s) r b (atRoot γ x h) < r ∧
      qLenOn γ E h (arc s x (zoomScale γ (.len s) r b (atRoot γ x h))) = ENNReal.ofReal (Real.exp (-(γ / 2) * b)) := by
  set ν := qLenOn γ E h with hνd
  have hm := hν.mono s hE
  have z0 : ν (arc s x 0) = 0 := by
    have : arc s x 0 = ∅ := eq_empty_of_forall_notMem fun v hv => absurd hv.1 (not_lt.2 hv.2)
    rw [this, measure_empty]
  have hhalf : r / 2 ∈ Ico 0 r := ⟨by linarith, by linarith⟩
  have hpos : 0 < ν (arc s x (r / 2)) := z0 ▸ hm ⟨le_rfl, hr⟩ hhalf (by linarith)
  filter_upwards [(level_tendsto hγ).eventually (gt_mem_nhds hpos)] with b hb
  set m := ENNReal.ofReal (Real.exp (-(γ / 2) * b)) with hmd
  have m0 : 0 < m := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  obtain ⟨c, hc, hcm⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ r / 2) ((hν.cont s x).mono Icc_subset_Ici_self)
    (show m ∈ Icc (ν (arc s x 0)) (ν (arc s x (r / 2))) from ⟨by rw [z0]; exact m0.le, hb.le⟩)
  have hcm : ν (arc s x c) = m := hcm
  have hc0 : 0 < c := hc.1.lt_of_ne fun e => m0.ne' (by rw [← hcm, ← e, z0])
  have hcr : c < r := by linarith [hc.2]
  have hJo : IsOpen (S11ZA2.Jw (Metric.ball (0 : ℂ) r)) := S11ZA2.open_Jw Metric.isOpen_ball
  have hsize : ∀ a, 0 < a → a < r → (Gauge.len s).size γ (Metric.ball 0 r) (atRoot γ x h) a = ν (arc s x a) := fun a _ har => by
    have hch : EdgeChart (fun z : ℂ => z + (x : ℂ)) hWin hWin (S11ZA2.Jw (Metric.ball (0 : ℂ) r)) E fun v => x + v := by
      have := chart_aff (I := S11ZA2.Jw (Metric.ball (0 : ℂ) r)) (E := E) one_pos x hJo fun v hv => by
        rw [one_mul]; exact hE v hv.1 (by simpa using hv.2)
      simpa [add_comm] using this
    rw [S11ZA2.size_eq, edgeLen_half]
    unfold atRoot
    rw [rule0 H hch (fun v hv => ⟨S11ZA2.bk_ne hv, ?_⟩) (S11ZA2.measurableSet_bk s a)]
    · congr 1
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by rw [add_sub_cancel_left]; exact hu.1, by rw [add_sub_cancel_left]; exact hu.2⟩
      · exact fun hv => ⟨v - x, hv, by ring⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (S11ZA2.bk_abs hv).trans_lt har
  have key : zoomScale γ (.len s) r b (atRoot γ x h) = c := by
    refine S11ZA2.scaleOf_single hc0 ((ENNReal.ofReal_lt_ofReal_iff hr).2 hcr) fun a ha har => ?_
    have har : a < r := (ENNReal.ofReal_lt_ofReal_iff hr).1 har
    rw [hsize a ha har]
    show ν (arc s x a) = m ↔ a = c
    rw [← hcm]
    exact hm.injOn.eq_iff ⟨ha.le, har⟩ ⟨hc0.le, hcr⟩
  rw [key]
  exact ⟨hc0, hcr, hcm⟩

end MoT.S11C1
