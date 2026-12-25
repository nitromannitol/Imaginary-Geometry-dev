import MoT.S15A51E
import MoT.S15A51G
import MoT.Sk06JoinA

/-!
# 15.A51, part F: the limit for a fixed height

* `fail_wedge`: for the unit wedge of weight `k + 2` the probability of failure on radius `R` tends to `0` as `R → ∞`.
* `mean_shift`: the mean of the record of the field `G + b` tends to the mean under `P_w` as `b → ∞` (11.Za2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A51

variable {γ w C R L : ℝ} {Ψ : ℝ × Fld (ballWin hWin 1) × Curve → Chain (Bead γ)} {S : Set (ℝ × Fld (ballWin hWin 1) × Curve)}
  {f : Chain (Bead γ) → ℝ}

/-! ## The unit chart and the zoom are dilations -/

theorem scaleOf_unique {A : ℝ → ℝ≥0∞} {m : ℝ≥0∞} (h : ∃! x : ℝ, 0 < x ∧ A x = m) : 0 < scaleOf A ⊤ m := by
  obtain ⟨x, ⟨h0, hx⟩, hu⟩ := h
  have e : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ A a = m} = {x} := by
    ext y
    exact ⟨fun hy => hu y ⟨hy.1, hy.2.2⟩, fun hy => by rw [mem_singleton_iff.1 hy]; exact ⟨h0, ENNReal.ofReal_lt_top, hx⟩⟩
  unfold scaleOf
  rw [e, ite_eq_left (singleton_nonempty x), csInf_singleton]
  exact h0

theorem size_left (h : HField) (a : ℝ) : (Gauge.len .left).size γ univ h a = qLen γ h (Ico (-a) 0) := by
  have e1 : {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ (univ : Set ℂ)} = {0}ᶜ := by ext x; simp
  have e2 : {x : ℝ | 0 < Side.left.sign * x ∧ Side.left.sign * x ≤ a} = Ico (-a) 0 := by
    ext x
    show 0 < (-1 : ℝ) * x ∧ (-1 : ℝ) * x ≤ a ↔ -a ≤ x ∧ x < 0
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  show qLenOn γ {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ (univ : Set ℂ)} h {x : ℝ | 0 < Side.left.sign * x ∧ Side.left.sign * x ≤ a} = _
  rw [e1, e2]; rfl

theorem unit_mv (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ h ∂thickField γ W,
    (∃ a : ℝ, 0 < a ∧ unitChart γ (.len .left) h = mv γ a 0 h) ∧ ∀ m : ℝ, 0 < m → ∃ a : ℝ, 0 < a ∧ qLen γ h (Ico (-a) 0) = ENNReal.ofReal m := by
  filter_upwards [((MoT.Sk06.gauge hγ).1 W (.len .left) hW).2] with h hh
  refine ⟨⟨_, scaleOf_unique (by simpa using hh.1 1 one_pos), rfl⟩, fun m hm => ?_⟩
  obtain ⟨a, ⟨ha, e⟩, -⟩ := hh.1 m hm
  exact ⟨a, ha, by rw [← size_left]; exact e⟩

theorem fine_unit (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : Fine γ (thickField γ W) (unitChart γ (.len .left)) := by
  refine ⟨((MoT.Sk06.gauge hγ).1 W (.len .left) hW).1, ?_⟩
  filter_upwards [unit_mv hγ hW, rule_thick hγ hW] with h hh H R hR
  obtain ⟨a, ha, e⟩ := hh.1
  rw [e, chg_mv ha hR]
  exact readings_move H (mul_pos ha hR) 0

theorem measurable_zoomB (b : ℝ) : Measurable (zoom γ (.len .left) 1 b) :=
  Measurable.comp (g := fun q : ℝ × ℝ × HField => zoom γ (.len .left) q.1 q.2.1 q.2.2) (f := fun h : HField => ((1 : ℝ), b, h))
    (S11ZA.measurable_zoom .left) (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem zoom_mv (b : ℝ) (h : HField) : ∃ a : ℝ, 0 < a ∧ zoom γ (.len .left) 1 b h = mv γ a b h :=
  ⟨_, S11ZA.zoomScale_pos .left 1 b h, rfl⟩

theorem fine_zoom (hγ : γ ∈ Ioo 0 2) (b : ℝ) : Fine γ (modelH 0) (zoom γ (.len .left) 1 b) := by
  refine ⟨(measurable_zoomB b).aemeasurable, ?_⟩
  filter_upwards [rule_model hγ] with h H R hR
  obtain ⟨a, ha, e⟩ := zoom_mv (γ := γ) b h
  rw [e, chg_mv ha hR]
  exact readings_move H (mul_pos ha hR) b

/-- The zoom is a dilation of the shifted field. -/
theorem mean_zoom (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hf : Measurable f) (b : ℝ) (h : HField) :
    mean γ w f (zoom γ (.len .left) 1 b h) = mean γ w f (shift h b) := by
  obtain ⟨a, ha, e⟩ := zoom_mv (γ := γ) b h
  have e1 : chg γ hWin (mulChart ((1 : ℝ) : ℂ)) h = h := by
    have := mv_one γ h
    unfold mv at this
    rwa [shift_zero] at this
  have e2 : shift h b = mv γ 1 b h := by unfold mv; rw [e1]
  rw [e, e2, ← mean_dil hγ hw hw' hf ha (mv γ 1 b h), chg_mv one_pos ha, one_mul]

/-! ## Failure -/

/-- **For the unit wedge the test succeeds on a large radius**: the stub has a contact, and the length up to its preimage is large. -/
theorem fail_wedge (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hL : 0 < L) (hr : Reader γ L Ψ S) :
    Tendsto (fun n : ℕ => ∫ h, probe γ w (bad S) ((n : ℝ) + 1) (unitChart γ (.len .left) h) ∂thickField γ (γ ^ 2 + 2)) atTop (𝓝 0) := by
  have hW : γ ^ 2 / 2 ≤ γ ^ 2 + 2 := by nlinarith [sq_nonneg γ]
  have := prob_arm hγ w
  have hb : Measurable (bad S) := measurable_const.indicator hr.test.compl
  have hn0 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hF := fine_unit hγ hW
  have hB : ∀ n : ℕ, ∀ᵐ h ∂thickField γ (γ ^ 2 + 2), ∀ᵐ c ∂arm γ w,
      S15A4.BanksRead γ 1 (chg γ hWin (mulChart (((n : ℝ) + 1 : ℝ) : ℂ)) (unitChart γ (.len .left) h)) c := fun n => by
    refine banks_wedge hγ hw hw' ((measurable_chg γ (conf_mul_half (hn0 n))).comp_aemeasurable hF.1) ?_
    filter_upwards [unit_mv hγ hW] with h hh
    obtain ⟨a, ha, e⟩ := hh.1
    show Bead.of γ (chg γ hWin (mulChart (((n : ℝ) + 1 : ℝ) : ℂ)) (unitChart γ (.len .left) h)) = _
    rw [bead_dil (hn0 n), e]
    unfold mv
    rw [shift_zero, bead_dil ha]
  rw [show (0 : ℝ) = ∫ _h : HField, (0 : ℝ) ∂thickField γ (γ ^ 2 + 2) by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((measurable_probe hγ hb abs_bad (hn0 n)).comp_aemeasurable hF.1).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun h => abs_mean_le _ fun c => abs_bad _) ?_
  filter_upwards [unit_mv hγ hW, rule_thick hγ hW, ae_all_iff.2 fun n : ℕ => Fine.null hγ hw hw' hF.1 (hn0 n),
    ae_all_iff.2 hB] with h hh H hn hB'
  obtain ⟨⟨a, ha, e⟩, hm⟩ := hh
  obtain ⟨a0, ha0, e0⟩ := hm (L + 1) (by linarith)
  unfold probe
  rw [show (0 : ℝ) = ∫ _c : Curve, (0 : ℝ) ∂arm γ w by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hb.comp ((measurable_seen (hn0 n)).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun c => abs_bad _) ?_
  filter_upwards [ae_arm hγ hw hw', ae_all_iff.2 hn, ae_all_iff.2 hB'] with c hc hc' hB''
  obtain ⟨y, hy, hy'⟩ := hc.2 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (a0 / (a * y))
  have hN' : a0 < N * (a * y) := (div_lt_iff₀ (mul_pos ha hy)).1 hN
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hNn
  have hNn' : (N : ℝ) ≤ n := Nat.cast_le.2 hNn
  have ha' : 0 < a * ((n : ℝ) + 1) := mul_pos ha (hn0 n)
  have ek : chg γ hWin (mulChart (((n : ℝ) + 1 : ℝ) : ℂ)) (unitChart γ (.len .left) h) = mv γ (a * ((n : ℝ) + 1)) 0 h := by
    rw [e, chg_mv ha (hn0 n)]
  have h0 := hc' n
  have h4 := hB'' n
  have key : ENNReal.ofReal (L + 1) ≤ qLen γ (mv γ (a * ((n : ℝ) + 1)) 0 h) (Ioo (-y) 0) := by
    rw [len_move H ha', mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, ← e0]
    refine measure_mono fun x hx => ⟨(a * ((n : ℝ) + 1))⁻¹ * x, ⟨?_, ?_⟩, mul_inv_cancel_left₀ ha'.ne' x⟩
    · have h3 : a0 < a * ((n : ℝ) + 1) * y := hN'.trans_le (by nlinarith [mul_pos ha hy])
      rw [inv_mul_eq_div, lt_div_iff₀ ha']
      linarith [hx.1]
    · exact mul_neg_of_pos_of_neg (inv_pos.2 ha') hx.2
  have h1 : seen γ ((n : ℝ) + 1) (unitChart γ (.len .left) h, c) ∈ S := by
    unfold seen
    simp only [ek] at h0 h4 ⊢
    exact (hr.read _ c hc.1 (readings_move H ha' 0) h0).2 h4 y hy hy' key
  unfold bad
  rw [indicator_of_notMem (by simpa using h1)]

/-! ## The limit -/

/-- **The mean of the record of the field `G + b`** tends to the mean under `P_w`. -/
theorem mean_shift (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hL : 0 < L) (hf : Measurable f) (hC0 : 0 < C) (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun b : ℝ => ∫ h, mean γ w (fun x => f (Sk15.record γ L x)) (shift h b) ∂modelH 0) atTop
      (𝓝 (∫ x, f (Sk15.record γ L x) ∂auxLaw γ w)) := by
  have := prob_arm hγ w
  have hk := (flow hγ).1
  have hW : γ ^ 2 / 2 ≤ γ ^ 2 + 2 := by linarith
  obtain ⟨Ψ, S, hr⟩ := exists_reader hγ hL
  have hrec : Measurable fun x : Chain (Bead γ) => f (Sk15.record γ L x) := hf.comp ((S15A4.records hγ).1 L)
  have hg : Measurable (good f Ψ S) := (hf.comp hr.meas).indicator hr.test
  have hb : Measurable (bad S) := measurable_const.indicator hr.test.compl
  have hU := fine_unit hγ hW
  have hZ := fun b => fine_zoom hγ b
  have hQ : (0 : ℝ) < Q γ := by have := hγ.1; unfold Q QuantumZipper.Qc; positivity
  -- the limit
  have eI : ∫ x, f (Sk15.record γ L x) ∂auxLaw γ w =
      ∫ h, mean γ w (fun x => f (Sk15.record γ L x)) (unitChart γ (.len .left) h) ∂thickField γ (γ ^ 2 + 2) := by
    rw [← mean_wedge hγ hw hw' hrec fun x => hC _]
    refine integral_congr_ae ?_
    filter_upwards [unit_mv hγ hW] with h hh
    obtain ⟨a, ha, e⟩ := hh.1
    show mean γ w _ h = mean γ w _ _
    rw [e]
    unfold mv
    rw [shift_zero, mean_dil hγ hw hw' hrec ha]
  -- the distance in total variation on radius `R`
  let t : ℝ → ℝ → ℝ := fun R b => (QuantumZipper.TV.tvDist (((modelH 0).map (zoom γ (.len .left) 1 b)).map (near R))
    ((unitWedge γ (γ ^ 2 + 2) (.len .left)).map (near R))).toReal
  have ht : ∀ R, 0 < R → Tendsto (t R) atTop (𝓝 0) := fun R hR => by
    have h1 := (MoT.S11ZA2.zoom_model hγ hQ .left one_pos).2.2 R hR
    rw [mul_zero, sub_zero] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    refine h2.congr fun b => ?_
    show _ = (QuantumZipper.TV.tvDist _ _).toReal
    rw [Measure.map_map (S11ZG.measurable_near R) (measurable_zoomB b)]
    rfl
  have pU : IsProbabilityMeasure (unitWedge γ (γ ^ 2 + 2) (.len .left)) := by unfold unitWedge; infer_instance
  have tv : ∀ {G : ℝ × Fld (ballWin hWin 1) × Curve → ℝ} {D : ℝ}, Measurable G → 0 < D → (∀ x, |G x| ≤ D) → ∀ {R : ℝ}, 0 < R → ∀ b,
      |∫ h, probe γ w G R (zoom γ (.len .left) 1 b h) ∂modelH 0 -
        ∫ h, probe γ w G R (unitChart γ (.len .left) h) ∂thickField γ (γ ^ 2 + 2)| ≤ 2 * D * t R b := fun {G D} hG hD0 hD {R} hR b => by
    have pZ : IsProbabilityMeasure ((modelH 0).map (zoom γ (.len .left) 1 b)) := inferInstance
    have hp : Measurable (probe γ w G R) := measurable_probe hγ hG hD hR
    have := probe_tv (w := w) hγ hG hD0 hD hR ((modelH 0).map (zoom γ (.len .left) 1 b)) (unitWedge γ (γ ^ 2 + 2) (.len .left))
    rw [integral_map (hZ b).1 hp.aestronglyMeasurable] at this
    unfold unitWedge at this
    rw [integral_map hU.1 hp.aestronglyMeasurable] at this
    exact this
  rw [eI, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := ((fail_wedge hγ hw hw' hL hr).eventually (gt_mem_nhds (show (0 : ℝ) < ε / (4 * C) by positivity))).exists
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [(ht _ hR).eventually (gt_mem_nhds (show (0 : ℝ) < ε / (8 * C) by positivity))] with b hbt
  have e1 : ∫ h, mean γ w (fun x => f (Sk15.record γ L x)) (shift h b) ∂modelH 0 =
      ∫ h, mean γ w (fun x => f (Sk15.record γ L x)) (zoom γ (.len .left) 1 b h) ∂modelH 0 := by
    simp only [mean_zoom hγ hw hw' hrec]
  have a1 := abs_le.1 (mean_probe hγ hw hw' hf hC0 hC hr (hZ b) hR)
  have a2 := abs_le.1 (mean_probe hγ hw hw' hf hC0 hC hr hU hR)
  have a3 := abs_le.1 (tv hg hC0 (abs_good hC0 hC) hR b)
  have a4 := abs_le.1 (tv hb one_pos abs_bad hR b)
  rw [lt_div_iff₀ (by positivity)] at hn hbt
  rw [Real.dist_eq, e1, abs_lt]
  have a5 := mul_le_mul_of_nonneg_left a4.2 hC0.le
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end MoT.S15A51
