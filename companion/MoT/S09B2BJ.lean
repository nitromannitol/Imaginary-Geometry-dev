import MoT.S09B2BI
import MoT.S09B2BH
import MoT.S09B2BD

/-!
# Piece 9b2b, part J: one sample of the coupling (`12-inward.tex` lines 50 to 70)

`uc h` is the field in the area-one chart, as a Borel function of the field; it is `unitChart γ .area h` as soon as the area one is attained at exactly one
radius. `GrowK`: finite area of half-disks and infinite area. `close_of`: the glued fields satisfy `Close`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc Anc6 S03F3 S03F5 S09D2 S03S2

variable {γ d : ℝ}

/-! ## The chart as a Borel function -/

/-- The area of the half-disk of radius `a`. -/
def ar (γ : ℝ) (h : HField) (a : ℝ) : ℝ≥0∞ := qArea γ h (Metric.ball 0 a)

theorem ar_mono (h : HField) : Monotone (ar γ h) := fun _ _ hab => measure_mono (Metric.ball_subset_ball hab)

def uc (γ : ℝ) (h : HField) : HField := dl γ (scQ (ar γ h)) h

/-- A dilation by a Borel function of the field; stated for any function, because the scale must not be unfolded. -/
theorem measurable_dlf (γ : ℝ) {x : HField → ℝ} (h1 : Measurable x) (h0 : ∀ h, 0 < x h) : Measurable fun h : HField => dl γ (x h) h := by
  have h2 := S05M6.measurable_chg_family (Ω := HField) γ (U := hWin) (V := hWin) (F := fun h => mulChart (x h : ℂ))
    (fun h => conf_mul_half (h0 h)) fun z _ => (Complex.measurable_ofReal.comp h1).mul_const z
  have h3 : Measurable fun h : HField => ((h, h) : Fld hWin × HField) := measurable_id.prodMk measurable_id
  exact Measurable.comp (g := fun q : Fld hWin × HField => chg γ hWin (mulChart (x q.2 : ℂ)) q.1) h2 h3

theorem measurable_uc (γ : ℝ) : Measurable (uc γ) :=
  measurable_dlf γ (measurable_scQ fun _ => S05M4.measurable_area γ hWin measurableSet_ball) fun _ => scQ_pos _

theorem uc_eq {h : HField} {x : ℝ} (H : S05M4.IsRoot (ar γ h) 1 x) : unitChart γ .area h = uc γ h := by
  rw [unit_eq]; unfold uc
  rw [scQ_eq H]; congr 1
  exact S05M4.scaleOf_eq H

/-! ## Finite and infinite area -/

/-- Half-disks have finite area, the half-plane has infinite area. -/
def GrowK (γ : ℝ) (h : HField) : Prop := (∀ n : ℕ, ar γ h n < ⊤) ∧ ∀ N : ℕ, ∃ n : ℕ, (N : ℝ≥0∞) < ar γ h n

theorem measurableSet_growK (γ : ℝ) : MeasurableSet {h : HField | GrowK γ h} := by
  have hA : ∀ n : ℕ, Measurable fun h : HField => ar γ h n := fun n => S05M4.measurable_area γ hWin measurableSet_ball
  have e : {h : HField | GrowK γ h} = (⋂ n : ℕ, {h | ar γ h n < ⊤}) ∩ ⋂ N : ℕ, ⋃ n : ℕ, {h | (N : ℝ≥0∞) < ar γ h n} := by
    ext h; simp only [GrowK, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
  rw [e]
  exact (MeasurableSet.iInter fun n => measurableSet_lt (hA n) measurable_const).inter
    (.iInter fun N => .iUnion fun n => measurableSet_lt measurable_const (hA n))

theorem GrowK.fin {h : HField} (H : GrowK γ h) (r : ℝ) : ar γ h r < ⊤ := by
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact (ar_mono h hn).trans_lt (H.1 n)

theorem ar_shift {h : HField} (G : GoodK γ h) (c r : ℝ) : ar γ (shift h c) r = ENNReal.ofReal (Real.exp (γ * c)) * ar γ h r := by
  unfold ar; rw [(area_shift_any G.lim c).2]; rfl

theorem root_shift {h : HField} (G : GoodK γ h) (H : GrowK γ h) (c : ℝ) {x : ℝ} (hx : 0 < x) (h1 : ar γ (shift h c) x = 1) :
    S05M4.IsRoot (ar γ (shift h c)) 1 x := by
  refine root_of_rat (ar_mono _) (fun p q hp hpq => ?_) hx h1
  rw [ar_shift G, ar_shift G]
  have h0 : ENNReal.ofReal (Real.exp (γ * c)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine (ENNReal.mul_lt_mul_iff_right h0 ENNReal.ofReal_ne_top).2 ?_
  have hsub : Metric.ball (0 : ℂ) (p : ℝ) ⊆ Metric.ball 0 (q : ℝ) := Metric.ball_subset_ball (by exact_mod_cast hpq.le)
  have h2 := G.pos p q hp hpq
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet (H.fin p).ne] at h2
  exact tsub_pos_iff_lt.1 h2

/-- If circles have no area then area one is attained. -/
theorem exists_root {h : HField} (G : GoodK γ h) (H : GrowK γ h) (hs : ∀ r : ℝ, 0 < r → qArea γ h (Metric.sphere 0 r) = 0) (c : ℝ) :
    ∃ x, S05M4.IsRoot (ar γ (shift h c)) 1 x := by
  set κ := ENNReal.ofReal (Real.exp (γ * c)) with hκ
  have h0 : κ ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have ht : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  -- a small radius
  have h1 : Tendsto (fun n : ℕ => ar γ h (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hanti : Antitone fun n : ℕ => Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1)) := fun a b hab =>
      Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
                                                                            linarith))
    have h2 := tendsto_measure_iInter_atTop (μ := qArea γ h) (s := fun n : ℕ => Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1))) (fun n => (measurableSet_ball (x := (0 : ℂ)) (ε := 1 / ((n : ℝ) + 1))).nullMeasurableSet) hanti ⟨0, (H.fin _).ne⟩
    have h3 : qArea γ h (⋂ n : ℕ, Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1))) = 0 := by
      refine measure_mono_null (fun z hz => ?_) G.lim.1
      have hz0 : z = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
        exact (mem_ball_zero_iff.1 (mem_iInter.1 hz n)).not_gt hn
      rw [hz0]
      intro h4
      have h4 : (0 : ℝ) < (0 : ℂ).im := h4
      simp at h4
    rwa [h3] at h2
  have h2 := ENNReal.Tendsto.const_mul (a := κ) h1 (Or.inr ht)
  rw [mul_zero] at h2
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds one_pos)).exists
  -- a large radius
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 h0)
  obtain ⟨m, hm⟩ := H.2 N
  have h3 : 1 < κ * ar γ h m := by
    rw [← ENNReal.mul_inv_cancel h0 ht]
    exact (ENNReal.mul_lt_mul_iff_right h0 ht).2 (hN.trans hm)
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ (m : ℝ) := by
    by_contra hc
    exact (h3.trans_le (mul_le_mul_right (ar_mono h (not_le.1 hc).le) κ)).not_gt hn
  have hco : ContinuousOn (ar γ (shift h c)) (Icc (1 / ((n : ℝ) + 1)) m) := fun x hx => by
    refine (cont_at (R := x + 1) ?_ (lt_add_one x) ?_).continuousWithinAt
    · show ar γ (shift h c) (x + 1) < ⊤
      rw [ar_shift G]; exact ENNReal.mul_lt_top ht.lt_top (H.fin _)
    · rw [(area_shift_any G.lim c).2, Measure.smul_apply, hs x (hp.trans_le hx.1), smul_zero]
  obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc hle hco (show (1 : ℝ≥0∞) ∈ _ from ⟨by rw [ar_shift G]; exact hn.le, by rw [ar_shift G]; exact h3.le⟩)
  exact ⟨x, root_shift G H c (hp.trans_le hx.1) hx1⟩

/-- The growth is that of the wedge. -/
theorem grow_of (hγ : γ ∈ Ioo 0 2) {k f : HField} (G : GoodK γ k) (hf : Sk03.AreaGood γ f) (hg : Sk04.Grows fun x => qArea γ f (Metric.ball 0 x)) {D M : ℝ}
    {w : ℂ → ℝ} (hw : ContinuousOn w (points outH)) (hM : ∀ z ∈ points outH, Real.exp 1 ≤ ‖z‖ → |w z| ≤ M)
    (e : restrictField outH k = restrictField outH (dl γ (Real.exp (-D)) f) + regular outH w) : GrowK γ k := by
  set g := dl γ (Real.exp (-D)) f with hgdef
  have hG : Sk03.AreaGood γ g := (S03A4.area_chart hγ hf (conf_mul_half (Real.exp_pos _))).1
  have hb : ∀ x, qArea γ g (Metric.ball 0 x) = qArea γ f (Metric.ball 0 (Real.exp (-D) * x)) := (area_dl (rule_of_good hγ hf) (Real.exp_pos _)).2
  have e1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have ho : ∀ r, ann (Real.exp 1) r ⊆ points outH := fun r z hz => mem_out.2 ⟨hz.1, e1.trans_le hz.2.1⟩
  have hA := fun r => area_out_le hγ G.lim hG hw e (measurableSet_ann (Real.exp 1) r) (ho r) (M := M) fun z hz => hM z (ho r hz) hz.2.1
  have sub : ∀ r, ann (Real.exp 1) r ⊆ Metric.ball 0 r := fun r z hz => mem_ball_zero_iff.2 hz.2.2
  have cov : ∀ r, Metric.ball 0 r ∩ points hWin ⊆ Metric.closedBall 0 (Real.exp 1) ∪ ann (Real.exp 1) r := fun r z hz => by
    rcases le_total ‖z‖ (Real.exp 1) with h | h
    · exact Or.inl (mem_closedBall_zero_iff.2 h)
    · exact Or.inr ⟨hz.2, h, mem_ball_zero_iff.1 hz.1⟩
  have hfin : ∀ r, qArea γ g (Metric.ball 0 r) < ⊤ := fun r => by rw [hb]; exact hg.fin _
  refine ⟨fun n => ?_, fun N => ?_⟩
  · unfold ar
    rw [qArea_inter]
    refine (measure_mono (cov n)).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨G.fin, (hA n).1.trans_lt ?_⟩))
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono (sub _)).trans_lt (hfin _))
  · set κ := ENNReal.ofReal (Real.exp (-(γ * M)))
    have h0 : κ ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have ht : κ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc : qArea γ g (Metric.closedBall 0 (Real.exp 1)) < ⊤ := (measure_mono (Metric.closedBall_subset_ball (lt_add_one _))).trans_lt (hfin _)
    have hT : Tendsto (fun n : ℕ => qArea γ g (Metric.ball 0 (n : ℝ))) atTop (𝓝 ⊤) := by
      simp only [hb]
      exact hg.top.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (Real.exp_pos _))
    have hlt : qArea γ g (Metric.closedBall 0 (Real.exp 1)) + κ⁻¹ * N < ⊤ :=
      ENNReal.add_lt_top.2 ⟨hc, ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0)) (ENNReal.natCast_lt_top N)⟩
    obtain ⟨n, hn⟩ := (hT.eventually (lt_mem_nhds hlt)).exists
    refine ⟨n, lt_of_lt_of_le ?_ ((hA n).2.trans (measure_mono (sub _)))⟩
    by_contra hcon
    have h1 : qArea γ g (ann (Real.exp 1) n) ≤ κ⁻¹ * N := by
      have := mul_le_mul_right (not_lt.1 hcon) κ⁻¹
      rwa [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul] at this
    refine hn.not_ge ?_
    rw [qArea_inter]
    exact (measure_mono (cov n)).trans ((measure_union_le _ _).trans (add_le_add le_rfl h1))

/-- For large `j` the chart of the coupled field is the Borel one. -/
theorem Close.eventually_uc {f : HField} {k : ℕ → HField} {b D B : ℕ → ℝ} {w : ℕ → ℂ → ℝ} (N : Close γ f (fun j => shift (k j) (-b j)) D B w) (hγ : γ ∈ Ioo 0 2)
    (G : ∀ j, GoodK γ (k j)) (H : ∀ j, GrowK γ (k j)) : ∀ᶠ j in atTop, unitChart γ .area (shift (k j) (-b j)) = uc γ (shift (k j) (-b j)) := by
  obtain ⟨s, hs, -, hl⟩ := N.scale hγ
  have hE : Tendsto (fun j => Real.exp (D j)) atTop atTop := Real.tendsto_exp_atTop.comp N.far
  filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hs)), hE.eventually_ge_atTop (2 / s)] with j h1 h2
  have hp := Real.exp_pos (D j)
  have h3 : 1 < scaleOf (fun a => qArea γ (shift (k j) (-b j)) (Metric.ball 0 a)) ⊤ 1 := by
    have h4 := (lt_div_iff₀ hp).1 h1
    refine lt_of_le_of_lt ?_ h4
    calc (1 : ℝ) = s / 2 * (2 / s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (half_pos hs).le
  have hne : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ qArea γ (shift (k j) (-b j)) (Metric.ball 0 a) = 1}.Nonempty := by
    by_contra hc
    unfold scaleOf at h3
    rw [ite_eq_right hc] at h3
    exact lt_irrefl _ h3
  obtain ⟨x, hx, -, hx1⟩ := hne
  exact uc_eq (root_shift (G j) (H j) _ hx hx1)

end MoT.S09B2B
