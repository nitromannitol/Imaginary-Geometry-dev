import IGBlueprint.Lib.N63_2FinFld
import IGBlueprint.Lib.N27_1FinBkD
import IGBlueprint.Lib.N29_13FinOch

/-!
# Node 63.2: the secant lift of the outer chart near a boundary point

`near x r`: the half disc at the real point `x`. `pairs_const`: two secant lifts of one map on it differ by a constant. `chart_lift`: the
secant lift built from the lens, the exponential and the inversion. `chart_const`: a secant lift whose diagonal is the derivative lift
found in `native_lift` is this one plus a known constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_2Fin
open IGBlueprint
open IGBlueprint.Lib.N27_3Fin (argOf_arg argOf_mul argOf_neg pairLift_comp)

variable {x r : ℝ} {l : Lens} {F : ℂ → ℂ} {L M : ℂ → ℂ → ℝ}

def near (x r : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ ‖w - x‖ < r}

theorem near_convex : Convex ℝ (near x r) := by
  have h : near x r = {w : ℂ | 0 ≤ w.im} ∩ ball (x : ℂ) r := by
    ext w; simp only [near, mem_ofPred_eq, mem_inter_iff, mem_ball, dist_eq_norm]
  rw [h]
  exact (convex_halfSpace_im_ge 0).inter (convex_ball _ _)

theorem near_closure : near x r ⊆ closure H := fun _ hw => N29_7Fin.mem_clH.2 hw.1

theorem near_ne (h : r ≤ |x|) {w : ℂ} (hw : w ∈ near x r) : w ≠ 0 := fun h0 => by
  have h1 := hw.2
  rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h1
  linarith

/-- **Two secant lifts on the half disc differ by a constant.** -/
theorem pairs_const (hr : 0 < r) (hL : PairLift (near x r) F L) (hM : PairLift (near x r) F M) :
    ∃ C : ℝ, ∀ p ∈ near x r, ∀ q ∈ near x r, p ≠ q → L p q = M p q + C := by
  set D : Set (ℂ × ℂ) := {z | z.1 ∈ near x r ∧ z.2 ∈ near x r ∧ z.1 ≠ z.2} with hD
  set P : Set (ℂ × ℂ) := {z | z.1 ∈ near x r ∧ z.2 ∈ near x r ∧ z.1.im < z.2.im} with hP
  have hPD : P ⊆ D := fun z hz => ⟨hz.1, hz.2.1, fun h => hz.2.2.ne (congrArg Complex.im h)⟩
  have hconv : Convex ℝ P := by
    intro y hy z hz a b ha hb hab
    refine ⟨near_convex hy.1 hz.1 ha hb hab, near_convex hy.2.1 hz.2.1 ha hb hab, ?_⟩
    have h1 := hy.2.2
    have h2 := hz.2.2
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · nlinarith
  have hc : ContinuousOn (fun z : ℂ × ℂ => L z.1 z.2 - M z.1 z.2) D := hL.1.sub hM.1
  have hx : (x : ℂ) ∈ near x r := ⟨by simp, by simpa using hr⟩
  have hx' : (x : ℂ) + (r / 2 : ℝ) * Complex.I ∈ near x r := by
    refine ⟨by simp; linarith, ?_⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hP0 : ((x : ℂ), (x : ℂ) + (r / 2 : ℝ) * Complex.I) ∈ P := ⟨hx, hx', by simp; linarith⟩
  set C : ℝ := L (x : ℂ) ((x : ℂ) + (r / 2 : ℝ) * Complex.I) - M (x : ℂ) ((x : ℂ) + (r / 2 : ℝ) * Complex.I) with hC
  have h1 : ∀ z ∈ P, L z.1 z.2 - M z.1 z.2 = C := fun z hz =>
    N29_1.connected_turn_constant hconv.isPreconnected (hc.mono hPD) (fun y hy =>
      N27_1Fin.argOf_diff (hL.2 _ hy.1 _ hy.2.1 (hPD hy).2.2).1 (hM.2 _ hy.1 _ hy.2.1 (hPD hy).2.2).1) hz hP0
  have h2 : ∀ p ∈ near x r, ∀ q ∈ near x r, p ≠ q → p.im ≤ q.im → L p q - M p q = C := fun p hp q hq hpq hle => by
    have t1 : Tendsto (fun ε : ℝ => (p, q + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (p, q)) := by
      have : Continuous fun ε : ℝ => (p, q + (ε : ℂ) * Complex.I) := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    have t2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (p, q + (ε : ℂ) * Complex.I) ∈ P := by
      have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖q + (ε : ℂ) * Complex.I - x‖ < r := by
        have : Continuous fun ε : ℝ => ‖q + (ε : ℂ) * Complex.I - x‖ := by fun_prop
        have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
        exact h.eventually (gt_mem_nhds hq.2)
      filter_upwards [h3, self_mem_nhdsWithin] with ε h4 h5
      have h5 : 0 < ε := h5
      have e1 : (q + (ε : ℂ) * Complex.I).im = q.im + ε := by simp
      exact ⟨hp, ⟨by rw [e1]; linarith [hq.1], h4⟩, by rw [e1]; linarith⟩
    have t3 := (hc (p, q) ⟨hp, hq, hpq⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t1, t2.mono fun ε h => hPD h⟩)
    refine tendsto_nhds_unique t3 (tendsto_const_nhds.congr' ?_)
    filter_upwards [t2] with ε h using (h1 _ h).symm
  refine ⟨C, fun p hp q hq hpq => ?_⟩
  rcases le_total p.im q.im with h | h
  · linarith [h2 p hp q hq hpq h]
  · rw [(hL.2 p hp q hq hpq).2, (hM.2 p hp q hq hpq).2]
    linarith [h2 q hq p hp hpq.symm h]

/-- The secant lift of the outer chart, from the lens. -/
def chartTurn (l : Lens) (p q : ℂ) : ℝ :=
  -p.arg - q.arg + l.turn (-p⁻¹) (-q⁻¹) + expTurn (l.liftMap (-p⁻¹)) (l.liftMap (-q⁻¹))

theorem inv_closed {w : ℂ} (hw : w ∈ closure H) (h0 : w ≠ 0) : -w⁻¹ ∈ closure H \ {0} := by
  refine ⟨N29_7Fin.mem_clH.2 ?_, fun h => h0 ?_⟩
  · rw [show (-w⁻¹).im = w.im / Complex.normSq w by rw [Complex.neg_im, Complex.inv_im]; ring]; exact div_nonneg (N29_7Fin.mem_clH.1 hw) (Complex.normSq_nonneg _)
  · have h : -w⁻¹ = 0 := h
    simpa using h

theorem inv_lift {K : Set ℂ} (hK : K ⊆ closure H \ {0}) : PairLift K (fun w : ℂ => -w⁻¹) fun p q => -p.arg - q.arg := by
  have hc : ContinuousOn Complex.arg K := N27_5Fin.arg_contOn.mono fun w hw => ⟨N29_7Fin.mem_clH.1 (hK hw).1, (hK hw).2⟩
  refine ⟨((hc.comp continuousOn_fst fun _ hz => hz.1).neg).sub (hc.comp continuousOn_snd fun _ hz => hz.2.1), fun p hp q hq hpq => ⟨?_, by ring⟩⟩
  have hp0 : p ≠ 0 := (hK hp).2
  have hq0 : q ≠ 0 := (hK hq).2
  have e1 : (-q⁻¹ - -p⁻¹) / (q - p) = p⁻¹ * q⁻¹ := by
    have : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
    field_simp; ring
  show ArgOf (-p.arg - q.arg) ((-q⁻¹ - -p⁻¹) / (q - p))
  rw [e1, sub_eq_add_neg]
  exact argOf_mul (N29_13Fin.argOf_inv (argOf_arg hp0)) (N29_13Fin.argOf_inv (argOf_arg hq0))

theorem exp_lift (c z : ℂ) : PairLift (ball c (N27_1Fin.eo / 2)) (fun u => Complex.exp u + z) expTurn := by
  have h : ∀ u ∈ ball c (N27_1Fin.eo / 2), ∀ v ∈ ball c (N27_1Fin.eo / 2), ‖v - u‖ < N27_1Fin.eo := fun u hu v hv => by
    have := dist_triangle_right v u c
    rw [mem_ball] at hu hv
    rw [← dist_eq_norm]; linarith
  refine ⟨N27_1Q5.expTurn_cont continuousOn_fst continuousOn_snd fun p hp => N27_1Fin.eo_im (h _ hp.1 _ hp.2.1), fun u hu v hv huv =>
    ⟨?_, N27_1Fin.expTurn_symm (h u hu v hv)⟩⟩
  have h1 := N27_1Q5.argOf_expTurn (N27_1Fin.eo_im (h u hu v hv))
  unfold N4_2.dd at h1
  rw [ite_eq_right huv, ← neg_div_neg_eq, neg_sub, neg_sub] at h1
  rwa [add_sub_add_right_eq_sub]

/-- **The secant lift of the outer chart near a boundary point.** -/
theorem chart_lift (hv : l.valid) (hc : ContinuousOn l.liftMap (closure H \ {0})) (hx : x ≠ 0) (z : ℂ) :
    ∃ r > 0, r ≤ |x| ∧ PairLift (near x r) (fun w => Complex.exp (l.liftMap (-w⁻¹)) + z) (chartTurn l) := by
  have hxc : (x : ℂ) ∈ closure H \ {0} := ⟨N29_7Fin.ofReal_clH x, by simpa using hx⟩
  have hcJ : ContinuousOn (fun w : ℂ => -w⁻¹) (closure H \ {0}) := (continuousOn_inv₀.mono fun w hw => hw.2).neg
  have hmJ : MapsTo (fun w : ℂ => -w⁻¹) (closure H \ {0}) (closure H \ {0}) := fun w hw => inv_closed hw.1 hw.2
  have h1 : ContinuousOn (fun w => l.liftMap (-w⁻¹)) (closure H \ {0}) := hc.comp hcJ hmJ
  obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhdsWithin_iff.1
    ((h1 _ hxc).eventually (ball_mem_nhds (l.liftMap (-(x : ℂ)⁻¹)) (half_pos N27_1Fin.eo_pos)))
  refine ⟨min ρ |x|, lt_min hρ (abs_pos.2 hx), min_le_right _ _, ?_⟩
  have hK : near x (min ρ |x|) ⊆ closure H \ {0} := fun w hw => ⟨near_closure hw, near_ne (min_le_right _ _) hw⟩
  have h3 := pairLift_comp (inv_lift hK) (hcJ.mono hK) hv.2.2.2.2 (hmJ.mono_left hK)
  refine pairLift_comp h3 (h1.mono hK) (exp_lift (l.liftMap (-(x : ℂ)⁻¹)) z) fun w hw => ?_
  exact h2 ⟨by rw [mem_ball, dist_eq_norm]; exact hw.2.trans_le (min_le_left _ _), hK hw⟩

/-- The diagonal of the secant lift. -/
theorem chartTurn_diag (hv : l.valid) {w : ℂ} (hw : w ∈ H) :
    Tendsto (chartTurn l w) (𝓝[≠] w) (𝓝 (lensTerm l w - π)) := by
  obtain ⟨hd, hi⟩ := N34_5FinDsk.lift_conf hv
  obtain ⟨Θ, q1, q2, q3⟩ := N29_7Fin.turn_diag hd hi
    ⟨hv.2.2.2.2.1.mono fun p hp => ⟨N29_7Fin.H_sub hp.1, N29_7Fin.H_sub hp.2.1, hp.2.2⟩,
      fun z hz w hw h => hv.2.2.2.2.2 z (N29_7Fin.H_sub hz) w (N29_7Fin.H_sub hw) h⟩
  have hJ : -w⁻¹ ∈ H := inv_mem hw
  have ho := N29_7Fin.H_open
  have e1 : l.argument (-w⁻¹) = Θ (-w⁻¹, -w⁻¹) := N29_7Fin.argument_eq rfl ⟨q1, q2, q3⟩ hJ
  have cJ : ContinuousAt (fun q : ℂ => -q⁻¹) w := (N7_1F.differentiableOn_J.continuousOn.continuousAt (ho.mem_nhds hw))
  have c1 : ContinuousAt Complex.arg w := Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < w.im from hw).ne')
  have c2 : ContinuousAt (fun q => Θ (-w⁻¹, -q⁻¹)) w :=
    ((q1.continuousAt ((ho.prod ho).mem_nhds ⟨hJ, hJ⟩)).comp (f := fun q : ℂ => (-w⁻¹, -q⁻¹)) (continuousAt_const.prodMk cJ))
  have c3 : ContinuousAt (fun q => l.liftMap (-q⁻¹)) w :=
    (hd.continuousOn.continuousAt (ho.mem_nhds hJ)).comp (f := fun q : ℂ => -q⁻¹) cJ
  have c4 : ContinuousAt (fun q => expTurn (l.liftMap (-w⁻¹)) (l.liftMap (-q⁻¹))) w := by
    have hO : {q : ℂ | |(l.liftMap (-q⁻¹) - l.liftMap (-w⁻¹)).im| < π} ∈ 𝓝 w := by
      have : ContinuousAt (fun q => |(l.liftMap (-q⁻¹) - l.liftMap (-w⁻¹)).im|) w :=
        (Complex.continuous_im.continuousAt.comp (c3.sub continuousAt_const)).abs
      refine this.eventually (gt_mem_nhds ?_)
      simp [Real.pi_pos]
    obtain ⟨V, hV, hVo, hwV⟩ := _root_.mem_nhds_iff.1 (inter_mem hO (ho.mem_nhds hw))
    have h1 : ContinuousOn (fun q => l.liftMap (-q⁻¹)) V :=
      (hd.continuousOn.comp N7_1F.differentiableOn_J.continuousOn N7_1F.mapsTo_J).mono fun q hq => (hV hq).2
    exact (N27_1Q5.expTurn_cont continuousOn_const h1 fun q hq => (hV hq).1).continuousAt (hVo.mem_nhds hwV)
  have h1 : Tendsto (fun q => -w.arg - q.arg + Θ (-w⁻¹, -q⁻¹) + expTurn (l.liftMap (-w⁻¹)) (l.liftMap (-q⁻¹))) (𝓝 w)
      (𝓝 (-w.arg - w.arg + Θ (-w⁻¹, -w⁻¹) + expTurn (l.liftMap (-w⁻¹)) (l.liftMap (-w⁻¹)))) :=
    (((continuousAt_const.sub c1).add c2).add c4).tendsto
  have e2 : -w.arg - w.arg + Θ (-w⁻¹, -w⁻¹) + expTurn (l.liftMap (-w⁻¹)) (l.liftMap (-w⁻¹)) = lensTerm l w - π := by
    rw [N27_1Q5.expTurn_self, ← e1]; unfold lensTerm; ring
  rw [e2] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw)] with q hq hqH
  have hne : -w⁻¹ ≠ -q⁻¹ := fun h => hq (inv_injective (neg_injective h)).symm
  unfold chartTurn
  rw [q3 (-w⁻¹, -q⁻¹) ⟨hJ, inv_mem hqH⟩ hne]

/-- **The secant lift is found from the diagonal.** -/
theorem chart_const (hv : l.valid) (hr : 0 < r) (hL : PairLift (near x r) F L) (hM : PairLift (near x r) F (chartTurn l))
    {α : ℂ → ℝ} {c : ℝ} (hd : ∀ w ∈ H, Tendsto (L w) (𝓝[≠] w) (𝓝 (α w))) (hα : ∀ w ∈ H, α w = lensTerm l w + c) :
    ∀ p ∈ near x r, ∀ q ∈ near x r, p ≠ q → L p q = chartTurn l p q + π + c := by
  obtain ⟨C, hC⟩ := pairs_const hr hL hM
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (x : ℂ) + (r / 2 : ℝ) * Complex.I := ⟨_, rfl⟩
  have hwn : ‖w - x‖ < r := by
    rw [hw, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hwH : w ∈ H := by show 0 < w.im; simp [hw]; exact hr
  have hN : ∀ᶠ q in 𝓝 w, q ∈ near x r := by
    have h1 : ∀ᶠ q : ℂ in 𝓝 w, ‖q - x‖ < r := by
      have : Continuous fun q : ℂ => ‖q - (x : ℂ)‖ := by fun_prop
      exact (this.tendsto w).eventually (gt_mem_nhds hwn)
    filter_upwards [h1, N29_7Fin.H_open.mem_nhds hwH] with q h2 h3 using ⟨le_of_lt h3, h2⟩
  have hwK : w ∈ near x r := hN.self_of_nhds
  have h1 : Tendsto (L w) (𝓝[≠] w) (𝓝 (lensTerm l w - π + C)) := by
    refine ((chartTurn_diag hv hwH).add_const C).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with q hq hqK
    exact (hC w hwK q hqK (Ne.symm hq)).symm
  have h2 := tendsto_nhds_unique h1 (hd w hwH)
  rw [hα w hwH] at h2
  intro p hp q hq hpq
  rw [hC p hp q hq hpq]; linarith

end IGBlueprint.Lib.N63_2Fin
