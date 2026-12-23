import IGBlueprint.Lib.N72_0FinBan
import IGBlueprint.Lib.N72_0FinRot
import IGBlueprint.Lib.N72_2FinSpa

/-!
# Node 72.0: the marked path from the critical weight on

`tip_circle`: if one of two different forces is at an end of the turn, then the tip is on the circle. `Base`: what holds almost surely for the marked path when it
does not fuse: it goes to the target, it has banks, and after a late time all gaps are open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Bas

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N47_2Fin (Whole run_force span_ext)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_2Fin (markedWord markedLaw marked_legal marked_ordered first last first_le le_last gap_first gap_last drift ae_of_radial lifeStep Stm72_2 fusionTime
  offset_first offset_last marked_len)
open IGBlueprint.Lib.N72_0Fin.Ban

/-- **A gap at an end of the turn puts the tip on the circle.** -/
theorem tip_circle {W P Q : Angle} (hA : AllGen W) (hP : ForceEq W P) (hQ : ForceEq W Q) {t : ℝ≥0} (h : P t < Q t) (h0 : P t = 0 ∨ Q t = 2 * π) :
    ‖radialTip W t‖ = 1 := by
  have hs := (span_ext hA hP hQ t).2
  have hc : ContinuousOn (radialInv W t) (closure D) := (hA.gen0 t).1
  have hcc : Continuous cis := by unfold cis; fun_prop
  have hD : closure D = closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero
  have hm : ∀ x, cis x ∈ closure D := fun x => by rw [hD, mem_closedBall_zero_iff, norm_cis]
  have hf : Continuous fun x : ℝ => ‖radialInv W t (cis x)‖ := (hc.comp_continuous hcc hm).norm
  have hcl : IsClosed {x : ℝ | ‖radialInv W t (cis x)‖ = 1} := isClosed_eq hf continuous_const
  have hsub : Ioo (W t + P t) (W t + Q t) ⊆ {x : ℝ | ‖radialInv W t (cis x)‖ = 1} := fun x hx => by
    have h1 : radialInv W t (cis x) ∈ sphere (0:ℂ) 1 := (hs x hx).1.1
    exact mem_sphere_zero_iff_norm.1 h1
  have h2 := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioo (by linarith : W t + P t ≠ W t + Q t)] at h2
  rcases h0 with e | e
  · have h3 := h2 (left_mem_Icc.2 (by linarith))
    rw [e, add_zero] at h3; exact h3
  · have h3 := h2 (right_mem_Icc.2 (by linarith))
    have e1 : cis (W t + Q t) = cis (W t) := by rw [e]; unfold cis; push_cast; rw [add_mul, Complex.exp_add, show (2 * (π:ℂ) * Complex.I) = 2 * π * Complex.I from rfl, Complex.exp_two_pi_mul_I, mul_one]
    show ‖radialInv W t (cis (W t))‖ = 1
    rw [← e1]; exact h3

/-- What holds for the marked path from the critical weight on. -/
structure Base (p : ConeProfile) (r : Radial) : Prop where
  whole : Whole r
  gen : AllGen r.W
  start : r.W 0 = 0
  nofuse : ∀ t, ¬r.allFused (markedWord p) t
  span : ∀ t, r.gap (markedWord p) (first p) t < r.gap (markedWord p) (last p) t
  mono : ∀ i j t, i ≤ j → r.gap (markedWord p) i t ≤ r.gap (markedWord p) j t
  late : ∃ T, ∀ t ≥ T, ∀ i, r.gap (markedWord p) i t ∈ Ioo 0 (2 * π)
  banks : ∃ Z, Is Z (liftC r)

theorem up_of (h72 : Stm72_2) {p : ConeProfile} (hp : p.good) (hc : -2 < p.c) :
    ∀ᵐ x ∂markedLaw p, fusionTime p x.1 = ⊤ → Whole x.1 → x.1.tip 0 = 1 → Up x.1 := by
  obtain ⟨n, hn, -⟩ := N65_3Fin.exists_list
  have h1 := h72 p hp hc (fun _ => univ) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) _ hn
  filter_upwards [h1] with x hx hf hw h0 s t hst
  obtain ⟨v, hv, B, hB⟩ := hx.2.2.2.2.2.1 s t hst (by rw [hf]; exact ENNReal.coe_lt_top)
  obtain ⟨⟨⟨O, hO, hAO, h0O, hov, -⟩, hch, -, -, -, hmap, hord, -⟩, ⟨e, he, hcc, -⟩, -, hfill, hband, -⟩ := hB
  have hs : (x.1.arc v).start = pt 1 := N72_3Fin.arc_one hw.tip_cont h0 v
  have hf0 : pt 0 ∉ planarFill (x.1.arc v).trace := fun h3 => by
    have h4 := hfill ⟨h3, 0, by show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1; simp, rfl⟩
    rw [hov] at h4; exact h0O h4.1
  obtain ⟨Y, W, a1, a2, a3, a4, a5, -, -⟩ := N72_3Fin.lift_band hcc he hord hch hband hmap hs hf0
  exact ⟨v, hv, Y, W, ⟨a1, a2, a3, a4⟩, a5⟩

theorem avoid_low {p : ConeProfile} (hp : p.good) (hc : avoid p.K ≤ p.c) : -2 < p.c := by
  unfold avoid at hc; linarith [hp.1]

/-- **The marked path from the critical weight on.** -/
theorem base (h72 : Stm72_2) {p : ConeProfile} (hp : p.good) (hc : avoid p.K ≤ p.c) : ∀ᵐ x ∂markedLaw p, Base p x.1 := by
  have hc' := avoid_low hp hc
  have hK0 : 0 < p.K := by linarith [hp.1]
  have hleg := marked_legal hp hc'
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hleg
  obtain ⟨n, hn, -⟩ := N65_3Fin.exists_list
  have h1 := h72 p hp hc' (fun _ => univ) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) _ hn
  have h2 : ∀ᵐ x ∂markedLaw p, (∀ t, ¬x.1.allFused (markedWord p) t) → Whole x.1 → AllGen x.1.W ∧ x.1.W 0 = 0 ∧
      (∀ i j t, i ≤ j → x.1.gap (markedWord p) i t ≤ x.1.gap (markedWord p) j t) ∧ (∀ i, ForceEq x.1.W (x.1.gap (markedWord p) i)) := by
    refine ae_of_radial (Q := fun r => (∀ t, ¬r.allFused (markedWord p) t) → Whole r → AllGen r.W ∧ r.W 0 = 0 ∧
      (∀ i j t, i ≤ j → r.gap (markedWord p) i t ≤ r.gap (markedWord p) j t) ∧ (∀ i, ForceEq r.W (r.gap (markedWord p) i))) hp ?_
    filter_upwards [N24_2Fin.ae_rg (μ := drift p) hK0 hε hcl, Vis.all_gen (μ := drift p) hK0 hleg] with r hr hA _ _
    obtain ⟨B, hB0, hBc, hrun, hWB⟩ := hr.good.run
    exact ⟨hA, hr.W_zero, hrun.mono, run_force hrun hWB⟩
  filter_upwards [h1, h2, up_of h72 hp hc', lifeStep p hp hc'] with x hx h2 h3 h4
  have hw := h4.1
  have hnf := hx.2.2.2.2.1 hc
  obtain ⟨hA, h0, hm, hF⟩ := h2 hnf hw
  have hft : fusionTime p x.1 = ⊤ := by
    unfold fusionTime
    have : {s : ℝ≥0∞ | ∃ t : ℝ≥0, s = t ∧ x.1.allFused (markedWord p) t} = ∅ := by
      ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨t, -, h⟩; exact hnf t h
    rw [this, sInf_empty]
  have ht0 : x.1.tip 0 = 1 := by
    have hu : x.1.W 0 = 2 * (1 : ℂ).arg := by rw [h0, arg_one]
    rw [← N57_2Fin.lc_exp hA 1 hu, N57_2Fin.lc_zero hA, mul_zero, Complex.exp_zero, mul_one, arg_one]; simp [cis]
  have hsp : ∀ t, x.1.gap (markedWord p) (first p) t < x.1.gap (markedWord p) (last p) t := fun t => by
    obtain ⟨y, hy⟩ := ((hx.2.2.2.2.2.2 t (by rw [hft]; exact ENNReal.coe_lt_top)).1).1
    have hy1 : x.1.V 0 t < y := hy.1
    have hy2 : y < x.1.V ((markedWord p).data.length - 1) t := hy.2
    have e : (markedWord p).data.length - 1 = (last p).val := by
      show (markedWord p).data.length - 1 = p.circular.data.length + 1
      rw [marked_len]; rfl
    rw [show x.1.V ((markedWord p).data.length - 1) t = x.1.V (last p).val t from congrFun (congrArg x.1.V e) t] at hy2
    show x.1.V 0 t + (markedWord p).offset (first p) - _ < x.1.V (last p).val t + (markedWord p).offset (last p) - _
    rw [offset_first, offset_last]; linarith
  refine ⟨hw, hA, h0, hnf, hsp, hm, ?_, exists_is hw hA h0 (h3 hft hw ht0)⟩
  have h5 : ∀ᶠ t in atTop, ‖x.1.tip t‖ < 1 := by
    have := hw.lim.norm; rw [norm_zero] at this; exact this.eventually_lt_const one_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1 h5
  refine ⟨T, fun t ht i => ?_⟩
  have h6 : ¬(x.1.gap (markedWord p) (first p) t = 0 ∨ x.1.gap (markedWord p) (last p) t = 2 * π) := fun h =>
    (hT t ht).ne (tip_circle hA (hF _) (hF _) (hsp t) h)
  push Not at h6
  exact ⟨(((hF _).mem t).1.lt_of_ne h6.1.symm).trans_le (hm _ _ t (first_le i)), (hm _ _ t (le_last i)).trans_lt (((hF _).mem t).2.lt_of_ne h6.2)⟩

end IGBlueprint.Lib.N72_0Fin.Bas
