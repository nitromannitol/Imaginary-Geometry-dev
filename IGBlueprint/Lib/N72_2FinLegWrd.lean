import IGBlueprint.Lib.N72_2FinLegCum
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N63_6FinRoom
import IGBlueprint.Outward

/-!
# Node 72.2, the input 42.2: the word seen from the root

`legal_retarget`: if the root `x ≠ 0` of a legal word is joined to `0` in the sense of `connectorTo`, then the word seen from `-1/x` is
legal. No upper bound on the other sums is needed. `result_congr`, `permits_congr`: the outward program reads the data only off a finite set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin.Leg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3

variable {K : ℝ} {w : Word}

theorem wt_low (hw : w.legal) (s : Side) (p : ℝ → Prop)
    (hp : ∀ m ∈ w.atSide s, ∀ m' ∈ w.atSide s, p m.1 → |m'.1| ≤ |m.1| → p m'.1) : -2 < wt (w.atSide s) p := by
  rcases wt_down w s p hp with h | ⟨r, hr, h⟩
  · rw [h]; norm_num
  · rw [h]; exact hw.2 s r hr

/-- A legal word with small sums from `e` on, seen from `e`. -/
theorem positive_legal' (hK : 4 < K) (hw : w.legal) {e : ℝ} (he : 0 < e) (hc : ∀ T ≥ e, w.cum .right T ≤ K/2 - 4) :
    (w.positiveTarget K e).legal := by
  refine ⟨positive_ordered hw.1 K he, fun s r hr => ?_⟩
  cases s with
  | right =>
    rw [cum_wt]
    change -2 < wt (w.positiveTarget K e).right _
    rw [wt_new_right]
    refine wt_low hw .right _ fun m hm m' hm' hy hxy => ?_
    have a1 := N14_1.right_nonneg hw.1 hm
    have a2 := N14_1.right_nonneg hw.1 hm'
    rw [abs_of_nonneg a1, abs_of_nonneg a2] at hxy
    have h1 : m'.1 < e := hxy.trans_lt hy.1
    refine ⟨h1, ?_⟩
    have h2 := mob_right he a2 h1
    have h3 := mob_mono hxy (mul_pos (by linarith : 0 < e-m'.1) (by linarith [hy.1] : 0 < e-m.1))
    rw [abs_of_nonneg h2]
    exact h3.trans ((le_abs_self _).trans hy.2)
  | left =>
    rcases lt_or_ge r e with hre | hre
    · rw [cum_wt]
      change -2 < wt (w.positiveTarget K e).left _
      rw [wt_new_left]
      have h1 : ¬|(-e)| ≤ r := by rw [abs_neg, abs_of_pos he]; exact not_le.2 hre
      have h2 : wt w.right (fun x => e < x ∧ |mob e x| ≤ r) = 0 := wt_false fun m _ hm => by
        have h3 := mob_tail he hm.1
        have h4 := neg_le_abs (mob e m.1)
        linarith [hm.2]
      rw [ite_no h1, h2, add_zero, add_zero]
      refine wt_low hw .left _ fun m hm m' hm' hy hyx => ?_
      have a1 := N14_1.left_nonpos hw.1 hm
      have a2 := N14_1.left_nonpos hw.1 hm'
      rw [abs_of_nonpos a1, abs_of_nonpos a2] at hyx
      have h3 := mob_mono (e := e) (by linarith : m.1 ≤ m'.1) (mul_pos (by linarith : 0 < e-m.1) (by linarith : 0 < e-m'.1))
      have h4 := (mob_left he a2).2
      have h5 := neg_le_abs (mob e m.1)
      rw [abs_of_nonpos h4]
      linarith
    · have h := cum_positive w K hw.1 e he hc r hre
      unfold avoid at h
      linarith

/-- **The word seen from the root is legal.** -/
theorem legal_retarget (hK : 4 < K) (hw : w.legal) {x : ℝ} (hx : x ≠ 0) (hc : (w.outerSteps K).connectorTo (dual K) x) :
    (w.retarget K (-x⁻¹)).legal := by
  obtain ⟨h1, h2⟩ := cum_of_connector K hK w hw.1 hx hc
  rcases lt_or_gt_of_ne hx with hx0 | hx0
  · have hr : 0 < -x⁻¹ := neg_pos.2 (inv_lt_zero.2 hx0)
    rw [show w.retarget K (-x⁻¹) = w.positiveTarget K (-x⁻¹) from ite_eq_left hr]
    exact positive_legal' hK hw hr fun T hT => h2 hx0 T (by rwa [inv_neg])
  · have hr : ¬0 < -x⁻¹ := not_lt.2 (neg_nonpos.2 (inv_pos.2 hx0).le)
    rw [show w.retarget K (-x⁻¹) = (w.swap.positiveTarget K (-(-x⁻¹))).swap from ite_eq_right hr, neg_neg]
    refine legal_swap (positive_legal' hK (legal_swap hw) (inv_pos.2 hx0) fun T hT => ?_)
    rw [N5_4.cum_swap]
    exact h1 hx0 T hT

/-! ### Data which agree off a finite set -/

variable {k : ℝ} {b b' : Steps} {S : Set ℝ}

theorem result_congr (hb : b.valid) (hb' : b'.valid) (hS : S.Finite) (h : ∀ y ∉ S, b.value y = b'.value y)
    (u : BoundaryPlan) (g : HField) : Outward.result k b u g = Outward.result k b' u g := by
  have e : ∀ n, Outward.atStage k b u g n = Outward.atStage k b' u g n := fun n => by
    unfold Outward.atStage Outward.initial SwitchState.start
    rw [N63_6Fin.word_congr_ae hb hb' hS h k]
  unfold Outward.result Outward.count
  simp only [e]

theorem permits_congr (hb : b.valid) (hb' : b'.valid) (hS : S.Finite) (h : ∀ y ∉ S, b.value y = b'.value y)
    {u : BoundaryPlan} (hp : b.permits k u) : b'.permits k u := by
  intro i hi s x hx hxc
  have hF : (S ∪ (b.changes : Set ℝ)).Finite := hS.union b.changes.finite_toSet
  have h1 : ∀ᶠ z in 𝓝[≠] x, z ∉ S ∪ (b.changes : Set ℝ) := by
    have h2 := (hF.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (x := x) fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hzr hzF
    exact hz ⟨hzF, hzr⟩
  have h2 : ∀ᶠ z in 𝓝 x, z ∈ s.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
  have h2' : ∀ᶠ z in 𝓝[≠] x, z ∈ s.ray := nhdsWithin_le_nhds h2
  have h5' : ∀ᶠ z in 𝓝[≠] x, b'.value z = b'.value x := nhdsWithin_le_nhds (hb' x hxc)
  obtain ⟨z, h3, h4, h5⟩ := (h1.and (h2'.and h5')).exists
  rw [mem_union, not_or] at h3
  have h6 := hp i hi s z h4 h3.2
  unfold Steps.reading at h6 ⊢
  rw [h z h3.1, h5] at h6
  exact h6

end IGBlueprint.Lib.N72_2Fin.Leg
