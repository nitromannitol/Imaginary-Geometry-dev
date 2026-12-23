import IGBlueprint.Lib.N72_2FinLegWrd
import IGBlueprint.Lib.N72_2FinLegTrf
import IGBlueprint.Lib.N72_2FinDefs
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N47_2FinPieDsc
import IGBlueprint.Lib.N39_2FinFork

/-!
# Node 72.2: the tip comparison of 42.2 for legal words, at the target infinity

**`open42_2L : N47_2Fin.Open42_2 → N36_2Fin.Open35_3 → Open42_2L`** (35.3 is not used).

At the root `x = 0` this is 42.2 itself. At a root `x ≠ 0` put `e = -1/x`. The word seen from `e` is legal (`legal_retarget`), so 42.2 holds for it
at the target infinity, the root `0` and the chart `f ∘ targetMap e`. The two outward programs are the same (`same_result`), and the path of the
word seen from `e` is an initial part of the path to infinity (`follow`), so the first arrival at the tip is the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_2Fin

namespace Leg

open IGBlueprint IGBlueprint.Lib

variable {K x : ℝ} {w : Word}

/-- The data seen from the root and the moved data agree off a finite set. -/
theorem same_steps (hK : 0 < K) (hw : w.ordered) (hx : x ≠ 0) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
    (((w.retarget K (-x⁻¹)).outerSteps K).moved 0).value y = ((w.outerSteps K).moved x).value y := by
  obtain ⟨S, hS, h⟩ := N47_2Fin.retarget_out hK hw (neg_ne_zero.2 (inv_ne_zero hx))
  refine ⟨S, hS, fun y hy => ?_⟩
  show ((w.retarget K (-x⁻¹)).outerSteps K).value (y + 0) = (w.outerSteps K).value (y + x)
  rw [add_zero, ← h y hy, ← N47_2Fin.outS_eq]
  show (N19_1Cor.outS K w).value (y + (- -x⁻¹)⁻¹) = _
  rw [neg_neg, inv_inv]

theorem outer_valid (K : ℝ) (w : Word) (x : ℝ) : ((w.outerSteps K).moved x).valid :=
  N47_2Fin.moved_valid (N47_2Fin.outerSteps_valid _ _) x

theorem same_field (hK : 0 < K) (hx : x ≠ 0) (h : HField) :
    moveField hWin ((0 : ℝ) : ℂ) 0 (centeredOut (dual K) (targetField K (-x⁻¹) h)) = moveField hWin x 0 (centeredOut (dual K) h) := by
  rw [N47_2Fin.out_target hK (neg_ne_zero.2 (inv_ne_zero hx)), N47_2Fin.moveField_eq, N47_2Fin.moveField_eq, N5_2Fin.flow_eq_shift 0,
    N7_4Fin.shiftField_zero, inv_neg, neg_neg, inv_inv]

/-- **The two outward programs are the same.** -/
theorem same_result (hK : 0 < K) (hw : w.ordered) (hx : x ≠ 0) (u : BoundaryPlan) (h : HField) :
    Outward.result (dual K) (((w.retarget K (-x⁻¹)).outerSteps K).moved 0) u
      (moveField hWin ((0 : ℝ) : ℂ) 0 (centeredOut (dual K) (targetField K (-x⁻¹) h))) =
    Outward.result (dual K) ((w.outerSteps K).moved x) u (moveField hWin x 0 (centeredOut (dual K) h)) := by
  obtain ⟨S, hS, hv⟩ := same_steps hK hw hx
  rw [same_field hK hx, result_congr (outer_valid _ _ _) (outer_valid _ _ _) hS hv]

theorem same_chart (hx : x ≠ 0) (f : SphereMap) :
    (f ∘ targetMap (-x⁻¹)) ∘ id ∘ exchange ∘ translate ((0 : ℝ) : ℂ) = f ∘ id ∘ exchange ∘ translate (x : ℂ) := by
  funext p
  have h1 : translate ((0 : ℝ) : ℂ) p = p := by rw [Complex.ofReal_zero, N39_2Fin.tr_zero]; rfl
  show f (targetMap (-x⁻¹) (exchange (translate ((0 : ℝ) : ℂ) p))) = f (exchange (translate (x : ℂ) p))
  rw [h1, N47_2Fin.Pie.target_eq (neg_ne_zero.2 (inv_ne_zero hx))]
  congr 3
  push_cast
  rw [inv_neg, neg_neg, inv_inv]

/-- The clause at the target infinity, without the case distinctions. -/
def AtPole (K : ℝ) (w : Word) (x : ℝ) (u : BoundaryPlan) (f : SphereMap) : Prop :=
  let R := fun h => Outward.result (dual K) ((w.outerSteps K).moved x) u (moveField hWin x 0 (centeredOut (dual K) h))
  let P := (w.field K).restrict {h | (R h).insideTip}
  ((w.outerSteps K).moved x).permits (dual K) u ∧
    (∀ᵐ h ∂P, N47_2Fin.firstAt (R h) K (f ∘ id ∘ exchange ∘ translate x) ((graphPath K w h).map f)) ∧
    Given P (fun h => ((R h).info,(R h).tipWord K)) (fun h => (N47_2Fin.tipChord (R h) K,(R h).tipField K)) (fun z => paired K z.2)

theorem at_pole (K : ℝ) (w : Word) (x : ℝ) (u : BoundaryPlan) (f : SphereMap) :
    N47_2Fin.tipComparison K w pole x u f ↔ ((w.outerSteps K).connectorTo (dual K) x → AtPole K w x u f) := by
  have h0 : ∀ h, N47_2Fin.targetBranch K w pole h = graphPath K w h := fun h => by
    unfold N47_2Fin.targetBranch
    rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]
  unfold N47_2Fin.tipComparison AtPole
  simp only [ite_true, h0]

/-- **Transport of the two clauses** along a map of the fields. -/
theorem back {P Q : Measure HField} {φ : HField → HField} (hφ : Measurable φ) (hQ : P.map φ = Q) {R' R : HField → Outward}
    (hR : ∀ h, R' (φ h) = R h) (hS : NullMeasurableSet {g | (R' g).insideTip} Q) (K : ℝ) {p : Outward → HField → Prop}
    (h2 : ∀ᵐ g ∂Q.restrict {g | (R' g).insideTip}, p (R' g) g)
    (h3 : Given (Q.restrict {g | (R' g).insideTip}) (fun h => ((R' h).info,(R' h).tipWord K))
      (fun h => (N47_2Fin.tipChord (R' h) K,(R' h).tipField K)) (fun z => paired K z.2)) :
    (∀ᵐ h ∂P.restrict {h | (R h).insideTip}, p (R h) (φ h)) ∧
      Given (P.restrict {h | (R h).insideTip}) (fun h => ((R h).info,(R h).tipWord K))
        (fun h => (N47_2Fin.tipChord (R h) K,(R h).tipField K)) (fun z => paired K z.2) := by
  obtain rfl : R = fun h => R' (φ h) := (funext hR).symm
  have hres := restrict_back hφ hQ hS
  refine ⟨?_, N69_3Fin.given_back hφ.aemeasurable hres h3⟩
  rw [← hres] at h2
  exact ae_of_ae_map hφ.aemeasurable h2

theorem ray_iff (s : Side) (x : ℝ) (h : x ∈ s.ray) : x⁻¹ ∈ s.ray := by
  cases s
  · have h1 : 0 < (-1 : ℝ) * x := h
    show 0 < (-1 : ℝ) * x⁻¹
    have := inv_lt_zero.2 (show x < 0 by linarith)
    linarith
  · have h1 : 0 < (1 : ℝ) * x := h
    show 0 < (1 : ℝ) * x⁻¹
    have := inv_pos.2 (show 0 < x by linarith)
    linarith

/-- **The clause at a root `x ≠ 0` from the clause of the word seen from the root.** -/
theorem at_root (hK : 4 < K) (hw : w.legal) (hx : x ≠ 0) (hc : (w.outerSteps K).connectorTo (dual K) x) {u : BoundaryPlan} (hu : u.valid)
    {f : SphereMap} (hf : ContinuousOn f (closure half)) (h : AtPole K (w.retarget K (-x⁻¹)) 0 u (f ∘ targetMap (-x⁻¹))) :
    AtPole K w x u f := by
  have hK0 : 0 < K := by linarith
  have he : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx)
  have hv := legal_retarget hK hw hx hc
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨S, hS, hval⟩ := same_steps hK0 hw.1 hx
  have hm : Measurable (targetField K (-x⁻¹)) := N33_1FinBd.measurable_targetField he
  have hlaw := N49_3Fin.target_law hK0 hw.1 he
  obtain ⟨h4, h5⟩ := back hm hlaw (same_result hK0 hw.1 hx u) (null_result hK hv.1 hu h1) K
    (p := fun c g => N47_2Fin.firstAt c K ((f ∘ targetMap (-x⁻¹)) ∘ id ∘ exchange ∘ translate ((0 : ℝ) : ℂ))
      ((graphPath K (w.retarget K (-x⁻¹)) g).map (f ∘ targetMap (-x⁻¹)))) h2 h3
  refine ⟨permits_congr (outer_valid _ _ _) (outer_valid _ _ _) hS hval h1, ?_, h5⟩
  obtain ⟨s, hs, hcum⟩ := cum_retarget K hK w hw.1 hx hc
  have h5 := follow hK hw he hv (s := s) (by rw [neg_neg]; exact ray_iff s x hs)
    (fun d hd => hcum d (by rwa [abs_neg, abs_inv] at hd))
  have h6 := N49_3Fin.graph_side hK0 hv
  rw [← hlaw] at h6
  have h7 := ae_of_ae_map hm.aemeasurable h6
  filter_upwards [h4, ae_restrict_of_ae h5, ae_restrict_of_ae h7, ae_restrict_of_ae (N49_3Fin.graph_side hK0 hw)] with g a1 a2 a3 a4
  rw [same_chart hx] at a1
  refine first_longer ?_ a1
  have hM := N33_1FinBd.mob_target he
  rw [← N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact a3.2.2 hM.cont.continuousOn hM.closed hf]
  exact map_prefix (hf.mono a4.2.2) a2

end Leg

open IGBlueprint.Lib.N72_2Fin.Leg in
/-- **The tip comparison for legal words at the target infinity.** -/
theorem open42_2L : N47_2Fin.Open42_2 → N36_2Fin.Open35_3 → Open42_2L := by
  intro h42 _ K w U a y f x u hK hw hf hu
  by_cases hx : x = 0
  · exact h42 K w U a y pole f x u hK hw hf N17_2Far.pole_mem_frontier (OnePoint.infty_ne_coe _)
      (fun h => (h.elim (fun h => h rfl) fun h => h hx).elim) hu
  · refine (at_pole K w x u f).2 fun hc => ?_
    have he : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx)
    have hv := legal_retarget hK hw hx hc
    have h1 := h42 K _ U a _ pole _ 0 u hK hv (strip_target he hf) N17_2Far.pole_mem_frontier (OnePoint.infty_ne_coe _)
      (fun h => (h.elim (fun h => h rfl) fun h => h rfl).elim) hu
    exact at_root hK hw hx hc hu.1 hf.1.1.2 ((at_pole K _ 0 u _).1 h1 (Or.inl rfl))

end IGBlueprint.Lib.N72_2Fin
