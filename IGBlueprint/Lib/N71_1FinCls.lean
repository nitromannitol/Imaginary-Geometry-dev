import IGBlueprint.Lib.N71_1FinDefs
import IGBlueprint.Lib.N44_1Fin

/-!
# Node 71.1: the clauses on a bounded domain

Each clause of `N71_1FinDefs` from the node it comes from. The only clause which is not a transport is `back_of`, the reversal in area time below eight: 68.3 gives the
reversed curve, and the area path of a reversed curve is the reversed area path (`area_turn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N71_1Fin

open IGBlueprint IGBlueprint.Lib

variable {R : Rooting} {K : ℝ} {w : Word}

theorem fill_low (h : K < 8) (w : Word) : correctedFill R K w = treeFill R K w := by unfold correctedFill; rw [ite_eq_left h]

theorem fill_high (h : 8 ≤ K) (w : Word) : correctedFill R K w = highFill K w := by unfold correctedFill; rw [ite_eq_right (not_lt.2 h)]

/-- **The area path of the exchanged curve**: if `B` is the exchanged and reversed curve `A`, it runs through the domain backwards. -/
theorem area_turn {U : Window} {f : SphereMap} {a b : Sph} (hf : StripChart f (onSphere U) a b) {A B : Curve} (hA : A.trace ⊆ closure half)
    (hB : B.trace ⊆ closure half) (h : B.map exchange = A.rev) (hU : (A.map f).fillsByArea U) (t : ℝ) :
    areaPath U (B.map (f ∘ exchange)) t = areaPath U (A.map f) (areaLength U - t) := by
  have e : B.map (f ∘ exchange) = (A.map f).rev := by
    rw [← N17_2Chart.map_map N44_1Fin.closed_half N44_1Fin.closed_half hB N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange hf.1.1.2, h,
      N3_2.rev_map N44_1Fin.closed_half hA hf.1.1.2]
  rw [e]
  exact N33_1Fin.revStep U _ hU.2.1 t

/-- The exchange is an involution on curves. -/
theorem exch_back {A B : Curve} (hA : A.trace ⊆ closure half) (h : A.map exchange = B) : B.map exchange = A := by
  rw [← h, N17_2Chart.map_map N44_1Fin.closed_half N44_1Fin.closed_half hA N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
    N17_2Rev.continuous_exchange.continuousOn, show exchange ∘ exchange = id from funext N3_2.exchange_exchange]
  exact N33_1Fin.map_id_curve A

theorem low68_3_of (h : N68_3Fin.Statement R) : Low68_3 R := fun K w _ _ _ _ hK hw _ _ h8 => ⟨(h K w ⟨hK, h8⟩ hw).1, (h K w ⟨hK, h8⟩ hw).2.1⟩

theorem high44_2_of (h : N44_2Fin.Statement) : High44_2 := fun K w U f a b _ hw hb hf h8 => by
  obtain ⟨h1, h2, -⟩ := h K w U a b f h8 (N56_9Fin.twoEnded_of hw) hb hf
  exact ⟨h1, h2, fun hw' => (h1.2.2.2 hw').1⟩

theorem phys_of (h68 : N68_3Fin.Statement R) (h44 : N44_2Fin.Statement) : Phys R := fun K w U f a b hK hw hb hf => by
  show physicalFilling K w (correctedFill R K w) f U
  rcases lt_or_ge K 8 with h8 | h8
  · rw [fill_low h8]; exact (h68 K w ⟨hK, h8⟩ hw).1.1.2 U a b f hb hf
  · rw [fill_high h8]; exact (h44 K w U a b f h8 (N56_9Fin.twoEnded_of hw) hb hf).1.1

theorem back_of (h68 : N68_3Fin.Statement R) (h44 : N44_2Fin.Statement) : Back R := fun K w U f a b hK hw hb hf => by
  rcases lt_or_ge K 8 with h8 | h8
  · obtain ⟨⟨⟨hG, hP⟩, -⟩, -, hl, hr⟩ := h68 K w ⟨hK, h8⟩ hw
    refine ⟨hl, ?_⟩
    simp only [fill_low h8]
    filter_upwards [hG.2.2.1, (hP U a b f hb hf).2.1, hr] with g g1 g2 g3
    have hA : (treeFill R K w g).trace ⊆ closure half := g1.2.2.2.1.subset
    have hr : (treeFill R K w g).rev.trace ⊆ closure half := N3_2.trace_rev_subset N44_1Fin.closed_half.isClosed hA
    have e := exch_back hr g3
    have hB : (treeFill R K (w.complement K) (exchangeSigned K g)).trace ⊆ closure half := by
      rw [← g3]
      rw [N4_1.trace_map_compact N44_1Fin.closed_half hr N17_2Rev.continuous_exchange.continuousOn]
      exact (image_mono hr).trans N17_2Raw.mapsTo_exchange.image_subset
    exact ⟨e, fun t _ => area_turn hf hA hB e g2 t⟩
  · obtain ⟨-, -, -, hl, hr⟩ := (h44 K w U a b f h8 (N56_9Fin.twoEnded_of hw) hb hf).2.1
    refine ⟨hl, ?_⟩
    simp only [fill_high h8]
    exact hr.mono fun g h => ⟨h.1, fun t _ => h.2 t⟩

theorem cross_of (h68 : N68_3Fin.Statement R) (h684 : N68_4Fin.Statement) (h44 : N44_2Fin.Statement) : Cross R := fun K w U f a b hK hw hb hf => by
  refine h684 K w _ hK hw (fun h8 => ?_) (fun h8 => ?_) U a b f hb hf
  · rw [fill_low h8]; exact (h68 K w ⟨hK, h8⟩ hw).1
  · rw [fill_high h8]; exact (h44 K w U a b f h8 (N56_9Fin.twoEnded_of hw) hb hf).2.1.1

end IGBlueprint.Lib.N71_1Fin
