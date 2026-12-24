import IGBlueprint.Lib.N78_MueHrm
import IGBlueprint.Lib.N78_MueBar

/-!
# Node 78.1, `pair_agree_boundary`: the mean near a point is the formula of one chamber

`CoverStep`: every point off both paths is, up to a turn, in a chamber or a pocket, and these have words and turns (open; plane topology and the existence of the
turn). `frame`: on a connected set off both paths the mean read from the held path is ONE formula: `flowMean` of the piece of the moving path in the chart of a
chamber which the moving path enters, else the mean of the word; plus `χ τ`, minus the constant of the record, plus `r` for each turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N79_1PosSta (E inv inv_spec chart_pt)

/-- Every chamber of the held path has a word and a turn. -/
def RecStep : Prop := ∀ p : PairParameters, p.good → ∀ I : AnnularCut, I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → NoBank A →
  (∀ D ∈ I.disks A second, ∃ v τ, ChamberWord p I A second D v ∧ HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ) ∧
    (second = false → ∀ r D, E3.Pocket I A r D → ∃ τ, PocketTurn I D τ)

/-- **The chambers and pockets fill the strip off both paths**, up to turns. -/
def CoverStep : Prop := ∀ I : AnnularCut, I.marked → ∀ X : DirectedPair, I.ordered X → Bare X → ∀ j : Bool, ∀ w ∈ room I X, ∃ k : ℤ,
  (∃ D ∈ I.disks (pr X j) (!j), pt (deck k w) ∈ D.U) ∨ (j = true ∧ ∃ r D, E3.Pocket I (pr X j) r D ∧ pt (deck k w) ∈ D.U)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {v : Word} {c : ℝ} {τ : ℂ → ℝ}

/-- The mean in the chart: of the moving path where it enters the chamber, else of the word. -/
def inner (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (B : Curve) (D : Chamber) (v : Word) (ζ : ℂ) : ℝ :=
  if D ∈ I.disks A second ∧ (B.openTrace ∩ D.U).Nonempty then flowMean p.q v (cellPiece I D B) ζ else v.mean p.q ζ

theorem inner_in (h : D ∈ I.disks A second ∧ (B.openTrace ∩ D.U).Nonempty) :
    inner p I A second B D v = flowMean p.q v (cellPiece I D B) := by funext ζ; exact ite_eq_left h

theorem inner_out (h : ¬ (D ∈ I.disks A second ∧ (B.openTrace ∩ D.U).Nonempty)) : inner p I A second B D v = v.mean p.q := by
  funext ζ; exact ite_eq_right h

/-- The held value over a connected set which has one point in a record. -/
theorem held_form (hU : ValueUnique p I A second) (hI : I.marked) (hA : HeldPath I A second) (hR : N78_Mhd.Reads p I A second D v c τ) {N : Set ℂ}
    (hN : IsPreconnected N) (hs : N ⊆ I.openStrip) (hoff : ∀ w ∈ N, I.logPoint w ∉ inRegion I A) {w₀ : ℂ} (hw₀ : w₀ ∈ N) {j : ℤ}
    (h1 : pt (deck j w₀) ∈ D.U) : ∀ w ∈ N, pt (deck j w) ∈ D.U ∧ heldValue p I A second (E I w) = form p I D v c τ (deck j w) := by
  have hsub : pt '' (deck j '' N) ⊆ D.U := by
    obtain ⟨W, ⟨z, hz, hz2⟩, hW⟩ := hR.comp hI hA
    have h2 : pt (deck j w₀) ∈ pt '' (deck j '' N) := ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩
    have h3 : IsPreconnected (pt '' (deck j '' N)) :=
      (hN.image _ (by unfold deck; fun_prop : Continuous (deck j)).continuousOn).image _ OnePoint.continuous_coe.continuousOn
    have h4 : pt '' (deck j '' N) ⊆ I.strip \ W := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h5 := deck_strip j (hs hw)
      exact ⟨⟨_, h5, rfl⟩, hW _ h5 (by rw [I.logPoint_deck]; exact hoff w hw)⟩
    have h5 := h3.subset_connectedComponentIn h2 h4
    rw [hz2] at h1 ⊢
    rwa [connectedComponentIn_eq h1]
  intro w hw
  have h2 : pt (deck j w) ∈ D.U := hsub ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨h2, ?_⟩
  obtain ⟨h3, h4⟩ := inv_spec hR.chart (show deck j w ∈ pt ⁻¹' D.U from h2)
  have hval : HeldValueAt p I A second (E I w) (form p I D v c τ (deck j w)) :=
    held_iff.2 ⟨D, v, c, τ, hR, _, h3, deck j w, by rw [(chart_pt hR.chart h3).2, h4], by rw [I.logPoint_deck]; rfl, rfl⟩
  exact hU _ _ _ (Classical.epsilon_spec ⟨_, hval⟩) hval

/-- The correction over a connected set: 0, or read in the chart of one chamber, whose leave is canonical. -/
theorem corr_form (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) {N : Set ℂ} (hN : IsPreconnected N)
    (hs : N ⊆ I.openStrip) (hoff : ∀ w ∈ N, I.logPoint w ∉ inRegion I A) {w₀ : ℂ} (hw₀ : w₀ ∈ N) :
    ((¬ ∃ D ∈ I.disks A second, E I w₀ ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty) ∧ ∀ w ∈ N, cellCorr p I A second B (E I w) = 0) ∨
    ∃ D ∈ I.disks A second, (B.openTrace ∩ D.U).Nonempty ∧ ∃ k : ℤ, ∀ w ∈ N, pt (deck k w) ∈ D.U ∧
      cellCorr p I A second B (E I w) = flowMean p.q (Classical.epsilon (ChamberWord p I A second D)) (cellPiece I D B) (inv D.chart (deck k w)) -
        (Classical.epsilon (ChamberWord p I A second D)).mean p.q (inv D.chart (deck k w)) := by
  have same : ∀ u ∈ N, (fun D => D ∈ I.disks A second ∧ E I u ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty) =
      fun D => D ∈ I.disks A second ∧ E I w₀ ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty := fun u hu => by
    funext D
    refine propext ⟨fun h => ⟨h.1, ?_, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
    · obtain ⟨j, hj⟩ := N78_Mub.cover hI o h.1 hN hs hoff hu h.2.1
      exact ⟨_, (hj w₀ hw₀).1, (hj w₀ hw₀).2.1⟩
    · obtain ⟨j, hj⟩ := N78_Mub.cover hI o h.1 hN hs hoff hw₀ h.2.1
      exact ⟨_, (hj u hu).1, (hj u hu).2.1⟩
  by_cases h : ∃ D, D ∈ I.disks A second ∧ E I w₀ ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty
  swap
  · refine Or.inl ⟨h, fun w hw => ?_⟩
    rw [N78_Mub.corr_eq, same w hw]
    unfold N78_Mub.corrOf; rw [dite_eq_right h]
  right
  obtain ⟨d1, d2, d3⟩ := h.choose_spec
  obtain ⟨c1, c2, -⟩ := N78_Mub.canon_facts hI o d1
  have d2' : E I w₀ ∈ cellDomain I (canonLeave I h.choose) := by
    obtain ⟨u, hu, e⟩ := d2; exact ⟨u, c2.symm ▸ hu, e⟩
  obtain ⟨j, hj⟩ := N78_Mub.cover hI o c1 hN hs hoff hw₀ d2'
  refine ⟨canonLeave I h.choose, c1, by rw [c2]; exact d3, j, fun w hw => ⟨(hj w hw).1, ?_⟩⟩
  rw [N78_Mub.corr_eq, same w hw]
  have e : cellCoord I (canonLeave I h.choose) (E I w) = inv (canonLeave I h.choose).chart (deck j w) := by
    unfold cellCoord
    rw [(hj w hw).2.2, (N78_Mub.coord_eq c1 (hj w hw).1).2]
    rfl
  unfold N78_Mub.corrOf
  rw [dite_eq_left h, e]

/-- **The mean near a point is the formula of one record.** -/
theorem frame (hU : ValueUnique p I A second) (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A)))
    (hr : (∀ D ∈ I.disks A second, ∃ v τ, ChamberWord p I A second D v ∧ HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ) ∧
      (second = false → ∀ r D, E3.Pocket I A r D → ∃ τ, PocketTurn I D τ)) {N : Set ℂ} (hN : IsPreconnected N)
    (hs : N ⊆ I.openStrip) (hoff : ∀ w ∈ N, I.logPoint w ∉ inRegion I A) {w₀ : ℂ} (hw₀ : w₀ ∈ N)
    (hc : ∃ k : ℤ, (∃ D ∈ I.disks A second, pt (deck k w₀) ∈ D.U) ∨ (second = false ∧ ∃ r D, E3.Pocket I A r D ∧ pt (deck k w₀) ∈ D.U)) :
    ∃ D v c τ, N78_Mhd.Reads p I A second D v c τ ∧ ∃ k : ℤ, ∀ w ∈ N, pt (deck k w) ∈ D.U ∧
      heldValue p I A second (E I w) + cellCorr p I A second B (E I w) - AnnularCut.γ p * I.edgeExt w =
        inner p I A second B D v (inv D.chart (deck k w)) + chi p.q * τ (inv D.chart (deck k w)) - c + p.r * k := by
  have hA : HeldPath I A second := ⟨B, o⟩
  have turn : ∀ (k : ℤ) (w : ℂ), AnnularCut.γ p * I.edgeExt (deck k w) = AnnularCut.γ p * I.edgeExt w + p.r * k := fun k w => by
    have h0 : fullTurn ≠ 0 := N78_Mhd.turn_pos.ne'
    rw [N78_Mua.ext_deck k hI]; unfold AnnularCut.γ; field_simp
  rcases corr_form (p := p) hI o hN hs hoff hw₀ with ⟨h, h0⟩ | ⟨D, hD, hB, k, hk⟩
  · -- the moving path does not enter
    have key : ∃ D v c τ, N78_Mhd.Reads p I A second D v c τ ∧ ∃ k : ℤ, pt (deck k w₀) ∈ D.U := by
      obtain ⟨k, ⟨D, hD, h1⟩ | ⟨h2, r, D, hD, h1⟩⟩ := hc
      · obtain ⟨v, τ, a, b⟩ := hr.1 D hD
        exact ⟨D, v, _, τ, Or.inl ⟨hD, a, b, rfl⟩, k, h1⟩
      · obtain ⟨τ, b⟩ := hr.2 h2 r D hD
        exact ⟨D, _, _, τ, Or.inr ⟨h2, r, hD, b, rfl, rfl⟩, k, h1⟩
    obtain ⟨D, v, c, τ, hR, k, h1⟩ := key
    refine ⟨D, v, c, τ, hR, k, fun w hw => ?_⟩
    obtain ⟨h2, h3⟩ := held_form hU hI hA hR hN hs hoff hw₀ h1 w hw
    refine ⟨h2, ?_⟩
    have ne : ¬ (D ∈ I.disks A second ∧ (B.openTrace ∩ D.U).Nonempty) := fun h4 =>
      h ⟨D, h4.1, ⟨_, h1, by rw [I.logPoint_deck, N78_Mub.read_E hI (hs hw₀)]⟩, h4.2⟩
    rw [h3, h0 w hw]
    rw [inner_out ne]
    unfold form
    rw [turn]; ring
  · obtain ⟨v₀, τ, a, b⟩ := hr.1 D hD
    have a' := Classical.epsilon_spec (p := ChamberWord p I A second D) ⟨v₀, a⟩
    have hR : N78_Mhd.Reads p I A second D (Classical.epsilon (ChamberWord p I A second D)) (if second then p.d else 0) τ := Or.inl ⟨hD, a', b, rfl⟩
    refine ⟨D, _, _, τ, hR, k, fun w hw => ⟨(hk w hw).1, ?_⟩⟩
    obtain ⟨h2, h3⟩ := held_form hU hI hA hR hN hs hoff hw₀ (hk w₀ hw₀).1 w hw
    rw [h3, (hk w hw).2]
    rw [inner_in ⟨hD, hB⟩]
    unfold form
    rw [turn]; ring

end IGBlueprint.Lib.N78_Mue
