import IGBlueprint.Lib.N78_MhdMis
import IGBlueprint.Lib.N78_MhdEdg
import IGBlueprint.Lib.N78_EdgeAngle

/-!
# Node 78.1, `held_off_self`: the held value along a set off the held line

`wall_turn`: a wall of the chambers in the open strip lies on a turn of the held line. `local_form`: on a connected set of the strip off the
held line and its turns, the held value is one constant (no chamber has a value there) or it is the formula of one chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint
open IGBlueprint.E3 (HeldPath HeldValueAt heldValue ChamberWord ChartTurn inRegion)
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec inv_diff chart_pt E)
open IGBlueprint.Lib.N79_1RulMov (disk_sub)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

/-- The words of `heldValue_unique` of the other group. -/
def ValueUnique : Prop := ∀ (p : PairParameters) (_ : p.good) (I : AnnularCut) (_ : I.marked) (A : Curve) (second : Bool)
  (_ : HeldPath I A second) (x : ℂ) (y y' : ℝ) (_ : HeldValueAt p I A second x y) (_ : HeldValueAt p I A second x y'), y = y'

/-- A wall in the open strip lies on a turn of the held line. -/
theorem wall_turn (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) {ζ : ℂ} (hζ : ζ ∈ I.openStrip)
    (h : pt ζ ∈ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) : ∃ j : ℤ, pt (deck j ζ) ∈ A.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hz : ∀ j : ℤ, pole ∉ A.trace → pt ζ ∈ (AnnularCut.liftShift A j).trace → ∃ j : ℤ, pt (deck j ζ) ∈ A.trace := fun j hp h =>
    ⟨-j, by convert shift_back hp h using 2; simp only [deck]; push_cast; ring⟩
  have h0 : pt ζ ∈ A.trace → ∃ j : ℤ, pt (deck j ζ) ∈ A.trace := fun h => ⟨0, by simpa [deck] using h⟩
  cases second
  · have o : I.ordered (B, A) := o
    obtain ⟨-, P⟩ := arms_of hm o
    have hs := separated_of hI o
    have hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
      exact ⟨q1, q2, q3, q4, q5, P.pole⟩
    have n1 := IGBlueprint.Piece.near_right hs hH
    have n2 := IGBlueprint.Piece.near_left hs hH
    have fin : ∀ d : Curve, d.finish ∈ d.trace := fun d => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rcases h with h | h
    · have h : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).join
         ((AnnularCut.liftShift A (-1)).between (pt ((I.nearestBase A .right)*Complex.I)) (AnnularCut.liftShift A (-1)).finish)).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)] at h
      exact hz _ P.pole (IGBlueprint.Piece.between_sub n1 (fin _) (h.resolve_left (off_line hζ)))
    · have h : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
         (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h
      exact h0 (IGBlueprint.Piece.between_sub n2 (fin _) (h.resolve_left (off_line hζ)))
  · have o : I.ordered (A, B) := o
    obtain ⟨P, -⟩ := arms_of hm o
    rcases h with h | h
    · have h : pt ζ ∈ (((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).join A).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans P.start.symm)] at h
      exact h0 (h.resolve_left (off_line hζ))
    · have h : pt ζ ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).join
         (AnnularCut.liftShift A 1)).trace := h
      have e2 : ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).finish = (AnnularCut.liftShift A 1).start := by
        rw [(N79_1Rul.line_spec _ _).2.1, (P.shift 1).start]; push_cast; rw [mul_one]
      rw [N7_3Fin.trace_join e2] at h
      exact hz _ P.pole (h.resolve_left (off_line hζ))

/-- Off the held line in the region, there is no wall. -/
theorem no_wall (hI : I.marked) (hA : HeldPath I A second) {ζ : ℂ} (hζ : ζ ∈ I.openStrip) (h : I.logPoint ζ ∉ inRegion I A) :
    pt ζ ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace := fun h1 => by
  obtain ⟨B, o⟩ := hA
  obtain ⟨j, hj⟩ := wall_turn (second := second) hI o hζ h1
  exact h ⟨_, hj, I.logPoint_deck j ζ⟩

theorem disk_chart (hD : D ∈ I.disks A second) : ChordChart D.chart (pt '' (pt ⁻¹' D.U)) D.enter D.leave := by
  have h : pt '' (pt ⁻¹' D.U) = D.U := image_preimage_eq_of_subset fun x hx => by
    obtain ⟨w, -, rfl⟩ := disk_sub hD hx; exact ⟨w, rfl⟩
  rw [h]; exact (N79_1Rul.chart_strip hD.2.1).1

theorem disk_strip (hD : D ∈ I.disks A second) {w : ℂ} (hw : pt w ∈ D.U) : w ∈ I.openStrip := by
  obtain ⟨v, hv, e⟩ := disk_sub hD hw
  rwa [← N79_1RulHld.pt_emb.injective e]

/-- The formula of the chamber `D` at the point `w` of it. -/
def form (p : PairParameters) (I : AnnularCut) (second : Bool) (D : Chamber) (v : Word) (τ : ℂ → ℝ) (w : ℂ) : ℝ :=
  v.mean p.q (inv D.chart w) + chi p.q * τ (inv D.chart w) - (if second then p.d else 0) +
    AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w

/-- The value where no chamber gives one. -/
def none' : ℝ := Classical.epsilon fun _ : ℝ => False

theorem held_none {x : ℂ} (h : ¬ ∃ y, HeldValueAt p I A second x y) : heldValue p I A second x = none' := by
  have e : HeldValueAt p I A second x = fun _ => False := by
    funext y; exact propext ⟨fun h1 => h ⟨y, h1⟩, False.elim⟩
  show Classical.epsilon _ = _
  rw [e]; rfl

theorem deck_strip (n : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) : deck n w ∈ I.openStrip := I.deck_mem_openStrip n hw

/-- **The held value on a connected set off the held line.** -/
theorem local_form (hU : ValueUnique) (hp : p.good) (hI : I.marked) (hA : HeldPath I A second) {N : Set ℂ} (hN : IsPreconnected N)
    (hs : N ⊆ I.openStrip) (hoff : ∀ w ∈ N, I.logPoint w ∉ inRegion I A) :
    (∀ w ∈ N, heldValue p I A second (E I w) = none') ∨
      ∃ D ∈ I.disks A second, ∃ v : Word, ∃ τ : ℂ → ℝ, Lift H (localCoord D.chart) τ ∧ ∃ n : ℤ, ∀ w ∈ N, pt (deck n w) ∈ D.U ∧
        heldValue p I A second (E I w) = form p I second D v τ (deck n w) := by
  by_cases h : ∃ w ∈ N, ∃ y, HeldValueAt p I A second (E I w) y
  swap
  · exact Or.inl fun w hw => held_none fun ⟨y, hy⟩ => h ⟨w, hw, y, hy⟩
  right
  obtain ⟨w₀, hw₀, y, D, hD, v, hv, τ, hτ, ζ, hζ, w₁, e1, e2, -⟩ := h
  have h1 : pt w₁ ∈ D.U := by
    rw [e1]; exact (N79_1Rul.chart_strip hD.2.1).1.1.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
  have h1s := disk_strip hD h1
  obtain ⟨j, hj⟩ := (N79_1PosSta.map_facts hI).2.1 w₀ (hs hw₀) w₁ h1s e2.symm
  have hj' : deck j w₀ = w₁ := by rw [hj]; simp only [deck, fullTurn]; push_cast; ring
  refine ⟨D, hD, v, τ, hτ.1, j, ?_⟩
  have hsub : pt '' (deck j '' N) ⊆ D.U := by
    obtain ⟨z, hz, hz2⟩ := hD.1
    have h2 : pt w₁ ∈ pt '' (deck j '' N) := ⟨_, ⟨w₀, hw₀, rfl⟩, by rw [hj']⟩
    have h3 : IsPreconnected (pt '' (deck j '' N)) :=
      (hN.image _ (by unfold deck; fun_prop : Continuous (deck j)).continuousOn).image _ OnePoint.continuous_coe.continuousOn
    have h4 : pt '' (deck j '' N) ⊆ I.strip \ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h5 := deck_strip j (hs hw)
      exact ⟨⟨_, h5, rfl⟩, no_wall hI hA h5 (by rw [I.logPoint_deck]; exact hoff w hw)⟩
    have h5 := h3.subset_connectedComponentIn h2 h4
    rw [hz2] at h1 ⊢
    rwa [connectedComponentIn_eq h1]
  intro w hw
  have h2 : pt (deck j w) ∈ D.U := hsub ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨h2, ?_⟩
  obtain ⟨h3, h4⟩ := inv_spec (disk_chart hD) (show deck j w ∈ pt ⁻¹' D.U from h2)
  have hval : HeldValueAt p I A second (E I w) (form p I second D v τ (deck j w)) :=
    ⟨D, hD, v, hv, τ, hτ, _, h3, deck j w, by rw [(chart_pt (disk_chart hD) h3).2, h4], by rw [I.logPoint_deck]; rfl, rfl⟩
  exact hU p hp I hI A second hA _ _ _ (Classical.epsilon_spec ⟨_, hval⟩) hval

end IGBlueprint.Lib.N78_Mhd
