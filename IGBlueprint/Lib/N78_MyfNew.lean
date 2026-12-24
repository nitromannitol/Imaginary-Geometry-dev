import IGBlueprint.Lib.N78_MyfTop
import IGBlueprint.Lib.N78_MueRec
import IGBlueprint.Lib.N78_MyjEnd
import IGBlueprint.Lib.N78_MykTop

/-!
# Node 78.1, `HeldSideStep` with the corrected turn

Written while `HeldTurn` lacked its third alternative; now `HeldTurn` has the text of `N78_Mue.HeldTurn'`, and the statements in the words of
`N78_MhdDef` are proved too (N78_MytTop). Here the held value is read with the corrected turn `N78_Mue.HeldTurn'`, all else word for word as in `N78_MhdDef`: `heldValue'`, `pairValue'`,
`HeldSideStep'`. `valueUnique'`: it has one value at each point. `heldSide'`: **the sides of the held path**, without a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Myf

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N78_Mua (CleanBank LastStep hold_of pocket_iff pocket_disk pocket_cross pocket_same pocketTurn_unique point_same inner_same disks_region
  last_reached lastStep_of)
open IGBlueprint.Lib.N79_1PosSta (E inv inv_spec chart_pt)

/-- `E3.HeldValueAt` with `HeldTurn'`. -/
def HeldValueAt' (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (x : ℂ) (y : ℝ) : Prop :=
  (∃ D ∈ I.disks A second, ∃ v : Word, ChamberWord p I A second D v ∧
    ∃ τ : ℂ → ℝ, HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D τ ∧
      ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
        y = v.mean p.q ζ + chi p.q * τ ζ - (if second then p.d else 0) + AnnularCut.γ p * I.edgeExt w) ∨
  (second = false ∧ ∃ right : Bool, ∃ D : Chamber, E3.Pocket I A right D ∧
    ∃ τ : ℂ → ℝ, PocketTurn I D τ ∧
      ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
        y = (pocketWord p right).mean p.q ζ + chi p.q * τ ζ - pocketShift p right +
          AnnularCut.γ p * I.edgeExt w)

/-- `E3.heldValue` with `HeldTurn'`. -/
def heldValue' (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (x : ℂ) : ℝ :=
  Classical.epsilon (HeldValueAt' p I A second x)

/-- `E3.pairValue` with `HeldTurn'`. -/
def pairValue' (p : PairParameters) (I : AnnularCut) (j : Bool) (X : DirectedPair) (x : ℂ) : ℝ :=
  heldValue' p I (pr X j) (!j) x + cellCorr p I (pr X j) (!j) (pr X (!j)) x

/-- **`N78_Mue.HeldSideStep` with the corrected turn.** -/
def HeldSideStep' : Prop := ∀ (p : PairParameters), p.good → ∀ I : AnnularCut, I.marked → ∀ X : DirectedPair, I.ordered X → Bare X → ∀ j : Bool,
  SideRead p I X (pairValue' p I j X) j

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {v : Word} {c : ℝ} {τ : ℂ → ℝ}

/-- `N78_Mhd.Reads` with `HeldTurn'`. -/
def Reads' (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (v : Word) (c : ℝ) (τ : ℂ → ℝ) : Prop :=
  (D ∈ I.disks A second ∧ ChamberWord p I A second D v ∧ HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D τ ∧
      c = if second then p.d else 0) ∨
    (second = false ∧ ∃ right : Bool, E3.Pocket I A right D ∧ PocketTurn I D τ ∧ v = pocketWord p right ∧ c = pocketShift p right)

theorem held_iff' {x : ℂ} {y : ℝ} : HeldValueAt' p I A second x y ↔ ∃ D v c τ, Reads' p I A second D v c τ ∧ ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ,
    pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧ y = v.mean p.q ζ + chi p.q * τ ζ - c + AnnularCut.γ p * I.edgeExt w := by
  constructor
  · rintro (⟨D, hD, v, hv, τ, hτ, ζ, hζ, w, h⟩ | ⟨hs, r, D, hD, τ, hτ, ζ, hζ, w, h⟩)
    · exact ⟨D, v, _, τ, Or.inl ⟨hD, hv, hτ, rfl⟩, ζ, hζ, w, h⟩
    · exact ⟨D, _, _, τ, Or.inr ⟨hs, r, hD, hτ, rfl, rfl⟩, ζ, hζ, w, h⟩
  · rintro ⟨D, v, c, τ, ⟨hD, hv, hτ, rfl⟩ | ⟨hs, r, hD, hτ, rfl, rfl⟩, ζ, hζ, w, h⟩
    · exact Or.inl ⟨D, hD, v, hv, τ, hτ, ζ, hζ, w, h⟩
    · exact Or.inr ⟨hs, r, D, hD, τ, hτ, ζ, hζ, w, h⟩

/-- A record of the corrected words lies in the same region as a record with a chart turn: the lemmas on the region of a record are those of `N78_Mhd.Reads`.
For a chamber they are taken from its `disks` clause. -/
theorem Reads'.region (hI : I.marked) (hA : HeldPath I A second) (h : Reads' p I A second D v c τ) :
    D.marked ∧ D.U ⊆ I.strip ∧ D.U ⊆ pt '' I.gap A second ∧ ∃ W : Set Sph, IsComp (I.strip \ W) D.U ∧
      ∀ ζ ∈ I.openStrip, I.logPoint ζ ∉ inRegion I A → pt ζ ∉ W := by
  have key : ∀ {W : Set Sph}, IsComp (I.strip \ W) D.U → D.U ⊆ I.strip := fun ⟨z, _, e⟩ x hx => by
    rw [e] at hx; exact (connectedComponentIn_subset _ _ hx).1
  rcases h with ⟨h, -⟩ | ⟨hs, r, h, h', h1, h2⟩
  · exact ⟨h.2.1, key h.1, h.2.2.1, _, h.1, fun ζ hζ h1 => no_wall hI hA hζ h1⟩
  · have R : N78_Mhd.Reads p I A second D v c τ := Or.inr ⟨hs, r, h, h', h1, h2⟩
    exact ⟨R.marked, R.sub, by rw [hs]; exact (pocket_iff.1 h).2.2.1, R.comp hI hA⟩

theorem Reads'.chart (hI : I.marked) (hA : HeldPath I A second) (h : Reads' p I A second D v c τ) :
    ChordChart D.chart (pt '' (pt ⁻¹' D.U)) D.enter D.leave := by
  obtain ⟨m, s, -⟩ := h.region hI hA
  have e : pt '' (pt ⁻¹' D.U) = D.U := image_preimage_eq_of_subset fun x hx => by
    obtain ⟨w, -, rfl⟩ := s hx; exact ⟨w, rfl⟩
  rw [e]; exact (N79_1Rul.chart_strip m).1

/-- In the last chamber the corrected turn is the old one. -/
theorem last_old (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) (hne : (closure D.U ∩ I.oneEdge).Nonempty)
    (h : HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D τ) : HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ := by
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := N78_Mua.seat_of hI hA
  exact Or.inl (h.resolve_right fun h => (h.elim And.left And.left) (last_reached hI hA (last_of S hD hne)))

/-- **One value at each point**, with the corrected turn. -/
theorem valueUnique' (hp : p.good) (hI : I.marked) (hA : HeldPath I A second) (x : ℂ) (y y' : ℝ) (hy : HeldValueAt' p I A second x y)
    (hy' : HeldValueAt' p I A second x y') : y = y' := by
  have hc : second = false → CleanBank I A := fun _ => N78_Mua.cleanBank I A
  have hL : LastStep := lastStep_of N78_Mxs.sideLowerStep
  obtain ⟨D, v, c, τ, hR, ζ, hζ, w, e1, e2, rfl⟩ := held_iff'.1 hy
  obtain ⟨D', v', c', τ', hR', ζ', hζ', w', e1', e2', rfl⟩ := held_iff'.1 hy'
  obtain ⟨m, s, g, -⟩ := hR.region hI hA
  obtain ⟨m', s', g', -⟩ := hR'.region hI hA
  have hw : pt w ∈ D.U := by rw [e1]; exact (N79_1Rul.chart_strip m).1.1.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
  have hw' : pt w' ∈ D'.U := by rw [e1']; exact (N79_1Rul.chart_strip m').1.1.1.2.2.1.mapsTo ⟨ζ', hζ', rfl⟩
  have mem : ∀ {z : ℂ} {U : Set Sph} {S : Set ℂ}, U ⊆ pt '' S → pt z ∈ U → z ∈ S := fun hU hz => by
    obtain ⟨u, hu, e⟩ := hU hz
    rwa [← N79_1RulHld.pt_emb.injective e]
  have hww : w = w' := point_same hI hA (mem g hw) (mem g' hw') (mem s hw) (mem s' hw') (e2.trans e2'.symm)
  subst hww
  have hx : (D.U ∩ D'.U).Nonempty := ⟨_, hw, hw'⟩
  have hz : D.chart (pt ζ) = D'.chart (pt ζ') := e1.symm.trans e1'
  have same : D = D' → ζ = ζ' := fun e => by
    subst e
    have cl : ∀ {u : ℂ}, u ∈ QuantumZipper.H → pt u ∈ closure half := fun hu => subset_closure ⟨_, hu, rfl⟩
    exact N79_1RulHld.pt_emb.injective (N79_1Rul.chart_inj m (cl hζ) (cl hζ') hz)
  congr 1
  rcases hR with ⟨hD, hv, hτ, rfl⟩ | ⟨hs, r, hD, hτ, rfl, rfl⟩ <;> rcases hR' with ⟨hD', hv', hτ', rfl⟩ | ⟨hs', r', hD', hτ', rfl, rfl⟩
  · congr 1
    by_cases hd : Disjoint (closure D.U) I.oneEdge
    · have e := inner_same hI hA hD hD' hx hd
      subst e
      obtain rfl := same rfl
      have word : ∀ {v}, ChamberWord p I A second D v → v = I.word p second A D := fun h => by
        rcases h with h | ⟨h, -⟩
        · exact h.2
        · exact absurd h (Set.not_nonempty_iff_eq_empty.2 hd.inter_eq)
      rw [word hv, word hv', heldTurn'_unique hI hA hD hτ hτ' hζ]
    · have hne := Set.not_disjoint_iff_nonempty_inter.1 hd
      have hU := disks_region hD hD' hx
      exact hL p hp I hI A second hA D hD D' hD' hU hne v v' hv hv' τ τ' (last_old hI hA hD hne hτ) (last_old hI hA hD' (hU ▸ hne) hτ') ζ hζ
        ζ' hζ' hz
  · subst hs'
    exact absurd (by rwa [inter_comm]) (pocket_disk (hold_of hI hA) (hc rfl) hI hA hD' hD)
  · subst hs
    exact absurd hx (pocket_disk (hold_of hI hA) (hc rfl) hI hA hD hD')
  · subst hs
    have h := hold_of hI hA
    have hr : r = r' := by
      cases r <;> cases r'
      · rfl
      · exact absurd (by rwa [inter_comm]) (pocket_cross h (hc rfl) hD' hD)
      · exact absurd hx (pocket_cross h (hc rfl) hD hD')
      · rfl
    subst hr
    have e := pocket_same h (hc rfl) hD hD' hx
    subst e
    obtain rfl := same rfl
    rw [pocketTurn_unique I D τ τ' hτ hτ' hζ]

/-- The held value over a connected set which has one point in a record (`N78_Mue.held_form`). -/
theorem held_form' (hp : p.good) (hI : I.marked) (hA : HeldPath I A second) (hR : Reads' p I A second D v c τ) {N : Set ℂ}
    (hN : IsPreconnected N) (hs : N ⊆ I.openStrip) (hoff : ∀ w ∈ N, I.logPoint w ∉ inRegion I A) {w₀ : ℂ} (hw₀ : w₀ ∈ N) {j : ℤ}
    (h1 : pt (deck j w₀) ∈ D.U) : ∀ w ∈ N, pt (deck j w) ∈ D.U ∧ heldValue' p I A second (E I w) = form p I D v c τ (deck j w) := by
  have hsub : pt '' (deck j '' N) ⊆ D.U := by
    obtain ⟨-, -, -, W, ⟨z, hz, hz2⟩, hW⟩ := hR.region hI hA
    have h2 : pt (deck j w₀) ∈ pt '' (deck j '' N) := ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩
    have h3 : IsPreconnected (pt '' (deck j '' N)) :=
      (hN.image _ (by unfold deck; fun_prop : Continuous (deck j)).continuousOn).image _ OnePoint.continuous_coe.continuousOn
    have h4 : pt '' (deck j '' N) ⊆ I.strip \ W := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h5 := N78_Mhd.deck_strip j (hs hw)
      exact ⟨⟨_, h5, rfl⟩, hW _ h5 (by rw [I.logPoint_deck]; exact hoff w hw)⟩
    have h5 := h3.subset_connectedComponentIn h2 h4
    rw [hz2] at h1 ⊢
    rwa [connectedComponentIn_eq h1]
  intro w hw
  have h2 : pt (deck j w) ∈ D.U := hsub ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨h2, ?_⟩
  have hch := hR.chart hI hA
  obtain ⟨h3, h4⟩ := inv_spec hch (show deck j w ∈ pt ⁻¹' D.U from h2)
  have hval : HeldValueAt' p I A second (E I w) (form p I D v c τ (deck j w)) :=
    held_iff'.2 ⟨D, v, c, τ, hR, _, h3, deck j w, by rw [(chart_pt hch h3).2, h4], by rw [I.logPoint_deck]; rfl, rfl⟩
  exact valueUnique' hp hI hA _ _ _ (Classical.epsilon_spec ⟨_, hval⟩) hval

end IGBlueprint.Lib.N78_Myf
