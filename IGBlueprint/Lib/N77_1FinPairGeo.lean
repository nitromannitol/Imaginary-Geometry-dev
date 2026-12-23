import IGBlueprint.Lib.N77_1FinDefs
import IGBlueprint.Lib.N77_1FinCan
import IGBlueprint.Lib.N77_2FinPrv
import IGBlueprint.Lib.N77_2FinNeg
import IGBlueprint.Lib.N77_2FinScl
import IGBlueprint.Lib.N29_8GeoLens
import IGBlueprint.Lib.N29_8PropDet

/-!
# Node 77.1, one parameter: the lenses of the held lift and the lenses of the ray

`Pair.core`: the lines of a good pair of rays are ordered. `part_eq`: the traversal of a lens of the held lift by the relative lift
is the transit of one based lens of the ray. `clauses`: the two deterministic clauses of `pairComponents'` from the order.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N29_8Geo (Pair)

variable {s : Seed} {θ φ : ℝ} {e e₂ : PlaneRay}

/-- **The lines of a good pair are ordered.** -/
theorem pair_core (h : Pair s θ φ e e₂) : Core e.tipLog e₂.tipLog where
  lf := h.old.line
  lg := h.new.line
  lo := h.below.1
  hi := h.below.2
  n1 := fun x y hxy hs => by
    obtain ⟨x',y',h1,h2⟩ := sub_symm h.new.line h.old.line hxy hs
    exact h.noarc 0 h1 (by rwa [deck_zero_comp])
  n2 := fun x y hxy => h.noarc 1 hxy

/-- The first sheet of a ray is a lift of its path. -/
theorem lifts_ray (he : Fine e) (s : Seed) (θ : ℝ) : (sheets s θ e.sequence 0).lifts e.path := by
  have h1 := N29_8Geo.fine_line he s θ 0
  have h2 := curve_eq he θ (p := s) 0
  rw [N26_1Fin.addIndex_zero] at h2
  exact ⟨h1,h2⟩

/-- The two deterministic clauses of `pairComponents'` for one second curve. -/
theorem clauses {a b : Passage} {A B : Curve} (h : orderedLifts a b (A,B)) :
    (∀ U, IsComp (a.gapRegion (a.translate 1)) U → ∃ l : Lens, (l.incident a (a.translate 1) ∧ l.scaled) ∧ points l.dom = U) ∧
    orderedLifts a (relativeLift a B) (A,B) ∧
    (∀ l : Lens, l.incident a (a.translate 1) → l.crosses (relativeLift a B).packedLine) ∧
    ∀ l j : Lens, l.incident a (a.translate 1) → j.incident a (a.translate 1) → a.packedLine.precedes l.exit j.entry →
      (relativeLift a B).packedLine.precedes l.exit j.entry := by
  have h1 := (rel_spec h).1
  have hc := core_of_ordered h1
  have hp := logPartition_of (a := a) (b := relativeLift a B) (c := a.translate 1) hc.lf hc.lg rfl hc.lo hc.hi (noShare_of hc.n1)
    fun x y x' y' _ hxy' he => hc.n2 x' y' hxy' (he ▸ image_subset_range _ _)
  obtain ⟨-,-,-,-,h2,h3,h4⟩ := hp
  refine ⟨fun U hU => ?_,h1,h3,fun l j hl hj hlj => (h4 l j hl hj hlj).2⟩
  obtain ⟨l,hl,hd⟩ := (h2 U hU).2
  obtain ⟨r,hr,hs⟩ := N29_8Prop.exists_scale (exists_walls (a := a) (c := a.translate 1) hc.lf (proper_deck hc.lf 1) hl.1 hl.2.2).1
  exact ⟨dil l r,⟨incident_dil hr hl,hs⟩,hd⟩

/-- **A lens of the held lift is a lens of the ray on another sheet**, with the same traversals. -/
theorem part_eq (he : Fine e) (s : Seed) (θ : ℝ) : ∃ n : ℤ, ∀ l : Lens,
    l.incident (heldLift' e.path) ((heldLift' e.path).translate 1) →
    (N36_2Fin.dl l (-n)).incident (sheets s θ e.sequence 0) (sheets s θ e.sequence 1) ∧
    ∀ (φ : ℝ) (e₂ : PlaneRay), Pair s θ φ e e₂ → (N36_2Fin.dl l (-n)).transit s φ e₂.sequence =
      l.traversal (relativeLift (heldLift' e.path) e₂.path).packedLine := by
  set a := sheets s θ e.sequence 0 with ha
  have la : a.lifts e.path := lifts_ray he s θ
  have pa : ProperLine a.pos := (proper_of_line la.1).1
  have ea : a.pos = e.tipLog := sheet_zero he s θ
  obtain ⟨hH,n,o,hn⟩ := held_spec la
  set H := heldLift' e.path with hHd
  have pH : ProperLine H.pos := (proper_of_line hH.1).1
  have pn := proper_deck pa n
  have pn1 : ProperLine (deck 1 ∘ (a.translate n).pos) := proper_deck pn 1
  have pc : (sheets s θ e.sequence 1).pos = deck 1 ∘ e.tipLog := (sheet_line he s θ 1).2.1
  refine ⟨n,fun l hl => ?_⟩
  -- the lens over the translated sheets
  have h1 : l.incident (a.translate n) ((a.translate n).translate 1) := by
    refine incident_time (a := H) (c := H.translate 1) pH (proper_deck pH 1) o.symm o.symm ?_ ?_ hl
    · rw [hn]; funext t; simp [Passage.translate]
    · show deck 1 ∘ (deck n ∘ a.pos) = (deck 1 ∘ H.pos) ∘ o.symm
      rw [hn]; funext t; simp
  have h2 := N36_2Fin.incident_dl (j := -n) (a := a.translate n) (a' := a) (c := (a.translate n).translate 1)
    (c' := sheets s θ e.sequence 1) pn pa pn1 (by rw [pc]; exact proper_deck he.line 1) (by
      show a.pos = deck (-n) ∘ deck n ∘ a.pos
      rw [deck_comp,neg_add_cancel,deck_zero_comp]) (by
      show _ = deck (-n) ∘ deck 1 ∘ deck n ∘ a.pos
      rw [pc,deck_comp,deck_comp,ea]; congr 2; ring) h1
  refine ⟨h2.2,fun φ e₂ hP => ?_⟩
  set b := sheets s φ e₂.sequence 0 with hb
  have lb : b.lifts e₂.path := lifts_ray hP.new s φ
  have eb : b.pos = e₂.tipLog := sheet_zero hP.new s φ
  have pb : ProperLine b.pos := (proper_of_line lb.1).1
  have c0 : Core a.pos b.pos := by rw [ea,eb]; exact pair_core hP
  have c1 : Core H.pos (b.translate n).pos := by
    rw [hn]; exact (c0.trans n).time o (OrderIso.refl ℝ)
  have h3 := rel_spec (ordered_of_core hH (trans_lifts lb n) c1)
  rw [h3.2]
  have h4 := trav_dl hl.1 h2.1 (b := b.translate n) (proper_deck pb n) (cross_of_core c1 hl) (-n)
  rw [←h4]
  show (N36_2Fin.dl l (-n)).traversal b.packedLine = _
  congr 1
  exact packed_time (a := (b.translate n).translate (-n)) (proper_deck (proper_deck pb n) (-n)) (OrderIso.refl ℝ) (by
    show b.pos = (deck (-n) ∘ deck n ∘ b.pos) ∘ _
    rw [deck_comp,neg_add_cancel,deck_zero_comp]; rfl)

end IGBlueprint.Lib.N77_1Fin
