import IGBlueprint.Lib.N77_2FinNlw
import IGBlueprint.S03
import IGBlueprint.Lib.N14_1Pair

/-!
# Node 77.2: the resampling property of the reversed pair

`match_lens`: a lens of the reversed line is the half turn of a lens of the line. `pair_rev`: the component law for `(A, M)` gives the
component law, with the weights exchanged, for the reversed curve and the reversed law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-- The reversed traversal in the exchanged chart. -/
def E (X : Curve) : Curve := X.rev.map exchange

theorem meas_E : Measurable E := (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp N15_8Fin.measurable_rev

theorem E_E (X : Curve) : E (E X) = X := by
  have hi := N17_2Rev.continuous_exchange
  unfold E
  rw [N3_2.rev_map isCompact_univ (subset_univ _) hi.continuousOn,N73_1Fin.map_map_univ _ hi hi,N14_1.rev_rev_curve,
    show exchange ∘ exchange = id from funext N3_2.exchange_exchange,N61_1.map_id_curve]

/-- The law of the reversed traversal. -/
theorem law_E {p : PairParameters} (hp : p.good) : (chordal p.q p.word).map E = chordal p.q p.swap.word := by
  have hl := N14_1.lam_pos' hp.1.1
  have h1 : -2 < p.left := by
    have : 0 < (p.r-p.d)/lam p.q := div_pos (sub_pos.2 hp.2.2) hl
    unfold PairParameters.left; linarith
  have h2 : -2 < p.right := by
    have : 0 < p.d/lam p.q := div_pos hp.2.1 hl
    unfold PairParameters.right; linarith
  have h3 := (IGBlueprint.n3_2 p.q p.left p.right hp.1 h1 h2).1
  have me := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have h4 : p.swap.word = .adjacent p.right p.left := by
    unfold PairParameters.word PairParameters.swap PairParameters.left PairParameters.right
    congr 3; ring
  rw [h4]
  have h5 : (chordal p.q p.word).map E = (backwards (adjLaw p.q p.left p.right)).map fun c => c.map exchange :=
    (Measure.map_map me N15_8Fin.measurable_rev).symm
  rw [h5,h3]
  show ((chordal p.q (.adjacent p.right p.left)).map fun c => c.map exchange).map (fun c => c.map exchange) = _
  rw [Measure.map_map me me]
  have h6 : (fun c : Curve => c.map exchange) ∘ (fun c => c.map exchange) = id := funext fun c => by
    show (c.map exchange).map exchange = c
    rw [N73_1Fin.map_map_univ _ N17_2Rev.continuous_exchange N17_2Rev.continuous_exchange,
      show exchange ∘ exchange = id from funext N3_2.exchange_exchange,N61_1.map_id_curve]
  rw [h6,Measure.map_id]

variable {l : Lens} {a b c : Passage}

theorem trans_zero (a : Passage) : a.translate 0 = a := by
  show ({a with pos := deck 0 ∘ a.pos} : Passage) = a
  rw [deck_zero_comp]

/-- The second line crosses the lenses. -/
theorem cross_of_core (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) : l.crosses b.packedLine := by
  have hp := logPartition_of (a := a) (b := b) (c := a.translate 1) h.lf h.lg rfl h.lo h.hi (noShare_of h.n1) fun x y x' y' _ hxy' he =>
    h.n2 x' y' hxy' (he ▸ image_subset_range _ _)
  exact hp.2.2.2.2.2.1 l hl

/-- The place of a lens only depends on the ranges and the packed lines. -/
theorem incident_time {a' c' : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) (o o' : ℝ ≃o ℝ) (ea : a'.pos = a.pos ∘ o)
    (ec : c'.pos = c.pos ∘ o') (h : l.incident a c) : l.incident a' c' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨h1,?_,?_⟩
  · have e1 : a'.above = a.above := up_congr (by rw [ea,range_time])
    have e2 : c'.below = c.below := down_congr (by rw [ec,range_time])
    unfold Passage.gapRegion at h2 ⊢
    rwa [e1,e2]
  · rwa [packed_time ha o ea,packed_time hc o' ec]

/-- The change of time after the half turn. -/
def ot (o : ℝ ≃o ℝ) : ℝ ≃o ℝ where
  toFun t := -o (-t)
  invFun t := -o.symm (-t)
  left_inv t := by simp
  right_inv t := by simp
  map_rel_iff' {s t} := by
    show -o (-s) ≤ -o (-t) ↔ s ≤ t
    rw [neg_le_neg_iff,o.le_iff_le,neg_le_neg_iff]

/-- The lens of the line that belongs to a lens of the reversed line. -/
def bk (n : ℤ) (l : Lens) : Lens := nl (N36_2Fin.dl l (-(n+1)))

theorem bk_dom (n : ℤ) {l j : Lens} (h : (bk n l).dom = (bk n j).dom) : l.dom = j.dom := by
  have h1 : points (bk n l).dom = points (bk n j).dom := by rw [h]
  have h2 := (Homeomorph.neg ℂ).injective.image_injective h1
  have h3 := (N36_2Fin.dH (-(n+1))).injective.image_injective h2
  exact TopologicalSpace.Opens.ext h3

/-- **A lens of the reversed line is the half turn of a lens of the line.** -/
theorem match_lens {a₁ : Passage} (ha : ProperLine a.pos) {n : ℤ} {o : ℝ ≃o ℝ} (e : a₁.pos = deck n ∘ ngl a.pos ∘ o)
    (hl : l.incident a₁ (a₁.translate 1)) : (bk n l).incident a (a.translate 1) ∧ ∀ b : Passage, Core a.pos b.pos →
      l.traversal ((ng b).translate (n+1)).packedLine = E ((bk n l).traversal b.packedLine) := by
  have pn := proper_ngl ha
  have pa₁ : ProperLine a₁.pos := by rw [e]; exact proper_deck (proper_time pn o) n
  have pc₁ : ProperLine (a₁.translate 1).pos := proper_deck pa₁ 1
  set j : ℤ := -(n+1) with hj
  set a' := a₁.translate j with ha'
  set c' := (a₁.translate 1).translate j with hc'
  have pa' : ProperLine a'.pos := proper_deck pa₁ j
  have pc' : ProperLine c'.pos := proper_deck pc₁ j
  obtain ⟨hok,h1⟩ := N36_2Fin.incident_dl (j := j) pa₁ pa' pc₁ pc' rfl rfl hl
  have hok' : LiftOK (N36_2Fin.dl l j) := (exists_walls pa' pc' h1.1 h1.2.2).1
  have h2 := incident_nl pa' pc' h1
  have ea : a'.pos = deck (-1) ∘ ngl a.pos ∘ o := by
    show deck j ∘ a₁.pos = _
    rw [e,deck_comp]; congr 2; omega
  have ec : c'.pos = ngl a.pos ∘ o := by
    show deck j ∘ deck 1 ∘ a₁.pos = _
    rw [e,deck_comp,deck_comp,show j+1+n = 0 by omega,deck_zero_comp]
  have en : ngl (ngl a.pos ∘ o) = a.pos ∘ ot o := by
    funext t
    show - -a.pos (-(o (-t))) = a.pos (-o (-t))
    rw [neg_neg]
  have ga : (ng a').pos = (a.translate 1).pos ∘ ot o := by
    show ngl a'.pos = _
    rw [ea,ngl_deck,en]; rfl
  have gc : (ng c').pos = a.pos ∘ ot o := by
    show ngl c'.pos = _
    rw [ec,en]
  constructor
  · refine incident_time (proper_ngl pc') (proper_ngl pa') (ot o).symm (ot o).symm ?_ ?_ h2
    · rw [gc]; funext t; simp
    · rw [ga]; funext t; simp
  · intro b hb
    have k1 : Core (ngl a.pos ∘ o) (deck 1 ∘ ngl b.pos) := by simpa using hb.neg.time o (OrderIso.refl ℝ)
    have k2 : Core a₁.pos ((ng b).translate (n+1)).pos := by
      have := k1.trans n
      rw [deck_comp] at this
      rw [e]; exact this
    have k3 : Core a'.pos (((ng b).translate (n+1)).translate j).pos := k2.trans j
    have eb : (((ng b).translate (n+1)).translate j).pos = ngl b.pos := by
      show deck j ∘ deck (n+1) ∘ ngl b.pos = _
      rw [deck_comp,show j+(n+1) = 0 by omega,deck_zero_comp]
    have pk : (((ng b).translate (n+1)).translate j).packedLine = (ng b).packedLine := by
      rw [packed_fun,packed_fun,eb]; rfl
    have t1 := trav_dl hl.1 hok k2.lg (cross_of_core k2 hl) j
    have c1 : (N36_2Fin.dl l j).incident a' (a'.translate 1) := by
      refine incident_time pa' pc' (OrderIso.refl ℝ) (OrderIso.refl ℝ) rfl ?_ h1
      show deck 1 ∘ deck j ∘ a₁.pos = deck j ∘ deck 1 ∘ a₁.pos
      rw [deck_comp,deck_comp,add_comm]
    have t2 := trav_nl h1.1 hok' (proper_ngl hb.lg) (b := ng b) (pk ▸ cross_of_core k3 c1)
    have eb2 : (ng (ng b)).packedLine = b.packedLine := by
      rw [packed_fun,packed_fun]
      show (Curve.ofFun fun t => pt (lineArc (ngl (ngl b.pos)) t)) = _
      rw [ngl_ngl]
    rw [eb2] at t2
    rw [←t1,pk]
    show _ = E ((nl (N36_2Fin.dl l j)).traversal b.packedLine)
    rw [t2]
    exact (E_E _).symm

end IGBlueprint.Lib.N77_2Fin
