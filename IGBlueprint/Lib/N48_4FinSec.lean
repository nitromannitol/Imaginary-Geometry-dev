import IGBlueprint.Lib.N48_4FinDkr
import IGBlueprint.Lib.N30_4FinCutRd
import IGBlueprint.Lib.N40_4FinEnt

/-!
# Node 48.4: the other sections of the field

`concat_shf`: the concatenation for one section of the field gives the one for each other section.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap
open IGBlueprint.Lib.N36_2Fin (dl dk dk_pk dH dH_apply incident_dl agrees_dl scaled_dl liftMap_dl)

variable {a c a' c' : Passage} {m : ℤ} {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l : Lens} {K : ℝ} {p : Seed} {d d' : Walls}

theorem line_iff {a : Passage} : a.line ↔ a.I = univ ∧ ProperLine a.pos :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

theorem occ_shf (hs : sectorShape K p d) (h : Shf m (wallLines p d).1 (wallLines p d').1) (h' : Shf m (wallLines p d).2 (wallLines p d').2)
    (hl : l.occupied p d) : (dl l m).occupied p d' := by
  have la := (line_iff.1 hs.1).2
  have lc := (line_iff.1 hs.2.1).2
  obtain ⟨h1, h2⟩ := incident_dl la (h.line la) lc (h'.line lc) h.pos h'.pos hl.1
  exact ⟨h2, agrees_dl h1 h.pos h.I h.arg hl.2.1, agrees_dl h1 h'.pos h'.I h'.arg hl.2.2⟩

/-- **The shape of the sector on another sheet.** -/
theorem shape_shf (hs : sectorShape K p d) (h : Shf m (wallLines p d).1 (wallLines p d').1) (h' : Shf m (wallLines p d).2 (wallLines p d').2) :
    sectorShape K p d' := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hs
  have la := (line_iff.1 g1).2
  have lc := (line_iff.1 g2).2
  have hg : sectorInterior p d' = deck m '' sectorInterior p d := h.gap h' la lc
  have hinj : Injective (deck m) := fun x y e => by have := congrArg (deck (-m)) e; rwa [deck_neg, deck_neg] at this
  have hZ : range (wallLines p d').1.pos ∩ range (wallLines p d').2.pos =
      deck m '' (range (wallLines p d).1.pos ∩ range (wallLines p d).2.pos) := by
    rw [h.range, h'.range, image_inter hinj]
  have hcomp : ∀ U, IsComp (sectorInterior p d') U → IsComp (sectorInterior p d) (deck (-m) '' U) := fun U hU => by
    have := N30_1ExteriorNormalization.isComp_image_equiv hU (dH (-m)).toEquiv (dH (-m)).continuous.continuousOn
      (dH (-m)).symm.continuous.continuousOn
    rw [hg] at this
    have e : (dH (-m)).toEquiv '' (deck m '' sectorInterior p d) = sectorInterior p d := by
      show deck (-m) '' (deck m '' _) = _
      rw [image_image]; simp only [deck_neg, image_id']
    rwa [e] at this
  have hU : ∀ U : Set ℂ, deck m '' (deck (-m) '' U) = U := fun U => by rw [image_image]; simp only [deck_neg', image_id']
  refine ⟨line_iff.2 ⟨h.I.trans (line_iff.1 g1).1, h.line la⟩, line_iff.2 ⟨h'.I.trans (line_iff.1 g2).1, h'.line lc⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg]; exact g3.image _
  · rw [hg]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [N29_1.exp_deck, N29_1.exp_deck] at e
    rw [g4 hx hy e]
  · intro U hUc
    obtain ⟨l, h1, h2, h3⟩ := g5 _ (hcomp U hUc)
    refine ⟨dl l m, occ_shf ⟨g1, g2, g3, g4, g5, g6, g7⟩ h h' h1, scaled_dl.2 h2, ?_⟩
    show deck m '' points l.dom = U
    rw [h3, hU]
  · intro hK
    obtain ⟨h1, h2⟩ := g6 hK
    refine ⟨hZ.trans (by rw [h1, image_empty]), ?_⟩
    rw [hg]; exact h2.image _ (deck_cont m).continuousOn
  · intro hK
    obtain ⟨h1, h2⟩ := g7 hK
    refine ⟨?_, fun U hUc => ?_⟩
    · rw [hZ]
      refine ⟨fun b => ?_, fun b => ?_⟩
      · obtain ⟨z, hz, hb⟩ := h1.1 b
        exact ⟨_, mem_image_of_mem _ hz, by rwa [deck_reE]⟩
      · obtain ⟨z, hz, hb⟩ := h1.2 b
        exact ⟨_, mem_image_of_mem _ hz, by rwa [deck_reE]⟩
    · have := (h2 _ (hcomp U hUc)).image (deck_cont m)
      rw [show deck m '' closure (deck (-m) '' U) = closure (deck m '' (deck (-m) '' U)) from (dH m).image_closure _, hU] at this
      exact this

/-- The field of a lens at the origin is the field without a move. -/
theorem unsigned_zero (l : Lens) (k : ℝ) (h : PlaneField) : l.unsigned k 0 h = l.field (.flow k 0 0) 0 h := by
  unfold Lens.unsigned
  rw [N30_4FinCut.moveField_zero]

theorem crd_shf {k : ℝ} (hk : flowing k) {h : PlaneField} (hs : sectorShape K (.flow k 0 0) d)
    (hl : l.occupied (.flow k 0 0) d) (m : ℤ) :
    crd K (.flow k 0 0) (shift h (m * (Seed.flow k 0 0).r)) (dl l m) = crd K (.flow k 0 0) h l := by
  have la := (line_iff.1 hs.1).2
  have lc := (line_iff.1 hs.2.1).2
  have hok := (N36_2Fin.incident_dl la (properLine_deck la 0) lc (properLine_deck lc 0) rfl rfl hl.1
    (a' := {(wallLines (.flow k 0 0) d).1 with pos := deck 0 ∘ (wallLines (.flow k 0 0) d).1.pos})
    (c' := {(wallLines (.flow k 0 0) d).2 with pos := deck 0 ∘ (wallLines (.flow k 0 0) d).2.pos})).1
  have h1 := N48_1Fin.unsigned_dl (z := 0) hk hl.1.1 hok (N40_4Fin.project_conf hl.1 hs.2.2.2.1).2.1 m h 0
  rw [zero_add, unsigned_zero, unsigned_zero, N25_2Pin.shift_zero] at h1
  unfold crd
  rw [← h1]

/-- **The concatenation in each section.** -/
theorem concat_shf {k : ℝ} (hk : flowing k) {g g' : PlaneField} (hg : g' = shift g (m * (Seed.flow k 0 0).r))
    (hs : sectorShape K (.flow k 0 0) (sectorWalls (.flow k 0 0) g))
    (h : Shf m (wallLines (.flow k 0 0) (sectorWalls (.flow k 0 0) g)).1 (wallLines (.flow k 0 0) (sectorWalls (.flow k 0 0) g')).1)
    (h' : Shf m (wallLines (.flow k 0 0) (sectorWalls (.flow k 0 0) g)).2 (wallLines (.flow k 0 0) (sectorWalls (.flow k 0 0) g')).2)
    (H : Run (wallLines (.flow k 0 0) (sectorWalls (.flow k 0 0) g)).1 (wallLines (.flow k 0 0) (sectorWalls (.flow k 0 0) g)).2 T
      (crd K (.flow k 0 0) g) φ S)
    (hT : ∀ l ∈ T, l.occupied (.flow k 0 0) (sectorWalls (.flow k 0 0) g) ∧ l.scaled) :
    concatenates K (.flow k 0 0) g' (strip fun s => deck m (S s)) ∧
      ∀ Y, concatenates K (.flow k 0 0) g' Y → Y = strip fun s => deck m (S s) := by
  refine concat_of (shape_shf hs h h') (H.deck h h' fun l hl => ?_) fun l hl => ?_
  · rw [hg]; exact crd_shf hk hs (hT l hl).1 m
  · have h1 := occ_shf hs h h' (hT _ hl).1
    have h2 := scaled_dl (j := m).2 (hT _ hl).2
    rw [dl_neg'] at h1 h2
    exact ⟨h1, h2⟩

end IGBlueprint.Lib.N48_4Fin
