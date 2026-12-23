import IGBlueprint.Lib.N48_4FinUnq
import IGBlueprint.Lib.N48_4FinScl

/-!
# Node 48.4: the clauses of `concatenates` for the strip path

`concat_of`: if the walls of the field have the occupied shape and a path runs through one scaled lens of each component along the chord of
the lens, then the strip path is a concatenation of the lenses, and it is the only one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

/-- The chord of a lens in the half-plane. -/
def crd (K : ℝ) (p : Seed) (h : PlaneField) (l : Lens) : Curve :=
  graphPath K (criticalPair K) (signedIn (dual K) (shift (l.field p 0 h) (Real.pi * chi (dual K))))

variable {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {K : ℝ} {p : Seed} {h : PlaneField}

/-- **The strip path is the only concatenation of the lenses.** -/
theorem concat_of (hsh : sectorShape K p (sectorWalls p h))
    (H : Run (wallLines p (sectorWalls p h)).1 (wallLines p (sectorWalls p h)).2 T (crd K p h) φ S)
    (hT : ∀ l ∈ T, l.occupied p (sectorWalls p h) ∧ l.scaled) :
    concatenates K p h (strip S) ∧ ∀ Y, concatenates K p h Y → Y = strip S := by
  obtain ⟨s₀, s₁, t₀, t₁, -, W, W'⟩ := exists_wal H.str H.inc H.all H.one
  obtain ⟨P, hP⟩ := H.exists_pos W
  obtain ⟨P', hP'⟩ := H.exists_pos W'
  obtain ⟨χ, hX⟩ := H.exists_ck
  have la := H.str.la
  have lc := H.str.lc
  have hI : (wallLines p (sectorWalls p h)).1.I = univ := hsh.1.1
  have hG : InjOn Complex.exp ((wallLines p (sectorWalls p h)).1.gapRegion (wallLines p (sectorWalls p h)).2) := hsh.2.2.2.1
  have hfr := H.frontiers W hP W' hP'
  have hti := H.tiled W hP fun l hl => (hT l hl).1
  have hin : ∀ l : Lens, l.occupied p (sectorWalls p h) → l.scaled → l.inward (strip S) = l.gapChord K p h := by
    intro l hl hs
    obtain ⟨l', hl', e⟩ := H.all l hl.1
    obtain ⟨e1, e2, e3⟩ := H.str.twin hl.1 (H.inc l' hl') e
    have e4 : l.inward (strip S) = l'.inward (strip S) := by unfold Lens.inward; rw [e2, e3]
    obtain ⟨g1, g2⟩ := gapChord_same hG la lc hI (H.inc l' hl') (hT l' hl').1.2 (hT l' hl').2 hl.1 hl.2 hs e e2 e3 p h
    rw [e4, H.inward_eq W hP hX hl']
    unfold Lens.gapChord crd
    rw [← g1]
    refine N17_2Chart.map_congr subset_rfl fun x hx => ?_
    have h1 := (H.ch l' hl').sub
    exact g2 (exch_closure (h1 hx))
  refine ⟨⟨hsh, hfr, hti, hin⟩, fun Y hY => ?_⟩
  have key : ∀ {Y}, concatenates K p h Y → Sat (wallLines p (sectorWalls p h)).1 (wallLines p (sectorWalls p h)).2 T (crd K p h)
      (wallLines p (sectorWalls p h)).1.pos (Con (wallLines p (sectorWalls p h)).1 (wallLines p (sectorWalls p h)).2) s₀ s₁ Y := by
    rintro Y ⟨-, ⟨-, -, -, -, -, -, -, -, hb, -⟩, ⟨h1, -, h3, -⟩, h4⟩
    refine ⟨H.str, H.inc, H.one, H.ch, W, fun y hy => ?_, fun y hy y' hy' hyy => ?_, fun y hy => ?_, fun z hz hzn => ?_, fun l hl => ?_⟩
    · exact hb.1 (by rw [packed_trace la]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · have m : ∀ {y}, y ∈ Icc (0:ℝ) 1 → pt (lineArc (wallLines p (sectorWalls p h)).1.pos y) ∈ (wallLines p (sectorWalls p h)).1.packedLine.trace :=
        fun {y} hy => by rw [packed_trace la]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ((hb.2 _ (m hy) _ (m hy')).1 ((precedes_iff la hy hy').2 hyy)).2.2
    · exact h1 _ ((W.kon y (W.Zs hy)).2 hy)
    · obtain ⟨U, ⟨l, hl, -, h5, h6⟩, -⟩ := h3 z ⟨hz, hzn⟩
      obtain ⟨l', hl', e⟩ := H.all l hl.1
      obtain ⟨e1, e2, e3⟩ := H.str.twin hl.1 (H.inc l' hl') e
      refine ⟨l', hl', e1 ▸ h5, ?_⟩
      unfold Lens.inInterval at h6 ⊢
      rw [e2, e3]; exact h6
    · exact h4 l (hT l hl).1 (hT l hl).2
  exact (key hY).uniq (key ⟨hsh, hfr, hti, hin⟩)

end IGBlueprint.Lib.N48_4Fin
