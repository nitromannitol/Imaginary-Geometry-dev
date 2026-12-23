import IGBlueprint.Lib.N48_4FinWls
import IGBlueprint.Lib.N48_4FinOkk
import IGBlueprint.Lib.N48_4FinPck

/-!
# Node 48.4: the concatenation in almost every realization

`Cat K h x`: in every section of the field, one lift of the inverted ray `x` is the only concatenation of the chords. `cat_det`: this holds in a
realization in which all disks have the property of the chords.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Open34_4)
open IGBlueprint.Lib.N36_2Fin (flw per dd Two)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N48_1Fin (pairG givenG)

variable {K : ℝ} {G : HGraph}

/-- The lift of the inverted ray on the sheet `n`. -/
abbrev lft (n : ℤ) (x : PlaneRay) : Curve := strip fun s => deck n (-x.tipLog s)

/-- One lift of `x` is the only concatenation, in each section. -/
def Cat (K : ℝ) (h : WPField (sd (dual K)).r) (x : PlaneRay) : Prop := ∃ n : ℤ, ∀ m : ℤ,
  let g := shift (sectorField (sd (dual K)) h) (m * (sd (dual K)).r)
  concatenates K (sd (dual K)) g (lft (n + m) x) ∧ ∀ Y, concatenates K (sd (dual K)) g Y → Y = lft (n + m) x

/-- One lens for each component of the gap. -/
theorem exists_pick {p : Seed} {d : Walls} (hs : sectorShape K p d) : ∃ T : Set Lens, (∀ l ∈ T, l.occupied p d ∧ l.scaled) ∧
    (∀ l : Lens, l.incident (wallLines p d).1 (wallLines p d).2 → ∃ l' ∈ T, points l'.dom = points l.dom) ∧
    ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l' := by
  classical
  have h5 := hs.2.2.2.2.1
  choose f hf using fun U : {U : Set ℂ // IsComp (sectorInterior p d) U} => h5 U.1 U.2
  refine ⟨range f, ?_, fun l hl => ⟨f ⟨_, hl.2.1⟩, ⟨_, rfl⟩, (hf _).2.2⟩, ?_⟩
  · rintro _ ⟨U, rfl⟩; exact ⟨(hf U).1, (hf U).2.1⟩
  · rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩ e
    rw [(hf U).2.2, (hf V).2.2] at e
    rw [Subtype.ext e]

/-- **The concatenation in one realization.** -/
theorem cat_det (hK : narrow K) {h : WPField (sd (dual K)).r} {c : Contour} {d : Walls} {i : Inward} {x : PlaneRay}
    {E E' : ℂ → PlaneRay} {D : Set ℂ}
    (hW : wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h)) = incidentPair (dual K) d .left)
    (hs : sectorShape K (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h)))
    (hsh : ∀ m : ℤ, let d := sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h)
      let d' := sectorWalls (sd (dual K)) (shift (sectorField (sd (dual K)) h) (m * (sd (dual K)).r))
      Shf m (wallLines (sd (dual K)) d).1 (wallLines (sd (dual K)) d').1 ∧ Shf m (wallLines (sd (dual K)) d).2 (wallLines (sd (dual K)) d').2)
    (H : Rlz (dual K) E E' D c (incidentPair (dual K) d .left).1 (incidentPair (dual K) d .left).2 i x)
    (hD : c.onDisks (dual K) d 0 .left)
    (hb : ∀ l : Lens, l.atWalls (dual K) d .left → l.scaled →
      l.lowerBlock 0 c = pairG K G (l.lowerField (dual K) 0 (sectorField (sd (dual K)) h)))
    (hO : ∀ l : Lens, l.atWalls (dual K) d .left → l.scaled → Okk K G (l.lowerField (dual K) 0 (sectorField (sd (dual K)) h))) :
    Cat K h x := by
  obtain ⟨T, hT, hall, hone⟩ := exists_pick hs
  have hoc : ∀ l : Lens, l.occupied (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h)) → l.atWalls (dual K) d .left :=
    fun l hl => by
      have h1 : l.incident (wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h))).1
          (wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h))).2 ∧
        l.calibrated (wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h))).1
          (wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h))).2 := hl
      rw [hW] at h1; exact h1
  have hcr : ∀ l : Lens, chr K (l.lowerField (dual K) 0 (sectorField (sd (dual K)) h)) = crd K (sd (dual K)) (sectorField (sd (dual K)) h) l :=
    fun l => by
      unfold Lens.lowerField crd
      rw [unsigned_zero]
  have hL : Lns c (incidentPair (dual K) d .left).1 (incidentPair (dual K) d .left).2 T (crd K (sd (dual K)) (sectorField (sd (dual K)) h)) := by
    rw [hW] at hall
    refine ⟨fun l hl => (hoc l (hT l hl).1).1, hall, hone, fun l hl => (hD.2.2 l (hoc l (hT l hl).1)).1,
      fun l hl => (hD.2.2 l (hoc l (hT l hl).1)).2.1.1, fun l hl => (hD.2.2 l (hoc l (hT l hl).1)).2.2.2, fun l hl => ?_, fun l hl => ?_⟩
    · rw [hb l (hoc l (hT l hl).1) (hT l hl).2, ← hcr l]
      exact (hO l (hoc l (hT l hl).1) (hT l hl).2).1
    · rw [← hcr l]; exact (hO l (hoc l (hT l hl).1) (hT l hl).2).2
  obtain ⟨φ, hφ⟩ := H.pre hL
  obtain ⟨n, hn⟩ := hφ.exists_run
  refine ⟨n, fun m => ?_⟩
  rw [← hW] at hn
  have h1 := concat_shf (flw hK.1) rfl hs (hsh m).1 (hsh m).2 hn hT
  have e : (fun s => deck m (deck n (-x.tipLog s))) = fun s => deck (n + m) (-x.tipLog s) := by
    funext s; simp only [deck]; push_cast; ring
  rw [e] at h1
  exact h1

end IGBlueprint.Lib.N48_4Fin
