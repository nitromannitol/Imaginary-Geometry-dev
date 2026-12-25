import MoT.S13S1E
import MoT.S13S1F

/-!
# Piece 13.S1: sectors of a sector (`17-splits.tex` 84 to 96, 178 to 186; `18-cyclic.tex` 172 to 184)

`sectors_det` is the deterministic content, for every chain whose beads carry two rays which are
simple chords, each pasted into the components of the other one (`TwoRays`). The hypothesis that the labels are different is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13S1

open MoT.Anc MoT.Sk13 MoT.S12E1

variable {γ : ℝ}

/-- **13.S1, deterministic.** -/
theorem sectors_det {r : RawChain (Dec hWin 2)} (hr : ∀ i l h c, r i = some (l, h, c) → TwoRays c) {d : Fin 3 → CutData}
    (hd : ∀ i, (d i).Of γ half (walls i) r) :
    (∀ e : CutData, e.Of γ half (walls 1) (keep 0 r) →
      ∃ f, NestedCut γ e (Sk13.inner e r 1) (fun s => s.select (d 1) (d 2)) f) ∧
    ∀ e : CutData, e.Of γ half (walls 0) (keep 1 r) →
      ∃ f, NestedCut γ e (Sk13.inner e r 0) (fun s => s.select (d 0) (d 1)) f := by
  -- the two lists on the two sides, put together
  have glue : ∀ (e : CutData) (j' : Fin 2) (D : Side → CutData),
      (∀ t : Side, ∃ f : CutData, f.Of γ half (walls (sideOf t)) (Sk13.inner e r j') ∧ f.out = (D t).out ∧
        (∀ m, ((D t).out m).isSome → e.idx (f.idx m) = (D t).idx m) ∧
        ∀ m, ((D t).out m).isSome → EqOn ((D t).piece m).F ((e.piece (f.idx m)).F ∘ (f.piece m).F) (closure half)) →
      ∃ f, NestedCut γ e (Sk13.inner e r j') D f := fun e j' D h => by
    choose f h1 h2 h3 h4 using h
    exact ⟨f, h1, h2, h3, h4⟩
  refine ⟨fun e he => glue e 1 _ fun t => ?_, fun e he => glue e 0 _ fun t => ?_⟩
  · cases t
    · refine nested_chain (s := .right) (t := .left) (j := 0) (i := 1) (fun n l h cs hn => ?_) (hd 1) he
      obtain ⟨h0, h1, h2, h3⟩ := hr _ _ _ _ hn
      exact nested_near h0 h2 (by simp [walls, Side.select]) (by simp [walls, Side.select, Side.opp])
        (fun P => wall_in .left _) fun P => wall_out .left _
    · refine nested_chain (s := .right) (t := .right) (j := 0) (i := 2) (fun n l h cs hn => ?_) (hd 2) he
      obtain ⟨h0, h1, h2, h3⟩ := hr _ _ _ _ hn
      exact nested_far h0 h2 h3 (by simp [walls, Side.select]) (by simp [walls, Side.select, Side.opp])
        (fun P => wall_out .right _) fun P => wall_in .right _
  · cases t
    · refine nested_chain (s := .left) (t := .left) (j := 1) (i := 0) (fun n l h cs hn => ?_) (hd 0) he
      obtain ⟨h0, h1, h2, h3⟩ := hr _ _ _ _ hn
      exact nested_far h1 h3 h2 (by simp [walls, Side.select]) (by simp [walls, Side.select, Side.opp])
        (fun P => wall_out .left _) fun P => wall_in .left _
    · refine nested_chain (s := .left) (t := .right) (j := 1) (i := 1) (fun n l h cs hn => ?_) (hd 1) he
      obtain ⟨h0, h1, h2, h3⟩ := hr _ _ _ _ hn
      exact nested_near h1 h3 (by simp [walls, Side.select]) (by simp [walls, Side.select, Side.opp])
        (fun P => wall_in .right _) fun P => wall_out .right _

/-- **13.S1, sectors of a sector**: `S13S1.sectors_of_sector`. For almost every chain with two rays: let `e` list the pieces of `V` (of `U`), and `d` those of
`B, C` (of `A, B`). Cut each piece of `e` by the part of the other ray in it: this gives the lists `d`, with the same fields in the same order, and the
charts are composed. -/
theorem sectors_of_sector {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)}
    [IsProbabilityMeasure ρ] (_hρ : ∀ᵐ r ∂ρ, S13C0.Labelled r) :
    ∀ᵐ r ∂fan3 γ x y z ρ, ∀ d : Fin 3 → CutData, (∀ i, (d i).Of γ half (walls i) r) →
      (∀ e : CutData, e.Of γ half (walls 1) (keep 0 r) →
        ∃ f, NestedCut γ e (Sk13.inner e r 1) (fun s => s.select (d 1) (d 2)) f) ∧
      ∀ e : CutData, e.Of γ half (walls 0) (keep 1 r) →
        ∃ f, NestedCut γ e (Sk13.inner e r 0) (fun s => s.select (d 0) (d 1)) f := by
  have hv : ∀ i, 0 < (![x, y, z] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> simpa
  filter_upwards [ae_beads hγ hv (ρ := ρ) (ae_twoRays hγ _ hv)] with r hr d hd
  exact sectors_det hr hd

end MoT.S13S1
