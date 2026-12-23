import IGBlueprint.BoxData

/-!
# Node 11.4: the box data with a closed crossing clause

THIS FILE RESTS ON A CHANGE OF `BoxData.valid`.  The frozen clause asks every member `c` of the compact
set `F.K` to satisfy `EndBox.across`, which contains `Disjoint c.openTrace (v ∪ w)`: the member meets
`v` and `w` only at its two ends.  That condition is not closed under limits, and a compact set which
holds the crossings of all curves using a label then does not exist in general.  Here the clause is
`Crosses`: simple, start on `v`, finish on `w`, trace in the image of the strip part `0 ≤ re ≤ 2`.
Every other clause of `boxValid` is that of `BoxData.valid`.  The file of `BoxData` is unchanged.
-/

set_option autoImplicit false

noncomputable section

open Set

namespace IGBlueprint.Lib.N11_4R

open IGBlueprint

/-- A simple curve from `v` to `w` inside the strip part of the box; it may meet `v` and `w` again. -/
def Crosses (B : EndBox) (c : Curve) : Prop :=
  c.Simple ∧ c.start ∈ B.v ∧ c.finish ∈ B.w ∧ c.trace ⊆ B.F '' {z ∈ EndBox.strip | z.re ∈ Icc 0 2}

theorem crosses_of_across {B : EndBox} {c : Curve} (h : B.across c) : Crosses B c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- `BoxData.valid` with `Crosses` in place of `EndBox.across`. -/
def boxValid (F : BoxData) (N : ℕ) (H : ℝ) : Prop :=
  F.box.valid ∧ F.box.area ⊆ band 0 H ∧ F.outer.valid ∧ F.outer.n ≤ N ∧
  F.small.valid ∧ F.small.n ≤ N ∧ compactCurves F.K ∧
  (∀ c ∈ F.K, Crosses F.box c) ∧
  F.fixed.good ∧ F.fixed.w = Word.bare ∧ F.fixed.launch ∈ F.box.area ∧
  (∀ c, F.outer.follows c → Disjoint c.trace F.box.w) ∧
  (∀ c, F.outer.follows c → c.start ∈ F.box.v → F.box.exterior c.rev) ∧
  (∀ c, F.small.follows c → Disjoint c.trace F.box.v)

theorem boxValid_of {F : BoxData} {N : ℕ} {H : ℝ} (h : F.valid N H) : boxValid F N H := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun c hc => crosses_of_across (h8 c hc), h9⟩

end IGBlueprint.Lib.N11_4R
