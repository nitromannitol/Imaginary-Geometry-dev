import IGBlueprint.Lib.N40_4FinAsm

/-!
# Node 40.4: the steps for the switched path in a gap

`FollowStep` from two steps, each of which stands alone. For a gap `l`, the switched ray `u` and own tests `T`:
`own u p l h T i` is the switched state of the field of the gap after `i` pieces, with the angles of the pieces of the ray in
the gap; `Reached i`: after `i` pieces this state is not done and its past is the ray from the entry to its `i`-th change in
the gap; `Held i`: the angle held from there on gives the whole crossing of the ray without the later changes.

* `HoldStep` (the law): `Reached i` implies `Held i`, for all own tests. For `i = 0` this is the graph statement at the entry.
* `ReadStep` (the clock): there are own tests which stop a held path exactly at the next change of the ray in the gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint
open IGBlueprint.StrictPlan (run)

/-- The plan with the first `n` changes only. -/
def cut (u : StrictPlan) (n : ℕ) : StrictPlan := ⟨u.first, u.changes.take n⟩

theorem cut_valid {u : StrictPlan} (hu : u.valid) (n : ℕ) : (cut u n).valid :=
  ⟨hu.1, fun j hj => hu.2 j (List.mem_of_mem_take hj)⟩

/-- The points of the changes. -/
def changesAt (u : StrictPlan) (p : Seed) (h : PlaneField) : List Sph :=
  (run u p h).stages.map fun x => packed ((line u p h).pos x.2)

/-- The number of changes before the entry. -/
def before (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) : ℕ :=
  ((changesAt u p h).filter fun z => decide ((line u p h).packedLine.precedes z l.entry)).length

/-- The changes in the gap. -/
def marks (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) : List Sph :=
  (changesAt u p h).filter fun z => decide (z ∈ ((line u p h).packedLine.between l.entry l.exit).openTrace)

/-- The switched state of the field of the gap after `i` pieces. -/
def own (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) (T : ℕ → OwnTest) (i : ℕ) : SwitchState :=
  (SwitchState.start p.q (gapHeights p.q) 0 (l.field p 0 h)).run p.q
    ((List.range i).map fun j => (u.angle (before u p l h + j), T j))

/-- The switched ray from the entry to the point `z`, in the coordinate of the gap. -/
def upTo (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) (z : Sph) : Curve :=
  ((line u p h).packedLine.between l.entry z).map (InverseOn l.chart (closure half))

/-- After `i` pieces the own state is at the `i`-th change of the ray in the gap. -/
def Reached (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) (T : ℕ → OwnTest) (i : ℕ) : Prop :=
  i = 0 ∨ (own u p l h T i).done = false ∧ (own u p l h T i).past = upTo u p l h ((marks u p l h).getD (i-1) (pt 0))

/-- The angle held after `i` pieces gives the crossing of the ray without the later changes. -/
def Held (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) (T : ℕ → OwnTest) (i : ℕ) : Prop :=
  let r := (own u p l h T i).step p.q (hold (u.angle (before u p l h + i)))
  r.done = true ∧ r.past = l.traversal (line (cut u (before u p l h + i)) p h).packedLine

/-- **Holding the angle.** Given the walls and the entry history: if the own state has reached the `i`-th change of the ray in
the gap (or `i = 0`, at the entry), then the held path of the field of the gap is the ray without the later changes. -/
def HoldStep : Prop := ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid →
  Conditional (wpField p.r) (walls p) (sectorField p) fun d J => ∀ l : Lens, l.occupied p d →
    Conditional J (beforeGap u p l) id fun _ μ => ∀ T : ℕ → OwnTest, (∀ n, (T n).valid) → ∀ᵐ h ∂μ,
      ∀ i ≤ (marks u p l h).length, Reached u p l h T i → Held u p l h T i

/-- **Reading the stops.** There are own tests, which depend on the walls and the entry history only, such that a held path
which is the ray is stopped exactly at the next change of the ray in the gap, and is not stopped if there is none. -/
def ReadStep : Prop := ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid →
  Conditional (wpField p.r) (walls p) (sectorField p) fun d J => ∀ l : Lens, l.occupied p d →
    Conditional J (beforeGap u p l) id fun _ μ => ∃ T : ℕ → OwnTest, (∀ n, (T n).valid) ∧ ∀ᵐ h ∂μ,
      ∀ i ≤ (marks u p l h).length, Reached u p l h T i → Held u p l h T i →
        (i < (marks u p l h).length → Reached u p l h T (i+1)) ∧
        (i = (marks u p l h).length → (own u p l h T (i+1)).done = true ∧
          (own u p l h T (i+1)).past = l.traversal (line u p h).packedLine)

theorem cond_mono {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X}
    {G : Ω → Y} {R S : X → Measure Y → Prop} (h : Conditional P F G R) (hRS : ∀ x μ, R x μ → S x μ) :
    Conditional P F G S := by
  obtain ⟨K, h1, h2⟩ := h
  exact ⟨K, h1, h2.mono fun x hx => hRS x _ hx⟩

/-- **The switched path in a gap, from the two steps.** -/
theorem followStep_of (h1 : HoldStep) (h2 : ReadStep) : FollowStep := by
  intro K p u hp hu
  have : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField (N21_3Fin.r_pos hp.2.2.1)).1
  obtain ⟨J, hJ, h3⟩ := cond_and (h1 K p u hp hu) (h2 K p u hp hu)
  refine ⟨J, hJ, ?_⟩
  filter_upwards [h3, hJ.2.2.2.1] with d ⟨a1, a2⟩ a3 l hl
  refine cond_mono (cond_and (a1 l hl) (a2 l hl)) fun b μ hμ => ?_
  obtain ⟨b1, T, hT, b2⟩ := hμ
  refine ⟨T, hT, ?_⟩
  filter_upwards [b1 T hT, b2] with h c1 c2
  have key : ∀ i ≤ (marks u p l h).length, Reached u p l h T i := by
    intro i
    induction i with
    | zero => exact fun _ => Or.inl rfl
    | succ i ih => exact fun hi => (c2 i (by omega) (ih (by omega)) (c1 i (by omega) (ih (by omega)))).1 (by omega)
  refine ⟨fun i => ?_, (c2 _ le_rfl (key _ le_rfl) (c1 _ le_rfl (key _ le_rfl))).2 rfl⟩
  have hi : i.val < (marks u p l h).length := i.isLt
  have h4 := (key (i.val+1) (by omega)).resolve_left (by omega)
  refine ⟨h4.1, h4.2.trans ?_⟩
  have e : (marks u p l h).getD (i.val+1-1) (pt 0) = (marks u p l h).get ⟨i.val, hi⟩ := by
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]; rfl
  rw [e]; rfl

end IGBlueprint.Lib.N40_4Fin
