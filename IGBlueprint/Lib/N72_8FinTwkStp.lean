import IGBlueprint.Boundary

/-!
# Node 72.8, `WalkStep`: step data from a finite set and a list

`sts C l`: the step data with the changes `C` and on each interval between them one entry of the list `l`. `exists_sts`: a function on a set `J` which is constant on each such interval is
given by a list. `sts_countable`: countably many data.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N72_8Fin.Twk

open IGBlueprint

/-- The number of changes on the left of `x`. -/
def idx (C : Finset ℝ) (x : ℝ) : ℕ := (C.filter (· < x)).card

/-- The data. -/
def sts (C : Finset ℝ) (l : List ℝ) : Steps := ⟨fun x => l.getD (idx C x) 0, C⟩

/-- No change is between the two points. -/
def Same (C : Finset ℝ) (x y : ℝ) : Prop := ∀ p ∈ C, p < x ↔ p < y

theorem Same.idx {C : Finset ℝ} {x y : ℝ} (h : Same C x y) : idx C x = idx C y := congrArg Finset.card (Finset.filter_congr h)

theorem same_of {C : Finset ℝ} {x y : ℝ} (h : Twk.idx C x = Twk.idx C y) : Same C x y := by
  have key : ∀ {x y : ℝ}, x ≤ y → Twk.idx C x = Twk.idx C y → Same C x y := fun {x y} hxy h p hp => by
    have h1 : C.filter (· < x) ⊆ C.filter (· < y) := Finset.monotone_filter_right _ fun a _ ha => lt_of_lt_of_le ha hxy
    have h2 := Finset.eq_of_subset_of_card_le h1 (ge_of_eq h)
    have h3 := Finset.ext_iff.1 h2 p
    simpa [hp] using h3
  rcases le_total x y with h1 | h1
  · exact key h1 h
  · exact fun p hp => (key h1 h.symm p hp).symm

theorem sts_valid (C : Finset ℝ) (l : List ℝ) : (sts C l).valid := by
  show ∀ y ∉ C, ∀ᶠ z in 𝓝 y, l.getD (idx C z) 0 = l.getD (idx C y) 0
  intro y hy
  have h : ∀ᶠ z in 𝓝 y, ∀ p ∈ C, p < z ↔ p < y := by
    refine (Finset.eventually_all C).2 fun p hp => ?_
    rcases lt_or_gt_of_ne (fun h : p = y => hy (h ▸ hp)) with h | h
    · filter_upwards [Ioi_mem_nhds h] with z hz using ⟨fun _ => h, fun _ => hz⟩
    · filter_upwards [Iio_mem_nhds h] with z hz using ⟨fun h' => absurd h' (not_lt.2 (le_of_lt hz)), fun h' => absurd h' (not_lt.2 h.le)⟩
  filter_upwards [h] with z hz
  rw [Same.idx hz]

/-- **A function which is constant between the changes is given by a list.** Off its domain the values are `-d` on the left and `d` on the right. -/
theorem exists_sts {C : Finset ℝ} (h0 : (0 : ℝ) ∈ C) {J : Set ℝ} {g : ℝ → ℝ} (d : ℝ) (hg : ∀ x ∈ J, ∀ y ∈ J, x ∉ C → y ∉ C → Same C x y → g x = g y) :
    ∃ l : List ℝ, (∀ e ∈ l, (∃ y ∈ J, y ∉ C ∧ e = g y) ∨ e = -d ∨ e = d) ∧ (∀ x ∈ J, x ∉ C → (sts C l).value x = g x) ∧
      ∀ x ∉ C, (∃ y ∈ J, y ∉ C ∧ Same C x y ∧ (sts C l).value x = g y) ∨ (x < 0 ∧ (sts C l).value x = -d) ∨ (0 < x ∧ (sts C l).value x = d) := by
  classical
  let f : ℕ → ℝ := fun i => if h : ∃ y ∈ J, y ∉ C ∧ idx C y = i then g h.choose else if ∃ y < 0, y ∉ C ∧ idx C y = i then -d else d
  let l : List ℝ := (List.range (C.card + 1)).map f
  have hval : ∀ x, (sts C l).value x = f (idx C x) := fun x => by
    have h1 : idx C x < C.card + 1 := Nat.lt_succ_of_le (Finset.card_filter_le _ _)
    show ((List.range (C.card + 1)).map f).getD (idx C x) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1]; rfl
  have f1 : ∀ x ∈ J, x ∉ C → f (idx C x) = g x := fun x hx hC => by
    have h : ∃ y ∈ J, y ∉ C ∧ idx C y = idx C x := ⟨x, hx, hC, rfl⟩
    show (if h : _ then _ else _) = _
    rw [dite_eq_left h]
    exact hg _ h.choose_spec.1 _ hx h.choose_spec.2.1 hC (same_of h.choose_spec.2.2)
  refine ⟨l, fun e he => ?_, fun x hx hC => (hval x).trans (f1 x hx hC), fun x hC => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    by_cases h : ∃ y ∈ J, y ∉ C ∧ idx C y = i
    · exact Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, dite_eq_left h⟩
    · right
      show (if h : _ then _ else _) = _ ∨ (if h : _ then _ else _) = _
      rw [dite_eq_right h]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  · by_cases h : ∃ y ∈ J, y ∉ C ∧ idx C y = idx C x
    · obtain ⟨y, h1, h2, h3⟩ := h
      exact Or.inl ⟨y, h1, h2, same_of h3.symm, by rw [hval, ← h3, f1 y h1 h2]⟩
    · right
      have hx0 : x ≠ 0 := fun e => hC (e ▸ h0)
      have e : (sts C l).value x = if ∃ y < 0, y ∉ C ∧ idx C y = idx C x then -d else d := (hval x).trans (dite_eq_right h)
      rcases lt_or_gt_of_ne hx0 with h1 | h1
      · exact Or.inl ⟨h1, e.trans (ite_eq_left ⟨x, h1, hC, rfl⟩)⟩
      · refine Or.inr ⟨h1, e.trans (ite_eq_right ?_)⟩
        rintro ⟨y, h2, -, h3⟩
        exact absurd ((same_of h3 0 h0).2 h1) (not_lt.2 h2.le)

/-- **Countably many data.** -/
theorem sts_countable {Q V : Set ℝ} (hQ : Q.Countable) (hV : V.Countable) : {e : Finset ℝ × List ℝ | ↑e.1 ⊆ Q ∧ ∀ v ∈ e.2, v ∈ V}.Countable := by
  classical
  have := hQ.to_subtype
  have := hV.to_subtype
  refine (countable_range fun e : Finset Q × List V => (e.1.map (Function.Embedding.subtype _), e.2.map Subtype.val)).mono ?_
  rintro ⟨C, l⟩ ⟨h1, h2⟩
  refine ⟨(C.subtype (· ∈ Q), l.pmap Subtype.mk h2), Prod.ext ?_ ?_⟩
  · exact Finset.subtype_map_of_mem fun x hx => h1 hx
  · show List.map Subtype.val (List.pmap Subtype.mk l h2) = l
    rw [List.map_pmap]; simp

end IGBlueprint.Lib.N72_8Fin.Twk
