import IGBlueprint.Lib.N25_1FinGridA
import IGBlueprint.Lib.N30_2GridMeas

/-!
# Node 25.1: the grid neighbourhoods have countably many values

`gset K n = cells n (picks K n)`, and `picks K n` is a finite or cofinite set of squares. The open
sets `out U V n`, the complement in `U` of the grid neighbourhood of the wall `U \ V`, increase to
`V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

/-- The selected squares. -/
def picks (K : Set ℂ) (n : ℕ) : Set (ℤ × ℤ) :=
  {c | (∃ w ∈ gridSquare n c.1 c.2, ∃ u ∈ K, sn (w - u) ≤ 2 / 2 ^ n) ∨
    (¬ IsBounded K ∧ ∀ w ∈ gridSquare n c.1 c.2, (2 : ℝ) ^ n ≤ sn w)}

/-- The union of a family of squares. -/
def cells (n : ℕ) (D : Set (ℤ × ℤ)) : Set ℂ := {z | ∃ i j : ℤ, z ∈ gridSquare n i j ∧ (i, j) ∈ D}

theorem gset_eq (K : Set ℂ) (n : ℕ) : gset K n = cells n (picks K n) := rfl

theorem finite_cells (n : ℕ) (R : ℝ) :
    {c : ℤ × ℤ | ∃ w ∈ gridSquare n c.1 c.2, sn w ≤ R}.Finite := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (R * 2 ^ n + 1)
  refine ((Set.finite_Icc (-(m : ℤ)) m).prod (Set.finite_Icc (-(m : ℤ)) m)).subset ?_
  have key : ∀ (a : ℝ) (i : ℤ), |a| ≤ R → a * 2 ^ n ∈ Icc (i : ℝ) (i + 1) →
      i ∈ Icc (-(m : ℤ)) m := fun a i ha hi => by
    have h1 := abs_le.1 ha
    have h3 : a * 2 ^ n ≤ R * 2 ^ n := by nlinarith
    have h4 : -(R * 2 ^ n) ≤ a * 2 ^ n := by nlinarith
    constructor
    · have : (-(m : ℝ)) ≤ (i : ℝ) := by linarith [hi.2]
      exact_mod_cast this
    · have : (i : ℝ) ≤ (m : ℝ) := by linarith [hi.1]
      exact_mod_cast this
  rintro ⟨i, j⟩ ⟨w, hw, hwR⟩
  exact ⟨key _ _ ((le_max_left _ _).trans hwR) hw.1, key _ _ ((le_max_right _ _).trans hwR) hw.2⟩

theorem isClosed_square (n : ℕ) (i j : ℤ) : IsClosed (gridSquare n i j) := by
  have h1 : IsClosed {z : ℂ | z.re * 2 ^ n ∈ Icc (i : ℝ) (i + 1)} :=
    isClosed_Icc.preimage (Complex.continuous_re.mul continuous_const)
  have h2 : IsClosed {z : ℂ | z.im * 2 ^ n ∈ Icc (j : ℝ) (j + 1)} :=
    isClosed_Icc.preimage (Complex.continuous_im.mul continuous_const)
  exact h1.inter h2

theorem isClosed_cells (n : ℕ) (D : Set (ℤ × ℤ)) : IsClosed (cells n D) := by
  have e : cells n D = ⋃ c : D, gridSquare n c.1.1 c.1.2 := by
    ext z; rw [mem_iUnion]
    exact ⟨fun ⟨i, j, h, hD⟩ => ⟨⟨(i, j), hD⟩, h⟩, fun ⟨c, h⟩ => ⟨c.1.1, c.1.2, h, c.2⟩⟩
  rw [e]
  refine LocallyFinite.isClosed_iUnion (fun z => ?_) fun c => isClosed_square n _ _
  refine ⟨{y | sn y < sn z + 1}, (isOpen_lt continuous_sn continuous_const).mem_nhds
    (lt_add_one (sn z)), ?_⟩
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine (finite_cells n (sn z + 1)).subset ?_
  rintro _ ⟨c, ⟨w, hw, hw'⟩, rfl⟩
  exact ⟨w, hw, le_of_lt hw'⟩

/-- The possible families. -/
def Fam : Set (Set (ℤ × ℤ)) := {D | D.Finite ∨ Dᶜ.Finite}

instance countable_fam : Countable Fam := by
  have h1 : {D : Set (ℤ × ℤ) | D.Finite}.Countable := Set.Countable.ofPred_finite
  have h2 : {D : Set (ℤ × ℤ) | Dᶜ.Finite}.Countable := by
    have : {D : Set (ℤ × ℤ) | Dᶜ.Finite} = compl '' {D : Set (ℤ × ℤ) | D.Finite} := by
      ext D
      exact ⟨fun h => ⟨Dᶜ, h, compl_compl D⟩, by rintro ⟨E, h, rfl⟩; simpa using h⟩
    rw [this]; exact h1.image _
  exact (h1.union h2).to_subtype

theorem picks_mem (K : Set ℂ) (n : ℕ) : picks K n ∈ Fam := by
  by_cases hK : IsBounded K
  · left
    obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℂ)
    refine (finite_cells n (2 / 2 ^ n + R)).subset ?_
    rintro ⟨i, j⟩ (⟨w, hw, u, hu, h⟩ | ⟨h, -⟩)
    · refine ⟨w, hw, ?_⟩
      have h1 := sn_add (w - u) u
      rw [sub_add_cancel] at h1
      exact h1.trans (add_le_add h ((sn_le_norm u).trans (mem_closedBall_zero_iff.1 (hR hu))))
    · exact absurd hK h
  · right
    refine (finite_cells n (2 ^ n)).subset ?_
    rintro ⟨i, j⟩ hc
    by_contra h
    exact hc (Or.inr ⟨hK, fun w hw => not_lt.1 fun h' => h ⟨w, hw, h'.le⟩⟩)

/-- The selection as a member of the countable family. -/
def pk (K : Set ℂ) (n : ℕ) : Fam := ⟨picks K n, picks_mem K n⟩

theorem measurableSet_pk (U : Window) (n : ℕ) (D : Fam) :
    MeasurableSet {V : Window | pk (points U \ points V) n = D} := by
  have h1 := N30_2GridCoding.measurableSet_grid_selected U n
  have e : {V : Window | pk (points U \ points V) n = D} = ⋂ c : ℤ × ℤ,
      {V : Window | c ∈ picks (points U \ points V) n ↔ c ∈ D.1} := by
    ext V
    rw [mem_iInter]
    refine ⟨fun h c => by rw [← h]; rfl, fun h => Subtype.ext (Set.ext h)⟩
  rw [e]
  refine MeasurableSet.iInter fun c => ?_
  have h2 : MeasurableSet {V : Window | c ∈ picks (points U \ points V) n} := h1 c.1 c.2
  by_cases hc : c ∈ D.1
  · have : {V : Window | c ∈ picks (points U \ points V) n ↔ c ∈ D.1} =
        {V : Window | c ∈ picks (points U \ points V) n} := by ext V; simp [hc]
    rw [this]; exact h2
  · have : {V : Window | c ∈ picks (points U \ points V) n ↔ c ∈ D.1} =
        {V : Window | c ∈ picks (points U \ points V) n}ᶜ := by ext V; simp [hc]
    rw [this]; exact h2.compl

/-- The complement of the squares in `U`. -/
def offc (U : Opens ℂ) (n : ℕ) (D : Set (ℤ × ℤ)) : Opens ℂ := off U (cells n D) (isClosed_cells n D)

/-- The complement in `U` of the grid neighbourhood of the wall. -/
def out (U V : Opens ℂ) (n : ℕ) : Opens ℂ := offc U n (picks ((U : Set ℂ) \ V) n)

theorem mem_out {U V : Opens ℂ} {n : ℕ} {z : ℂ} :
    z ∈ (out U V n : Set ℂ) ↔ z ∈ (U : Set ℂ) ∧ z ∉ gset ((U : Set ℂ) \ V) n := Iff.rfl

theorem out_mono (U V : Opens ℂ) : Monotone (out U V) := fun _ _ h _ hz =>
  ⟨hz.1, fun h' => hz.2 (gset_anti _ h h')⟩

theorem out_le (U V : Opens ℂ) (n : ℕ) : out U V n ≤ V := fun z hz => by
  by_contra h
  exact hz.2 (sub_gset _ n ⟨hz.1, h⟩)

theorem out_le' (U V : Opens ℂ) (n : ℕ) : out U V n ≤ U := fun _ hz => hz.1

theorem out_sup {U V : Opens ℂ} (hV : V ≤ U) : (V : Set ℂ) ⊆ ⋃ n, (out U V n : Set ℂ) := by
  intro z hz
  have h1 : z ∉ closure ((U : Set ℂ) \ V) := fun h => by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h V V.isOpen hz
    exact hw'.2 hw
  obtain ⟨n, hn⟩ := exists_notMem_gset h1
  exact mem_iUnion.2 ⟨n, hV hz, hn⟩

end IGBlueprint.Lib.N25_1Fin
