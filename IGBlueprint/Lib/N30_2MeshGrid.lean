import IGBlueprint.Lib.N30_2PlanarSquare
import Mathlib.Algebra.Order.Floor.Semiring

/-! Finite disjoint half-open square grids and their exact dyadic
cardinality bound. A subcollection of cells meeting a compact gradient
support uses at most the full grid's cardinality. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function

namespace IGBlueprint.Lib.N30_2MeshGrid

open N30_2PlanarSquare

/-- A finite positive mesh covers its half-open real interval. -/
theorem exists_grid_index {a l x : ℝ} {N : ℕ} (hl : 0 < l)
    (hx : x ∈ Ioc a (a+(N : ℝ)*l)) :
    ∃ i : Fin N, x ∈ Ioc (a+(i : ℕ)*l) (a+(i : ℕ)*l+l) := by
  let t := (x-a)/l
  have ht : 0 < t := div_pos (sub_pos.2 hx.1) hl
  have htN : t ≤ (N : ℝ) := (div_le_iff₀ hl).2 (by linarith [hx.2])
  let k := ⌈t⌉₊
  have hk : 0 < k := Nat.ceil_pos.2 ht
  have hkN : k ≤ N := Nat.ceil_le.2 htN
  let i : Fin N := ⟨k-1,by omega⟩
  obtain ⟨hlo,hhi⟩ := (Nat.ceil_eq_iff hk.ne').1 (show ⌈t⌉₊ = k from rfl)
  have he : ((i : ℕ) : ℝ)+1 = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel ((show 1 ≤ k by omega))
  refine ⟨i,?_ ,?_⟩
  · have h1 := (lt_div_iff₀ hl).1 hlo
    change a+((i : ℕ) : ℝ)*l < x
    change ((i : ℕ) : ℝ)*l < x-a at h1
    linarith
  · have h1 := (div_le_iff₀ hl).1 hhi
    change x ≤ a+((i : ℕ) : ℝ)*l+l
    rw [← he] at h1
    linarith

/-- The cell indexed by the two coordinates of a finite square grid. -/
def cell (a c l : ℝ) {N : ℕ} (i : Fin N × Fin N) : Set ℂ :=
  meshSquare (a+(i.1 : ℕ)*l) (c+(i.2 : ℕ)*l) l

/-- The whole finite square grid covers its declared bounding square. -/
theorem grid_covers {a c l : ℝ} {N : ℕ} (hl : 0 < l) :
    meshSquare a c ((N : ℝ)*l) ⊆ ⋃ i : Fin N × Fin N, cell a c l i := by
  intro z hz
  have hz' : z.re ∈ Ioc a (a+(N : ℝ)*l) ∧ z.im ∈ Ioc c (c+(N : ℝ)*l) := hz
  obtain ⟨i,hi⟩ := exists_grid_index hl hz'.1
  obtain ⟨j,hj⟩ := exists_grid_index hl hz'.2
  exact mem_iUnion.2 ⟨(i,j),hi,hj⟩

/-- Different grid cells are disjoint because they are half-open. -/
theorem grid_pairwise_disjoint {a c l : ℝ} {N : ℕ} (hl : 0 < l) :
    Pairwise (Disjoint on (cell a c l : Fin N × Fin N → Set ℂ)) := by
  have hstep (a : ℝ) (i j : Fin N) (h : i < j) :
      a+((i : ℕ) : ℝ)*l+l ≤ a+((j : ℕ) : ℝ)*l := by
    have he : ((i : ℕ) : ℝ)+1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    nlinarith [mul_le_mul_of_nonneg_right he hl.le]
  intro i j hij
  refine disjoint_left.2 (fun z hi hj => ?_)
  have hi' : z.re ∈ Ioc (a+(i.1 : ℕ)*l) (a+(i.1 : ℕ)*l+l) ∧
      z.im ∈ Ioc (c+(i.2 : ℕ)*l) (c+(i.2 : ℕ)*l+l) := hi
  have hj' : z.re ∈ Ioc (a+(j.1 : ℕ)*l) (a+(j.1 : ℕ)*l+l) ∧
      z.im ∈ Ioc (c+(j.2 : ℕ)*l) (c+(j.2 : ℕ)*l+l) := hj
  rcases lt_trichotomy i.1 j.1 with h | he | h
  · exact hj'.1.1.not_ge (hi'.1.2.trans (hstep a i.1 j.1 h))
  · rcases lt_trichotomy i.2 j.2 with h | he' | h
    · exact hj'.2.1.not_ge (hi'.2.2.trans (hstep c i.2 j.2 h))
    · exact hij (Prod.ext he he')
    · exact hi'.2.1.not_ge (hj'.2.2.trans (hstep c j.2 i.2 h))
  · exact hi'.1.1.not_ge (hj'.1.2.trans (hstep a j.1 i.1 h))

/-- The number of squares in any subset of a dyadic refinement is
O(mesh⁻²), with the exact counting constant of the initial grid. -/
theorem dyadic_cell_count {N : ℕ} {n : ℕ} (S : Finset (Fin (N*2^n) × Fin (N*2^n))) :
    (S.card : ℝ) ≤ (N : ℝ)^2 / ((1/2 : ℝ)^n)^2 := by
  have h := Finset.card_le_univ S
  have h' : (S.card : ℝ) ≤ ((N*2^n : ℕ) : ℝ)^2 := by
    exact_mod_cast (by simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using h :
      S.card ≤ (N*2^n)^2)
  refine h'.trans_eq ?_
  push_cast
  simp only [one_pow,div_pow,one_div,inv_pow,div_inv_eq_mul,mul_pow]

end IGBlueprint.Lib.N30_2MeshGrid
