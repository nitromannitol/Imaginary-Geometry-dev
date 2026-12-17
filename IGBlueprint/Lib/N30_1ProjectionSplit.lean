import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UnitInterval

/-! A simple compact logarithmic traversal projects to finitely many simple blocks. -/

set_option autoImplicit false

open Set Topology Complex
open scoped unitInterval

namespace IGBlueprint.Lib.N30_1ProjectionSplit

/-- On imaginary intervals of width less than `2π`, exponential preserves injectivity.
The finite subdivision here uses the smaller oscillation bound `π`. -/
theorem exists_simple_exp_blocks {w : I → ℂ} (hw : Continuous w) (hwi : Function.Injective w) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ m, ∀ n ≥ m, t n = 1) ∧
      ∀ n, InjOn (exp ∘ w) (Icc (t n) (t (n + 1))) ∧
        ∀ x ∈ Icc (t n) (t (n + 1)), ∀ y ∈ Icc (t n) (t (n + 1)),
          |(w x).im - (w y).im| < Real.pi := by
  let U : I → Set I := fun x => {y | |(w y).im - (w x).im| < Real.pi / 2}
  have hUo (x : I) : IsOpen (U x) := isOpen_lt
    (((Complex.continuous_im.comp hw).sub continuous_const).abs) continuous_const
  have hcom : univ ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.mpr ⟨x, by dsimp [U]; rw [sub_self, abs_zero]; exact half_pos Real.pi_pos⟩
  obtain ⟨t, h0, hmon, hm, hsplit⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hUo hcom
  refine ⟨t, h0, hmon, hm, fun n => ?_⟩
  obtain ⟨z, hz⟩ := hsplit n
  have him : ∀ x ∈ Icc (t n) (t (n + 1)), |(w x).im - (w z).im| < Real.pi / 2 :=
    fun _ hx => hz hx
  constructor
  · intro x hx y hy he
    have hl : ∀ u ∈ Icc (t n) (t (n + 1)),
        -(Real.pi) < (w u - ((w z).im : ℂ) * Complex.I).im ∧
          (w u - ((w z).im : ℂ) * Complex.I).im ≤ Real.pi := by
      intro u hu
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]
      obtain ⟨hl, hr⟩ := abs_lt.mp (him u hu)
      constructor <;> linarith [Real.pi_pos]
    have hExp : exp (w x - ((w z).im : ℂ) * Complex.I) = exp (w y - ((w z).im : ℂ) * Complex.I) := by
      change exp (w x) = exp (w y) at he
      rw [Complex.exp_sub, Complex.exp_sub, he]
    have hEq := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hl x hx).1 (hl x hx).2
      (hl y hy).1 (hl y hy).2 hExp
    apply hwi
    linear_combination hEq
  · intro x hx y hy
    obtain ⟨hxl, hxr⟩ := abs_lt.mp (him x hx)
    obtain ⟨hyl, hyr⟩ := abs_lt.mp (him y hy)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The finite subdivision gives an exact finite union of simple projected images. -/
theorem exists_finite_exp_cover {w : I → ℂ} (hw : Continuous w) (hwi : Function.Injective w) :
    ∃ (m : ℕ) (t : ℕ → I), t 0 = 0 ∧ Monotone t ∧ t m = 1 ∧
      (∀ n < m, InjOn (exp ∘ w) (Icc (t n) (t (n + 1)))) ∧
      range (exp ∘ w) = ⋃ n ∈ Finset.range m, (exp ∘ w) '' Icc (t n) (t (n + 1)) := by
  classical
  obtain ⟨t, h0, hmon, ⟨m, hm⟩, hsplit⟩ := exists_simple_exp_blocks hw hwi
  have hm' : ∃ k, t k = 1 := ⟨m, hm m le_rfl⟩
  let N := Nat.find hm'
  have hN : t N = 1 := Nat.find_spec hm'
  have hN0 : N ≠ 0 := by
    intro hn
    have : (0 : I) = 1 := h0.symm.trans (hn ▸ hN)
    have := congrArg Subtype.val this
    norm_num at this
  refine ⟨N, t, h0, hmon, hN, fun n _ => (hsplit n).1, ?_⟩
  refine subset_antisymm ?_ (iUnion₂_subset fun _ _ => image_subset_range _ _)
  rintro _ ⟨x, rfl⟩
  have hNX : x ≤ t (N - 1 + 1) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0), hN]
    exact unitInterval.le_one'
  have hFind : ∃ k, x ≤ t (k + 1) := ⟨N - 1, hNX⟩
  let n := Nat.find hFind
  have hn : x ≤ t (n + 1) := Nat.find_spec hFind
  have hnN : n < N := by
    have h := Nat.find_min' hFind (m := N - 1) hNX
    omega
  have hnX : t n ≤ x := by
    by_cases hn0 : n = 0
    · rw [hn0, h0]
      exact unitInterval.nonneg x
    · exact le_of_lt (lt_of_not_ge (by
        simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)] using
          Nat.find_min hFind (m := n - 1) (by omega : n - 1 < n)))
  exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hnN, mem_image_of_mem _ ⟨hnX, hn⟩⟩

end IGBlueprint.Lib.N30_1ProjectionSplit
