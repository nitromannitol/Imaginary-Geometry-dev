import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import QuantumZipper.Proofs.GFF.ZeroRegBoundary

/-! Countable simultaneous control of finite comparison nets. The finite
exceptional levels are absorbed into one sample-dependent constant. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace IGBlueprint.Lib.N76_1ChainEvent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Superexponential Gaussian tails dominate the exponential of a
quadratic counting bound, even after grouping the double-indexed nets
by their total level. -/
theorem summable_net_bound {B c r : ℝ} (hc : 0<c) (hr : 1<r) :
    Summable fun n : ℕ=>Real.exp (B*((n:ℝ)+1)^2-c*r^n) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  have hshift : Tendsto (fun n : ℕ=>((n:ℝ)+1)^2/r^n) atTop (𝓝 0) := by
    have h := ((ht.comp (tendsto_add_atTop_nat 1)).const_mul r)
    convert h using 1
    · ext n
      simp only [Function.comp_apply]
      push_cast
      rw [pow_succ]
      field_simp [ne_of_gt (lt_trans zero_lt_one hr)] <;> simp [pow_succ]
    · simp
  have hb : ∀ᶠ n : ℕ in atTop, (|B|+1)*(((n:ℝ)+1)^2/r^n)<c := by
    have h : Tendsto (fun n : ℕ=>(|B|+1)*(((n:ℝ)+1)^2/r^n)) atTop (𝓝 0) := by
      simpa using hshift.const_mul (|B|+1)
    exact h.eventually (Iio_mem_nhds hc)
  apply Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat
  filter_upwards [hb] with n hn
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have hpn : 0<r^n := pow_pos (lt_trans zero_lt_one hr) _
  have hn' := (div_lt_iff₀ hpn).1 (by simpa [mul_div_assoc] using hn : (|B|+1)*((n:ℝ)+1)^2/r^n<c)
  have hB : B ≤ |B| := le_abs_self _
  have hN : (n:ℝ)≤((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg ((n:ℝ)+1))]

/-- A finite collection of comparison errors at each level, with a
summable probability of any violation, has a common geometric bound
on almost every sample. -/
theorem ae_bounded_edges {I : ℕ → Type*} [∀ n,Fintype (I n)]
    (D : (n : ℕ) → I n → Ω → ℝ) (b : ℕ → ℝ) (hb : ∀ n,0<b n)
    (hs : (∑' n,P {ω | ∃ i, b n < |D n i ω|})≠⊤) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0<C ∧ ∀ n i, |D n i ω|≤C*b n := by
  classical
  filter_upwards [ae_eventually_notMem hs] with ω hω
  obtain ⟨N,hN⟩ := eventually_atTop.1 hω
  let C := 1+∑ n ∈ Finset.range N,∑ i : I n, |D n i ω|/b n
  have hC : 1≤C := by
    dsimp [C]
    have h : 0≤∑ n ∈ Finset.range N,∑ i : I n, |D n i ω|/b n :=
      Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hb n).le
    linarith
  refine ⟨C,lt_of_lt_of_le zero_lt_one hC,fun n i=>?_⟩
  by_cases hn : N≤n
  · have hi : |D n i ω|≤b n := le_of_not_gt (fun h=>hN n hn ⟨i,h⟩)
    exact hi.trans (by simpa using mul_le_mul_of_nonneg_right hC (hb n).le)
  · have hmem : n∈Finset.range N := Finset.mem_range.2 (lt_of_not_ge hn)
    have h1 : |D n i ω|/b n≤∑ j : I n, |D n j ω|/b n :=
      Finset.single_le_sum (f:=fun j : I n=>|D n j ω|/b n) (fun j _=>div_nonneg (abs_nonneg _) (hb n).le) (Finset.mem_univ i)
    have h2 : (∑ j : I n, |D n j ω|/b n)≤∑ m ∈ Finset.range N,∑ j : I m, |D m j ω|/b m :=
      Finset.single_le_sum (f:=fun m=>∑ j : I m, |D m j ω|/b m) (fun m _=>Finset.sum_nonneg fun j _=>div_nonneg (abs_nonneg _) (hb m).le) hmem
    apply (div_le_iff₀ (hb n)).1
    dsimp [C]
    linarith

/-- One common full-measure event for all finite nets with the Gaussian
comparison count and tail estimates. -/
theorem ae_net_event [IsProbabilityMeasure P] {I : ℕ → Type*} [∀ n,Fintype (I n)]
    (D : (n : ℕ) → I n → Ω → ℝ) (b : ℕ → ℝ) (hb : ∀ n,0<b n)
    {B c r : ℝ} (hc : 0<c) (hr : 1<r)
    (hcard : ∀ n,(Fintype.card (I n):ℝ)≤Real.exp (B*((n:ℝ)+1)^2))
    (htail : ∀ n i,P.real {ω | b n ≤ |D n i ω|}≤2*Real.exp (-c*r^n)) :
    ∀ᵐ ω ∂P, ∃ C : ℝ,0<C ∧ ∀ n i,|D n i ω|≤C*b n := by
  apply ae_bounded_edges D b hb
  have hbound (n : ℕ) : P {ω | ∃ i,b n < |D n i ω|}≤
      ENNReal.ofReal (2*Real.exp (B*((n:ℝ)+1)^2-c*r^n)) := by
    have he : {ω | ∃ i,b n < |D n i ω|}⊆⋃ i : I n,{ω | b n ≤ |D n i ω|} := by
      rintro ω ⟨i,hi⟩
      exact mem_iUnion.2 ⟨i,hi.le⟩
    calc
      _ ≤ P (⋃ i : I n,{ω | b n ≤ |D n i ω|}) := measure_mono he
      _ ≤ ∑ i : I n,P {ω | b n ≤ |D n i ω|} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : I n, ENNReal.ofReal (2*Real.exp (-c*r^n)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [←ofReal_measureReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal (htail n i)
      _ = ENNReal.ofReal ((Fintype.card (I n):ℝ)*(2*Real.exp (-c*r^n))) := by
        simp [Finset.sum_const,ENNReal.ofReal_mul (Nat.cast_nonneg _) ]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [sub_eq_add_neg,Real.exp_add,neg_mul]
        calc
          _ ≤ Real.exp (B*((n:ℝ)+1)^2)*(2*Real.exp (-(c*r^n))) :=
            mul_le_mul_of_nonneg_right (hcard n) (by positivity)
          _ = _ := by ring
  exact ne_top_of_le_ne_top ((summable_net_bound (B:=B) hc hr).mul_left 2).tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum hbound)

end IGBlueprint.Lib.N76_1ChainEvent

#print axioms IGBlueprint.Lib.N76_1ChainEvent.summable_net_bound
#print axioms IGBlueprint.Lib.N76_1ChainEvent.ae_bounded_edges

#print axioms IGBlueprint.Lib.N76_1ChainEvent.ae_net_event
