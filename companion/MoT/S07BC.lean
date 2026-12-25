import MathFin.Probability.Martingales.LevyQuadraticSums
import Mathlib

/-!
# The criterion for a bounded martingale with a Lipschitz bracket: estimates along a partition

`m` is a martingale, `|m| ≤ K`, `m² + c` is a martingale, `|c_q - c_p| ≤ L (q - p)`, all almost surely. No monotonicity of `c` is used.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S07B

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}

/-- A martingale increment is orthogonal to the bounded past (bounds almost surely). -/
theorem orth_real {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f 𝓕 P) {i j : ℝ≥0} (hij : i ≤ j) {V : Ω → ℝ} (hV : StronglyMeasurable[𝓕 i] V)
    {B : ℝ} (hB : ∀ᵐ ω ∂P, |V ω| ≤ B) : ∫ ω, V ω * (f j ω - f i ω) ∂P = 0 := by
  have hb (k : ℝ≥0) : Integrable (fun ω => V ω * f k ω) P :=
    (hf.integrable k).bdd_mul (hV.mono (𝓕.le i)).aestronglyMeasurable hB
  simp_rw [mul_sub]
  rw [integral_sub (hb j) (hb i), sub_eq_zero, ← integral_condExp (𝓕.le i)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hV (hb j) (hf.integrable j), hf.condExp_ae_eq hij] with ω h1 h2
  exact h1.trans (by rw [Pi.mul_apply, h2])

omit [IsProbabilityMeasure P] in
/-- From real to complex weights. -/
theorem orth_complex {D : Ω → ℝ} (hD : Integrable D P) {V : Ω → ℂ} (hV : AEStronglyMeasurable V P) {B : ℝ} (hB : ∀ᵐ ω ∂P, ‖V ω‖ ≤ B)
    (hre : ∫ ω, (V ω).re * D ω ∂P = 0) (him : ∫ ω, (V ω).im * D ω ∂P = 0) : ∫ ω, V ω * (D ω : ℂ) ∂P = 0 := by
  have hi : Integrable (fun ω => V ω * (D ω : ℂ)) P := hD.ofReal.bdd_mul hV hB
  apply Complex.ext
  · have := integral_re hi
    simp only [RCLike.re_eq_complex_re] at this
    rw [← this, Complex.zero_re, ← hre]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp)
  · have := integral_im hi
    simp only [RCLike.im_eq_complex_im] at this
    rw [← this, Complex.zero_im, ← him]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp)

/-- One cell: `e^w - 1` for `w = iD - G/2`, to second order. -/
theorem cell_bound {D G δ g B : ℝ} (hD : |D| ≤ δ) (hG : |G| ≤ g) (hδ : δ ≤ B) (hg : g ≤ B) :
    ‖Complex.exp (Complex.I * (D : ℂ) - (G : ℂ) / 2) - 1 - (Complex.I * (D : ℂ) - ((D ^ 2 + G : ℝ) : ℂ) / 2)‖ ≤
      (Real.exp (2 * B) * (2 + 2 * B) + 1) * ((δ + g) * (D ^ 2 + g)) := by
  have hD0 := abs_nonneg D
  have hG0 := abs_nonneg G
  have hδ0 : 0 ≤ δ := hD0.trans hD
  have hg0 : 0 ≤ g := hG0.trans hG
  have hB0 : 0 ≤ B := hδ0.trans hδ
  set w : ℂ := Complex.I * (D : ℂ) - (G : ℂ) / 2 with hw
  have hwn : ‖w‖ ≤ |D| + g := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith
  have hT : ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 * Real.exp ‖w‖ := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have e : Complex.exp w - 1 - (Complex.I * (D : ℂ) - ((D ^ 2 + G : ℝ) : ℂ) / 2) =
      (Complex.exp w - (1 + w + w ^ 2 / 2)) + (-(Complex.I * ((D * G / 2 : ℝ) : ℂ)) + ((G ^ 2 / 8 : ℝ) : ℂ)) := by
    rw [hw]
    push_cast
    linear_combination ((D : ℂ) ^ 2 / 2) * Complex.I_sq
  rw [e]
  have h1 : ‖-(Complex.I * ((D * G / 2 : ℝ) : ℂ)) + ((G ^ 2 / 8 : ℝ) : ℂ)‖ ≤ (δ + g) * g := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ G ^ 2 / 8), abs_of_pos (by norm_num : (0 : ℝ) < 2), ← sq_abs G]
    have a1 : |D| * |G| ≤ δ * g := mul_le_mul hD hG hG0 hδ0
    have a2 : |G| ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hG0 hG 2
    have a3 : 0 ≤ δ * g := by positivity
    nlinarith
  have h2 : ‖w‖ ^ 3 * Real.exp ‖w‖ ≤ (δ + g) * (2 * D ^ 2 + 2 * B * g) * Real.exp (2 * B) := by
    have b1 : ‖w‖ ≤ 2 * B := by linarith
    have b2 : ‖w‖ ^ 3 ≤ (δ + g) * (2 * D ^ 2 + 2 * B * g) := by
      have b3 : (|D| + g) ^ 2 ≤ 2 * D ^ 2 + 2 * B * g := by
        rw [← sq_abs D]
        nlinarith [sq_nonneg (|D| - g), mul_le_mul_of_nonneg_right hg hg0]
      calc ‖w‖ ^ 3 ≤ (|D| + g) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hwn 3
        _ = (|D| + g) * (|D| + g) ^ 2 := by ring
        _ ≤ (δ + g) * (2 * D ^ 2 + 2 * B * g) := mul_le_mul (by linarith) b3 (by positivity) (by positivity)
    exact mul_le_mul b2 (Real.exp_le_exp.2 b1) (Real.exp_pos _).le (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add (hT.trans h2) h1).trans ?_)
  have c1 : 0 ≤ (δ + g) * D ^ 2 := by positivity
  have c2 : 0 ≤ (δ + g) * g := by positivity
  have c3 := (Real.exp_pos (2 * B)).le
  have c4 : 0 ≤ Real.exp (2 * B) * (B * ((δ + g) * D ^ 2)) := by positivity
  have c5 : 0 ≤ Real.exp (2 * B) * ((δ + g) * g) := by positivity
  nlinarith

section Partition

variable {m c : ℝ≥0 → Ω → ℝ} {K L : ℝ} (hM : Martingale m 𝓕 P) (hM2 : Martingale (fun t ω => m t ω ^ 2 + c t ω) 𝓕 P)
  (hK : ∀ᵐ ω ∂P, ∀ t, |m t ω| ≤ K) (hL : ∀ᵐ ω ∂P, ∀ p q : ℝ≥0, p ≤ q → |c q ω - c p ω| ≤ L * ((q : ℝ) - p))

/-- The compensated squared increment. -/
def xi (m c : ℝ≥0 → Ω → ℝ) (p q : ℝ≥0) (ω : Ω) : ℝ := (m q ω - m p ω) ^ 2 + (c q ω - c p ω)

include hM hM2 in
omit [IsProbabilityMeasure P] in
theorem measurable_c (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (c t) := by
  have := (hM2.stronglyAdapted t).sub ((hM.stronglyAdapted t).pow 2)
  convert this using 1
  funext ω
  simp

include hM hM2 in
omit [IsProbabilityMeasure P] in
theorem measurable_xi {p q r : ℝ≥0} (hp : p ≤ r) (hq : q ≤ r) : StronglyMeasurable[𝓕 r] (xi m c p q) :=
  ((((hM.stronglyAdapted q).mono (𝓕.mono hq)).sub ((hM.stronglyAdapted p).mono (𝓕.mono hp))).pow 2).add
    (((measurable_c hM hM2 q).mono (𝓕.mono hq)).sub ((measurable_c hM hM2 p).mono (𝓕.mono hp)))

include hK hL in
omit [IsProbabilityMeasure P] in
theorem abs_xi_le : ∀ᵐ ω ∂P, ∀ p q : ℝ≥0, p ≤ q → |xi m c p q ω| ≤ 4 * K ^ 2 + L * ((q : ℝ) - p) := by
  filter_upwards [hK, hL] with ω h1 h2 p q hpq
  refine (abs_add_le _ _).trans (add_le_add ?_ (h2 p q hpq))
  rw [abs_of_nonneg (sq_nonneg _), show 4 * K ^ 2 = (2 * K) ^ 2 by ring]
  refine sq_le_sq' ?_ ?_ <;> linarith [abs_le.1 (h1 p), abs_le.1 (h1 q)]

include hM hM2 hK hL in
theorem integrable_xi {p q : ℝ≥0} (hpq : p ≤ q) : Integrable (xi m c p q) P :=
  Integrable.of_bound ((measurable_xi hM hM2 hpq le_rfl).mono (𝓕.le q)).aestronglyMeasurable _
    ((abs_xi_le hK hL).mono fun _ h => h p q hpq)

include hM hM2 hK in
/-- `ξ` is orthogonal to the bounded past. -/
theorem orth_xi {p q : ℝ≥0} (hpq : p ≤ q) {V : Ω → ℝ} (hV : StronglyMeasurable[𝓕 p] V) {B : ℝ} (hB : ∀ᵐ ω ∂P, |V ω| ≤ B) :
    ∫ ω, V ω * xi m c p q ω ∂P = 0 := by
  have hVm := (hV.mono (𝓕.le p)).aestronglyMeasurable (μ := P)
  have hVa : ∀ᵐ ω ∂P, |V ω * m p ω| ≤ B * K := by
    filter_upwards [hB, hK] with ω h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 (h2 p) (abs_nonneg _) ((abs_nonneg _).trans h1)
  have i1 : Integrable (fun ω => V ω * ((m q ω ^ 2 + c q ω) - (m p ω ^ 2 + c p ω))) P :=
    ((hM2.integrable q).sub (hM2.integrable p)).bdd_mul hVm hB
  have i2 : Integrable (fun ω => V ω * m p ω * (m q ω - m p ω)) P :=
    ((hM.integrable q).sub (hM.integrable p)).bdd_mul (hVm.mul ((hM.stronglyAdapted p).mono (𝓕.le p)).aestronglyMeasurable) hVa
  have h1 := orth_real hM2 hpq hV hB
  have h2 := orth_real hM hpq (hV.mul (hM.stronglyAdapted p)) hVa
  calc ∫ ω, V ω * xi m c p q ω ∂P
      = ∫ ω, (V ω * ((m q ω ^ 2 + c q ω) - (m p ω ^ 2 + c p ω)) - 2 * (V ω * m p ω * (m q ω - m p ω))) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by simp only [xi]; ring)
    _ = 0 := by
        rw [integral_sub i1 (i2.const_mul 2), integral_const_mul]
        simp only [Pi.mul_apply] at h2
        rw [h1, h2]
        ring

include hM hM2 hK hL in
/-- `E[ξ²] ≤ 2 (4K² + g) g` for a cell with `L (q - p) ≤ g`. -/
theorem integral_xi_sq_le {p q : ℝ≥0} (hpq : p ≤ q) {g : ℝ} (hg : L * ((q : ℝ) - p) ≤ g) :
    ∫ ω, xi m c p q ω ^ 2 ∂P ≤ 2 * (4 * K ^ 2 + g) * g := by
  have hx := integrable_xi hM hM2 hK hL hpq
  have h0 := orth_xi hM hM2 hK hpq (V := fun _ => 1) stronglyMeasurable_const (B := 1) (ae_of_all _ fun _ => by simp)
  simp only [one_mul] at h0
  have hb : ∀ᵐ ω ∂P, xi m c p q ω ^ 2 ≤ (4 * K ^ 2 + g) * (xi m c p q ω + 2 * g) := by
    filter_upwards [abs_xi_le hK hL, hL] with ω h1 h2
    have h3 := (h1 p q hpq).trans (add_le_add_right hg (4 * K ^ 2))
    have h4 := (h2 p q hpq).trans hg
    have h5 : |xi m c p q ω| ≤ xi m c p q ω + 2 * g := by
      have h6 := abs_le.1 h4
      have h7 : 0 ≤ (m q ω - m p ω) ^ 2 := sq_nonneg _
      have h8 : xi m c p q ω = (m q ω - m p ω) ^ 2 + (c q ω - c p ω) := rfl
      rw [abs_le]; constructor <;> linarith
    rw [← sq_abs, sq]
    exact mul_le_mul h3 h5 (abs_nonneg _) ((abs_nonneg _).trans h3)
  calc ∫ ω, xi m c p q ω ^ 2 ∂P ≤ ∫ ω, (4 * K ^ 2 + g) * (xi m c p q ω + 2 * g) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((hx.add (integrable_const _)).const_mul _) hb
    _ = 2 * (4 * K ^ 2 + g) * g := by
        rw [integral_const_mul, integral_add hx (integrable_const _), h0]
        simp
        ring

include hM hM2 hK hL in
/-- The sums of the `ξ` over a partition are bounded in `L²`. -/
theorem integral_sum_xi_sq {π : ℕ → ℝ≥0} (hπ : Monotone π) {g : ℝ} (hg : ∀ k, L * ((π (k + 1) : ℝ) - π k) ≤ g) (n : ℕ) :
    StronglyMeasurable[𝓕 (π n)] (fun ω => ∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω) ∧
    (∀ᵐ ω ∂P, |∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω| ≤ n * (4 * K ^ 2 + g)) ∧
    ∫ ω, (∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω) ^ 2 ∂P ≤ n * (2 * (4 * K ^ 2 + g) * g) := by
  induction n with
  | zero => simpa using stronglyMeasurable_const
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs := hπ (Nat.le_succ n)
    have hxm := measurable_xi hM hM2 (r := π (n + 1)) hs le_rfl
    have hxb : ∀ᵐ ω ∂P, |xi m c (π n) (π (n + 1)) ω| ≤ 4 * K ^ 2 + g :=
      (abs_xi_le hK hL).mono fun ω h => (h _ _ hs).trans (add_le_add_right (hg n) _)
    simp only [Finset.sum_range_succ]
    refine ⟨(h1.mono (𝓕.mono hs)).add hxm, ?_, ?_⟩
    · filter_upwards [h2, hxb] with ω a b
      refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
      push_cast; ring
    · have hSm := (h1.mono (𝓕.le _)).aestronglyMeasurable (μ := P)
      have hXm := (hxm.mono (𝓕.le _)).aestronglyMeasurable (μ := P)
      have i1 : Integrable (fun ω => (∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω) ^ 2) P :=
        (MemLp.of_bound (p := 2) hSm _ h2).integrable_sq
      have i2 : Integrable (fun ω => xi m c (π n) (π (n + 1)) ω ^ 2) P :=
        (MemLp.of_bound (p := 2) hXm _ hxb).integrable_sq
      have i3 : Integrable (fun ω => (∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω) * xi m c (π n) (π (n + 1)) ω) P :=
        (integrable_xi hM hM2 hK hL hs).bdd_mul hSm h2
      have h4 := orth_xi hM hM2 hK hs h1 h2
      calc ∫ ω, (∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω + xi m c (π n) (π (n + 1)) ω) ^ 2 ∂P
          = ∫ ω, ((∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω) ^ 2 +
              2 * ((∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω) * xi m c (π n) (π (n + 1)) ω) +
              xi m c (π n) (π (n + 1)) ω ^ 2) ∂P := integral_congr_ae (ae_of_all _ fun ω => by ring)
        _ ≤ n * (2 * (4 * K ^ 2 + g) * g) + 2 * 0 + 2 * (4 * K ^ 2 + g) * g := by
            have e1 := integral_add (i1.add (i3.const_mul 2)) i2
            have e2 := integral_add i1 (i3.const_mul 2)
            simp only [Pi.add_apply] at e1
            rw [e1, e2, integral_const_mul]
            have h4' : ∫ ω, (∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω) * xi m c (π n) (π (n + 1)) ω ∂P = 0 := h4
            rw [h4']
            exact add_le_add (add_le_add h3 le_rfl) (integral_xi_sq_le hM hM2 hK hL hs (hg n))
        _ = _ := by push_cast; ring

end Partition

end MoT.S07B
