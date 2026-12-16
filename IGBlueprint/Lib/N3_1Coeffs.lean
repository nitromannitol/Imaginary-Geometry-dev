import IGBlueprint.Lib.N3_1
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Helpers for node 3.1: coefficient estimates and the substitution matrices.

* `tcoeff n h`: the `n`-th Taylor coefficient of `h` at `0`; `coeff n f = tcoeff n f.val`.
* Cauchy's estimate: `‖tcoeff n h‖ ≤ 1` when `h` is holomorphic on `D` with `‖h‖ ≤ 1` there.
* `powCoeff f k n = tcoeff n (f ^ k)`, the entry `(k, n)` of the substitution matrix `T_f` on
  `ℂ[z]/(z^{N+1})` (row `k`: the image of `z^k`). It is bounded by `1`, measurable in `f`,
  triangular (`powCoeff f k n = 0` for `n < k`) with diagonal `f'(0)^k`, and
  `powCoeff (comp f g) k n = ∑_{j ≤ n} powCoeff f k j * powCoeff g j n` (IG.tex 1158-1160). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N3_1

/-- The `n`-th Taylor coefficient at `0`. -/
def tcoeff (n : ℕ) (h : ℂ → ℂ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0

lemma coeff_eq_tcoeff (n : ℕ) (f : Self) : coeff n f = tcoeff n f.val := rfl

/-- Cauchy's estimate on the unit disk. -/
lemma norm_tcoeff_le_one {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h D) (hb : ∀ z ∈ D, ‖h z‖ ≤ 1)
    (n : ℕ) : ‖tcoeff n h‖ ≤ 1 := by
  have key : ∀ r : ℝ, 0 < r → r < 1 → ‖tcoeff n h‖ * r ^ n ≤ 1 := by
    intro r hr0 hr1
    have hsub : closedBall (0 : ℂ) r ⊆ D := closedBall_subset_ball hr1
    have hdc : DiffContOnCl ℂ h (ball (0 : ℂ) r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact hd.mono hsub
    have hC : ∀ z ∈ sphere (0 : ℂ) r, ‖h z‖ ≤ 1 := fun z hz =>
      hb z (hsub (sphere_subset_closedBall hz))
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr0 hdc hC
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hrn : 0 < r ^ n := pow_pos hr0 n
    rw [mul_one, le_div_iff₀ hrn] at hc
    unfold tcoeff
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n h 0‖ * r ^ n
        = (n.factorial : ℝ)⁻¹ * (‖iteratedDeriv n h 0‖ * r ^ n) := by ring
      _ ≤ (n.factorial : ℝ)⁻¹ * n.factorial := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 1 := inv_mul_cancel₀ hf.ne'
  have ht : Tendsto (fun r : ℝ => ‖tcoeff n h‖ * r ^ n) (𝓝[<] 1) (𝓝 (‖tcoeff n h‖ * 1 ^ n)) :=
    ((continuous_const.mul (continuous_pow n)).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, mul_one] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact key r hr.1 hr.2

lemma norm_val_le_one (f : Self) {z : ℂ} (hz : z ∈ D) : ‖f.val z‖ ≤ 1 :=
  (mem_ball_zero_iff.1 (mapsTo f hz)).le

/-- Uniform Cauchy bound on the coefficients. -/
lemma norm_coeff_le_one (f : Self) (n : ℕ) : ‖coeff n f‖ ≤ 1 :=
  norm_tcoeff_le_one f.2.1 (fun _ hz => norm_val_le_one f hz) n

lemma analyticAt_zero (f : Self) : AnalyticAt ℂ f.val 0 := analyticOnNhd f 0 zero_mem_D

/-! ### Agreement modulo `z ^ m` -/

/-- `A = B + z ^ m * R` near `0` with `R` analytic at `0`. -/
def ModPow (m : ℕ) (A B : ℂ → ℂ) : Prop :=
  ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), A z = B z + z ^ m * R z

lemma iteratedDeriv_eq_of_modPow {m : ℕ} {A B : ℂ → ℂ} (hA : AnalyticAt ℂ A 0)
    (hB : AnalyticAt ℂ B 0) (h : ModPow m A B) {i : ℕ} (hi : i < m) :
    iteratedDeriv i A 0 = iteratedDeriv i B 0 := by
  obtain ⟨R, hR, hev⟩ := h
  have hsub : AnalyticAt ℂ (fun z => A z - B z) 0 := hA.fun_sub hB
  have hord : (m : ℕ∞) ≤ analyticOrderAt (fun z => A z - B z) 0 := by
    rw [natCast_le_analyticOrderAt hsub]
    refine ⟨R, hR, ?_⟩
    filter_upwards [hev] with z hz
    show A z - B z = (z - 0) ^ m • R z
    rw [hz, sub_zero, smul_eq_mul]
    ring
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsub] at hord
  have h0 := hord i hi
  rw [iteratedDeriv_fun_sub hA.contDiffAt hB.contDiffAt] at h0
  exact sub_eq_zero.1 h0

lemma tcoeff_eq_of_modPow {m : ℕ} {A B : ℂ → ℂ} (hA : AnalyticAt ℂ A 0)
    (hB : AnalyticAt ℂ B 0) (h : ModPow m A B) {i : ℕ} (hi : i < m) :
    tcoeff i A = tcoeff i B :=
  congrArg (fun x => (i.factorial : ℂ)⁻¹ * x) (iteratedDeriv_eq_of_modPow hA hB h hi)

/-- Taylor's formula: `A` agrees with its Taylor polynomial of degree `< m` modulo `z ^ m`. -/
lemma modPow_taylor {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (m : ℕ) :
    ModPow m A (fun z => ∑ i ∈ Finset.range m, tcoeff i A * z ^ i) := by
  obtain ⟨F, hF, hev⟩ := hA.exists_eq_sum_add_pow_mul m
  refine ⟨F, hF, Eventually.of_forall fun z => ?_⟩
  rw [hev z]
  simp only [smul_eq_mul, tcoeff]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A function analytic at `0` and vanishing there is `z` times an analytic function. -/
lemma exists_eq_mul_of_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ z, g z = z * G z := by
  obtain ⟨G, hG, hgG⟩ := hg.exists_eq_sum_add_pow_mul 1
  refine ⟨G, hG, fun z => ?_⟩
  rw [hgG z, Finset.sum_range_one, iteratedDeriv_zero, hg0, smul_zero, zero_add, pow_one,
    smul_eq_mul]

/-- Substitution of `g` (analytic, `g 0 = 0`) preserves agreement modulo `z ^ m`. -/
lemma modPow_comp {m : ℕ} {A B g : ℂ → ℂ} (h : ModPow m A B) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) : ModPow m (A ∘ g) (B ∘ g) := by
  obtain ⟨R, hR, hev⟩ := h
  obtain ⟨G, hG, hgz⟩ := exists_eq_mul_of_zero hg hg0
  have hRg : AnalyticAt ℂ (R ∘ g) 0 := by
    refine AnalyticAt.comp ?_ hg
    rw [hg0]
    exact hR
  refine ⟨fun z => G z ^ m * (R ∘ g) z, (hG.pow m).mul hRg, ?_⟩
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by
    have := hg.continuousAt.tendsto
    rwa [hg0] at this
  filter_upwards [ht.eventually hev] with z hz
  have hz' : A (g z) = B (g z) + g z ^ m * R (g z) := hz
  show A (g z) = B (g z) + z ^ m * (G z ^ m * R (g z))
  have e : g z ^ m = z ^ m * G z ^ m := by rw [hgz z, mul_pow]
  rw [hz', e]
  ring

/-- Linearity of `tcoeff` on finite combinations. -/
lemma tcoeff_sum {N n : ℕ} (c : ℕ → ℂ) (P : ℕ → ℂ → ℂ) (hP : ∀ j, AnalyticAt ℂ (P j) 0) :
    tcoeff n (fun z => ∑ j ∈ Finset.range N, c j * P j z) =
      ∑ j ∈ Finset.range N, c j * tcoeff n (P j) := by
  unfold tcoeff
  rw [iteratedDeriv_fun_sum (f := fun j z => c j * P j z)
      (fun j _ => (analyticAt_const.mul (hP j)).contDiffAt),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul (c j) (hP j).contDiffAt]
  ring

lemma tcoeff_monomial (c : ℂ) (i k : ℕ) :
    tcoeff i (fun z => c * z ^ k) = if i = k then c else 0 := by
  unfold tcoeff
  rw [iteratedDeriv_const_mul (f := fun z : ℂ => z ^ k) c (contDiff_id.pow k).contDiffAt,
    iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    have : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp
  · simp

/-! ### The substitution matrices -/

/-- Entry `(k, n)` of the substitution matrix of `f`: the `n`-th coefficient of `f ^ k`. -/
def powCoeff (f : Self) (k n : ℕ) : ℂ := tcoeff n (fun z => f.val z ^ k)

lemma powCoeff_one (f : Self) (n : ℕ) : powCoeff f 1 n = coeff n f := by
  unfold powCoeff
  rw [coeff_eq_tcoeff]
  congr 1
  funext z
  exact pow_one _

lemma norm_powCoeff_le_one (f : Self) (k n : ℕ) : ‖powCoeff f k n‖ ≤ 1 :=
  norm_tcoeff_le_one (f.2.1.pow k) (fun z hz => by
    show ‖f.val z ^ k‖ ≤ 1
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_val_le_one f hz)) n

lemma measurable_iteratedDeriv_zero (n : ℕ) :
    Measurable fun f : Self => iteratedDeriv n f.val 0 :=
  (measurable_iteratedDeriv n).comp (f := fun f : Self => ((⟨0, zero_mem_D⟩ : D), f))
    (measurable_const.prodMk measurable_id)

lemma measurable_iteratedDeriv_pow (k n : ℕ) :
    Measurable fun f : Self => iteratedDeriv n (fun z => f.val z ^ k) 0 := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero]
    exact measurable_const
  | succ k ih =>
    have e : ∀ f : Self, iteratedDeriv n (fun z => f.val z ^ (k + 1)) 0 =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
          iteratedDeriv i (fun z => f.val z ^ k) 0 * iteratedDeriv (n - i) f.val 0 := by
      intro f
      have ha := analyticAt_zero f
      rw [show (fun z => f.val z ^ (k + 1)) = (fun z => f.val z ^ k) * f.val from
        funext fun z => pow_succ _ _]
      exact iteratedDeriv_mul (ha.pow k).contDiffAt ha.contDiffAt
    simp only [e]
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_const.mul (ih i)).mul (measurable_iteratedDeriv_zero (n - i))

lemma measurable_powCoeff (k n : ℕ) : Measurable fun f : Self => powCoeff f k n := by
  show Measurable fun f : Self =>
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z => f.val z ^ k) 0
  exact (measurable_iteratedDeriv_pow k n).const_mul _

/-- `f ^ k = f'(0)^k z^k + z^(k+1) S`. -/
lemma pow_split (f : Self) (k : ℕ) : ∃ S : ℂ → ℂ, AnalyticAt ℂ S 0 ∧
    ∀ z, f.val z ^ k = deriv f.val 0 ^ k * z ^ k + z ^ (k + 1) * S z := by
  have hf0 : f.val 0 = 0 := f.2.2.2.1
  obtain ⟨F, hF, hf2⟩ := (analyticAt_zero f).exists_eq_sum_add_pow_mul 2
  have hf1 : ∀ z, f.val z = z * (deriv f.val 0 + z * F z) := by
    intro z
    rw [hf2 z, Finset.sum_range_succ, Finset.sum_range_one, iteratedDeriv_zero,
      iteratedDeriv_one, hf0]
    simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
      pow_zero, pow_one]
    ring
  have hH : AnalyticAt ℂ (fun z => (deriv f.val 0 + z * F z) ^ k) 0 :=
    (analyticAt_const.add (analyticAt_id.mul hF)).pow k
  obtain ⟨S, hS, hH1⟩ := hH.exists_eq_sum_add_pow_mul 1
  refine ⟨S, hS, fun z => ?_⟩
  have e := hH1 z
  rw [Finset.sum_range_one, iteratedDeriv_zero] at e
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_mul, add_zero,
    pow_one, smul_eq_mul] at e
  rw [hf1 z, mul_pow]
  linear_combination z ^ k * e

/-- Triangularity with diagonal `f'(0)^k`. -/
lemma powCoeff_of_le (f : Self) {k n : ℕ} (hn : n ≤ k) :
    powCoeff f k n = if n = k then deriv f.val 0 ^ k else 0 := by
  obtain ⟨S, hS, hsplit⟩ := pow_split f k
  have hmod : ModPow (k + 1) (fun z => f.val z ^ k) (fun z => deriv f.val 0 ^ k * z ^ k) :=
    ⟨S, hS, Eventually.of_forall hsplit⟩
  have hA : AnalyticAt ℂ (fun z => f.val z ^ k) 0 := (analyticAt_zero f).pow k
  have hB : AnalyticAt ℂ (fun z => deriv f.val 0 ^ k * z ^ k) 0 :=
    analyticAt_const.mul (analyticAt_id.pow k)
  calc powCoeff f k n = tcoeff n (fun z => deriv f.val 0 ^ k * z ^ k) :=
        tcoeff_eq_of_modPow hA hB hmod (Nat.lt_succ_of_le hn)
    _ = _ := tcoeff_monomial _ _ _

lemma powCoeff_of_lt (f : Self) {k n : ℕ} (hn : n < k) : powCoeff f k n = 0 := by
  rw [powCoeff_of_le f hn.le, if_neg hn.ne]

lemma powCoeff_diag (f : Self) (k : ℕ) : powCoeff f k k = deriv f.val 0 ^ k := by
  rw [powCoeff_of_le f le_rfl, if_pos rfl]

/-- The diagonal is positive real: `f'(0) = a > 0`. -/
lemma powCoeff_diag_pos (f : Self) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ powCoeff f k k = ((a ^ k : ℝ) : ℂ) := by
  obtain ⟨-, -, -, a, ha, hfa, -⟩ := f.2
  refine ⟨a, ha, ?_⟩
  rw [powCoeff_diag, hfa, Complex.ofReal_pow]

/-- Composition rule `T_{f∘g} = T_f T_g` (rows indexed by powers): IG.tex 1158-1160. -/
theorem powCoeff_comp (f g : Self) (k n : ℕ) :
    powCoeff (comp f g) k n =
      ∑ j ∈ Finset.range (n + 1), powCoeff f k j * powCoeff g j n := by
  have hA : AnalyticAt ℂ (fun w => f.val w ^ k) 0 := (analyticAt_zero f).pow k
  have hg := analyticAt_zero g
  have hg0 : g.val 0 = 0 := g.2.2.2.1
  have hmod := modPow_comp (modPow_taylor hA (n + 1)) hg hg0
  have hP : ∀ x : ℂ, AnalyticAt ℂ
      (fun w => ∑ i ∈ Finset.range (n + 1), tcoeff i (fun w => f.val w ^ k) * w ^ i) x := by
    intro x
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact analyticAt_const.mul (analyticAt_id.pow i)
  have hAg : AnalyticAt ℂ ((fun w => f.val w ^ k) ∘ g.val) 0 := by
    refine AnalyticAt.comp ?_ hg
    rw [hg0]
    exact hA
  have hBg := (hP (g.val 0)).comp hg
  calc powCoeff (comp f g) k n = tcoeff n ((fun w => f.val w ^ k) ∘ g.val) := rfl
    _ = tcoeff n ((fun w => ∑ i ∈ Finset.range (n + 1),
          tcoeff i (fun w => f.val w ^ k) * w ^ i) ∘ g.val) :=
        tcoeff_eq_of_modPow hAg hBg hmod (Nat.lt_succ_self n)
    _ = ∑ j ∈ Finset.range (n + 1), tcoeff j (fun w => f.val w ^ k) *
          tcoeff n (fun z => g.val z ^ j) :=
        tcoeff_sum (fun j => tcoeff j (fun w => f.val w ^ k)) (fun j z => g.val z ^ j)
          (fun j => hg.pow j)
    _ = _ := rfl

/-! ### Mixed tensor matrices and their expectations -/

open scoped ComplexConjugate

/-- Entry of `U_f = T_f^{⊗a} ⊗ conj(T_f)^{⊗b}`: rows `(r, r')`, columns `(c, c')` (IG.tex 1161-1164). -/
def tensorEntry (f : Self) {a b : ℕ} (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) : ℂ :=
  (∏ i, powCoeff f (r i) (c i)) * ∏ i, conj (powCoeff f (r' i) (c' i))

/-- Intermediate indices `j ≤ c` (componentwise). -/
def cols {a : ℕ} (c : Fin a → ℕ) : Finset (Fin a → ℕ) :=
  Fintype.piFinset fun i => Finset.range (c i + 1)

/-- `U_{f∘g} = U_f U_g` entrywise (rows indexed by powers). -/
theorem tensorEntry_comp (f g : Self) {a b : ℕ} (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) :
    tensorEntry (comp f g) r c r' c' =
      ∑ j ∈ cols c, ∑ j' ∈ cols c', tensorEntry f r j r' j' * tensorEntry g j c j' c' := by
  unfold tensorEntry cols
  simp only [powCoeff_comp, map_sum, map_mul]
  rw [Finset.prod_univ_sum, Finset.prod_univ_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [Finset.prod_mul_distrib]
  ring

lemma norm_tensorEntry_le_one (f : Self) {a b : ℕ} (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) :
    ‖tensorEntry f r c r' c'‖ ≤ 1 := by
  unfold tensorEntry
  rw [norm_mul]
  have h1 : ‖∏ i, powCoeff f (r i) (c i)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => norm_powCoeff_le_one f _ _
  have h2 : ‖∏ i, conj (powCoeff f (r' i) (c' i))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [Complex.norm_conj]
      exact norm_powCoeff_le_one f _ _
  calc ‖∏ i, powCoeff f (r i) (c i)‖ * ‖∏ i, conj (powCoeff f (r' i) (c' i))‖ ≤ 1 * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma measurable_tensorEntry {a b : ℕ} (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) :
    Measurable fun f : Self => tensorEntry f r c r' c' := by
  show Measurable fun f : Self =>
    (∏ i, powCoeff f (r i) (c i)) * ∏ i, conj (powCoeff f (r' i) (c' i))
  refine Measurable.mul ?_ ?_
  · exact Finset.measurable_prod _ fun i _ => measurable_powCoeff (r i) (c i)
  · exact Finset.measurable_prod _ fun i _ =>
      Complex.continuous_conj.measurable.comp (measurable_powCoeff (r' i) (c' i))

lemma integrable_tensorEntry (μ : Measure Self) [IsFiniteMeasure μ] {a b : ℕ}
    (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) :
    Integrable (fun f => tensorEntry f r c r' c') μ :=
  Integrable.of_bound (measurable_tensorEntry r c r' c').aestronglyMeasurable 1
    (ae_of_all _ fun f => norm_tensorEntry_le_one f r c r' c')

/-- `E U_{F∘G} = (E U_F)(E U_G)` for independent `F ~ μ`, `G ~ ν` (IG.tex 1166-1168). -/
theorem integral_tensorEntry_comp (μ ν : Measure Self) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℕ} (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) :
    ∫ p, tensorEntry (comp p.1 p.2) r c r' c' ∂(μ.prod ν) =
      ∑ j ∈ cols c, ∑ j' ∈ cols c',
        (∫ f, tensorEntry f r j r' j' ∂μ) * ∫ g, tensorEntry g j c j' c' ∂ν := by
  have hI : ∀ (j : Fin a → ℕ) (j' : Fin b → ℕ), Integrable (fun p : Self × Self =>
      tensorEntry p.1 r j r' j' * tensorEntry p.2 j c j' c') (μ.prod ν) := fun j j' =>
    (integrable_tensorEntry μ r j r' j').mul_prod (integrable_tensorEntry ν j c j' c')
  simp only [tensorEntry_comp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      exact integral_prod_mul (fun f => tensorEntry f r j r' j') (fun g => tensorEntry g j c j' c')
    · exact fun j' _ => hI j j'
  · exact fun j _ => integrable_finsetSum _ fun j' _ => hI j j'

end IGBlueprint.Lib.N3_1
