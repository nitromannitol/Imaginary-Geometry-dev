import IGBlueprint.Lib.N2_2Brown

/-!
# Node 2.2, item 3: the exponential of a Brownian cell

For a Brownian motion `B` of `𝓔`, a time `r ≤ t`, and bounded variables `c`, `W` known at `r`,
`E[W exp(-i c (B_t - B_r))] = E[W exp(-c² (t - r) / 2)]` (`HasFreeze`, proved for Brownian motions
in `hasFreeze_of_isFilteredBrownianReal`): the increment is independent of the past and Gaussian,
so `c` is frozen. Products of the cells `exp(-i c (X_{t∧b} - X_{t∧a}) + c² (t∧b - t∧a) / 2)` are
then martingales in the multiplier form `E[Z Y_t] = E[Z Y_s]` for bounded `Z` known at `s`
(`mulMart_cellProd`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2Ito

open InteractingSLE InteractingSLE.WholeField

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem integral_gaussianReal_cexp (x : ℝ) (v : ℝ≥0) :
    ∫ z, Complex.exp (((-x * z : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 v) =
      Complex.exp (((-((v : ℝ) * x ^ 2 / 2)) : ℝ) : ℂ) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) (-x)
  rw [charFun_apply] at h
  have e : ∀ z : ℝ, (inner ℝ z (-x) : ℝ) = -x * z := fun z => by
    simp [RCLike.inner_apply, mul_comm]
  simp_rw [e] at h
  rw [h]
  congr 1
  push_cast
  ring

/-- The freezing identity for the increments of `X`. -/
def HasFreeze (𝓔 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ ⦃r t : ℝ≥0⦄, r ≤ t → ∀ ⦃c : Ω → ℝ⦄, StronglyMeasurable[𝓔 r] c → ∀ ⦃W : Ω → ℂ⦄,
    StronglyMeasurable[𝓔 r] W → ∀ C : ℝ, (∀ ω, ‖W ω‖ ≤ C) →
    ∫ ω, W ω * Complex.exp (((-c ω * (X t ω - X r ω) : ℝ) : ℂ) * Complex.I) ∂P =
      ∫ ω, W ω * Complex.exp (((-(((t : ℝ) - r) * c ω ^ 2 / 2)) : ℝ) : ℂ) ∂P

theorem norm_cexp_ofReal_mul_I (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-- **Brownian increments freeze bounded multipliers known at the left end.** -/
theorem hasFreeze_of_isFilteredBrownianReal [IsProbabilityMeasure P] {𝓔 : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal 𝓔 B P) : HasFreeze 𝓔 P B := by
  intro r t hrt c hc W hW C hWC
  set Y : Ω → ℝ × ℂ := fun ω => (c ω, W ω) with hYdef
  set Δ : Ω → ℝ := fun ω => B t ω - B r ω with hΔdef
  have hY : Measurable[𝓔 r] Y := hc.measurable.prodMk hW.measurable
  have hYm : Measurable Y := hY.mono (𝓔.le r) le_rfl
  have hBm : ∀ u, Measurable (B u) := fun u => (hB.2.1 u).mono (𝓔.le u) le_rfl
  have hΔm : Measurable Δ := (hBm t).sub (hBm r)
  have hind : IndepFun Y Δ P :=
    Indep.symm (indep_of_indep_of_le_right (hB.2.2 r t hrt) hY.comap_le)
  have hjoint : P.map (fun ω => (Y ω, Δ ω)) = (P.map Y).prod (P.map Δ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hΔm.aemeasurable).mp hind
  have hlaw : HasLaw Δ (gaussianReal 0 (nndist (t : ℝ) (r : ℝ))) P := hB.1.hasLaw_sub t r
  set F : (ℝ × ℂ) × ℝ → ℂ := fun p => p.1.2 * Complex.exp (((-p.1.1 * p.2 : ℝ) : ℂ) * Complex.I)
    with hFdef
  have hF : Measurable F := by
    refine (measurable_fst.snd).mul ?_
    refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).mul_const _)
    exact (measurable_fst.fst.neg).mul measurable_snd
  have hYΔ : AEMeasurable (fun ω => (Y ω, Δ ω)) P := (hYm.prodMk hΔm).aemeasurable
  have hFint : Integrable (fun ω => F (Y ω, Δ ω)) P := by
    refine Integrable.of_bound (C := C) (hF.comp (hYm.prodMk hΔm)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [hFdef, hYdef, norm_mul, norm_cexp_ofReal_mul_I, mul_one]
    exact hWC ω
  have hFprod : Integrable F ((P.map Y).prod (P.map Δ)) := by
    rw [← hjoint, integrable_map_measure hF.aestronglyMeasurable hYΔ]
    exact hFint
  have hv : ((nndist (t : ℝ) (r : ℝ) : ℝ≥0) : ℝ) = (t : ℝ) - r := by
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hrt))]
  have hinner : ∀ y : ℝ × ℂ, ∫ z, F (y, z) ∂(P.map Δ) =
      y.2 * Complex.exp (((-(((t : ℝ) - r) * y.1 ^ 2 / 2)) : ℝ) : ℂ) := by
    intro y
    rw [hlaw.map_eq]
    simp only [hFdef]
    rw [integral_const_mul, integral_gaussianReal_cexp, hv]
  set Gf : ℝ × ℂ → ℂ := fun y => y.2 * Complex.exp (((-(((t : ℝ) - r) * y.1 ^ 2 / 2)) : ℝ) : ℂ)
    with hGdef
  have hGm : Measurable Gf := by
    refine measurable_snd.mul ?_
    refine Complex.measurable_exp.comp (Complex.measurable_ofReal.comp ?_)
    exact ((measurable_const.mul (measurable_fst.pow_const 2)).div_const 2).neg
  have e1 : (fun ω => W ω * Complex.exp (((-c ω * (B t ω - B r ω) : ℝ) : ℂ) * Complex.I)) =
      fun ω => F (Y ω, Δ ω) := rfl
  have e2 : (fun ω => W ω * Complex.exp (((-(((t : ℝ) - r) * c ω ^ 2 / 2)) : ℝ) : ℂ)) =
      fun ω => Gf (Y ω) := rfl
  rw [e1, e2, ← integral_map hYΔ hF.aestronglyMeasurable, hjoint, integral_prod F hFprod,
    ← integral_map hYm.aemeasurable hGm.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall hinner)

/-- The freezing identity passes to a process with almost surely the same values. -/
theorem HasFreeze.congr {𝓔 : Filtration ℝ≥0 mΩ} {X X' : ℝ≥0 → Ω → ℝ} (hX : HasFreeze 𝓔 P X)
    (h : ∀ t, X' t =ᵐ[P] X t) : HasFreeze 𝓔 P X' := by
  intro r t hrt c hc W hW C hWC
  rw [← hX hrt hc hW C hWC]
  refine integral_congr_ae ?_
  filter_upwards [h t, h r] with ω h1 h2
  rw [h1, h2]

theorem hasFreeze_noiseOn [IsProbabilityMeasure P] {𝓔 : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal 𝓔 B P) {G : Set Ω} (hG0 : P Gᶜ = 0) :
    HasFreeze 𝓔 P (noiseOn B G) := by
  refine (hasFreeze_of_isFilteredBrownianReal hB).congr fun t => ?_
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hG0
  filter_upwards [hGae] with ω hω
  simp only [noiseOn, hω, ite_true]

/-! ### Cells -/

/-- The time `t` clamped to `[a, b]`. -/
def clampT (a b t : ℝ≥0) : ℝ≥0 := max a (min b t)

theorem clampT_of_le_left {a b t : ℝ≥0} (hab : a ≤ b) (h : t ≤ a) : clampT a b t = a := by
  simp [clampT, min_eq_right (h.trans hab), h]

theorem clampT_of_ge_right {a b t : ℝ≥0} (hab : a ≤ b) (h : b ≤ t) : clampT a b t = b := by
  simp [clampT, min_eq_left h, hab]

theorem clampT_mono (a b : ℝ≥0) {s t : ℝ≥0} (h : s ≤ t) : clampT a b s ≤ clampT a b t :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem le_clampT (a b t : ℝ≥0) : a ≤ clampT a b t := le_max_left _ _

theorem clampT_le {a b : ℝ≥0} (hab : a ≤ b) (t : ℝ≥0) : clampT a b t ≤ b :=
  max_le hab (min_le_left _ _)

theorem clampT_le_self_of_le {a b t : ℝ≥0} (h : a ≤ t) : clampT a b t ≤ t :=
  max_le h (min_le_right _ _)

/-- The exponential cell over `[a, b]` with coefficient `c`. -/
def cellC (X : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (c : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (((-c ω * (X (clampT a b t) ω - X a ω) : ℝ) : ℂ) * Complex.I) *
    Complex.exp (((c ω ^ 2 * (((clampT a b t : ℝ≥0) : ℝ) - a) / 2) : ℝ) : ℂ)

theorem norm_cellC (X : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (c : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖cellC X a b c t ω‖ = Real.exp (c ω ^ 2 * (((clampT a b t : ℝ≥0) : ℝ) - a) / 2) := by
  rw [cellC, norm_mul, norm_cexp_ofReal_mul_I, one_mul, Complex.norm_exp_ofReal]

theorem cellC_of_le_left (X : ℝ≥0 → Ω → ℝ) {a b : ℝ≥0} (hab : a ≤ b) (c : Ω → ℝ) {t : ℝ≥0}
    (h : t ≤ a) (ω : Ω) : cellC X a b c t ω = 1 := by
  simp [cellC, clampT_of_le_left hab h]

theorem cellC_of_ge_right (X : ℝ≥0 → Ω → ℝ) {a b : ℝ≥0} (hab : a ≤ b) (c : Ω → ℝ) {t : ℝ≥0}
    (h : b ≤ t) (ω : Ω) : cellC X a b c t ω = cellC X a b c b ω := by
  simp only [cellC, clampT_of_ge_right hab h, clampT_of_ge_right hab le_rfl]

theorem norm_cellC_le (X : ℝ≥0 → Ω → ℝ) {a b : ℝ≥0} (hab : a ≤ b) {c : Ω → ℝ} {K : ℝ}
    (hc : ∀ ω, |c ω| ≤ K) (t : ℝ≥0) (ω : Ω) :
    ‖cellC X a b c t ω‖ ≤ Real.exp (K ^ 2 * ((b : ℝ) - a) / 2) := by
  rw [norm_cellC]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ two_pos.le)
  have h1 : (0 : ℝ) ≤ ((clampT a b t : ℝ≥0) : ℝ) - a := sub_nonneg.2 (by exact_mod_cast le_clampT a b t)
  have h2 : ((clampT a b t : ℝ≥0) : ℝ) - a ≤ (b : ℝ) - a := by
    have := clampT_le hab t; push_cast; linarith [(show ((clampT a b t : ℝ≥0) : ℝ) ≤ b by exact_mod_cast this)]
  have h3 : c ω ^ 2 ≤ K ^ 2 := by
    have := hc ω; nlinarith [abs_nonneg (c ω), sq_abs (c ω)]
  exact mul_le_mul h3 h2 h1 (sq_nonneg K)

/-- Adaptedness of the cell. -/
theorem stronglyMeasurable_cellC {𝓔 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hXa : ∀ u, StronglyMeasurable[𝓔 u] (X u)) {a b : ℝ≥0} (hab : a ≤ b) {c : Ω → ℝ}
    (hc : StronglyMeasurable[𝓔 a] c) (u : ℝ≥0) : StronglyMeasurable[𝓔 u] (cellC X a b c u) := by
  rcases le_total u a with hua | hau
  · rw [funext fun ω => cellC_of_le_left X hab c hua ω]; exact stronglyMeasurable_const
  · have hcu : StronglyMeasurable[𝓔 u] c := hc.mono (𝓔.mono hau)
    have h1 : StronglyMeasurable[𝓔 u] (X (clampT a b u)) :=
      (hXa _).mono (𝓔.mono (clampT_le_self_of_le hau))
    have h2 : StronglyMeasurable[𝓔 u] (X a) := (hXa a).mono (𝓔.mono hau)
    have hr1 : Measurable[𝓔 u] fun ω => -c ω * (X (clampT a b u) ω - X a ω) :=
      (hcu.measurable.neg.mul (h1.measurable.sub h2.measurable))
    have hr2 : Measurable[𝓔 u] fun ω => c ω ^ 2 * (((clampT a b u : ℝ≥0) : ℝ) - a) / 2 :=
      ((hcu.measurable.pow_const 2).mul_const _).div_const 2
    have hm : Measurable[𝓔 u] fun ω => cellC X a b c u ω :=
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hr1).mul_const _)).mul
        (Complex.measurable_exp.comp (Complex.measurable_ofReal.comp hr2))
    exact hm.stronglyMeasurable

/-- The martingale property tested against bounded multipliers known at the earlier time. -/
def MulMart (𝓔 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℂ) : Prop :=
  ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃Z : Ω → ℂ⦄, StronglyMeasurable[𝓔 s] Z → ∀ C : ℝ,
    (∀ ω, ‖Z ω‖ ≤ C) → ∫ ω, Z ω * Y t ω ∂P = ∫ ω, Z ω * Y s ω ∂P

/-- **One cell is a martingale.** -/
theorem mulMart_cellC {𝓔 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : HasFreeze 𝓔 P X)
    (hXa : ∀ u, StronglyMeasurable[𝓔 u] (X u)) {a b : ℝ≥0} (hab : a ≤ b) {c : Ω → ℝ}
    (hc : StronglyMeasurable[𝓔 a] c) {K : ℝ} (hK : ∀ ω, |c ω| ≤ K) :
    MulMart 𝓔 P (cellC X a b c) := by
  intro s t hst Z hZ C hZC
  rcases le_or_gt s b with hsb | hbs
  · set r := clampT a b s with hr
    set t' := clampT a b t with ht'
    have hrt : r ≤ t' := clampT_mono a b hst
    have hsr : s ≤ r := le_max_of_le_right (le_min hsb le_rfl)
    have hcr : StronglyMeasurable[𝓔 r] c := hc.mono (𝓔.mono (le_clampT a b s))
    set W : Ω → ℂ := fun ω => Z ω * cellC X a b c s ω *
      Complex.exp (((c ω ^ 2 * ((t' : ℝ) - r) / 2) : ℝ) : ℂ) with hW
    have hWm : StronglyMeasurable[𝓔 r] W := by
      have h1 : StronglyMeasurable[𝓔 r] (cellC X a b c s) := by
        rcases le_total s a with hsa | has
        · rw [funext fun ω => cellC_of_le_left X hab c hsa ω]; exact stronglyMeasurable_const
        · have : r = s := by rw [hr, clampT]; simp [has, hsb]
          rw [this]; exact stronglyMeasurable_cellC hXa hab hc s
      have h2 : Measurable[𝓔 r] fun ω => c ω ^ 2 * ((t' : ℝ) - r) / 2 :=
        ((hcr.measurable.pow_const 2).mul_const _).div_const 2
      exact ((hZ.mono (𝓔.mono hsr)).mul h1).mul
        (Complex.measurable_exp.comp (Complex.measurable_ofReal.comp h2)).stronglyMeasurable
    have hWC : ∀ ω, ‖W ω‖ ≤ C * Real.exp (K ^ 2 * ((b : ℝ) - a) / 2) *
        Real.exp (K ^ 2 * ((b : ℝ) - a) / 2) := by
      intro ω
      rw [hW, norm_mul, norm_mul, Complex.norm_exp_ofReal]
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hZC ω)
      refine mul_le_mul (mul_le_mul (hZC ω) (norm_cellC_le X hab hK s ω) (norm_nonneg _) hC0)
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      refine div_le_div_of_nonneg_right ?_ two_pos.le
      have h1 : (0 : ℝ) ≤ (t' : ℝ) - r := sub_nonneg.2 (by exact_mod_cast hrt)
      have h2 : (t' : ℝ) - r ≤ (b : ℝ) - a := by
        have e1 : (t' : ℝ) ≤ b := by exact_mod_cast clampT_le hab t
        have e2 : (a : ℝ) ≤ r := by exact_mod_cast le_clampT a b s
        linarith
      have h3 : c ω ^ 2 ≤ K ^ 2 := by
        have := hK ω; nlinarith [abs_nonneg (c ω), sq_abs (c ω)]
      exact mul_le_mul h3 h2 h1 (sq_nonneg K)
    have hfr := hX hrt hcr hWm _ hWC
    have e1 : ∀ ω, Z ω * cellC X a b c t ω = W ω *
        Complex.exp (((-c ω * (X t' ω - X r ω) : ℝ) : ℂ) * Complex.I) := by
      intro ω
      simp only [hW, cellC]
      rw [← ht', ← hr]
      have : ∀ x y : ℂ, Complex.exp x * Complex.exp y = Complex.exp (x + y) := fun x y =>
        (Complex.exp_add x y).symm
      simp only [mul_assoc, this]
      congr 2
      push_cast
      ring
    have e2 : ∀ ω, W ω * Complex.exp (((-(((t' : ℝ) - r) * c ω ^ 2 / 2)) : ℝ) : ℂ) =
        Z ω * cellC X a b c s ω := by
      intro ω
      simp only [hW, mul_assoc, ← Complex.exp_add]
      have : ((c ω ^ 2 * ((t' : ℝ) - r) / 2 : ℝ) : ℂ) + ((-(((t' : ℝ) - r) * c ω ^ 2 / 2)) : ℝ) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero, mul_one]
    simp_rw [e1, hfr, e2]
  · have hbt : b ≤ t := hbs.le.trans hst
    congr 1 with ω
    rw [cellC_of_ge_right X hab c hbt, cellC_of_ge_right X hab c hbs.le]

/-! ### Products of cells -/

/-- The product of the first `N` cells on the times `T`. -/
def cellProd (X : ℝ≥0 → Ω → ℝ) (T : ℕ → ℝ≥0) (c : ℕ → Ω → ℝ) (N : ℕ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  ∏ i ∈ Finset.range N, cellC X (T i) (T (i + 1)) (c i) t ω

variable {X : ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0} {c : ℕ → Ω → ℝ}

theorem cellProd_zero (t : ℝ≥0) (ω : Ω) : cellProd X T c 0 t ω = 1 := by simp [cellProd]

theorem cellProd_succ (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    cellProd X T c (N + 1) t ω = cellProd X T c N t ω * cellC X (T N) (T (N + 1)) (c N) t ω :=
  Finset.prod_range_succ _ _

theorem cellProd_frozen (hT : Monotone T) (N : ℕ) {t : ℝ≥0} (ht : T N ≤ t) (ω : Ω) :
    cellProd X T c N t ω = cellProd X T c N (T N) ω := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : T (i + 1) ≤ T N := hT (Finset.mem_range.1 hi)
  rw [cellC_of_ge_right X (hT (Nat.le_succ i)) _ (hi'.trans ht),
    cellC_of_ge_right X (hT (Nat.le_succ i)) _ hi']

theorem stronglyMeasurable_cellProd {𝓔 : Filtration ℝ≥0 mΩ}
    (hXa : ∀ u, StronglyMeasurable[𝓔 u] (X u)) (hT : Monotone T)
    (hc : ∀ i, StronglyMeasurable[𝓔 (T i)] (c i)) (N : ℕ) (u : ℝ≥0) :
    StronglyMeasurable[𝓔 u] (cellProd X T c N u) := by
  induction N with
  | zero =>
    rw [funext fun ω => cellProd_zero (X := X) (T := T) (c := c) u ω]
    exact stronglyMeasurable_const
  | succ N ih =>
    rw [funext fun ω => cellProd_succ (X := X) (T := T) (c := c) N u ω]
    exact ih.mul (stronglyMeasurable_cellC hXa (hT (Nat.le_succ N)) (hc N) u)

theorem norm_cellProd_le (hT : Monotone T) {K : ℝ} (hK : ∀ i ω, |c i ω| ≤ K) (N : ℕ) (t : ℝ≥0)
    (ω : Ω) : ‖cellProd X T c N t ω‖ ≤
      ∏ i ∈ Finset.range N, Real.exp (K ^ 2 * ((T (i + 1) : ℝ) - T i) / 2) := by
  rw [cellProd, norm_prod]
  exact Finset.prod_le_prod₀ (h0 := fun i _ => norm_nonneg _)
    (h1 := fun i _ => norm_cellC_le X (hT (Nat.le_succ i)) (hK i) t ω)

/-- **Products of cells are martingales.** -/
theorem mulMart_cellProd {𝓔 : Filtration ℝ≥0 mΩ} (hX : HasFreeze 𝓔 P X)
    (hXa : ∀ u, StronglyMeasurable[𝓔 u] (X u)) (hT : Monotone T)
    (hc : ∀ i, StronglyMeasurable[𝓔 (T i)] (c i)) {K : ℝ} (hK : ∀ i ω, |c i ω| ≤ K) (N : ℕ) :
    MulMart 𝓔 P (cellProd X T c N) := by
  induction N with
  | zero =>
    intro s t _ Z _ _ _
    simp [cellProd_zero]
  | succ N ih =>
    intro s t hst Z hZ C hZC
    set p := T N with hp
    have hpq : T N ≤ T (N + 1) := hT (Nat.le_succ N)
    have hcell := mulMart_cellC (P := P) hX hXa hpq (hc N) (hK N)
    set bd := ∏ i ∈ Finset.range N, Real.exp (K ^ 2 * ((T (i + 1) : ℝ) - T i) / 2) with hbd
    have hYb : ∀ u ω, ‖cellProd X T c N u ω‖ ≤ bd := fun u ω => norm_cellProd_le hT hK N u ω
    have hC0 : ∀ ω, 0 ≤ C := fun ω => (norm_nonneg _).trans (hZC ω)
    simp_rw [cellProd_succ]
    rcases le_total p s with hps | hsp
    · -- (I) the earlier cells are frozen
      have e : ∀ u, s ≤ u → ∀ ω, Z ω * (cellProd X T c N u ω * cellC X (T N) (T (N + 1)) (c N) u ω) =
          (Z ω * cellProd X T c N p ω) * cellC X (T N) (T (N + 1)) (c N) u ω := fun u hu ω => by
        rw [cellProd_frozen hT N (hps.trans hu) ω]; ring
      simp_rw [e t hst, e s le_rfl]
      refine hcell hst (hZ.mul ((stronglyMeasurable_cellProd hXa hT hc N p).mono (𝓔.mono hps)))
        (C * bd) fun ω => ?_
      rw [norm_mul]
      exact mul_le_mul (hZC ω) (hYb p ω) (norm_nonneg _) (hC0 ω)
    · rcases le_total t p with htp | hpt
      · -- (II) the new cell is still `1`
        have e : ∀ u, u ≤ p → ∀ ω, Z ω * (cellProd X T c N u ω * cellC X (T N) (T (N + 1)) (c N) u ω) =
            Z ω * cellProd X T c N u ω := fun u hu ω => by
          rw [cellC_of_le_left X hpq _ hu, mul_one]
        simp_rw [e t htp, e s hsp]
        exact ih hst hZ C hZC
      · -- (III) through the time `p`
        have e1 : ∀ ω, Z ω * (cellProd X T c N t ω * cellC X (T N) (T (N + 1)) (c N) t ω) =
            (Z ω * cellProd X T c N p ω) * cellC X (T N) (T (N + 1)) (c N) t ω := fun ω => by
          rw [cellProd_frozen hT N hpt ω]; ring
        have e2 : ∀ ω, Z ω * (cellProd X T c N s ω * cellC X (T N) (T (N + 1)) (c N) s ω) =
            Z ω * cellProd X T c N s ω := fun ω => by
          rw [cellC_of_le_left X hpq _ hsp, mul_one]
        have e3 : ∀ ω, (Z ω * cellProd X T c N p ω) * cellC X (T N) (T (N + 1)) (c N) p ω =
            Z ω * cellProd X T c N p ω := fun ω => by
          rw [cellC_of_le_left X hpq _ le_rfl, mul_one]
        simp_rw [e1, e2]
        have hZ' : StronglyMeasurable[𝓔 p] fun ω => Z ω * cellProd X T c N p ω :=
          (hZ.mono (𝓔.mono hsp)).mul (stronglyMeasurable_cellProd hXa hT hc N p)
        have h3 := hcell hpt hZ' (C * bd) fun ω => by
          rw [norm_mul]; exact mul_le_mul (hZC ω) (hYb p ω) (norm_nonneg _) (hC0 ω)
        rw [h3]
        simp_rw [e3]
        exact ih hsp hZ C hZC

end IGBlueprint.Lib.N2_2Ito
