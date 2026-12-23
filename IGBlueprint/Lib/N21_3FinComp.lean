import IGBlueprint.Lib.N21_3FinPhase

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped Real

/-! # Node 21.3: the conditional means of two prescriptions pair equally with the phases

`Adm u Z`: the function `Z` of the ray is a product of phase characters at times at most `u`.
`mean_eq`: `∫ Z m_T` is the same for the two prescriptions. The difference is transported back to
`-∞` by the bracket identity, where the means vanish. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

/-- Products of phase characters at times at most `u`. -/
inductive Adm (p : Seed) : ℝ → (PlaneRay → ℂ) → Prop
  | one (u : ℝ) : Adm p u fun _ => 1
  | step {s u : ℝ} {Z : PlaneRay → ℂ} (h : Adm p s Z) (hsu : s ≤ u) (j : ℤ) :
      Adm p u fun e => Z e * ep p j s e

variable {p : Seed}

theorem Adm.norm {u : ℝ} {Z : PlaneRay → ℂ} (h : Adm p u Z) (e : PlaneRay) : ‖Z e‖ = 1 := by
  induction h with
  | one u => simp
  | step h hsu j ih => rw [norm_mul, norm_ep, ih, mul_one]

theorem Adm.aesm {K : Measure (PlanePair p)} (hK : PlanePrescription p K) {u : ℝ}
    {Z : PlaneRay → ℂ} (h : Adm p u Z) :
    AEStronglyMeasurable[recFilt K p.ρ u] (fun x : PlanePair p => Z x.1) K := by
  induction h with
  | one u => exact aestronglyMeasurable_const
  | step h hsu j ih =>
    have h1 := ih.mul (aesm_ep hK j _)
    exact h1.mono ((recFilt K p.ρ).mono hsu)

theorem Adm.mono {s u : ℝ} {Z : PlaneRay → ℂ} (h : Adm p s Z) (hsu : s ≤ u) : Adm p u Z := by
  cases h with
  | one u => exact .one _
  | step h hsv j => exact .step h (hsv.trans hsu) j

theorem Adm.sh (hp : p.good) {J J' : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    (hJ' : PlanePrescription p J') {u : ℝ} {Z : PlaneRay → ℂ} (h : Adm p u Z) : Sh J J' Z := by
  induction h with
  | one u => exact Sh.const 1
  | step h hsu j ih => exact ih.mul (Sh.ep hp hJ hJ' j _)

/-- The conditional mean is a function of the past. -/
theorem aesm_mean {K : Measure (PlanePair p)} {T ρ : ℝ} {φ ψ : PlaneTest}
    {n : ℝ → PlanePair p → ℝ} (hn : JointData p K T ρ φ ψ n) :
    AEStronglyMeasurable[recFilt K p.ρ T] (fun x => (n T x : ℂ)) K := by
  have h := aesm_WR hn (ω := 0) ⟨0, by simp⟩ (le_refl T)
  refine (h.const_mul (-I)).congr (.of_forall fun x => ?_)
  unfold brW brR charGaussian
  simp only [zero_mul, Complex.ofReal_zero, sub_zero, zero_pow two_ne_zero, mul_zero, zero_div,
    Complex.exp_zero, one_mul]
  rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

section Two

variable (hp : p.good) {J J' : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  (hJ' : PlanePrescription p J') {T ρ : ℝ} (hρ : 0 < ρ) {φ ψ : PlaneTest}
  (hφ0 : mass φ = 0) (hφ : OffZero ρ φ) (hψ : IsCenter p T ψ) (hψρ : OffZero ρ ψ)
  {m m' : ℝ → PlanePair p → ℝ} (hm : JointData p J T ρ φ ψ m) (hm' : JointData p J' T ρ φ ψ m')

/-- The difference of the pairings. -/
def dif (J J' : Measure (PlanePair p)) (m m' : ℝ → PlanePair p → ℝ) (u : ℝ) (Z : PlaneRay → ℂ) : ℂ :=
  (∫ x, (m u x : ℂ) * Z x.1 ∂J) - ∫ x, (m' u x : ℂ) * Z x.1 ∂J'

include hp hρ hφ0 hφ hψ hψρ

theorem split_int {K : Measure (PlanePair p)} (hK : PlanePrescription p K)
    {n : ℝ → PlanePair p → ℝ} (hn : JointData p K T ρ φ ψ n) {u : ℝ} (hu : u ≤ T) (ω : ℝ)
    {Z : PlanePair p → ℂ} (hZ : AEStronglyMeasurable Z K) (hB : ∀ x, ‖Z x‖ = 1) :
    ∫ x, Z x * brR p n φ ψ ω u x ∂K =
      I * (∫ x, (n u x : ℂ) * Z x ∂K) - ω * ∫ x, Z x * (hq x.1 u φ ψ : ℂ) ∂K := by
  obtain ⟨i1, i2⟩ := integrable_parts hp hK hρ hφ0 hφ hψ hψρ hn hu
  have j1 : Integrable (fun x => (n u x : ℂ) * Z x) K :=
    (i1.ofReal (𝕜 := ℂ)).mul_bdd hZ (.of_forall fun x => (hB x).le)
  have j2 : Integrable (fun x : PlanePair p => Z x * (hq x.1 u φ ψ : ℂ)) K :=
    (i2.ofReal (𝕜 := ℂ)).bdd_mul hZ (.of_forall fun x => (hB x).le)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (j1.const_mul I) (j2.const_mul (ω : ℂ))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [brR]; push_cast; ring

include hJ hJ' hm hm'

theorem dif_step_before {s u : ℝ} (hsu : s ≤ u) (hu : u ≤ T) (k : ℤ) {Z : PlaneRay → ℂ}
    (hZ : Adm p s Z) :
    dif J J' m m' u (fun e => Z e * ep p k u e) =
      epC p k s u * dif J J' m m' s (fun e => Z e * ep p k s e) := by
  have key : ∀ {K : Measure (PlanePair p)} (_ : PlanePrescription p K)
      {n : ℝ → PlanePair p → ℝ} (_ : JointData p K T ρ φ ψ n),
      I * (∫ x, (n u x : ℂ) * (Z x.1 * ep p k u x.1) ∂K) -
        ((k / dco p : ℝ) : ℂ) * (∫ x, (Z x.1 * ep p k u x.1) * (hq x.1 u φ ψ : ℂ) ∂K) =
      epC p k s u * (I * (∫ x, (n s x : ℂ) * (Z x.1 * ep p k s x.1) ∂K) -
        ((k / dco p : ℝ) : ℂ) * (∫ x, (Z x.1 * ep p k s x.1) * (hq x.1 s φ ψ : ℂ) ∂K)) := by
    intro K hK n hn
    have hZm := hZ.aesm hK
    have hm1 : ∀ v, AEStronglyMeasurable (fun x : PlanePair p => Z x.1 * ep p k v x.1) K := fun v =>
      (hZm.mono ((recFilt K p.ρ).le s)).mul ((aesm_ep hK k v).mono ((recFilt K p.ρ).le v))
    have hn1 : ∀ v (x : PlanePair p), ‖Z x.1 * ep p k v x.1‖ = 1 := fun v x => by
      rw [norm_mul, norm_ep, hZ.norm, mul_one]
    rw [← split_int hp hρ hφ0 hφ hψ hψρ hK hn hu _ (hm1 u) (hn1 u),
      ← split_int hp hρ hφ0 hφ hψ hψρ hK hn (hsu.trans hu) _ (hm1 s) (hn1 s)]
    exact bracket_step hp hK hρ hφ0 hφ hψ hψρ hn hsu hu k hZm (B := 1)
      (.of_forall fun x => (hZ.norm x.1).le)
  have h1 := key hJ hm
  have h2 := key hJ' hm'
  have hsh : ∀ v, ∫ x : PlanePair p, (Z x.1 * ep p k v x.1) * (hq x.1 v φ ψ : ℂ) ∂J =
      ∫ x : PlanePair p, (Z x.1 * ep p k v x.1) * (hq x.1 v φ ψ : ℂ) ∂J' := fun v =>
    (((hZ.sh hp hJ hJ').mul (Sh.ep hp hJ hJ' k v)).mul (Sh.hq hJ hJ' v φ ψ).ofReal).integral
      hp hJ hJ'
  rw [hsh u, hsh s] at h1
  unfold dif
  refine mul_left_cancel₀ I_ne_zero ?_
  linear_combination h1 - h2

theorem dif_step_after {s u : ℝ} (hTs : T ≤ s) (hsu : s ≤ u) (k : ℤ) {Z : PlaneRay → ℂ}
    (hZ : Adm p s Z) :
    dif J J' m m' T (fun e => Z e * ep p k u e) =
      epC p k s u * dif J J' m m' T (fun e => Z e * ep p k s e) := by
  have key : ∀ {K : Measure (PlanePair p)} (_ : PlanePrescription p K)
      {n : ℝ → PlanePair p → ℝ} (_ : JointData p K T ρ φ ψ n),
      ∫ x, (n T x : ℂ) * (Z x.1 * ep p k u x.1) ∂K =
        epC p k s u * ∫ x, (n T x : ℂ) * (Z x.1 * ep p k s x.1) ∂K := by
    intro K hK n hn
    obtain ⟨i1, -⟩ := integrable_parts hp hK hρ hφ0 hφ hψ hψρ hn le_rfl
    have hZm := hZ.aesm hK
    have hYm : AEStronglyMeasurable[recFilt K p.ρ s] (fun x => (n T x : ℂ) * Z x.1) K :=
      ((aesm_mean hn).mono ((recFilt K p.ρ).mono hTs)).mul hZm
    have hYi : Integrable (fun x => (n T x : ℂ) * Z x.1) K :=
      (i1.ofReal (𝕜 := ℂ)).mul_bdd (hZm.mono ((recFilt K p.ρ).le s))
        (.of_forall fun x => (hZ.norm x.1).le)
    have h := noise_step hp hK hsu k hYm hYi
    simpa only [mul_assoc] using h
  unfold dif
  rw [key hJ hm, key hJ' hm']
  ring

/-- Transport of a vanishing pairing to later times. -/
theorem dif_zero_mono {s u : ℝ} (hsu : s ≤ u) (k : ℤ) {Z : PlaneRay → ℂ} (hZ : Adm p s Z)
    (h : dif J J' m m' (min s T) (fun e => Z e * ep p k s e) = 0) :
    dif J J' m m' (min u T) (fun e => Z e * ep p k u e) = 0 := by
  rcases le_total u T with hu | hu
  · rw [min_eq_left hu, dif_step_before hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' hsu hu k hZ]
    rw [min_eq_left (hsu.trans hu)] at h
    rw [h, mul_zero]
  · rw [min_eq_right hu]
    rcases le_total T s with hs | hs
    · rw [min_eq_right hs] at h
      rw [dif_step_after hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' hs hsu k hZ, h, mul_zero]
    · rw [min_eq_left hs] at h
      have hZ' : Adm p T Z := hZ.mono hs
      rw [dif_step_after hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' le_rfl hu k hZ',
        dif_step_before hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' hs le_rfl k hZ, h, mul_zero, mul_zero]

theorem dif_one {u : ℝ} (k : ℤ) :
    dif J J' m m' (min u T) (fun e => 1 * ep p k u e) = 0 := by
  have : IsProbabilityMeasure J := hJ.1
  have : IsProbabilityMeasure J' := hJ'.1
  set v := min u T with hv
  -- it suffices to treat the time `v ≤ T`
  suffices h : dif J J' m m' (min v T) (fun e => 1 * ep p k v e) = 0 from
    dif_zero_mono hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' (min_le_left u T) k (Adm.one v) h
  have hvT : v ≤ T := min_le_right _ _
  rw [min_eq_left hvT]
  set C := farConst p * (1 / ρ) * ∫ z, |φ z| with hC
  have hbd : ∀ s ≤ v, 161 * Real.exp s ≤ ρ →
      ‖dif J J' m m' v (fun e => 1 * ep p k v e)‖ ≤ 2 * C * Real.exp s := by
    intro s hsv hsρ
    rw [dif_step_before hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' hsv hvT k (Adm.one s), norm_mul]
    have h1 : ∀ {K : Measure (PlanePair p)} [IsProbabilityMeasure K]
        {n : ℝ → PlanePair p → ℝ} (_ : JointData p K T ρ φ ψ n),
        ‖∫ x, (n s x : ℂ) * (1 * ep p k s x.1) ∂K‖ ≤ C * Real.exp s := by
      intro K _ n hn
      have h2 := norm_integral_le_of_norm_le_const (μ := K) (C := C * Real.exp s)
        (f := fun x => (n s x : ℂ) * (1 * ep p k s x.1))
        ((hn.small s (hsv.trans hvT) hsρ).mono fun x hx => by
          rw [norm_mul, one_mul, norm_ep, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hx)
      simpa using h2
    have h3 : ‖dif J J' m m' s (fun e => 1 * ep p k s e)‖ ≤ C * Real.exp s + C * Real.exp s :=
      (norm_sub_le _ _).trans (add_le_add (h1 hm) (h1 hm'))
    calc _ ≤ 1 * (C * Real.exp s + C * Real.exp s) :=
          mul_le_mul (norm_epC_le hsv k) h3 (norm_nonneg _) zero_le_one
      _ = _ := by ring
  have hlim : Tendsto (fun s : ℝ => 2 * C * Real.exp s) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul (2 * C)
  have hE : Tendsto (fun s : ℝ => 161 * Real.exp s) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul 161
  have := ge_of_tendsto hlim ((eventually_le_atBot v).and
    (hE.eventually (gt_mem_nhds hρ)) |>.mono fun s hs => hbd s hs.1 hs.2.le)
  exact norm_le_zero_iff.1 this

/-- **The conditional means pair equally with products of phases.** -/
theorem dif_adm {u : ℝ} {Z : PlaneRay → ℂ} (hZ : Adm p u Z) :
    ∀ k : ℤ, dif J J' m m' (min u T) (fun e => Z e * ep p k u e) = 0 := by
  induction hZ with
  | one u => exact fun k => dif_one hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' k
  | @step s u Z h hsu j ih =>
    intro k
    have h1 : Adm p s fun e => Z e * ep p j s e := h.step le_rfl j
    refine dif_zero_mono hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' hsu k h1 ?_
    have h2 := ih (j + k)
    simpa only [ep_add, mul_assoc] using h2

theorem mean_eq {u : ℝ} (hu : T ≤ u) {Z : PlaneRay → ℂ} (hZ : Adm p u Z) :
    ∫ x, (m T x : ℂ) * Z x.1 ∂J = ∫ x, (m' T x : ℂ) * Z x.1 ∂J' := by
  have h := dif_adm hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' hZ 0
  rw [min_eq_right hu] at h
  have h0 : (fun e => Z e * ep p 0 u e) = Z := by
    funext e; unfold ep; simp
  rw [h0] at h
  exact sub_eq_zero.1 h

end Two

end IGBlueprint.Lib.N21_3Fin
