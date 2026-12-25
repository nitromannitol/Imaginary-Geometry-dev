import MoT.S03A1AD

/-!
# A1a, part E: the rate, and a random additive constant

`thick_rate`: for `c² l < 2 d` and `∬ δ ≤ K e^{-dL}` the difference is at most `const · M · e^{-β L}`,
`β = rate c l d > 0` (`e^{-L} = ε`). `thick_rate_const`: the same with rate `β/2` after multiplication by
`e^{cY}`, `Y` a Gaussian variable which has bounded covariances with the field (change of the pin).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A1A

/-- The thickness which is added to the typical one, `c l`. -/
def eta (c l d : ℝ) : ℝ := (d - c ^ 2 * l / 2) / (2 * (c + 1))

/-- The rate. -/
def rate (c l d : ℝ) : ℝ := min ((d - c ^ 2 * l / 2) / 4) (eta c l d ^ 2 / (2 * l))

variable {c l d : ℝ}

theorem eta_pos (hc : 0 ≤ c) (hd : c ^ 2 * l < 2 * d) : 0 < eta c l d := by
  unfold eta; exact div_pos (by linarith) (by linarith)

theorem rate_pos (hc : 0 ≤ c) (hl : 0 < l) (hd : c ^ 2 * l < 2 * d) : 0 < rate c l d := by
  unfold rate
  exact lt_min (by linarith) (div_pos (pow_pos (eta_pos hc hd) 2) (by linarith))

/-- The constant of `thick_rate`. -/
def rcst (c l d C K : ℝ) : ℝ :=
  √(cst c C * Real.exp (5 / 2 * c ^ 2 * C) * K) +
    2 * Real.exp (eta c l d * c * C / l + eta c l d ^ 2 * C / (2 * l ^ 2)) * K

theorem rcst_nonneg {C K : ℝ} (hK : 0 ≤ K) : 0 ≤ rcst c l d C K := by unfold rcst; positivity

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {S : Set T}
  {C L : ℝ} {δ : T → T → ℝ} {W : Fin 3 → T → Ω → ℝ}

theorem ThickPair.thick_rate (H : ThickPair P S l C L δ W) {m : Measure T} [IsFiniteMeasure m]
    (hS : ∀ᵐ t ∂m, t ∈ S) (hc : 0 ≤ c) (hl : 0 < l) (hd : c ^ 2 * l < 2 * d) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {K M : ℝ} (hK : 0 ≤ K) (hm : m.real univ ≤ K)
    (hδ : ∫ p : T × T, δ p.1 p.2 ∂(m.prod m) ≤ K * Real.exp (-d * L))
    {f : T → ℝ} (hf : Measurable f) (hM : ∀ t, |f t| ≤ M) (hM0 : 0 ≤ M) :
    Integrable (fun p : T × Ω => f p.1 * wdiff c P W p.1 p.2) (m.prod P) ∧
    ∫ ω, |∫ t, f t * wdiff c P W t ω ∂m| ∂P ≤ M * (rcst c l d C K * Real.exp (-rate c l d * L)) := by
  set η := eta c l d with hη
  have hη0 : 0 < η := eta_pos hc hd
  have hcη : c * η ≤ (d - c ^ 2 * l / 2) / 2 := by
    have h1 : η * (2 * (c + 1)) = d - c ^ 2 * l / 2 := by
      rw [hη]; unfold eta; field_simp
    nlinarith
  obtain ⟨h1, h2⟩ := H.core hS hc hC (div_nonneg hη0.le hl.le : 0 ≤ η / l) ((c * l + η) * L) hf hM hM0
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hM0)⟩
  have hcst : 0 ≤ cst c C := by unfold cst; positivity
  have r1 : rate c l d ≤ (d - c ^ 2 * l / 2) / 4 := min_le_left _ _
  have r2 : rate c l d ≤ η ^ 2 / (2 * l) := min_le_right _ _
  have e1 : √(cst c C * big c C (l * L) ((c * l + η) * L) * ∫ p : T × T, δ p.1 p.2 ∂(m.prod m)) ≤
      √(cst c C * Real.exp (5 / 2 * c ^ 2 * C) * K) * Real.exp (-rate c l d * L) := by
    have h3 : cst c C * big c C (l * L) ((c * l + η) * L) * ∫ p : T × T, δ p.1 p.2 ∂(m.prod m) ≤
        cst c C * Real.exp (5 / 2 * c ^ 2 * C) * K * Real.exp (-rate c l d * L) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hδ (mul_nonneg hcst (big_pos _ _ _ _).le)).trans ?_
      have h4 : big c C (l * L) ((c * l + η) * L) * Real.exp (-d * L) ≤
          Real.exp (5 / 2 * c ^ 2 * C) * Real.exp (-rate c l d * L) ^ 2 := by
        unfold big
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hcη hL, mul_le_mul_of_nonneg_right r1 hL]
      calc _ = cst c C * K * (big c C (l * L) ((c * l + η) * L) * Real.exp (-d * L)) := by ring
        _ ≤ cst c C * K * (Real.exp (5 / 2 * c ^ 2 * C) * Real.exp (-rate c l d * L) ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg hcst hK)
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  have e2 : 2 * Real.exp (-(η / l) * ((c * l + η) * L - c * (l * L + C)) + (η / l) ^ 2 * (l * L + C) / 2) *
      m.real univ ≤ 2 * Real.exp (η * c * C / l + η ^ 2 * C / (2 * l ^ 2)) * K * Real.exp (-rate c l d * L) := by
    have h3 : Real.exp (-(η / l) * ((c * l + η) * L - c * (l * L + C)) + (η / l) ^ 2 * (l * L + C) / 2) ≤
        Real.exp (η * c * C / l + η ^ 2 * C / (2 * l ^ 2)) * Real.exp (-rate c l d * L) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 : -(η / l) * ((c * l + η) * L - c * (l * L + C)) + (η / l) ^ 2 * (l * L + C) / 2 =
          η * c * C / l + η ^ 2 * C / (2 * l ^ 2) + -(η ^ 2 / (2 * l)) * L := by
        field_simp; ring
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_right r2 hL]
    calc _ ≤ 2 * (Real.exp (η * c * C / l + η ^ 2 * C / (2 * l ^ 2)) * Real.exp (-rate c l d * L)) * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 two_pos.le) hm measureReal_nonneg (by positivity)
      _ = _ := by ring
  unfold rcst
  rw [← hη]
  exact (add_le_add e1 e2).trans (le_of_eq (add_mul _ _ _).symm)

/-- **With a random additive constant** `Y`: the factor `e^{cY}` costs half of the rate. -/
theorem ThickPair.thick_rate_const (H : ThickPair P S l C L δ W) {m : Measure T} [IsFiniteMeasure m]
    (hS : ∀ᵐ t ∂m, t ∈ S) (hc : 0 < c) (hl : 0 < l) (hd : c ^ 2 * l < 2 * d) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {K M : ℝ} (hK : 0 ≤ K) (hm : m.real univ ≤ K)
    (hδ : ∫ p : T × T, δ p.1 p.2 ∂(m.prod m) ≤ K * Real.exp (-d * L))
    {f : T → ℝ} (hf : Measurable f) (hM : ∀ t, |f t| ≤ M) (hM0 : 0 ≤ M)
    {Y : Ω → ℝ} (hYm : Measurable Y) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hYG : IsGaussianProcess (fun (q : Option (Fin 3 × S)) ω => q.elim (Y ω) fun p => W p.1 p.2 ω) P)
    (hYv : cov[Y, Y; P] ≤ C) (hYc : ∀ t ∈ S, ∀ i : Fin 2, cov[Y, W i.succ t; P] ≤ C) :
    Integrable (fun p : T × Ω => f p.1 * (Real.exp (c * Y p.2) * wdiff c P W p.1 p.2)) (m.prod P) ∧
    ∫ ω, |∫ t, f t * (Real.exp (c * Y ω) * wdiff c P W t ω) ∂m| ∂P ≤
      M * ((rcst c l d C K + 2 * Real.exp (4 * c ^ 2 * C) * K) * Real.exp (-(rate c l d / 2) * L)) ∧
    ∀ i : Fin 2, Integrable (fun p : T × Ω => f p.1 * (Real.exp (c * Y p.2) * wick c P (W i.succ p.1) p.2)) (m.prod P) := by
  have := H.prob
  obtain ⟨h1, h2⟩ := H.thick_rate hS hc.le hl hd hC hL hK hm hδ hf hM hM0
  set β := rate c l d
  set Z : Option (Fin 3 × S) → Ω → ℝ := fun q ω => q.elim (Y ω) fun p => W p.1 p.2 ω with hZ
  have hZm : ∀ q, Measurable (Z q) := by
    rintro (_ | p)
    · exact hYm
    · exact H.mt _ _
  have hZ0 : ∀ q, ∫ ω, Z q ω ∂P = 0 := by
    rintro (_ | p)
    · exact hY0
    · exact H.mean _ _ p.2.2
  -- the moments of `e^{κ Y}` times a Wick exponential
  have mom : ∀ κ : ℝ, 0 ≤ κ → ∀ t ∈ S, ∀ i : Fin 2,
      Integrable (fun ω => Real.exp (κ * Y ω) * wick c P (W i.succ t) ω) P ∧
      ∫ ω, Real.exp (κ * Y ω) * wick c P (W i.succ t) ω ∂P ≤ Real.exp (κ ^ 2 * C / 2 + κ * c * C) := by
    intro κ hκ t ht i
    have a1 := integrable_wick_mul hYG hZm hZ0 none (some (i.succ, ⟨t, ht⟩)) κ c
    have a2 := integral_wick_mul hYG hZm hZ0 none (some (i.succ, ⟨t, ht⟩)) κ c
    have e : ∀ ω, Real.exp (κ * Y ω) * wick c P (W i.succ t) ω = Real.exp (κ ^ 2 * cov[Y, Y; P] / 2) *
        (wick κ P (Z none) ω * wick c P (Z (some (i.succ, ⟨t, ht⟩))) ω) := fun ω => by
      rw [← mul_assoc]
      congr 1
      change _ = _ * Real.exp (κ * Y ω - κ ^ 2 * cov[Y, Y; P] / 2)
      rw [← Real.exp_add]; ring_nf
    simp_rw [e]
    refine ⟨a1.const_mul _, ?_⟩
    rw [integral_const_mul, a2, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have a3 := mul_le_mul_of_nonneg_left hYv (sq_nonneg κ)
    have a4 : κ * c * cov[Z none, Z (some (i.succ, ⟨t, ht⟩)); P] ≤ κ * c * C :=
      mul_le_mul_of_nonneg_left (hYc t ht i) (mul_nonneg hκ hc.le)
    linarith
  -- integrability on the product, for a factor `e^{κ Y}`
  have hEm : ∀ κ : ℝ, Measurable fun p : T × Ω => Real.exp (κ * Y p.2) := fun κ =>
    Real.measurable_exp.comp ((hYm.comp measurable_snd).const_mul κ)
  have ip : ∀ κ : ℝ, 0 ≤ κ → ∀ i : Fin 2,
      Integrable (fun p : T × Ω => Real.exp (κ * Y p.2) * wick c P (W i.succ p.1) p.2) (m.prod P) := by
    intro κ hκ i
    have hms : AEStronglyMeasurable (fun p : T × Ω => Real.exp (κ * Y p.2) * wick c P (W i.succ p.1) p.2)
        (m.prod P) := ((hEm κ).mul (H.meas_wick c i.succ)).aestronglyMeasurable
    rw [integrable_prod_iff hms]
    refine ⟨hS.mono fun t ht => (mom κ hκ t ht i).1, ?_⟩
    refine Integrable.mono' (integrable_const (Real.exp (κ ^ 2 * C / 2 + κ * c * C)))
      hms.norm.integral_prod_right' (hS.mono fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))) (mom κ hκ t ht i).2
    exact Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (wick_pos _ _ _)).le
  have hfs : AEStronglyMeasurable (fun p : T × Ω => f p.1) (m.prod P) :=
    (hf.comp measurable_fst).aestronglyMeasurable
  have hi : Integrable (fun p : T × Ω => f p.1 * (Real.exp (c * Y p.2) * wdiff c P W p.1 p.2)) (m.prod P) := by
    refine Integrable.bdd_mul ?_ hfs (Eventually.of_forall fun p => hM _)
    refine ((ip c hc.le 0).sub (ip c hc.le 1)).congr (Eventually.of_forall fun p => ?_)
    exact (mul_sub _ _ _).symm
  refine ⟨hi, ?_, fun i => (ip c hc.le i).bdd_mul hfs (Eventually.of_forall fun p => hM _)⟩
  set A := β * L / (2 * c) with hA
  have hcA : c * A = β * L / 2 := by rw [hA]; field_simp
  -- the sum of the two exponentials, with `e^{2 c Y}`
  set N : Ω → ℝ := fun ω => ∫ t, (Real.exp (2 * c * Y ω) * wick c P (W 1 t) ω +
    Real.exp (2 * c * Y ω) * wick c P (W 2 t) ω) ∂m with hN
  have ip2 := (ip (2 * c) (by linarith) 0).add (ip (2 * c) (by linarith) 1)
  have hNi : Integrable N P := ip2.integral_prod_right
  have hNb : ∫ ω, N ω ∂P ≤ 2 * Real.exp (4 * c ^ 2 * C) * K := by
    calc ∫ ω, N ω ∂P = ∫ t, ∫ ω, (Real.exp (2 * c * Y ω) * wick c P (W 1 t) ω +
          Real.exp (2 * c * Y ω) * wick c P (W 2 t) ω) ∂P ∂m := (integral_integral_swap ip2).symm
      _ ≤ ∫ _t, 2 * Real.exp (4 * c ^ 2 * C) ∂m := by
          refine integral_mono_ae ip2.integral_prod_left (integrable_const _) (hS.mono fun t ht => ?_)
          have b1 := mom (2 * c) (by linarith) t ht 0
          have b2 := mom (2 * c) (by linarith) t ht 1
          refine (integral_add b1.1 b2.1).trans_le ?_
          have e : (2 * c) ^ 2 * C / 2 + 2 * c * c * C = 4 * c ^ 2 * C := by ring
          rw [e] at b1 b2
          linarith [b1.2, b2.2]
      _ ≤ _ := by
          rw [integral_const, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hDi : Integrable (fun ω => |∫ t, f t * wdiff c P W t ω ∂m|) P := h1.integral_prod_right.abs
  have key : ∀ᵐ ω ∂P, |∫ t, f t * (Real.exp (c * Y ω) * wdiff c P W t ω) ∂m| ≤
      Real.exp (c * A) * |∫ t, f t * wdiff c P W t ω ∂m| + Real.exp (-(c * A)) * (M * N ω) := by
    filter_upwards [ip2.prod_left_ae] with ω hω
    have hN0 : 0 ≤ N ω := integral_nonneg fun t => (add_pos (mul_pos (Real.exp_pos _) (wick_pos _ _ _))
      (mul_pos (Real.exp_pos _) (wick_pos _ _ _))).le
    by_cases h : Y ω ≤ A
    · have e : ∫ t, f t * (Real.exp (c * Y ω) * wdiff c P W t ω) ∂m =
          Real.exp (c * Y ω) * ∫ t, f t * wdiff c P W t ω ∂m := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun t => by simp only; ring)
      rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (c * Y ω) ≤ Real.exp (c * A) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hc.le)
      have h3 := mul_le_mul_of_nonneg_right this (abs_nonneg (∫ t, f t * wdiff c P W t ω ∂m))
      have h4 : 0 ≤ Real.exp (-(c * A)) * (M * N ω) := by positivity
      linarith
    · have h3 : Real.exp (c * Y ω) ≤ Real.exp (-(c * A)) * Real.exp (2 * c * Y ω) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left (not_le.1 h).le hc.le]
      have h4 : |∫ t, f t * (Real.exp (c * Y ω) * wdiff c P W t ω) ∂m| ≤ Real.exp (-(c * A)) * (M * N ω) := by
        rw [hN]; simp only
        rw [← integral_const_mul, ← integral_const_mul]
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (Eventually.of_forall fun _ => abs_nonneg _) ((hω.const_mul M).const_mul _)
          (Eventually.of_forall fun t => ?_))
        change |f t * (Real.exp (c * Y ω) * wdiff c P W t ω)| ≤ Real.exp (-(c * A)) * (M *
          (Real.exp (2 * c * Y ω) * wick c P (W 1 t) ω + Real.exp (2 * c * Y ω) * wick c P (W 2 t) ω))
        have p1 := wick_pos (P := P) c (W 1 t) ω
        have p2 := wick_pos (P := P) c (W 2 t) ω
        have h5 : |wdiff c P W t ω| ≤ wick c P (W 1 t) ω + wick c P (W 2 t) ω := by
          unfold wdiff; rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc _ ≤ M * ((Real.exp (-(c * A)) * Real.exp (2 * c * Y ω)) *
              (wick c P (W 1 t) ω + wick c P (W 2 t) ω)) :=
              mul_le_mul (hM t) (mul_le_mul h3 h5 (abs_nonneg _) (by positivity)) (by positivity) hM0
          _ = _ := by ring
      have h5 : 0 ≤ Real.exp (c * A) * |∫ t, f t * wdiff c P W t ω ∂m| := by positivity
      linarith
  refine (integral_mono_ae hi.integral_prod_right.abs
    ((hDi.const_mul _).add ((hNi.const_mul M).const_mul _)) key).trans ?_
  refine (integral_add (hDi.const_mul _) ((hNi.const_mul M).const_mul _)).trans_le ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hcA]
  have t1 : Real.exp (β * L / 2) * Real.exp (-β * L) = Real.exp (-(β / 2) * L) := by
    rw [← Real.exp_add]; ring_nf
  have t2 : Real.exp (-(β * L / 2)) = Real.exp (-(β / 2) * L) := by ring_nf
  calc _ ≤ Real.exp (β * L / 2) * (M * (rcst c l d C K * Real.exp (-β * L))) +
        Real.exp (-(β * L / 2)) * (M * (2 * Real.exp (4 * c ^ 2 * C) * K)) := by gcongr
    _ = M * (rcst c l d C K * (Real.exp (β * L / 2) * Real.exp (-β * L)) +
        2 * Real.exp (4 * c ^ 2 * C) * K * Real.exp (-(β * L / 2))) := by ring
    _ = _ := by rw [t1, t2]; ring

end MoT.S03A1A
