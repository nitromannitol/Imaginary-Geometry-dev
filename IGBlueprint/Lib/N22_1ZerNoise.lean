import IGBlueprint.Lib.N22_1Noise

/-!
# Node 22.1, weight zero: the increments of the continued centre value

`Bv` is the centre value continued after the exit by an independent Brownian motion. After a time
`S` before the exit its increments, read on the rational times, have the law of the increments of
that Brownian motion, under every measure for which the stopped exponentials have mean one
(`map_incP_eq`). By the noise hypothesis this holds for `P` restricted to an event read from the
ray at the time `S` (`integral_weight`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Zer

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N22_1Noise

variable {V : Window} {p : Seed}

/-- **The stopped exponentials have mean one against weights read at an earlier time.** -/
theorem integral_weight {P : Measure RayPath} {S : ℝ}
    (hexit : ∀ᵐ s ∂P, S ≤ Tx V s)
    (hnoise : ∀ a b : ℝ, a ≤ b → ∀ (ξ : ℝ) (w : ℝ × PlaneRay → ℂ), Measurable w →
      (∃ C, ∀ y, ‖w y‖ ≤ C) → Integrable (fun s => w (capRec V a (rayDecode s))) P →
      ∫ s, w (capRec V a (rayDecode s)) * capExp p V ξ a b (rayDecode s) ∂P =
        ∫ s, w (capRec V a (rayDecode s)) ∂P)
    {F : PlaneRay → ℂ} (hF : Measurable F) (hF1 : ∀ e, ‖F e‖ ≤ 1)
    (hFS : ∀ (s : RayPath) (c : ℝ), S ≤ c → F ((rayDecode s).absolute c) = F (rayDecode s))
    (hFi : Integrable (fun s => F (rayDecode s)) P) {t : ℕ → ℝ} (ht : Monotone t) (h0 : S ≤ t 0)
    (n : ℕ) (ξ : ℕ → ℝ) :
    ∫ s, F (rayDecode s) *
      ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂P =
        ∫ s, F (rayDecode s) ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    set w : ℝ × PlaneRay → ℂ := fun y => F y.2 * wtest p (fun _ => 1) t ξ n y with hw
    have hwm : Measurable w :=
      (hF.comp measurable_snd).mul (measurable_wtest p continuous_const t ξ n)
    have hwb : ∃ C, ∀ y, ‖w y‖ ≤ C := by
      refine ⟨1 * ∏ i ∈ Finset.range n, Real.exp (ξ i ^ 2 / 2 * (t (i + 1) - t i)), fun y => ?_⟩
      rw [hw]
      simp only [wtest, one_mul, norm_mul, norm_prod]
      refine (mul_le_mul (hF1 _) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
        norm_exp_le (ht (Nat.le_succ i))) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have e1 : (fun s => w (capRec V (t n) (rayDecode s))) =ᵐ[P] fun s => F (rayDecode s) *
        ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) := by
      filter_upwards [hexit] with s hs
      show F ((rayDecode s).absolute (cap V (t n) (rayDecode s))) *
        wtest p (fun _ => 1) t ξ n (capRec V (t n) (rayDecode s)) = _
      have h2 := hFS s (cap V (t n) (rayDecode s)) (le_min (h0.trans (ht (Nat.zero_le n))) hs)
      rw [wtest_capRec p V _ ht, one_mul, h2]
    have hi : Integrable (fun s => F (rayDecode s) *
        ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s)) P :=
      hFi.mul_bdd (Finset.measurable_fun_prod _ fun _ _ =>
        measurable_capExp p V _ _ _).aestronglyMeasurable
        (Eventually.of_forall fun s => norm_prod_capExp_le p V n ht ξ s)
    have hn := hnoise (t n) (t (n + 1)) (ht (Nat.le_succ n)) (ξ n) w hwm hwb (hi.congr e1.symm)
    rw [integral_congr_ae e1, ih] at hn
    rw [← hn]
    refine integral_congr_ae ?_
    filter_upwards [e1] with s hs
    rw [hs, Finset.prod_range_succ, mul_assoc]

section Brown

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {W₀ : Measure Ω₀} [IsProbabilityMeasure W₀]
  {β : ℝ≥0 → Ω₀ → ℝ} {S₀ : ℝ}

/-- The increments of the continued centre value after the time `S`. -/
def incP (p : Seed) (V : Window) (S₀ : ℝ) (β : ℝ≥0 → Ω₀ → ℝ) (S : ℝ) (u : ℝ≥0)
    (x : RayPath × Ω₀) : ℝ := Bv p V S₀ β x (S + u) - Bv p V S₀ β x S

omit [MeasurableSpace Ω₀] in
theorem incP_zero (S : ℝ) (x : RayPath × Ω₀) : incP p V S₀ β S 0 x = 0 := by simp [incP]

theorem measurable_incP (hβm : ∀ t, Measurable (β t)) (hβc : ∀ ω, Continuous (β · ω)) (S : ℝ)
    (u : ℝ≥0) : Measurable (incP p V S₀ β S u) :=
  (measurable_Bv hβm hβc _).sub (measurable_Bv hβm hβc _)

omit [MeasurableSpace Ω₀] in
theorem continuous_Bv (hβc : ∀ ω, Continuous (β · ω)) (x : RayPath × Ω₀) :
    Continuous (Bv p V S₀ β x) := by
  unfold Bv
  have h1 := continuous_Nv p x.1
  have h2 := hβc x.2
  fun_prop

omit [MeasurableSpace Ω₀] in
theorem continuous_incP (hβc : ∀ ω, Continuous (β · ω)) (S : ℝ) (x : RayPath × Ω₀) :
    Continuous fun u => incP p V S₀ β S u x := by
  have := continuous_Bv (p := p) (V := V) (S₀ := S₀) hβc x
  unfold incP
  fun_prop

/-- **The law of the increments after `S` is that of a Brownian motion.** -/
theorem map_incP_eq (hβ : IsPreBrownianReal β W₀) (hβm : ∀ t, Measurable (β t))
    (hβc : ∀ ω, Continuous (β · ω)) {Q : Measure RayPath} [IsFiniteMeasure Q]
    (hT : ∀ᵐ s ∂Q, S₀ ≤ Tx V s) {S : ℝ}
    (hQ : ∀ (t : ℕ → ℝ), Monotone t → t 0 = S → ∀ (n : ℕ) (ξ : ℕ → ℝ),
      ∫ s, ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂Q =
        ∫ _, (1 : ℂ) ∂Q) :
    (Q.prod W₀).map (fun x (q : ℚ) => incP p V S₀ β S (q : ℝ).toNNReal x) =
      (Q.prod W₀).map (fun x (q : ℚ) => β (q : ℝ).toNNReal x.2 - β 0 x.2) := by
  have hm1 : Measurable fun (x : RayPath × Ω₀) (q : ℚ) => incP p V S₀ β S (q : ℝ).toNNReal x :=
    Measurable.of_eval fun q => measurable_incP hβm hβc S _
  have hm2 : Measurable fun (x : RayPath × Ω₀) (q : ℚ) => β (q : ℝ).toNNReal x.2 - β 0 x.2 :=
    Measurable.of_eval fun q => ((hβm _).comp measurable_snd).sub ((hβm _).comp measurable_snd)
  refine path_ext (S₁ := 0) (fun q _ R => measure_lt_top _ _) (fun q _ R => measure_lt_top _ _) ?_
  intro b hb hb' n t ξ ht h0
  have ht' : Monotone fun i => ((t i : ℚ) : ℝ).toNNReal := fun i j hij =>
    Real.toNNReal_le_toNNReal (Rat.cast_le.2 (ht hij))
  have h00 : ((t 0 : ℚ) : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos h0
  have hm : Measurable fun y : ℚ → ℝ => b (y (t 0)) * ∏ i ∈ Finset.range n,
      Complex.exp (Complex.I * (ξ i * (y (t (i + 1)) - y (t i)) : ℝ)) := by
    have := hb.measurable
    refine (by fun_prop : Measurable fun y : ℚ → ℝ => b (y (t 0))).mul
      (Finset.measurable_fun_prod _ fun i _ => ?_)
    fun_prop
  rw [integral_map hm1.aemeasurable hm.aestronglyMeasurable,
    integral_map hm2.aemeasurable hm.aestronglyMeasurable]
  simp only [h00, incP_zero, sub_self]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  -- both sides are explicit
  set τ : ℕ → ℝ := fun i => S + ((t i : ℚ) : ℝ).toNNReal with hτ
  have hτm : Monotone τ := fun i j hij => by
    have := NNReal.coe_le_coe.2 (ht' hij)
    simp only [hτ]; linarith
  have hτ0 : τ 0 = S := by simp only [hτ, h00]; simp
  have hbd : ∀ g : ℕ → ℝ,
      ‖∏ i ∈ Finset.range n, Complex.exp (Complex.I * (g i : ℝ))‖ ≤ 1 := fun g => by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hB := measurable_Bv (p := p) (V := V) (S₀ := S₀) hβm hβc
  have e1 : ∀ (x : RayPath × Ω₀) i, incP p V S₀ β S ((t (i + 1) : ℚ) : ℝ).toNNReal x -
      incP p V S₀ β S ((t i : ℚ) : ℝ).toNNReal x =
      Bv p V S₀ β x (τ (i + 1)) - Bv p V S₀ β x (τ i) := fun x i => by
    simp only [incP, hτ]; ring
  have e2 : ∀ (x : RayPath × Ω₀) i, β ((t (i + 1) : ℚ) : ℝ).toNNReal x.2 - β 0 x.2 -
      (β ((t i : ℚ) : ℝ).toNNReal x.2 - β 0 x.2) =
      β ((t (i + 1) : ℚ) : ℝ).toNNReal x.2 - β ((t i : ℚ) : ℝ).toNNReal x.2 := fun x i => by ring
  simp only [e1, e2]
  have i1 : Integrable (fun x : RayPath × Ω₀ => ∏ i ∈ Finset.range n, Complex.exp (Complex.I *
      (ξ i * (Bv p V S₀ β x (τ (i + 1)) - Bv p V S₀ β x (τ i)) : ℝ))) (Q.prod W₀) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable
      (Finset.measurable_fun_prod _ fun i _ => ?_)) 1 (Eventually.of_forall fun x => hbd _)
    have h1 := hB (τ (i + 1))
    have h2 := hB (τ i)
    fun_prop
  have i2 : Integrable (fun x : RayPath × Ω₀ => ∏ i ∈ Finset.range n, Complex.exp (Complex.I *
      (ξ i * (β ((t (i + 1) : ℚ) : ℝ).toNNReal x.2 - β ((t i : ℚ) : ℝ).toNNReal x.2) : ℝ)))
      (Q.prod W₀) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable
      (Finset.measurable_fun_prod _ fun i _ => ?_)) 1 (Eventually.of_forall fun x => hbd _)
    have h1 := (hβm ((t (i + 1) : ℚ) : ℝ).toNNReal).comp (measurable_snd : Measurable (Prod.snd : RayPath × Ω₀ → Ω₀))
    have h2 := (hβm ((t i : ℚ) : ℝ).toNNReal).comp (measurable_snd : Measurable (Prod.snd : RayPath × Ω₀ → Ω₀))
    simp only [Function.comp_def] at h1 h2
    fun_prop
  rw [integral_prod _ i1, integral_prod _ i2]
  have e3 : ∫ ω, ∏ i ∈ Finset.range n, Complex.exp (Complex.I *
      (ξ i * (β ((t (i + 1) : ℚ) : ℝ).toNNReal ω - β ((t i : ℚ) : ℝ).toNNReal ω) : ℝ)) ∂W₀ =
      (∏ i ∈ Finset.range n, Complex.exp ((-(ξ i ^ 2 / 2 * (τ (i + 1) - τ i)) : ℝ))) * 1 := by
    rw [brown_prod hβ ht', mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hτ]
    congr 2
    ring
  simp only [e3]
  rw [integral_const_mul, ← hQ τ hτm hτ0 n ξ, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hT] with s hs
  exact integral_fiber hβ hs hτm n ξ

end Brown

end IGBlueprint.Lib.N22_1Zer
