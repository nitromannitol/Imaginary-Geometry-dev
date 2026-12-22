import IGBlueprint.Lib.N30_5FinRanLat
import IGBlueprint.Lib.N30_5FinMovPl

/-!
# Node 31.9: cutting a charge which takes two values far apart

`exists_step`: for integers `c < c'` with `c' - c ≥ 3` there is a smooth step `φ` with `φ 0 = 0`, slopes in `[0, 2/3]`, an integer value
at `c` and the next integer at `c'`. `energy_split`: the energy of `g` exceeds the sum of the energies of `φ ∘ g` and `g - φ ∘ g` by
at least `2/3` of the energy of `φ ∘ g`. `cost_split`: the same for the limiting costs of a charge with the values `c` and `c'`.
`weight`: under the lattice law the product of the masses of two points with such a difference is small.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N31_9Fin

open IGBlueprint

/-! ### The step -/

/-- **A smooth step of height one between two integers of distance at least three**, with slopes at most `2/3`. -/
theorem exists_step {c c' : ℤ} (h : 3 ≤ c' - c) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧
    (∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ 2 / 3) ∧ ∃ e : ℤ, φ c = e ∧ φ c' = e + 1 := by
  obtain ⟨a, h1, h2, h3⟩ : ∃ a : ℤ, c ≤ a ∧ a + 2 ≤ c' ∧ (0 ≤ a ∨ a + 2 ≤ 0) := by
    by_cases h0 : c + 2 ≤ 0
    · exact ⟨c, le_rfl, by omega, .inr h0⟩
    · exact ⟨max c 0, le_max_left _ _, by omega, .inl (le_max_right _ _)⟩
  let f : ContDiffBump ((a : ℝ) + 1) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  let ρ : ℝ → ℝ := f.normed volume
  have hc : Continuous ρ := f.continuous_normed
  have hs : Function.support ρ = Ioo (a : ℝ) (a + 2) := by
    rw [show Function.support ρ = Metric.ball ((a : ℝ) + 1) 1 from f.support_normed_eq, Real.ball_eq_Ioo]
    congr 1 <;> ring
  have hi : ∫ x, ρ x = 1 := f.integral_normed
  have hle : ∀ x, ρ x ≤ 2 / 3 := fun x => by
    refine (f.normed_le_div_measure_closedBall_rIn (μ := volume) x).trans (le_of_eq ?_)
    rw [show f.rIn = 3 / 4 from rfl, Real.closedBall_eq_Icc, Real.volume_real_Icc_of_le (by linarith)]
    norm_num
  let φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, ρ t
  have hd : ∀ x, HasDerivAt φ (ρ x) x := fun x => hc.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hd' : deriv φ = ρ := funext fun x => (hd x).deriv
  have full : ∀ x y : ℝ, x ≤ a → (a : ℝ) + 2 ≤ y → ∫ t in x..y, ρ t = 1 := fun x y hx hy => by
    rw [intervalIntegral.integral_eq_integral_of_support_subset, hi]
    rw [hs]
    exact Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc hx hy)
  have zero : ∀ x y : ℝ, (x ≤ a ∧ y ≤ a) ∨ ((a : ℝ) + 2 ≤ x ∧ (a : ℝ) + 2 ≤ y) → ∫ t in x..y, ρ t = 0 := fun x y hxy => by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => ?_)
    by_contra h0
    have h4 : t ∈ Ioo (a : ℝ) (a + 2) := hs ▸ h0
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact absurd (ht.2.trans (max_le hx hy)) (not_le.2 h4.1)
    · exact absurd ((le_min hx hy).trans ht.1.le) (not_le.2 h4.2)
  have hca : (c : ℝ) ≤ a := by exact_mod_cast h1
  have hca' : (a : ℝ) + 2 ≤ c' := by exact_mod_cast h2
  refine ⟨φ, contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, hd' ▸ f.contDiff_normed⟩,
    intervalIntegral.integral_same, fun x => by rw [hd']; exact ⟨f.nonneg_normed x, hle x⟩, ?_⟩
  rcases h3 with h3 | h3
  · have h3' : (0 : ℝ) ≤ a := by exact_mod_cast h3
    refine ⟨0, ?_, ?_⟩
    · rw [Int.cast_zero]; exact zero _ _ (.inl ⟨h3', hca⟩)
    · rw [Int.cast_zero, zero_add]; exact full _ _ h3' hca'
  · have h3' : (a : ℝ) + 2 ≤ 0 := by exact_mod_cast h3
    refine ⟨-1, ?_, ?_⟩
    · show ∫ t in (0 : ℝ)..c, ρ t = _
      rw [intervalIntegral.integral_symm, full _ _ hca h3']; simp
    · rw [Int.cast_neg, Int.cast_one, neg_add_cancel]; exact zero _ _ (.inr ⟨h3', hca'⟩)

/-! ### The energies -/

variable {U : Window} {N : ℕ}

theorem energy_split {D : Set ℂ} {g : ℂ → ℝ} (hg : smooth g) (hgc : HasCompactSupport g) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (hs : ∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ 2 / 3) :
    energy D (φ ∘ g) + energy D (fun z => g z - φ (g z)) + 2 / 3 * energy D (φ ∘ g) ≤ energy D g := by
  have hφg : ContDiff ℝ ∞ (φ ∘ g) := hφ.comp hg
  have hφc : HasCompactSupport (φ ∘ g) := hgc.comp_left h0
  have hint : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) D := fun f hf hfc => by
    have h1 : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 := (hf.continuous_fderiv (by simp)).norm.pow 2
    exact (h1.integrable_of_hasCompactSupport ((hfc.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp))).integrableOn
  have i1 := hint _ hφg hφc
  have i2 := hint (fun z => g z - φ (g z)) (hg.sub hφg) (hgc.sub hφc)
  have i3 := hint g hg hgc
  have hdg : ∀ z, HasFDerivAt g (fderiv ℝ g z) z := fun z => (hg.differentiable (by simp) z).hasFDerivAt
  have hdφ : ∀ x, HasDerivAt φ (deriv φ x) x := fun x => (hφ.differentiable (by simp) x).hasDerivAt
  have e1 : ∀ z, fderiv ℝ (φ ∘ g) z = deriv φ (g z) • fderiv ℝ g z := fun z =>
    ((hdφ (g z)).comp_hasFDerivAt z (hdg z)).fderiv
  have e2 : ∀ z, fderiv ℝ (fun z => g z - φ (g z)) z = (1 - deriv φ (g z)) • fderiv ℝ g z := fun z => by
    rw [sub_smul, one_smul]
    exact ((hdg z).sub ((hdφ (g z)).comp_hasFDerivAt z (hdg z))).fderiv
  simp only [N39_1.energy_eq]
  have h1 : ∫ z in D, ‖fderiv ℝ (φ ∘ g) z‖ ^ 2 + ‖fderiv ℝ (fun z => g z - φ (g z)) z‖ ^ 2 + 2 / 3 * ‖fderiv ℝ (φ ∘ g) z‖ ^ 2 ≤
      ∫ z in D, ‖fderiv ℝ g z‖ ^ 2 := by
    refine integral_mono ((i1.add i2).add (i1.const_mul _)) i3 fun z => ?_
    obtain ⟨a, b⟩ := hs (g z)
    simp only [e1, e2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := sq_nonneg ‖fderiv ℝ g z‖
    nlinarith [mul_nonneg a (sub_nonneg.2 b), mul_nonneg (mul_nonneg a (sub_nonneg.2 b)) this, mul_nonneg a this]
  have i4 : IntegrableOn (fun z => 2 / 3 * ‖fderiv ℝ (φ ∘ g) z‖ ^ 2) D := i1.const_mul _
  have i12 : IntegrableOn (fun z => ‖fderiv ℝ (φ ∘ g) z‖ ^ 2 + ‖fderiv ℝ (fun z => g z - φ (g z)) z‖ ^ 2) D := i1.add i2
  rw [integral_add i12 i4, integral_add i1 i2, integral_const_mul] at h1
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * π)⁻¹ by positivity)
  linarith

/-! ### The costs -/

/-- **The cut of a charge** with two values far apart. -/
theorem cost_split {E : ℕ → Plates N} (hE : ∀ i, Monotone fun t => E t i) {d : Charges N} (hd : finiteCost U E d) {c c' : ℤ}
    (h3 : 3 ≤ c' - c) (hv : ∀ i, d i = c ∨ d i = c') : ∃ f : ℤ → ℤ, f c' = f c + 1 ∧
      finiteCost U E (fun i => f (d i)) ∧ finiteCost U E (fun i => d i - f (d i)) ∧
      ∀ Λ : ℝ, (∃ t₀, ∀ t ≥ t₀, ∀ g, plateValues U (E t) (fun i => f (d i)) g → Λ ≤ energy (points U) g) →
        limitingCost U E (fun i => f (d i)) + limitingCost U E (fun i => d i - f (d i)) + 2 / 3 * Λ ≤ limitingCost U E d := by
  obtain ⟨φ, p1, p2, p3, e, p4, p5⟩ := exists_step h3
  have hcc : c' ≠ c := by omega
  let f : ℤ → ℤ := fun n => if n = c' then e + 1 else e
  have hf : ∀ i, φ (d i) = f (d i) := fun i => by
    rcases hv i with h | h
    · rw [h, p4]; simp only [f]; rw [ite_eq_right hcc.symm]
    · rw [h, p5]; simp only [f]; simp
  have cut : ∀ t g, plateValues U (E t) d g → plateValues U (E t) (fun i => f (d i)) (φ ∘ g) ∧
      plateValues U (E t) (fun i => d i - f (d i)) fun z => g z - φ (g z) := fun t g ⟨g1, g2, g3, g4⟩ => by
    have hs : Function.support (φ ∘ g) ⊆ Function.support g := fun z hz hz' => hz (by
      show φ (g z) = 0
      rw [show g z = 0 from hz', p2])
    have hs' : Function.support (fun z => g z - φ (g z)) ⊆ Function.support g := fun z hz hz' => hz (by
      show g z - φ (g z) = 0
      rw [show g z = 0 from hz', p2, sub_zero])
    refine ⟨⟨p1.comp g1, g2.comp_left p2, (closure_mono hs).trans g3, fun i => ?_⟩,
      ⟨g1.sub (p1.comp g1), g2.mono hs', (closure_mono hs').trans g3, fun i => ?_⟩⟩
    · obtain ⟨V, hV, hE, hVe⟩ := g4 i
      refine ⟨V, hV, hE, fun z hz => ?_⟩
      show φ (g z) = _
      rw [hVe hz]; exact hf i
    · obtain ⟨V, hV, hE, hVe⟩ := g4 i
      refine ⟨V, hV, hE, fun z hz => ?_⟩
      show g z - φ (g z) = _
      rw [hVe hz]
      simp only [hf i]
      push_cast; ring
  have x1 : ∀ t, ∃ g, plateValues U (E t) (fun i => f (d i)) g := fun t => (hd.1 t).elim fun g hg => ⟨_, (cut t g hg).1⟩
  have x2 : ∀ t, ∃ g, plateValues U (E t) (fun i => d i - f (d i)) g := fun t => (hd.1 t).elim fun g hg => ⟨_, (cut t g hg).2⟩
  have key : ∀ (Λ : ℝ) t, 0 ≤ Λ → (∀ g, plateValues U (E t) (fun i => f (d i)) g → Λ ≤ energy (points U) g) →
      plateCost U (E t) (fun i => f (d i)) + plateCost U (E t) (fun i => d i - f (d i)) + 2 / 3 * Λ ≤ limitingCost U E d := by
    intro Λ t hΛ h
    refine le_trans ?_ (le_csSup hd.2 ⟨t, rfl⟩ : plateCost U (E t) d ≤ _)
    obtain ⟨g₀, hg₀⟩ := hd.1 t
    refine le_csInf ⟨_, g₀, hg₀, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    have h1 := energy_split (D := points U) hg.1 hg.2.1 p1 p2 p3
    have h2 := N30_5FinMov.cost_le (cut t g hg).1
    have h4 := N30_5FinMov.cost_le (cut t g hg).2
    have h5 := h _ (cut t g hg).1
    linarith
  have nn : ∀ t (a : Charges N), (∃ g, plateValues U (E t) a g) → 0 ≤ plateCost U (E t) a := fun t a ⟨g, hg⟩ =>
    le_csInf ⟨_, g, hg, rfl⟩ (by rintro _ ⟨g', -, rfl⟩; exact N39_1.energy_nonneg _ _)
  have k0 := fun t => key 0 t le_rfl fun g _ => N39_1.energy_nonneg _ _
  have f1 : finiteCost U E (fun i => f (d i)) := ⟨x1, limitingCost U E d, by
    rintro _ ⟨t, rfl⟩
    have := k0 t; have := nn t _ (x2 t)
    show plateCost U (E t) _ ≤ _
    linarith⟩
  have f2 : finiteCost U E (fun i => d i - f (d i)) := ⟨x2, limitingCost U E d, by
    rintro _ ⟨t, rfl⟩
    have := k0 t; have := nn t _ (x1 t)
    show plateCost U (E t) _ ≤ _
    linarith⟩
  have hcf : f c' = f c + 1 := by simp only [f]; rw [ite_eq_right hcc.symm]; simp
  have mono : ∀ (a : Charges N), (∀ t, ∃ g, plateValues U (E t) a g) → Monotone (plateSeq U E a) := fun a ha t t' ht =>
    N30_3FinLi.cost_mono (fun i => hE i ht) (ha t')
  refine ⟨f, hcf, f1, f2, fun Λ ⟨t₀, ht₀⟩ => ?_⟩
  have l1 : Tendsto (plateSeq U E fun i => f (d i)) atTop (𝓝 (limitingCost U E fun i => f (d i))) :=
    tendsto_atTop_ciSup (mono _ x1) f1.2
  have l2 : Tendsto (plateSeq U E fun i => d i - f (d i)) atTop (𝓝 (limitingCost U E fun i => d i - f (d i))) :=
    tendsto_atTop_ciSup (mono _ x2) f2.2
  refine le_of_tendsto ((l1.add l2).add_const (2 / 3 * Λ)) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  by_cases hΛ : 0 ≤ Λ
  · exact key Λ t hΛ (ht₀ t ht)
  · have := k0 t
    show plateCost U (E t) _ + plateCost U (E t) _ + _ ≤ _
    linarith

/-! ### The weights -/

/-- **The product of two masses of a lattice law** whose difference can be cut. -/
theorem weight {p : ℝ} {B : Set (Charges N)} {Q : Charges N → ℝ} {k d v v' : Charges N} {ν : Measure (Charges N)}
    (h : latticeLaw p B Q k ν) (h0 : (0 : Charges N) ∈ B) (hd : d ∈ B) (hv : v ∈ B) (hv' : v' ∈ B) (hsum : v + v' = d) {Λ : ℝ}
    (hΛ : Q v + Q v' + 2 / 3 * Λ ≤ Q d) :
    (ν {k}).toReal * (ν {k + d}).toReal ≤ Real.exp (-(p ^ 2 / 3 * Λ)) := by
  obtain ⟨hν, hpos, L, hL⟩ := h
  have hp : ∀ a ∈ B, 0 < (ν {k + a}).toReal := fun a ha => ENNReal.toReal_pos ((hpos a).2 ha).ne' (measure_ne_top _ _)
  have h1 : ∀ a, (ν {k + a}).toReal ≤ 1 := fun a => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hk : 0 < (ν {k}).toReal := by have := hp 0 h0; rwa [add_zero] at this
  have hl : ∀ a ∈ B, Real.log (ν {k + a}).toReal = Real.log (ν {k}).toReal + ((∑ i, L i * a i) - p ^ 2 * Q a / 2) := fun a ha => by
    have := hL a ha
    rw [Real.log_div (hp a ha).ne' hk.ne'] at this
    linarith
  have hS : (∑ i, L i * (d i : ℝ)) = (∑ i, L i * (v i : ℝ)) + ∑ i, L i * (v' i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsum, Pi.add_apply]; push_cast; ring
  have n1 := Real.log_nonpos (hp v hv).le (h1 v)
  have n2 := Real.log_nonpos (hp v' hv').le (h1 v')
  rw [← Real.log_le_iff_le_exp (mul_pos hk (hp d hd)), Real.log_mul hk.ne' (hp d hd).ne']
  have e1 := hl d hd
  have e2 := hl v hv
  have e3 := hl v' hv'
  have := mul_le_mul_of_nonneg_left hΛ (sq_nonneg p)
  linarith

end IGBlueprint.Lib.N31_9Fin
