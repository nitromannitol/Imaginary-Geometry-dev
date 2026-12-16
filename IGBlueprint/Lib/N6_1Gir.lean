import IGBlueprint.Lib.N6_1Hel

/-!
# Node 6.1: Girsanov's theorem for a drift of bounded energy

For a progressive drift `θ` with `∫₀^∞ θ² ≤ b` (deterministically), the terminal densities of the
truncations `clampR m ∘ θ` converge in `L¹` (Hellinger bound, `one_sub_integral_sqrt_tail_le`), and
the limit `Z` is a probability density, positive a.s., with `E Z² ≤ e^b`, under which `B + ∫ θ` is a
Brownian motion of the filtration (`girsanov_energy`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Girsanov

/-! ### Truncation -/

/-- Truncation at level `m`. -/
def clampR (m x : ℝ) : ℝ := max (-m) (min m x)

theorem continuous_clampR (m : ℝ) : Continuous (clampR m) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampR_mem {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    (0 ≤ x → 0 ≤ clampR m x ∧ clampR m x ≤ x ∧ clampR m x ≤ m) ∧
      (x ≤ 0 → x ≤ clampR m x ∧ clampR m x ≤ 0 ∧ -m ≤ clampR m x) := by
  unfold clampR
  refine ⟨fun hx => ⟨?_, ?_, ?_⟩, fun hx => ⟨?_, ?_, ?_⟩⟩
  · exact le_max_of_le_right (le_min hm hx)
  · exact max_le (by linarith) (min_le_right _ _)
  · exact max_le (by linarith) (min_le_left _ _)
  · exact le_max_of_le_right (le_min (by linarith) le_rfl)
  · exact max_le (by linarith) ((min_le_right _ _).trans hx)
  · exact le_max_left _ _

theorem abs_clampR_le {m : ℝ} (hm : 0 ≤ m) (x : ℝ) : |clampR m x| ≤ m := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨a, -, c⟩ := (clampR_mem hm x).1 hx
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨a, b, c⟩ := (clampR_mem hm x).2 hx
    rw [abs_le]; constructor <;> linarith

theorem sq_clampR_le {m : ℝ} (hm : 0 ≤ m) (x : ℝ) : clampR m x ^ 2 ≤ x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨a, b, -⟩ := (clampR_mem hm x).1 hx
    nlinarith
  · obtain ⟨a, b, -⟩ := (clampR_mem hm x).2 hx
    nlinarith

theorem clampR_of_abs_le {m x : ℝ} (h : |x| ≤ m) : clampR m x = x := by
  rw [abs_le] at h
  unfold clampR
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The square above level `N`. -/
def tailSq (N x : ℝ) : ℝ := if N < |x| then x ^ 2 else 0

theorem measurable_tailSq (N : ℝ) : Measurable (tailSq N) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id.abs) (measurable_id.pow_const 2)
    measurable_const

theorem tailSq_nonneg (N x : ℝ) : 0 ≤ tailSq N x := by
  unfold tailSq; split_ifs <;> positivity

theorem tailSq_le (N x : ℝ) : tailSq N x ≤ x ^ 2 := by
  unfold tailSq; split_ifs
  · exact le_rfl
  · positivity

theorem sq_clampR_sub_le {N m k : ℝ} (hN : 0 ≤ N) (hm : N ≤ m) (hk : N ≤ k) (x : ℝ) :
    (clampR m x - clampR k x) ^ 2 ≤ tailSq N x := by
  unfold tailSq
  split_ifs with h
  · rcases le_total 0 x with hx | hx
    · obtain ⟨a, b, -⟩ := (clampR_mem (hN.trans hm) x).1 hx
      obtain ⟨c, d, -⟩ := (clampR_mem (hN.trans hk) x).1 hx
      nlinarith
    · obtain ⟨a, b, -⟩ := (clampR_mem (hN.trans hm) x).2 hx
      obtain ⟨c, d, -⟩ := (clampR_mem (hN.trans hk) x).2 hx
      nlinarith
  · replace h := not_lt.1 h
    rw [clampR_of_abs_le (h.trans hm), clampR_of_abs_le (h.trans hk)]
    simp

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {θ : ℝ≥0 → Ω → ℝ}

/-- The truncated drift. -/
def truncDrift (θ : ℝ≥0 → Ω → ℝ) (m : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω => clampR m (θ s ω)

theorem isStronglyProgressive_truncDrift (hθ : IsStronglyProgressive 𝓕 θ) (m : ℕ) :
    IsStronglyProgressive 𝓕 (truncDrift θ m) := fun i =>
  (continuous_clampR _).comp_stronglyMeasurable (hθ i)

theorem abs_truncDrift_le (m : ℕ) (t : ℝ≥0) (ω : Ω) : |truncDrift θ m t ω| ≤ m :=
  abs_clampR_le (Nat.cast_nonneg m) _

theorem isRiemannRegular_truncDrift (hreg : IsRiemannRegular P θ) (m : ℕ) :
    IsRiemannRegular P (truncDrift θ m) := by
  filter_upwards [hreg] with ω h
  filter_upwards [h] with u hu using (continuous_clampR _).continuousAt.comp_continuousWithinAt hu

theorem quadInt_truncDrift_le (hθ : IsStronglyProgressive 𝓕 θ)
    (hint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t)
    (m : ℕ) (t : ℝ≥0) (ω : Ω) : quadInt (truncDrift θ m) t ω ≤ quadInt θ t ω := by
  unfold quadInt truncDrift
  refine intervalIntegral.integral_mono_on t.coe_nonneg ?_ (hint ω t) fun u _ =>
    sq_clampR_le (Nat.cast_nonneg m) _
  exact intervalIntegrable_of_bdd
    (((continuous_clampR _).measurable.comp (measurable_time_of_progressive hθ ω)).pow_const 2)
    (C := (m : ℝ) ^ 2) (fun u => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampR_le (Nat.cast_nonneg m) _) 2)
    _ _

/-- **Fatou** for an almost surely convergent sequence with bounded integrals. -/
theorem lintegral_le_of_ae_tendsto {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : ℕ → Ω → ℝ≥0∞} {f : Ω → ℝ≥0∞} (hFm : ∀ n, AEMeasurable (F n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω))) {C : ℝ≥0∞}
    (hC : ∀ n, ∫⁻ ω, F n ω ∂P ≤ C) : ∫⁻ ω, f ω ∂P ≤ C := by
  calc ∫⁻ ω, f ω ∂P = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂P :=
        lintegral_congr_ae (by filter_upwards [hlim] with ω h using h.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂P) atTop := lintegral_liminf_le' hFm
    _ ≤ C := liminf_le_of_le ⟨0, by simp⟩ fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hC n)

/-! ### The energy above a level -/

/-- The energy of `θ` above level `N`. -/
def tailEnergy (θ : ℝ≥0 → Ω → ℝ) (N : ℝ) (ω : Ω) : ℝ :=
  ∫ u in Ioi (0 : ℝ), tailSq N (θ u.toNNReal ω)

theorem coe_natCast_nnreal (n : ℕ) : (((n : ℝ≥0) : ℝ)) = (n : ℝ) := NNReal.coe_natCast n

theorem tendsto_coe_nat_nnreal : Tendsto (fun n : ℕ => (((n : ℝ≥0) : ℝ))) atTop atTop := by
  simp only [coe_natCast_nnreal]; exact tendsto_natCast_atTop_atTop

section Energy

variable (hθ : IsStronglyProgressive 𝓕 θ)
  (hint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t)
  {b : ℝ} (hE : ∀ ω t, quadInt θ t ω ≤ b)

include hθ hint hE

theorem integrableOn_sq_Ioi (ω : Ω) :
    IntegrableOn (fun u : ℝ => θ u.toNNReal ω ^ 2) (Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := b) (a := 0)
    (b := fun n : ℕ => (((n : ℝ≥0) : ℝ))) (fun n => (hint ω _).1) tendsto_coe_nat_nnreal
    (Eventually.of_forall fun n => ?_)
  have e : (∫ x in (0 : ℝ)..(((n : ℝ≥0) : ℝ)), ‖θ x.toNNReal ω ^ 2‖) = quadInt θ n ω := by
    unfold quadInt
    congr 1; funext x; rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [e]; exact hE ω n

omit hE in
theorem measurable_tailSq_comp (N : ℝ) (ω : Ω) :
    Measurable fun u : ℝ => tailSq N (θ u.toNNReal ω) :=
  (measurable_tailSq N).comp (measurable_time_of_progressive hθ ω)

theorem integrableOn_tailSq (N : ℝ) (ω : Ω) :
    IntegrableOn (fun u : ℝ => tailSq N (θ u.toNNReal ω)) (Ioi 0) :=
  (integrableOn_sq_Ioi hθ hint hE ω).mono' (measurable_tailSq_comp hθ hint N ω).aestronglyMeasurable
    (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (tailSq_nonneg _ _)]; exact tailSq_le _ _)

theorem tailEnergy_nonneg (N : ℝ) (ω : Ω) : 0 ≤ tailEnergy θ N ω :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => tailSq_nonneg _ _

theorem quadInt_sub_le_tailEnergy {N : ℝ} (hN : 0 ≤ N) {m k : ℕ} (hm : N ≤ m) (hk : N ≤ k)
    (t : ℝ≥0) (ω : Ω) :
    quadInt (fun s ω => truncDrift θ m s ω - truncDrift θ k s ω) t ω ≤ tailEnergy θ N ω := by
  have hTi : IntegrableOn (fun u : ℝ => tailSq N (θ u.toNNReal ω)) (Ioi 0) :=
    integrableOn_tailSq hθ hint hE N ω
  unfold quadInt tailEnergy truncDrift
  calc ∫ u in (0 : ℝ)..(t : ℝ), (clampR m (θ u.toNNReal ω) - clampR k (θ u.toNNReal ω)) ^ 2
      ≤ ∫ u in (0 : ℝ)..(t : ℝ), tailSq N (θ u.toNNReal ω) := by
        refine intervalIntegral.integral_mono_on t.coe_nonneg ?_ ?_ fun u _ =>
          sq_clampR_sub_le hN hm hk _
        · refine intervalIntegrable_of_bdd ((((continuous_clampR _).measurable.comp
            (measurable_time_of_progressive hθ ω)).sub ((continuous_clampR _).measurable.comp
            (measurable_time_of_progressive hθ ω))).pow_const 2) (C := ((m : ℝ) + k) ^ 2)
            (fun u => ?_) _ _
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
            (abs_clampR_le (Nat.cast_nonneg m) _) (abs_clampR_le (Nat.cast_nonneg k) _))) 2
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).2
            (hTi.mono_set Ioc_subset_Ioi_self)
    _ ≤ ∫ u in Ioi (0 : ℝ), tailSq N (θ u.toNNReal ω) := by
        rw [intervalIntegral.integral_of_le t.coe_nonneg]
        exact setIntegral_mono_set hTi (ae_of_all _ fun _ => tailSq_nonneg _ _)
          (ae_of_all _ Ioc_subset_Ioi_self)

theorem measurable_tailEnergy (N : ℝ) : Measurable (tailEnergy θ N) := by
  have hm : ∀ n : ℕ, Measurable fun ω => ∫ u in (0 : ℝ)..(((n : ℝ≥0) : ℝ)),
      tailSq N (θ u.toNNReal ω) := fun n =>
    ((stronglyMeasurable_integral_comp hθ (measurable_tailSq N) n).measurable).mono (𝓕.le _) le_rfl
  exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω =>
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_tailSq hθ hint hE N ω)
      tendsto_coe_nat_nnreal)

theorem tendsto_tailEnergy (ω : Ω) :
    Tendsto (fun N : ℕ => tailEnergy θ N ω) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun N : ℕ => fun u : ℝ => tailSq N (θ u.toNNReal ω)) (f := fun _ => 0)
    (fun u : ℝ => θ u.toNNReal ω ^ 2)
    (fun N => (measurable_tailSq_comp hθ hint (N : ℝ) ω).aestronglyMeasurable)
    (integrableOn_sq_Ioi hθ hint hE ω)
    (fun N => ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (tailSq_nonneg _ _)]; exact tailSq_le _ _)
    (ae_of_all _ fun u => by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |θ u.toNNReal ω|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      unfold tailSq
      rw [if_neg (not_lt.2 (hN₀.le.trans (by exact_mod_cast hN)))])
  simpa [tailEnergy] using h

theorem tendsto_integral_min_tailEnergy [IsProbabilityMeasure P] :
    Tendsto (fun N : ℕ => ∫ ω, min 1 (tailEnergy θ N ω / 8) ∂P) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun N : ℕ => fun ω => min 1 (tailEnergy θ N ω / 8)) (f := fun _ => 0) (fun _ => 1)
    (fun N => (measurable_const.min ((measurable_tailEnergy hθ hint hE N).div_const 8)).aestronglyMeasurable)
    (integrable_const 1)
    (fun N => ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (by linarith [tailEnergy_nonneg hθ hint hE N ω]))]
      exact min_le_left _ _)
    (ae_of_all _ fun ω => by
      have := ((tendsto_tailEnergy hθ hint hE ω).div_const 8).min (tendsto_const_nhds (x := (1:ℝ)))
      simpa [min_comm] using this)
  simpa using h

end Energy

/-! ### The Cauchy estimate -/

section Cauchy

variable [IsProbabilityMeasure P] [hB : IsFilteredPreBrownian B 𝓕 P]
  (hθ : IsStronglyProgressive 𝓕 θ) (hreg : IsRiemannRegular P θ)
  (hint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t)
  {b : ℝ} (hE : ∀ ω t, quadInt θ t ω ≤ b)

include hB hθ hreg hint hE

/-- The terminal density of the truncation at level `m`. -/
abbrev tdens (P : Measure Ω) (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) (B θ : ℝ≥0 → Ω → ℝ) (m : ℕ) :
    Ω → ℝ :=
  tailDensity P 𝓕 B (truncDrift θ m)

omit hB hreg in
theorem energy_truncDrift (m : ℕ) : ∀ᵐ ω ∂P, ∀ t, quadInt (truncDrift θ m) t ω ≤ b :=
  ae_of_all _ fun ω t => (quadInt_truncDrift_le hθ hint m t ω).trans (hE ω t)

theorem tdens_props (m : ℕ) :
    Measurable (tdens P 𝓕 B θ m) ∧ Integrable (tdens P 𝓕 B θ m) P ∧
      (∀ᵐ ω ∂P, 0 ≤ tdens P 𝓕 B θ m ω) ∧ ∫ ω, tdens P 𝓕 B θ m ω ∂P = 1 ∧
      Integrable (fun ω => tdens P 𝓕 B θ m ω ^ 2) P ∧
      ∫ ω, tdens P 𝓕 B θ m ω ^ 2 ∂P ≤ Real.exp b := by
  have h1 := isStronglyProgressive_truncDrift hθ m
  have h2 : ∀ t ω, |truncDrift θ m t ω| ≤ m := abs_truncDrift_le m
  have h3 := isRiemannRegular_truncDrift hreg m
  have h4 := energy_truncDrift (P := P) hθ hint hE m
  obtain ⟨i2, s2⟩ := integral_sq_tailDensity_le (B := B) h1 h2 h3 h4
  exact ⟨measurable_tailDensity, integrable_tailDensity (B := B) h1 h2 h3 h4,
    ae_tailDensity_nonneg (B := B) h1 h2 h3 h4, integral_tailDensity (B := B) h1 h2 h3 h4, i2, s2⟩

/-- **The Cauchy estimate** for the square roots of the truncated terminal densities. -/
theorem integral_sq_sqrt_sub_le {N m k : ℕ} (hm : N ≤ m) (hk : N ≤ k) :
    ∫ ω, (√(tdens P 𝓕 B θ m ω) - √(tdens P 𝓕 B θ k ω)) ^ 2 ∂P ≤
      2 * (Real.exp (b / 2) * √(∫ ω, min 1 (tailEnergy θ N ω / 8) ∂P)) := by
  obtain ⟨m1, i1, p1, e1, -, -⟩ := tdens_props (B := B) hθ hreg hint hE m
  obtain ⟨m2, i2, p2, e2, -, -⟩ := tdens_props (B := B) hθ hreg hint hE k
  have hH := one_sub_integral_sqrt_tail_le (B := B) (isStronglyProgressive_truncDrift hθ m)
    (isStronglyProgressive_truncDrift hθ k) (abs_truncDrift_le m) (abs_truncDrift_le k)
    (isRiemannRegular_truncDrift hreg m) (isRiemannRegular_truncDrift hreg k)
    (energy_truncDrift (P := P) hθ hint hE m) (energy_truncDrift (P := P) hθ hint hE k)
    (measurable_tailEnergy hθ hint hE N) (tailEnergy_nonneg hθ hint hE N)
    (ae_of_all _ fun ω n => quadInt_sub_le_tailEnergy hθ hint hE (Nat.cast_nonneg N)
      (by exact_mod_cast hm) (by exact_mod_cast hk) n ω)
  have hsqi : Integrable (fun ω => √(tdens P 𝓕 B θ m ω * tdens P 𝓕 B θ k ω)) P := by
    refine ((i1.add i2).div_const 2).mono' ((m1.mul m2).sqrt.aestronglyMeasurable) ?_
    filter_upwards [p1, p2] with ω a b
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_mul_le_half_add a b
  have heq : (fun ω => (√(tdens P 𝓕 B θ m ω) - √(tdens P 𝓕 B θ k ω)) ^ 2) =ᵐ[P]
      fun ω => tdens P 𝓕 B θ m ω + tdens P 𝓕 B θ k ω -
        2 * √(tdens P 𝓕 B θ m ω * tdens P 𝓕 B θ k ω) := by
    filter_upwards [p1, p2] with ω a b
    rw [sub_sq, Real.sq_sqrt a, Real.sq_sqrt b, Real.sqrt_mul a]
    ring
  rw [integral_congr_ae heq, integral_sub (by exact i1.add i2) (hsqi.const_mul 2),
    integral_add i1 i2,
    integral_const_mul, e1, e2]
  linarith

end Cauchy

/-! ### The limit density -/

section Limit

variable [IsProbabilityMeasure P] [hB : IsFilteredPreBrownian B 𝓕 P]
  (hθ : IsStronglyProgressive 𝓕 θ) (hreg : IsRiemannRegular P θ)
  (hint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t)
  {b : ℝ} (hE : ∀ ω t, quadInt θ t ω ≤ b)

include hB hθ hreg hint hE

/-- The positive part of the truncated terminal density. -/
def pdens (P : Measure Ω) (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) (B θ : ℝ≥0 → Ω → ℝ) (m : ℕ) :
    Ω → ℝ := fun ω => max 0 (tdens P 𝓕 B θ m ω)

omit [IsProbabilityMeasure P] hB hθ hreg hint hE in
theorem pdens_nonneg (m : ℕ) (ω : Ω) : 0 ≤ pdens P 𝓕 B θ m ω := le_max_left _ _

omit [IsProbabilityMeasure P] hB hθ hreg hint hE in
theorem ofReal_pdens (m : ℕ) (ω : Ω) :
    ENNReal.ofReal (pdens P 𝓕 B θ m ω) = ENNReal.ofReal (tdens P 𝓕 B θ m ω) := by
  unfold pdens
  rcases le_total 0 (tdens P 𝓕 B θ m ω) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

theorem pdens_ae_eq (m : ℕ) : pdens P 𝓕 B θ m =ᵐ[P] tdens P 𝓕 B θ m := by
  obtain ⟨-, -, p, -⟩ := tdens_props (B := B) hθ hreg hint hE m
  filter_upwards [p] with ω h using max_eq_right h

theorem pdens_props (m : ℕ) :
    Measurable (pdens P 𝓕 B θ m) ∧ Integrable (pdens P 𝓕 B θ m) P ∧
      ∫ ω, pdens P 𝓕 B θ m ω ∂P = 1 ∧ Integrable (fun ω => pdens P 𝓕 B θ m ω ^ 2) P ∧
      ∫ ω, pdens P 𝓕 B θ m ω ^ 2 ∂P ≤ Real.exp b := by
  obtain ⟨m1, i1, -, e1, i2, e2⟩ := tdens_props (B := B) hθ hreg hint hE m
  have hae := pdens_ae_eq (B := B) hθ hreg hint hE m
  have hae2 : (fun ω => pdens P 𝓕 B θ m ω ^ 2) =ᵐ[P] fun ω => tdens P 𝓕 B θ m ω ^ 2 := by
    filter_upwards [hae] with ω h; rw [h]
  refine ⟨measurable_const.max m1, i1.congr hae.symm, by rw [integral_congr_ae hae, e1],
    i2.congr hae2.symm, by rw [integral_congr_ae hae2]; exact e2⟩

/-- The square root of the truncated density, in `L²`. -/
theorem memLp_sqrt_pdens (m : ℕ) : MemLp (fun ω => √(pdens P 𝓕 B θ m ω)) 2 P := by
  obtain ⟨m1, i1, -, -, -⟩ := pdens_props (B := B) hθ hreg hint hE m
  refine (memLp_two_iff_integrable_sq m1.sqrt.aestronglyMeasurable).2 ?_
  refine i1.congr (ae_of_all _ fun ω => ?_)
  exact (Real.sq_sqrt (pdens_nonneg m ω)).symm

omit [IsProbabilityMeasure P] hB hθ hreg hint hE in
/-- The `L²` class of the square root of the truncated density. -/
def rootLp (P : Measure Ω) (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) (B θ : ℝ≥0 → Ω → ℝ) (m : ℕ) :
    Lp ℝ 2 P :=
  open Classical in if h : MemLp (fun ω => √(pdens P 𝓕 B θ m ω)) 2 P then h.toLp _ else 0

theorem rootLp_eq (m : ℕ) :
    rootLp P 𝓕 B θ m = (memLp_sqrt_pdens (B := B) hθ hreg hint hE m).toLp _ := by
  rw [rootLp, dite_cond_eq_true (eq_true (memLp_sqrt_pdens (B := B) hθ hreg hint hE m))]

theorem integral_sq_sqrt_pdens_sub_le {N m k : ℕ} (hm : N ≤ m) (hk : N ≤ k) :
    ∫ ω, (√(pdens P 𝓕 B θ m ω) - √(pdens P 𝓕 B θ k ω)) ^ 2 ∂P ≤
      2 * (Real.exp (b / 2) * √(∫ ω, min 1 (tailEnergy θ N ω / 8) ∂P)) := by
  refine le_of_eq_of_le (integral_congr_ae ?_) (integral_sq_sqrt_sub_le (B := B) hθ hreg hint hE hm hk)
  filter_upwards [pdens_ae_eq (B := B) hθ hreg hint hE m, pdens_ae_eq (B := B) hθ hreg hint hE k] with ω a c
  rw [a, c]

theorem dist_rootLp_le {N m k : ℕ} (hm : N ≤ m) (hk : N ≤ k) :
    dist (rootLp P 𝓕 B θ m) (rootLp P 𝓕 B θ k) ≤
      √(2 * (Real.exp (b / 2) * √(∫ ω, min 1 (tailEnergy θ N ω / 8) ∂P))) := by
  rw [dist_eq_norm, rootLp_eq (B := B) hθ hreg hint hE, rootLp_eq (B := B) hθ hreg hint hE,
    ← MemLp.toLp_sub, Lp.norm_toLp,
    InteractingSLE.Girsanov.eLpNorm_two_eq_sqrt ((memLp_sqrt_pdens (B := B) hθ hreg hint hE m).sub
      (memLp_sqrt_pdens (B := B) hθ hreg hint hE k)), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (integral_sq_sqrt_pdens_sub_le (B := B) hθ hreg hint hE hm hk)

omit hB hreg in
theorem tendsto_bound :
    Tendsto (fun N : ℕ => √(2 * (Real.exp (b / 2) * √(∫ ω, min 1 (tailEnergy θ N ω / 8) ∂P))))
      atTop (𝓝 0) := by
  have h := tendsto_integral_min_tailEnergy (P := P) hθ hint hE
  have h2 := ((Real.continuous_sqrt.tendsto 0).comp h).const_mul (Real.exp (b / 2))
  have h3 := (Real.continuous_sqrt.tendsto _).comp (h2.const_mul 2)
  have e : √(2 * (Real.exp (b / 2) * √0)) = 0 := by simp
  rw [e] at h3
  exact h3

theorem cauchySeq_rootLp : CauchySeq (rootLp P 𝓕 B θ) :=
  cauchySeq_of_le_tendsto_0 _ (fun _ _ _ hm hk => dist_rootLp_le (B := B) hθ hreg hint hE hm hk)
    (tendsto_bound (P := P) hθ hint hE)

theorem lintegral_inv_tdens_le (m : ℕ) :
    ∫⁻ ω, (ENNReal.ofReal (tdens P 𝓕 B θ m ω))⁻¹ ∂P ≤ ENNReal.ofReal (Real.exp b) := by
  have h1 := isStronglyProgressive_truncDrift hθ m
  have h2 : ∀ t ω, |truncDrift θ m t ω| ≤ m := abs_truncDrift_le m
  have h3 := isRiemannRegular_truncDrift hreg m
  have h4 := energy_truncDrift (P := P) hθ hint hE m
  refine lintegral_le_of_ae_tendsto (F := fun n ω => (ENNReal.ofReal
    (densAt P 𝓕 B (truncDrift θ m) n ω))⁻¹) (fun n => ?_) ?_ (fun n => ?_)
  · exact ((((stronglyMeasurable_doleansDensity (B := B) h1 h2 h3 n).measurable.mono (𝓕.le _)
      le_rfl)).ennreal_ofReal.inv).aemeasurable
  · filter_upwards [ae_tendsto_densAt (B := B) h1 h2 h3 h4] with ω h
    exact tendsto_inv_iff.2 ((ENNReal.continuous_ofReal.tendsto _).comp h)
  · have e : ∀ ω, (ENNReal.ofReal (densAt P 𝓕 B (truncDrift θ m) n ω))⁻¹ =
        ENNReal.ofReal (doleansDensity P 𝓕 B (truncDrift θ m) n ω)⁻¹ := fun ω =>
      (ENNReal.ofReal_inv_of_pos (doleansDensity_pos _ ω)).symm
    simp only [e]
    exact lintegral_inv_doleansDensity_le hB h1 h2 h3 n (by filter_upwards [h4] with ω h using h n)

/-- **The limit density** of the truncations: a probability density, positive a.s., with
`E Z² ≤ e^b`, the `L¹` limit of the truncated terminal densities. -/
theorem exists_limit_density :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧ Integrable Z P ∧ ∫ ω, Z ω ∂P = 1 ∧
      Integrable (fun ω => Z ω ^ 2) P ∧ ∫ ω, Z ω ^ 2 ∂P ≤ Real.exp b ∧ (∀ᵐ ω ∂P, 0 < Z ω) ∧
      Tendsto (fun m => ∫ ω, |pdens P 𝓕 B θ m ω - Z ω| ∂P) atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete (cauchySeq_rootLp (B := B) hθ hreg hint hE)
  set s : Ω → ℝ := ⇑S
  have hsm : Measurable s := (Lp.stronglyMeasurable S).measurable
  have hsL : MemLp s 2 P := Lp.memLp S
  have hs2 : Integrable (fun ω => s ω ^ 2) P := hsL.integrable_sq
  set r : ℕ → Ω → ℝ := fun m ω => √(pdens P 𝓕 B θ m ω)
  have hrL : ∀ m, MemLp (r m) 2 P := memLp_sqrt_pdens (B := B) hθ hreg hint hE
  have hr : ∀ m, ⇑(rootLp P 𝓕 B θ m) =ᵐ[P] r m := fun m => by
    rw [rootLp_eq (B := B) hθ hreg hint hE m]; exact MemLp.coeFn_toLp _
  have hpr : ∀ m ω, pdens P 𝓕 B θ m ω = r m ω ^ 2 := fun m ω =>
    (Real.sq_sqrt (pdens_nonneg m ω)).symm
  have hr2 : ∀ m, ∫ ω, r m ω ^ 2 ∂P = 1 := fun m => by
    rw [← (pdens_props (B := B) hθ hreg hint hE m).2.2.1]
    exact integral_congr_ae (ae_of_all _ fun ω => (hpr m ω).symm)
  have hnorm : ∀ m, ‖rootLp P 𝓕 B θ m - S‖ = √(∫ ω, (r m ω - s ω) ^ 2 ∂P) := fun m => by
    rw [Lp.norm_def]
    have he : ⇑(rootLp P 𝓕 B θ m - S) =ᵐ[P] r m - s := by
      filter_upwards [Lp.coeFn_sub (rootLp P 𝓕 B θ m) S, hr m] with ω a c
      rw [a, Pi.sub_apply, c]; rfl
    rw [eLpNorm_congr_ae he, InteractingSLE.Girsanov.eLpNorm_two_eq_sqrt ((hrL m).sub hsL),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rfl
  have hS0 : Tendsto (fun m => √(∫ ω, (r m ω - s ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    have := tendsto_iff_norm_sub_tendsto_zero.1 hS
    simpa only [hnorm] using this
  set Z : Ω → ℝ := fun ω => s ω ^ 2
  -- the L¹ estimate
  have hL1 : ∀ m, ∫ ω, |pdens P 𝓕 B θ m ω - Z ω| ∂P ≤
      √(∫ ω, (r m ω - s ω) ^ 2 ∂P) * √(2 + 2 * ∫ ω, s ω ^ 2 ∂P) := fun m => by
    have hrm : Measurable (r m) := (pdens_props (B := B) hθ hreg hint hE m).1.sqrt
    have hd2 : Integrable (fun ω => (r m ω - s ω) ^ 2) P := ((hrL m).sub hsL).integrable_sq
    have hr2i : Integrable (fun ω => r m ω ^ 2) P := (hrL m).integrable_sq
    have hg2 : Integrable (fun ω => (|r m ω| + |s ω|) ^ 2) P :=
      ((hr2i.const_mul 2).add (hs2.const_mul 2)).mono'
        ((hrm.abs.add hsm.abs).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have := sq_nonneg (|r m ω| - |s ω|)
          simp only [Pi.add_apply] at this ⊢
          nlinarith [sq_abs (r m ω), sq_abs (s ω)])
    have hf2 : Integrable (fun ω => |r m ω - s ω| ^ 2) P := hd2.congr (ae_of_all _ fun ω => by
      simp only [sq_abs])
    have hfg : Integrable (fun ω => |r m ω - s ω| * (|r m ω| + |s ω|)) P :=
      ((hf2.add hg2).div_const 2).mono' ((hrm.sub hsm).abs.mul
        (hrm.abs.add hsm.abs)).aestronglyMeasurable (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (by positivity)]
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (|r m ω - s ω| - (|r m ω| + |s ω|))])
    have hCS := IGBlueprint.Lib.N6_1.integral_mul_le_sqrt (P := P)
      (f := fun ω => |r m ω - s ω|) (g := fun ω => |r m ω| + |s ω|)
      (ae_of_all _ fun ω => abs_nonneg _) (ae_of_all _ fun ω => by positivity)
      (hrm.sub hsm).abs.aestronglyMeasurable (hrm.abs.add hsm.abs).aestronglyMeasurable hf2 hg2
    calc ∫ ω, |pdens P 𝓕 B θ m ω - Z ω| ∂P ≤ ∫ ω, |r m ω - s ω| * (|r m ω| + |s ω|) ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hfg
            (ae_of_all _ fun ω => ?_)
          simp only [hpr, Z]
          rw [sq_sub_sq, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ √(∫ ω, |r m ω - s ω| ^ 2 ∂P) * √(∫ ω, (|r m ω| + |s ω|) ^ 2 ∂P) := hCS
      _ ≤ √(∫ ω, (r m ω - s ω) ^ 2 ∂P) * √(2 + 2 * ∫ ω, s ω ^ 2 ∂P) := by
          refine mul_le_mul (le_of_eq (by simp only [sq_abs])) (Real.sqrt_le_sqrt ?_)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have e : 2 + 2 * ∫ ω, s ω ^ 2 ∂P = ∫ ω, (2 * r m ω ^ 2 + 2 * s ω ^ 2) ∂P := by
            rw [integral_add (hr2i.const_mul 2) (hs2.const_mul 2), integral_const_mul,
              integral_const_mul, hr2 m]; ring
          rw [e]
          refine integral_mono hg2 ((hr2i.const_mul 2).add (hs2.const_mul 2)) fun ω => ?_
          have := sq_nonneg (|r m ω| - |s ω|)
          simp only [Pi.add_apply]
          nlinarith [sq_abs (r m ω), sq_abs (s ω)]
  have hconv : Tendsto (fun m => ∫ ω, |pdens P 𝓕 B θ m ω - Z ω| ∂P) atTop (𝓝 0) := by
    have h0 := hS0.mul_const (√(2 + 2 * ∫ ω, s ω ^ 2 ∂P))
    rw [zero_mul] at h0
    exact squeeze_zero (fun m => integral_nonneg fun _ => abs_nonneg _) hL1 h0
  have hZm : Measurable Z := hsm.pow_const 2
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => sq_nonneg _
  have hZi : Integrable Z P := hs2
  -- total mass
  have hint1 : ∫ ω, Z ω ∂P = 1 := by
    have h : Tendsto (fun m => ∫ ω, pdens P 𝓕 B θ m ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hconv
      rw [← integral_sub (pdens_props (B := B) hθ hreg hint hE m).2.1 hZi]
      exact norm_integral_le_integral_norm _
    have h1 : Tendsto (fun m => ∫ ω, pdens P 𝓕 B θ m ω ∂P) atTop (𝓝 1) := by
      simp only [fun m => (pdens_props (B := B) hθ hreg hint hE m).2.2.1]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h h1
  -- an almost surely convergent subsequence
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hS).exists_seq_tendsto_ae
  have hae : ∀ᵐ ω ∂P, Tendsto (fun i => pdens P 𝓕 B θ (ns i) ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [hns, ae_all_iff.2 hr] with ω h hall
    have h' : Tendsto (fun i => r (ns i) ω) atTop (𝓝 (s ω)) := by
      refine h.congr fun i => ?_
      exact hall (ns i)
    simp only [hpr]
    exact h'.pow 2
  -- second moment
  have hZ2l : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P ≤ ENNReal.ofReal (Real.exp b) := by
    refine lintegral_le_of_ae_tendsto (F := fun i ω => ENNReal.ofReal (pdens P 𝓕 B θ (ns i) ω ^ 2))
      (fun i => (((pdens_props (B := B) hθ hreg hint hE (ns i)).1.pow_const 2).ennreal_ofReal
        ).aemeasurable) ?_ fun i => ?_
    · filter_upwards [hae] with ω h
      exact (ENNReal.continuous_ofReal.tendsto _).comp (h.pow 2)
    · obtain ⟨-, -, -, i2, e2⟩ := pdens_props (B := B) hθ hreg hint hE (ns i)
      rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal e2
  have hZ2 : Integrable (fun ω => Z ω ^ 2) P := by
    refine ⟨(hZm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact hZ2l.trans_lt ENNReal.ofReal_lt_top
  have hZ2b : ∫ ω, Z ω ^ 2 ∂P ≤ Real.exp b := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos b).le,
      ofReal_integral_eq_lintegral_ofReal hZ2 (ae_of_all _ fun _ => sq_nonneg _)]
    exact hZ2l
  -- positivity
  have hinv : ∫⁻ ω, (ENNReal.ofReal (Z ω))⁻¹ ∂P ≤ ENNReal.ofReal (Real.exp b) := by
    refine lintegral_le_of_ae_tendsto
      (F := fun i ω => (ENNReal.ofReal (pdens P 𝓕 B θ (ns i) ω))⁻¹)
      (fun i => ((pdens_props (B := B) hθ hreg hint hE (ns i)).1.ennreal_ofReal.inv).aemeasurable)
      ?_ fun i => ?_
    · filter_upwards [hae] with ω h
      exact tendsto_inv_iff.2 ((ENNReal.continuous_ofReal.tendsto _).comp h)
    · simp only [ofReal_pdens]
      exact lintegral_inv_tdens_le (B := B) hθ hreg hint hE (ns i)
  have hpos : ∀ᵐ ω ∂P, 0 < Z ω := by
    filter_upwards [ae_lt_top' hZm.ennreal_ofReal.inv.aemeasurable
      (hinv.trans_lt ENNReal.ofReal_lt_top).ne] with ω h
    change (ENNReal.ofReal (Z ω))⁻¹ < ⊤ at h
    rw [ENNReal.inv_lt_top, ENNReal.ofReal_pos] at h
    exact h
  exact ⟨Z, hZm, hZ0, hZi, hint1, hZ2, hZ2b, hpos, hconv⟩

end Limit

/-! ### Girsanov's theorem for a drift of bounded energy -/

section Final

theorem intervalIntegrable_drift (hθ : IsStronglyProgressive 𝓕 θ)
    (hint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t)
    (ω : Ω) (a c : ℝ) : IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω) volume a c := by
  have h2 : ∀ t, IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω) volume 0 t := fun t => by
    refine ((intervalIntegrable_const (c := (1 : ℝ))).add (hint ω t)).mono_fun
      (measurable_time_of_progressive hθ ω).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    show ‖θ u.toNNReal ω‖ ≤ ‖1 + θ u.toNNReal ω ^ 2‖
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    nlinarith [abs_nonneg (θ u.toNNReal ω), sq_abs (θ u.toNNReal ω), sq_nonneg (|θ u.toNNReal ω| - 1)]
  exact (h2 a).symm.trans (h2 c)

theorem tendsto_drift_truncDrift (hθ : IsStronglyProgressive 𝓕 θ)
    (hint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t)
    (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun m => drift (truncDrift θ m) t ω) atTop (𝓝 (drift θ t ω)) := by
  unfold drift truncDrift
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun u => |θ u.toNNReal ω|) (Eventually.of_forall fun m =>
      ((continuous_clampR _).measurable.comp (measurable_time_of_progressive hθ ω)).aestronglyMeasurable)
    (Eventually.of_forall fun m => ae_of_all _ fun u _ => ?_)
    (intervalIntegrable_drift hθ hint ω 0 t).abs (ae_of_all _ fun u _ => ?_)
  · rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    exact sq_clampR_le (Nat.cast_nonneg m) _
  · obtain ⟨m₀, hm₀⟩ := exists_nat_ge |θ u.toNNReal ω|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    exact (clampR_of_abs_le (hm₀.trans (by exact_mod_cast hm))).symm

theorem continuous_drift (hθ : IsStronglyProgressive 𝓕 θ)
    (hint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t)
    (ω : Ω) : Continuous fun t : ℝ≥0 => drift θ t ω :=
  (intervalIntegral.continuous_primitive (intervalIntegrable_drift hθ hint ω) 0).comp
    NNReal.continuous_coe

/-- **Girsanov's theorem for a drift of bounded energy.** If `∫₀^∞ θ² ≤ b` for every path, there
is a probability density `Z > 0` with `E Z² ≤ e^b` under which `B + ∫ θ` is a Brownian motion of
the filtration. -/
theorem girsanov_energy (hBF : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ᵐ ω ∂P, Continuous fun t => B t ω)
    (hθ : IsStronglyProgressive 𝓕 θ) (hreg : IsRiemannRegular P θ)
    (hint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t)
    {b : ℝ} (hE : ∀ ω t, quadInt θ t ω ≤ b) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧ Integrable Z P ∧ ∫ ω, Z ω ∂P = 1 ∧
      Integrable (fun ω => Z ω ^ 2) P ∧ ∫ ω, Z ω ^ 2 ∂P ≤ Real.exp b ∧ (∀ᵐ ω ∂P, 0 < Z ω) ∧
      IsFilteredBrownianReal 𝓕 (girsanovProcess B θ) (weight P Z) := by
  have : IsProbabilityMeasure P := hBF.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hB : IsFilteredPreBrownian B 𝓕 P := isFilteredPreBrownian_of_isFilteredBrownianReal hBF
  obtain ⟨Z, hZm, hZ0, hZi, hZ1, hZ2, hZ2b, hpos, hconv⟩ :=
    exists_limit_density (B := B) hθ hreg hint hE
  refine ⟨Z, hZm, hZ0, hZi, hZ1, hZ2, hZ2b, hpos, ?_⟩
  refine isFilteredBrownianReal_of_tendsto P (Zs := pdens P 𝓕 B θ)
    (fun m => (pdens_props (B := B) hθ hreg hint hE m).1) hZm pdens_nonneg hZ0
    (fun m => (pdens_props (B := B) hθ hreg hint hE m).2.1) hZi hconv
    (Xs := fun m => girsanovProcess B (truncDrift θ m)) (fun m => ?_) (fun t => ?_) ?_ ?_
  · have h := (isFilteredBrownianReal_girsanovTail hBF (isStronglyProgressive_truncDrift hθ m)
      (abs_truncDrift_le m) (isRiemannRegular_truncDrift hreg m)
      (energy_truncDrift (P := P) hθ hint hE m)).2
    have e : girsanovMeasureTail P 𝓕 B (truncDrift θ m) = weight P (pdens P 𝓕 B θ m) := by
      unfold girsanovMeasureTail weight
      congr 1; funext ω; exact (ofReal_pdens m ω).symm
    rwa [e] at h
  · exact ae_of_all _ fun ω => (tendsto_drift_truncDrift hθ hint t ω).const_add _
  · exact fun t => ((stronglyAdapted_girsanovProcess (B := B) (P := P) hθ) t).measurable
  · filter_upwards [hBc] with ω h
    exact h.add (continuous_drift hθ hint ω)

end Final

end IGBlueprint.Lib.N6_1
