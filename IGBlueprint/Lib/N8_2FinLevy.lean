import IGBlueprint.Lib.MathlibAll

/-!
# Node 8.2: conditional expectations along a decreasing filtration with trivial tail

`levy_down`: if `𝒢 n` decreases and every event measurable for all `𝒢 n` has probability zero or
one, then `E[g | 𝒢 n] → E g` in `L¹` for bounded measurable `g`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N8_2Fin

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝒢 : ℕ → MeasurableSpace Ω} {g : Ω → ℝ} {C : ℝ}

theorem abs_condExp_le (hb : ∀ ω, |g ω| ≤ C) (m' : MeasurableSpace Ω) :
    ∀ᵐ ω ∂P, |(P[g | m']) ω| ≤ C :=
  ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hb)

variable [IsProbabilityMeasure P]

theorem int_mul (hb : ∀ ω, |g ω| ≤ C) (m₁ m₂ : MeasurableSpace Ω) :
    Integrable (fun ω => (P[g | m₁]) ω * (P[g | m₂]) ω) P :=
  integrable_condExp.mul_bdd (c := C)
    integrable_condExp.aestronglyMeasurable (abs_condExp_le hb m₂)

theorem integral_mul_condExp (hle : ∀ n, 𝒢 n ≤ m) (hanti : Antitone 𝒢)
    (hb : ∀ ω, |g ω| ≤ C) {n k : ℕ} (h : n ≤ k) :
    ∫ ω, (P[g | 𝒢 n]) ω * (P[g | 𝒢 k]) ω ∂P
      = ∫ ω, (P[g | 𝒢 k]) ω * (P[g | 𝒢 k]) ω ∂P := by
  have h1 : P[P[g | 𝒢 n] * P[g | 𝒢 k] | 𝒢 k] =ᵐ[P] P[g | 𝒢 k] * P[g | 𝒢 k] := by
    refine (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
      (int_mul hb _ _) integrable_condExp).trans ?_
    filter_upwards [condExp_condExp_of_le (μ := P) (f := g) (hanti h) (hle n)] with ω hω
    simp only [Pi.mul_apply, hω]
  have h2 := integral_congr_ae h1
  rw [integral_condExp (hle k)] at h2
  simpa only [Pi.mul_apply] using h2

omit [IsProbabilityMeasure P] in
theorem int3 {a b c : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P) :
    ∫ ω, (a ω - b ω + c ω) ∂P = ∫ ω, a ω ∂P - ∫ ω, b ω ∂P + ∫ ω, c ω ∂P := by
  have h1 := integral_add (ha.sub hb) hc
  have h2 := integral_sub ha hb
  simp only [Pi.sub_apply] at h1
  rw [h1, h2]

theorem integral_sub_sq (hle : ∀ n, 𝒢 n ≤ m) (hanti : Antitone 𝒢)
    (hb : ∀ ω, |g ω| ≤ C) {n k : ℕ} (h : n ≤ k) :
    ∫ ω, ((P[g | 𝒢 n]) ω - (P[g | 𝒢 k]) ω) ^ 2 ∂P
      = ∫ ω, (P[g | 𝒢 n]) ω * (P[g | 𝒢 n]) ω ∂P - ∫ ω, (P[g | 𝒢 k]) ω * (P[g | 𝒢 k]) ω ∂P := by
  have e : (fun ω => ((P[g | 𝒢 n]) ω - (P[g | 𝒢 k]) ω) ^ 2) = fun ω =>
      (P[g | 𝒢 n]) ω * (P[g | 𝒢 n]) ω - 2 * ((P[g | 𝒢 n]) ω * (P[g | 𝒢 k]) ω)
        + (P[g | 𝒢 k]) ω * (P[g | 𝒢 k]) ω := by
    funext ω; ring
  rw [e, int3 (int_mul hb _ _) ((int_mul hb _ _).const_mul 2) (int_mul hb _ _),
    integral_const_mul, integral_mul_condExp hle hanti hb h]
  ring

theorem memLp_condExp (hb : ∀ ω, |g ω| ≤ C) (m' : MeasurableSpace Ω) : MemLp (P[g | m']) 2 P :=
  MemLp.of_bound integrable_condExp.aestronglyMeasurable C (abs_condExp_le hb m')

theorem dist_sq (hb : ∀ ω, |g ω| ≤ C) (n k : ℕ) :
    dist ((memLp_condExp (P := P) hb (𝒢 n)).toLp _) ((memLp_condExp hb (𝒢 k)).toLp _) ^ 2
      = ∫ ω, ((P[g | 𝒢 n]) ω - (P[g | 𝒢 k]) ω) ^ 2 ∂P := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [((memLp_condExp (P := P) hb (𝒢 n)).sub (memLp_condExp hb (𝒢 k))).coeFn_toLp]
    with ω hω
  rw [hω]
  simp [pow_two]

theorem exists_subseq (hle : ∀ n, 𝒢 n ≤ m) (hanti : Antitone 𝒢) (hb : ∀ ω, |g ω| ≤ C) :
    ∃ (h : Ω → ℝ) (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun j => (P[g | 𝒢 (ns j)]) ω) atTop (𝓝 (h ω)) := by
  set F : ℕ → Lp ℝ 2 P := fun n => (memLp_condExp (P := P) hb (𝒢 n)).toLp _
  set a : ℕ → ℝ := fun n => ∫ ω, (P[g | 𝒢 n]) ω * (P[g | 𝒢 n]) ω ∂P
  have ha : Antitone a := fun n k h => by
    have := integral_sub_sq (P := P) hle hanti hb h
    have h0 : 0 ≤ ∫ ω, ((P[g | 𝒢 n]) ω - (P[g | 𝒢 k]) ω) ^ 2 ∂P :=
      integral_nonneg fun ω => sq_nonneg _
    simp only [a]; linarith
  have hbd : BddBelow (range a) := ⟨0, by
    rintro _ ⟨n, rfl⟩; exact integral_nonneg fun ω => mul_self_nonneg _⟩
  have hlim := tendsto_atTop_ciInf ha hbd
  have hc : CauchySeq F := by
    refine cauchySeq_of_le_tendsto_0 (fun n => √(a n - ⨅ i, a i)) (fun n k N hn hk => ?_) ?_
    · have key : ∀ n k, N ≤ n → n ≤ k → dist (F n) (F k) ≤ √(a N - ⨅ i, a i) := fun n k hN hnk => by
        refine Real.le_sqrt_of_sq_le ?_
        rw [dist_sq hb, integral_sub_sq hle hanti hb hnk]
        exact sub_le_sub (ha hN) (ciInf_le hbd k)
      rcases le_total n k with h | h
      · exact key n k hn h
      · rw [dist_comm]; exact key k n hk h
    · have : Tendsto (fun n => √(a n - ⨅ i, a i)) atTop (𝓝 (√((⨅ i, a i) - ⨅ i, a i))) :=
        (Real.continuous_sqrt.tendsto _).comp (hlim.sub_const _)
      simpa using this
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hH).exists_seq_tendsto_ae
  refine ⟨H, ns, hns, ?_⟩
  filter_upwards [hae, ae_all_iff.2 fun n => (memLp_condExp (P := P) hb (𝒢 n)).coeFn_toLp]
    with ω h1 h2
  exact h1.congr fun j => h2 _

theorem levy_down (hle : ∀ n, 𝒢 n ≤ m) (hanti : Antitone 𝒢) (hg : Measurable g)
    (hb : ∀ ω, |g ω| ≤ C)
    (h01 : ∀ A : Set Ω, (∀ n, MeasurableSet[𝒢 n] A) → P A = 0 ∨ P A = 1) :
    Tendsto (fun n => ∫ ω, |(P[g | 𝒢 n]) ω - ∫ ω', g ω' ∂P| ∂P) atTop (𝓝 0) := by
  have hgi : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hb)
  obtain ⟨h, ns, hns, hae⟩ := exists_subseq (P := P) hle hanti hb
  set H : Ω → ℝ := fun ω => limsup (fun j => (P[g | 𝒢 (ns j)]) ω) atTop
  have hHn : ∀ n, Measurable[𝒢 n] H := fun n => by
    have e : H = fun ω => limsup (fun j => (P[g | 𝒢 (ns (j + n))]) ω) atTop := by
      funext ω; exact (limsup_nat_add (fun j => (P[g | 𝒢 (ns j)]) ω) n).symm
    rw [e]
    refine Measurable.limsup fun j => ?_
    exact stronglyMeasurable_condExp.measurable.mono
      (hanti ((Nat.le_add_left n j).trans (hns.id_le _))) le_rfl
  obtain ⟨c, hc⟩ : ∃ c, H =ᵐ[P] Function.const Ω c := by
    refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    have hms : MeasurableSet (H ⁻¹' U) := hle 0 _ (hHn 0 hU)
    rcases h01 (H ⁻¹' U) (fun n => hHn n hU) with h0 | h1
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h0)
    · exact Or.inl ((prob_compl_eq_zero_iff hms).2 h1)
  have hae' : ∀ᵐ ω ∂P, Tendsto (fun j => (P[g | 𝒢 (ns j)]) ω) atTop (𝓝 c) := by
    filter_upwards [hae, hc] with ω h1 h2
    have : H ω = h ω := h1.limsup_eq
    rwa [← this, h2] at h1
  have hint : c = ∫ ω', g ω' ∂P := by
    have h1 : Tendsto (fun j => ∫ ω, (P[g | 𝒢 (ns j)]) ω ∂P) atTop (𝓝 (∫ _, c ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun j => integrable_condExp.aestronglyMeasurable) (integrable_const C)
        (fun j => abs_condExp_le hb _) hae'
    simp only [integral_condExp (hle _), integral_const, probReal_univ, one_smul] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds |>.symm ▸ rfl
  rw [← hint]
  -- L² distances to the constant decrease
  have hsq : ∀ n, ∫ ω, ((P[g | 𝒢 n]) ω - c) ^ 2 ∂P
      = ∫ ω, (P[g | 𝒢 n]) ω * (P[g | 𝒢 n]) ω ∂P - c ^ 2 := fun n => by
    have e : (fun ω => ((P[g | 𝒢 n]) ω - c) ^ 2) = fun ω =>
        (P[g | 𝒢 n]) ω * (P[g | 𝒢 n]) ω - (2 * c) * (P[g | 𝒢 n]) ω + c ^ 2 := by
      funext ω; ring
    rw [e, int3 (int_mul hb _ _) (integrable_condExp.const_mul _) (integrable_const _),
      integral_const_mul, integral_condExp (hle n), ← hint]
    simp only [integral_const, probReal_univ, one_smul]; ring
  have hmono : Antitone fun n => ∫ ω, ((P[g | 𝒢 n]) ω - c) ^ 2 ∂P := fun n k h => by
    have := integral_sub_sq (P := P) hle hanti hb h
    have h0 : 0 ≤ ∫ ω, ((P[g | 𝒢 n]) ω - (P[g | 𝒢 k]) ω) ^ 2 ∂P :=
      integral_nonneg fun ω => sq_nonneg _
    simp only [hsq]; linarith
  have hsub : Tendsto (fun j => ∫ ω, ((P[g | 𝒢 (ns j)]) ω - c) ^ 2 ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun j ω => ((P[g | 𝒢 (ns j)]) ω - c) ^ 2) (f := fun _ => 0) (fun _ => (C + |c|) ^ 2)
      (fun j => ((integrable_condExp.aestronglyMeasurable).sub aestronglyMeasurable_const).pow 2)
      (integrable_const _) (fun j => by
        filter_upwards [abs_condExp_le (P := P) hb (𝒢 (ns j))] with ω hω
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by gcongr)) 2)
      (by filter_upwards [hae'] with ω hω; simpa using ((hω.sub_const c).pow 2))
    simpa using this
  have hfull : Tendsto (fun n => ∫ ω, ((P[g | 𝒢 n]) ω - c) ^ 2 ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_atTop_ciInf hmono ⟨0, by
      rintro _ ⟨n, rfl⟩; exact integral_nonneg fun ω => sq_nonneg _⟩
    have h2 := tendsto_nhds_unique (h1.comp hns.tendsto_atTop) hsub
    rwa [h2] at h1
  have hs : Tendsto (fun n => √(∫ ω, ((P[g | 𝒢 n]) ω - c) ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hfull
  refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_) hs
  refine Real.le_sqrt_of_sq_le ?_
  have hm2 : MemLp (fun ω => |(P[g | 𝒢 n]) ω - c|) 2 P :=
    ((memLp_condExp hb _).sub (memLp_const c)).abs
  have hv := variance_nonneg (fun ω => |(P[g | 𝒢 n]) ω - c|) P
  rw [variance_eq_sub hm2] at hv
  simpa only [Pi.pow_apply, sq_abs, sub_nonneg] using hv

end IGBlueprint.Lib.N8_2Fin
