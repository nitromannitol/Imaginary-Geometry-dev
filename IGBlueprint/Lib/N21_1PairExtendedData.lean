import IGBlueprint.Lib.N21_1PairExtendedDomination
import IGBlueprint.Lib.N21_1PairExtendedRead
import IGBlueprint.Lib.N21_1PairLocalData

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW IGBlueprint.Lib.PathAC IGBlueprint.Lib.Semimart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {q μ l r : ℝ}

def extended_dσ (q μ l r : ℝ) (R : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (v : ℝ) (ω : Ω) : ℝ :=
  cutAt (τ ω) (posDens fun v => extendedσ q μ l r R (rp x₁ ω v) (rp x₂ ω v) (rp y₁ ω v) (rp y₂ ω v)) v

/-- The drift density of the stopped mean gap. -/
def extended_dμ (q μ l r : ℝ) (R : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (v : ℝ) (ω : Ω) : ℝ :=
  cutAt (τ ω) (posDens fun v => extendedμ q μ l r R (rp x₁ ω v) (rp x₂ ω v) (rp y₁ ω v) (rp y₂ ω v)) v


/-- The stopped primitives for two extended pair solutions, with
only finite deterministic upper and positive lower width bounds. -/
theorem pairData_of_extended_primitives
    {M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ} (w : Wts r l) {R : ℝ → ℝ} (hRb : ∀ x, |R x| ≤ 5)
    {δ' : ℝ} {τ : Ω → ℝ≥0} {m N : ℝ} {T : ℝ≥0}
    (hm : 0 < m) (hN : 0 ≤ N)
    (hτs : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, (τ ω : ℝ) ≤ T)
    (hB : ∀ ω (t : ℝ≥0), t ≤ τ ω → x₁ t ω ≤ N ∧ x₂ t ω ≤ N ∧ y₁ t ω ≤ N ∧ y₂ t ω ≤ N ∧
      m ≤ pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω) ∧ |M t ω| ≤ N ∧ |W₁ t ω-W₂ t ω| ≤ N)
    (hO : ∀ ω (t : ℝ≥0), t < τ ω →
      |x₁ t ω-x₂ t ω|+|y₁ t ω-y₂ t ω| ≤ δ' * pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω))
    (hcond : ∀ x₁ x₂ y₁ y₂ W₁ W₂ : ℝ, 0 < x₁ → 0 < x₂ → 0 < y₁ → 0 < y₂ →
      |x₁-x₂|+|y₁-y₂| ≤ δ'*pS x₁ x₂ y₁ y₂ →
      w.Cond (extendedK q μ l r) (pS x₁ x₂ y₁ y₂) (extendedσ q μ l r R x₁ x₂ y₁ y₂)
        ((x₁+x₂)/2) (extendedμ q μ l r R x₁ x₂ y₁ y₂) |x₁-x₂| |y₁-y₂| |W₁-W₂|
        (sgnDens (x₁-x₂) (extendedDx q μ l r R x₁ y₁-extendedDx q μ l r R x₂ y₂))
        (sgnDens (y₁-y₂) (extendedDy q μ l r R x₁ y₁-extendedDy q μ l r R x₂ y₂))
        (sgnDens (W₁-W₂) (extendedDW q μ l r R x₁ y₁-extendedDW q μ l r R x₂ y₂))
        (1/(x₁*x₂)) (1/(y₁*y₂)))
    (hmart : Martingale M 𝓕 P)
    (had : StronglyAdapted 𝓕 x₁ ∧ StronglyAdapted 𝓕 x₂ ∧ StronglyAdapted 𝓕 y₁ ∧
      StronglyAdapted 𝓕 y₂ ∧ StronglyAdapted 𝓕 W₁ ∧ StronglyAdapted 𝓕 W₂)
    (hcont : ∀ ω, Continuous (fun t => M t ω) ∧ Continuous (fun t => x₁ t ω) ∧
      Continuous (fun t => x₂ t ω) ∧ Continuous (fun t => y₁ t ω) ∧ Continuous (fun t => y₂ t ω) ∧
      Continuous (fun t => W₁ t ω) ∧ Continuous (fun t => W₂ t ω))
    (hnonneg : ∀ t ω, t ≤ τ ω → 0 ≤ x₁ t ω ∧ 0 ≤ x₂ t ω ∧ 0 ≤ y₁ t ω ∧ 0 ≤ y₂ t ω)
    (hocc : ∀ ω, ∀ᵐ v : ℝ, 0 < v → v.toNNReal < τ ω →
      rp x₁ ω v ≠ 0 ∧ rp x₂ ω v ≠ 0 ∧ rp y₁ ω v ≠ 0 ∧ rp y₂ ω v ≠ 0)
    (hpS : ∀ ω, IsPrim (rp (stpS x₁ x₂ y₁ y₂ τ) ω) fun v => extended_dσ q μ l r R x₁ x₂ y₁ y₂ τ v ω)
    (hpX : ∀ ω, IsPrim (fun v : ℝ => (x₁ (min v.toNNReal (τ ω)) ω +
      x₂ (min v.toNNReal (τ ω)) ω) / 2 - M (min v.toNNReal (τ ω)) ω)
      fun v => extended_dμ q μ l r R x₁ x₂ y₁ y₂ τ v ω)
    (hpLx : ∀ ω, IsPrim (rp (stpL x₁ x₂ τ) ω)
      fun v => dℓ (extendedDx q μ l r R) x₁ x₂ x₁ x₂ y₁ y₂ τ v ω)
    (hpLy : ∀ ω, IsPrim (rp (stpL y₁ y₂ τ) ω)
      fun v => dℓ (extendedDy q μ l r R) y₁ y₂ x₁ x₂ y₁ y₂ τ v ω)
    (hpLz : ∀ ω, IsPrim (rp (stpL W₁ W₂ τ) ω)
      fun v => dℓ (extendedDW q μ l r R) W₁ W₂ x₁ x₂ y₁ y₂ τ v ω) :
    w.PairData (extendedK q μ l r) P 𝓕 τ
      (stpS x₁ x₂ y₁ y₂ τ) (stpX x₁ x₂ τ) (stpP M τ)
      (stpL x₁ x₂ τ) (stpL y₁ y₂ τ) (stpL W₁ W₂ τ)
      (extended_dσ q μ l r R x₁ x₂ y₁ y₂ τ) (extended_dμ q μ l r R x₁ x₂ y₁ y₂ τ)
      (dℓ (extendedDx q μ l r R) x₁ x₂ x₁ x₂ y₁ y₂ τ)
      (dℓ (extendedDy q μ l r R) y₁ y₂ x₁ x₂ y₁ y₂ τ)
      (dℓ (extendedDW q μ l r R) W₁ W₂ x₁ x₂ y₁ y₂ τ)
      (rprod x₁ x₂) (rprod y₁ y₂) m N (pcA l r * (2 * N) + extendedPcB q μ l r * T) T := by
  -- adaptedness of the paths before stopping
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := had
  have hcmin : ∀ ω, Continuous fun t : ℝ≥0 => min t (τ ω) := fun ω =>
    continuous_id.min continuous_const
  have hL : ∀ {Y₁ Y₂ : ℝ≥0 → Ω → ℝ}, StronglyAdapted 𝓕 Y₁ → StronglyAdapted 𝓕 Y₂ →
      (∀ ω, Continuous fun t => Y₁ t ω) → (∀ ω, Continuous fun t => Y₂ t ω) →
      StronglyAdapted 𝓕 (stpL Y₁ Y₂ τ) := fun h1 h2 c1 c2 =>
    adapted_stop (Y := fun t ω => |_ - _|)
      (fun t => (continuous_abs.measurable.comp ((h1 t).measurable.sub
        (h2 t).measurable)).stronglyMeasurable) (fun ω => ((c1 ω).sub (c2 ω)).abs) hτs
  have hmt : ∀ ω (t : ℝ≥0), min t (τ ω) ≤ τ ω := fun ω t => min_le_right _ _
  refine
    { hm := hm
      hN := hN
      hT := T.2
      S_ge := fun t ω => (hB ω _ (hmt ω t)).2.2.2.2.1
      S_prim := hpS
      Lx_prim := hpLx
      Ly_prim := hpLy
      Lz_prim := hpLz
      X_cont := fun ω => (((hcont ω).2.1.comp (hcmin ω)).add
        ((hcont ω).2.2.1.comp (hcmin ω))).div_const 2
      μX_int := fun ω a b => (hpX ω).int a b
      X_eq := fun p p' ω => by
        have h := (hpX ω).eq p p'
        simp only [Real.toNNReal_coe] at h
        simp only [stpX, stpP]
        linarith
      mart := ?_
      stop := hτs
      τ_le := hτT
      S_ad := adapted_stop (Y := fun t ω => pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω))
        (fun t => ((((a1 t).measurable.add (a2 t).measurable).div_const 2).add
          (((a3 t).measurable.add (a4 t).measurable).div_const 2)).stronglyMeasurable)
        (fun ω => (((hcont ω).2.1.add (hcont ω).2.2.1).div_const 2).add
          (((hcont ω).2.2.2.1.add (hcont ω).2.2.2.2.1).div_const 2)) hτs
      X_ad := adapted_stop (Y := fun t ω => (x₁ t ω + x₂ t ω) / 2)
        (fun t => (((a1 t).measurable.add (a2 t).measurable).div_const 2).stronglyMeasurable)
        (fun ω => ((hcont ω).2.1.add (hcont ω).2.2.1).div_const 2) hτs
      Lx_ad := hL a1 a2 (fun ω => (hcont ω).2.1) (fun ω => (hcont ω).2.2.1)
      Ly_ad := hL a3 a4 (fun ω => (hcont ω).2.2.2.1) (fun ω => (hcont ω).2.2.2.2.1)
      Lz_ad := hL a5 a6 (fun ω => (hcont ω).2.2.2.2.2.1) (fun ω => (hcont ω).2.2.2.2.2.2)
      M_bdd := fun t ω _ => (hB ω _ (hmt ω t)).2.2.2.2.2.1
      X_bdd := fun t ω _ => by
        obtain ⟨b1, b2, -⟩ := hB ω _ (hmt ω t)
        obtain ⟨n1, n2, -⟩ := hnonneg (min t (τ ω)) ω (min_le_right _ _)
        simp only [stpX]
        rw [abs_of_nonneg (by positivity)]
        linarith
      Lx_bdd := fun t ω _ => by
        obtain ⟨b1, b2, -⟩ := hB ω _ (hmt ω t)
        obtain ⟨n1, n2, -⟩ := hnonneg (min t (τ ω)) ω (min_le_right _ _)
        simp only [stpL, abs_abs]
        exact abs_sub_le_of_nonneg_of_le n1 b1 n2 b2
      Ly_bdd := fun t ω _ => by
        obtain ⟨-, -, b3, b4, -⟩ := hB ω _ (hmt ω t)
        obtain ⟨-, -, n3, n4⟩ := hnonneg (min t (τ ω)) ω (min_le_right _ _)
        simp only [stpL, abs_abs]
        exact abs_sub_le_of_nonneg_of_le n3 b3 n4 b4
      Lz_bdd := fun t ω _ => by
        simp only [stpL, abs_abs]
        exact (hB ω _ (hmt ω t)).2.2.2.2.2.2
      var := fun ω => ?_
      cond := fun ω => ?_ }
  · have h := martingale_stop hmart (fun ω => (hcont ω).1) hτs
    have e : (fun t ω => stpP M τ (min t (τ ω)) ω) = fun t ω => M (min t (τ ω)) ω := by
      funext t ω
      simp only [stpP, min_assoc, min_self]
    rw [e]
    exact h
  · -- the variation bound
    have hτ0 : (0 : ℝ) ≤ τ ω := (τ ω).2
    have hint : IntervalIntegrable (fun v =>
        |extended_dσ q μ l r R x₁ x₂ y₁ y₂ τ v ω| + |extended_dμ q μ l r R x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (extendedDx q μ l r R) x₁ x₂ x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (extendedDy q μ l r R) y₁ y₂ x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (extendedDW q μ l r R) W₁ W₂ x₁ x₂ y₁ y₂ τ v ω|) volume 0 (τ ω) :=
      (((((hpS ω).int 0 _).abs.add ((hpX ω).int 0 _).abs).add ((hpLx ω).int 0 _).abs).add
        ((hpLy ω).int 0 _).abs).add ((hpLz ω).int 0 _).abs
    have hint2 : IntervalIntegrable (fun v => pcA l r * extended_dσ q μ l r R x₁ x₂ y₁ y₂ τ v ω +
        extendedPcB q μ l r) volume 0 (τ ω) :=
      (((hpS ω).int 0 _).const_mul _).add intervalIntegrable_const
    have hne : ∀ v : ℝ, ¬ (0 < v ∧ v < τ ω) → ∀ g : ℝ → ℝ, cutAt (τ ω) (posDens g) v = 0 :=
      fun v hv g => by
        unfold cutAt posDens
        split_ifs with h1 h2
        · exact absurd ⟨h2, h1⟩ hv
        · rfl
        · rfl
    have hle : ∫ v in (0 : ℝ)..τ ω, (|extended_dσ q μ l r R x₁ x₂ y₁ y₂ τ v ω| +
        |extended_dμ q μ l r R x₁ x₂ y₁ y₂ τ v ω| + |dℓ (extendedDx q μ l r R) x₁ x₂ x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (extendedDy q μ l r R) y₁ y₂ x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (extendedDW q μ l r R) W₁ W₂ x₁ x₂ y₁ y₂ τ v ω|) ≤
        ∫ v in (0 : ℝ)..τ ω, (pcA l r * extended_dσ q μ l r R x₁ x₂ y₁ y₂ τ v ω + extendedPcB q μ l r) := by
      refine intervalIntegral.integral_mono_ae_restrict hτ0 hint hint2 ?_
      filter_upwards [ae_restrict_of_ae (hocc ω)] with v hv
      by_cases h1 : 0 < v ∧ v < τ ω
      · have hlt : v.toNNReal < τ ω := (Real.toNNReal_lt_iff_lt_coe h1.1.le).2 h1.2
        obtain ⟨n1, n2, n3, n4⟩ := hnonneg v.toNNReal ω hlt.le
        obtain ⟨z1, z2, z3, z4⟩ := hv h1.1 hlt
        simp only [extended_dσ, extended_dμ, dℓ, cutAt, posDens, h1.2, h1.1, ↓reduceIte]
        exact extended_gs_le hRb _ _ (lt_of_le_of_ne n1 (Ne.symm z1))
          (lt_of_le_of_ne n2 (Ne.symm z2)) (lt_of_le_of_ne n3 (Ne.symm z3))
          (lt_of_le_of_ne n4 (Ne.symm z4))
      · simp only [extended_dσ, extended_dμ, dℓ, hne v h1, abs_zero, add_zero, mul_zero, zero_add]
        exact extendedPcB_nonneg q μ l r
    refine hle.trans ?_
    rw [intervalIntegral.integral_add (((hpS ω).int 0 _).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, ← (hpS ω).eq, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    have hS1 : rp (stpS x₁ x₂ y₁ y₂ τ) ω (τ ω) ≤ 2 * N := by
      obtain ⟨b1, b2, b3, b4, -⟩ := hB ω _ (hmt ω (τ ω))
      simp only [rp, Real.toNNReal_coe, stpS, pS]
      linarith
    have hS0 : 0 ≤ rp (stpS x₁ x₂ y₁ y₂ τ) ω 0 :=
      hm.le.trans (hB ω _ (hmt ω (0 : ℝ).toNNReal)).2.2.2.2.1
    have hcA := pcA_nonneg l r
    have hcB := extendedPcB_nonneg q μ l r
    have e1 : pcA l r * (rp (stpS x₁ x₂ y₁ y₂ τ) ω (τ ω) - rp (stpS x₁ x₂ y₁ y₂ τ) ω 0) ≤
        pcA l r * (2 * N) := mul_le_mul_of_nonneg_left (by linarith) hcA
    have e2 : (τ ω : ℝ) * extendedPcB q μ l r ≤ extendedPcB q μ l r * T := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hτT ω) hcB
    linarith
  · -- the pointwise conditions
    have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [hocc ω, hne0] with v hv hv0 hv0' hvτ
    have hpos : 0 < v := lt_of_le_of_ne hv0' (Ne.symm hv0)
    have hlt : v.toNNReal < τ ω := (Real.toNNReal_lt_iff_lt_coe hv0').2 hvτ
    have o5 := hO ω _ hlt
    obtain ⟨n1, n2, n3, n4⟩ := hnonneg v.toNNReal ω hlt.le
    obtain ⟨z1, z2, z3, z4⟩ := hv hpos hlt
    have hmn := min_toNNReal_of_lt hvτ
    simp only [rp, stpS, stpX, stpL, extended_dσ, extended_dμ, dℓ, rprod, cutAt, posDens, hvτ,
      hpos, ↓reduceIte, hmn]
    simp only [rp] at z1 z2 z3 z4
    exact hcond _ _ _ _ _ _ (lt_of_le_of_ne n1 (Ne.symm z1))
      (lt_of_le_of_ne n2 (Ne.symm z2)) (lt_of_le_of_ne n3 (Ne.symm z3))
      (lt_of_le_of_ne n4 (Ne.symm z4)) o5



/-- Read the stopped primitives directly from the extended integrated
path equations and obtain the common generator data. -/
theorem pairData_of_extended_paths
    {M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ} (w : Wts r l) {R : ℝ → ℝ} (hRb : ∀ x, |R x| ≤ 5) (hRc : Continuous R)
    {δ' : ℝ} {τ : Ω → ℝ≥0} {m N : ℝ} {T : ℝ≥0}
    (hm : 0 < m) (hN : 0 ≤ N)
    (hτs : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, (τ ω : ℝ) ≤ T)
    (hB : ∀ ω (t : ℝ≥0), t ≤ τ ω → x₁ t ω ≤ N ∧ x₂ t ω ≤ N ∧ y₁ t ω ≤ N ∧ y₂ t ω ≤ N ∧
      m ≤ pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω) ∧ |M t ω| ≤ N ∧ |W₁ t ω-W₂ t ω| ≤ N)
    (hO : ∀ ω (t : ℝ≥0), t < τ ω →
      |x₁ t ω-x₂ t ω|+|y₁ t ω-y₂ t ω| ≤ δ' * pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω))
    (hcond : ∀ x₁ x₂ y₁ y₂ W₁ W₂ : ℝ, 0 < x₁ → 0 < x₂ → 0 < y₁ → 0 < y₂ →
      |x₁-x₂|+|y₁-y₂| ≤ δ'*pS x₁ x₂ y₁ y₂ →
      w.Cond (extendedK q μ l r) (pS x₁ x₂ y₁ y₂) (extendedσ q μ l r R x₁ x₂ y₁ y₂)
        ((x₁+x₂)/2) (extendedμ q μ l r R x₁ x₂ y₁ y₂) |x₁-x₂| |y₁-y₂| |W₁-W₂|
        (sgnDens (x₁-x₂) (extendedDx q μ l r R x₁ y₁-extendedDx q μ l r R x₂ y₂))
        (sgnDens (y₁-y₂) (extendedDy q μ l r R x₁ y₁-extendedDy q μ l r R x₂ y₂))
        (sgnDens (W₁-W₂) (extendedDW q μ l r R x₁ y₁-extendedDW q μ l r R x₂ y₂))
        (1/(x₁*x₂)) (1/(y₁*y₂)))
    (hmart : Martingale M 𝓕 P)
    (had : StronglyAdapted 𝓕 x₁ ∧ StronglyAdapted 𝓕 x₂ ∧ StronglyAdapted 𝓕 y₁ ∧
      StronglyAdapted 𝓕 y₂ ∧ StronglyAdapted 𝓕 W₁ ∧ StronglyAdapted 𝓕 W₂)
    (hcont : ∀ ω, Continuous (fun t => M t ω) ∧ Continuous (fun t => x₁ t ω) ∧
      Continuous (fun t => x₂ t ω) ∧ Continuous (fun t => y₁ t ω) ∧ Continuous (fun t => y₂ t ω) ∧
      Continuous (fun t => W₁ t ω) ∧ Continuous (fun t => W₂ t ω))
    {B : ℝ≥0 → Ω → ℝ} (hM : ∀ t ω, M t ω = Real.sqrt q*B t ω)
    (hM0 : ∀ ω, M 0 ω = 0)
    (h₁ : ∀ ω, ExtendedPairPath q μ l r R (B · ω) (x₁ · ω) (y₁ · ω) (W₁ · ω) (τ ω))
    (h₂ : ∀ ω, ExtendedPairPath q μ l r R (B · ω) (x₂ · ω) (y₂ · ω) (W₂ · ω) (τ ω)) :
    w.PairData (extendedK q μ l r) P 𝓕 τ
      (stpS x₁ x₂ y₁ y₂ τ) (stpX x₁ x₂ τ) (stpP M τ)
      (stpL x₁ x₂ τ) (stpL y₁ y₂ τ) (stpL W₁ W₂ τ)
      (extended_dσ q μ l r R x₁ x₂ y₁ y₂ τ) (extended_dμ q μ l r R x₁ x₂ y₁ y₂ τ)
      (dℓ (extendedDx q μ l r R) x₁ x₂ x₁ x₂ y₁ y₂ τ)
      (dℓ (extendedDy q μ l r R) y₁ y₂ x₁ x₂ y₁ y₂ τ)
      (dℓ (extendedDW q μ l r R) W₁ W₂ x₁ x₂ y₁ y₂ τ)
      (rprod x₁ x₂) (rprod y₁ y₂) m N (pcA l r * (2 * N) + extendedPcB q μ l r * T) T := by
  have hRead₁ (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) :=
    (h₁ ω).read_densities hRc (hcont ω).2.1 (hcont ω).2.2.2.1 t ht
  have hRead₂ (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) :=
    (h₂ ω).read_densities hRc (hcont ω).2.2.1 (hcont ω).2.2.2.2.1 t ht
  have h1x (t : ℝ≥0) (ω : Ω) (ht : t ≤ τ ω) :
      x₁ t ω = x₁ 0 ω+M t ω+∫ v in (0:ℝ)..t, extendedDx q μ l r R (rp x₁ ω v) (rp y₁ ω v) := by
    rw [hM]
    exact (hRead₁ ω t ht).2.1
  have h2x (t : ℝ≥0) (ω : Ω) (ht : t ≤ τ ω) :
      x₂ t ω = x₂ 0 ω+M t ω+∫ v in (0:ℝ)..t, extendedDx q μ l r R (rp x₂ ω v) (rp y₂ ω v) := by
    rw [hM]
    exact (hRead₂ ω t ht).2.1
  have h1y (t : ℝ≥0) (ω : Ω) (ht : t ≤ τ ω) :
      y₁ t ω = y₁ 0 ω-M t ω+∫ v in (0:ℝ)..t, extendedDy q μ l r R (rp x₁ ω v) (rp y₁ ω v) := by
    rw [hM]
    exact (hRead₁ ω t ht).2.2.1
  have h2y (t : ℝ≥0) (ω : Ω) (ht : t ≤ τ ω) :
      y₂ t ω = y₂ 0 ω-M t ω+∫ v in (0:ℝ)..t, extendedDy q μ l r R (rp x₂ ω v) (rp y₂ ω v) := by
    rw [hM]
    exact (hRead₂ ω t ht).2.2.1
  have h1w (t : ℝ≥0) (ω : Ω) (ht : t ≤ τ ω) :
      W₁ t ω = W₁ 0 ω+M t ω+∫ v in (0:ℝ)..t, extendedDW q μ l r R (rp x₁ ω v) (rp y₁ ω v) := by
    rw [hM]
    exact (hRead₁ ω t ht).2.2.2
  have h2w (t : ℝ≥0) (ω : Ω) (ht : t ≤ τ ω) :
      W₂ t ω = W₂ 0 ω+M t ω+∫ v in (0:ℝ)..t, extendedDW q μ l r R (rp x₂ ω v) (rp y₂ ω v) := by
    rw [hM]
    exact (hRead₂ ω t ht).2.2.2
  simp only [rp] at h1x h2x h1y h2y h1w h2w
  refine pairData_of_extended_primitives w hRb hm hN hτs hτT hB hO hcond hmart had hcont
    (fun t ω ht => ⟨((h₁ ω).nonneg t ht).1,((h₂ ω).nonneg t ht).1,
      ((h₁ ω).nonneg t ht).2,((h₂ ω).nonneg t ht).2⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · intro ω
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 (h₁ ω).pos,
      (ae_restrict_iff' measurableSet_Icc).1 (h₂ ω).pos] with u hu₁ hu₂ hu₀ huτ
    have huv : u ∈ Icc 0 ((τ ω:ℝ≥0):ℝ) :=
      ⟨hu₀.le,((Real.toNNReal_lt_iff_lt_coe hu₀.le).1 huτ).le⟩
    exact ⟨(hu₁ huv).1.ne',(hu₂ huv).1.ne',(hu₁ huv).2.ne',(hu₂ huv).2.ne'⟩
  · intro ω
    apply isPrim_stopPath_local (F := fun t => pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω))
    · exact (((hRead₁ ω (τ ω) le_rfl).1.1.add (hRead₂ ω (τ ω) le_rfl).1.1).div_const 2).add
        (((hRead₁ ω (τ ω) le_rfl).1.2.1.add (hRead₂ ω (τ ω) le_rfl).1.2.1).div_const 2)
    · intro t ht
      obtain ⟨⟨i1,i3,-⟩,-⟩ := hRead₁ ω t ht
      obtain ⟨⟨i2,i4,-⟩,-⟩ := hRead₂ ω t ht
      simp only [extendedσ,rp]
      rw [intervalIntegral.integral_add ((i1.add i2).div_const 2) ((i3.add i4).div_const 2),
        intervalIntegral.integral_div,intervalIntegral.integral_div,
        intervalIntegral.integral_add i1 i2,intervalIntegral.integral_add i3 i4,
        h1x t ω ht,h2x t ω ht,h1y t ω ht,h2y t ω ht]
      unfold pS
      ring
  · intro ω
    apply isPrim_stopPath_local (F := fun t => (x₁ t ω+x₂ t ω)/2-M t ω)
    · exact ((hRead₁ ω (τ ω) le_rfl).1.1.add (hRead₂ ω (τ ω) le_rfl).1.1).div_const 2
    · intro t ht
      simp only [extendedμ,rp]
      rw [intervalIntegral.integral_div,intervalIntegral.integral_add (hRead₁ ω t ht).1.1 (hRead₂ ω t ht).1.1,
        h1x t ω ht,h2x t ω ht,hM0 ω]
      ring
  · intro ω
    apply isPrim_absStop_local (F := fun t => x₁ t ω-x₂ t ω)
    · exact (hRead₁ ω (τ ω) le_rfl).1.1.sub (hRead₂ ω (τ ω) le_rfl).1.1
    · intro t ht
      simp only [rp]
      rw [intervalIntegral.integral_sub (hRead₁ ω t ht).1.1 (hRead₂ ω t ht).1.1,
        h1x t ω ht,h2x t ω ht]
      ring
  · intro ω
    apply isPrim_absStop_local (F := fun t => y₁ t ω-y₂ t ω)
    · exact (hRead₁ ω (τ ω) le_rfl).1.2.1.sub (hRead₂ ω (τ ω) le_rfl).1.2.1
    · intro t ht
      simp only [rp]
      rw [intervalIntegral.integral_sub (hRead₁ ω t ht).1.2.1 (hRead₂ ω t ht).1.2.1,
        h1y t ω ht,h2y t ω ht]
      ring
  · intro ω
    apply isPrim_absStop_local (F := fun t => W₁ t ω-W₂ t ω)
    · exact (hRead₁ ω (τ ω) le_rfl).1.2.2.sub (hRead₂ ω (τ ω) le_rfl).1.2.2
    · intro t ht
      simp only [rp]
      rw [intervalIntegral.integral_sub (hRead₁ ω t ht).1.2.2 (hRead₂ ω t ht).1.2.2,
        h1w t ω ht,h2w t ω ht]
      ring

end IGBlueprint.Lib.N21_1Pair
