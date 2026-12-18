import IGBlueprint.Lib.N21_1PairPicard
import IGBlueprint.Lib.N21_1PairAdaptIntegral

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Continuous adapted paths with a common initial state. -/
def IterPaths {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace E] (F : Filtration ℝ≥0 mΩ) (z : Ω → E) :=
  {V : ℝ≥0 → Ω → E // (∀ t, Measurable[F t] (V t)) ∧
    (∀ ω, Continuous (V · ω)) ∧ ∀ ω, V 0 ω = z ω}

/-- A response which is Volterra Lipschitz on its good samples has a
continuous adapted fixed point on a finite deterministic time interval.
The actual response at the limit identifies the fixed point, so the
singular term in the response equation never has to be passed to a limit. -/
theorem exists_adapted_fixed_point {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {z : Ω → E}
    (hzm : Measurable[F 0] z)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {T : ℝ≥0} {L : ℝ} (hL : 0 ≤ L)
    (Good : IterPaths F z → IterPaths F z → Ω → Prop)
    (hExists : ∀ V, ∃ U, ∀ᵐ ω ∂P, Good V U ω)
    (hLip : ∀ V V' U U' ω, Good V U ω → Good V' U' ω →
      ∀ t ≤ T, ‖U.1 t ω-U'.1 t ω‖ ≤ L * ∫ u in (0 : ℝ)..t,
        ‖V.1 u.toNNReal ω-V'.1 u.toNNReal ω‖) :
    ∃ V U : IterPaths F z, ∀ᵐ ω ∂P, Good V U ω ∧ ∀ t ≤ T, V.1 t ω = U.1 t ω := by
  classical
  let next (V : IterPaths F z) := Classical.choose (hExists V)
  have hn (V : IterPaths F z) : ∀ᵐ ω ∂P, Good V (next V) ω :=
    Classical.choose_spec (hExists V)
  let Vseq : ℕ → IterPaths F z := Nat.rec
    ⟨fun _ => z, fun t => hzm.mono (F.mono zero_le) le_rfl, fun _ => continuous_const, fun _ => rfl⟩
    (fun _ V => next V)
  let G (ω : Ω) := ∀ n, Good (Vseq n) (Vseq (n+1)) ω
  have hg : ∀ᵐ ω ∂P, G ω := ae_all_iff.2 fun n => hn (Vseq n)
  let A := (toMeasurable P {ω | ¬G ω})ᶜ
  have hAm : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have hAa : ∀ᵐ ω ∂P, ω ∈ A := by
    rw [ae_iff,show {ω | ω ∉ A} = toMeasurable P {ω | ¬G ω} by ext ω; simp [A],measure_toMeasurable]
    exact ae_iff.1 hg
  have hA0 : MeasurableSet[F 0] A := by
    simpa only [compl_compl] using (hnull Aᶜ hAm.compl (ae_iff.1 hAa)).compl
  have hAg (ω : Ω) (hω : ω ∈ A) : G ω := by
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  have hlim (ω : Ω) (hω : ω ∈ A) : ∃ v : ℝ → E, Continuous v ∧
      TendstoUniformlyOn (fun n t => (Vseq n).1 t.toNNReal ω) v atTop (Icc 0 (T : ℝ)) := by
    apply picard_converges_norm T.2 hL (fun n => ((Vseq n).2.2.1 ω).comp continuous_real_toNNReal)
    intro n t ht
    simpa only [Function.comp_apply,Real.coe_toNNReal _ ht.1] using
      hLip (Vseq (n+1)) (Vseq n) (Vseq (n+2)) (Vseq (n+1)) ω
        (hAg ω hω (n+1)) (hAg ω hω n) t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2)
  let V (t : ℝ≥0) (ω : Ω) := if ω ∈ A then limUnder atTop (fun n => (Vseq n).1 (min t T) ω) else z ω
  have hVm (t : ℝ≥0) : Measurable[F t] (V t) := by
    letI : MeasurableSpace Ω := F t
    apply Measurable.ite (F.mono zero_le A hA0)
    · exact (StronglyMeasurable.limUnder (l := atTop) (fun n =>
        (((Vseq n).2.1 (min t T)).mono (F.mono (min_le_left _ _)) le_rfl).stronglyMeasurable)).measurable
    · exact hzm.mono (F.mono zero_le) le_rfl
  have hVread (ω : Ω) (hω : ω ∈ A) {v : ℝ → E}
      (hv : TendstoUniformlyOn (fun n t => (Vseq n).1 t.toNNReal ω) v atTop (Icc 0 (T : ℝ)))
      (t : ℝ≥0) : V t ω = v (min t T : ℝ≥0) := by
    have ht : ((min t T : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) :=
      ⟨(min t T).2,NNReal.coe_le_coe.2 (min_le_right _ _)⟩
    have hh := hv.tendsto_at ht
    simp only [Real.toNNReal_coe] at hh
    simp only [V,hω,if_true,hh.limUnder_eq]
  have hVc (ω : Ω) : Continuous (V · ω) := by
    by_cases hω : ω ∈ A
    · obtain ⟨v,hvc,hv⟩ := hlim ω hω
      have heq : (fun t => V t ω) = fun t => v (min t T : ℝ≥0) := funext (hVread ω hω hv)
      rw [heq]
      exact hvc.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
    · simp only [V,hω,if_false]; exact continuous_const
  have hV0 (ω : Ω) : V 0 ω = z ω := by
    by_cases hω : ω ∈ A
    · have hmin : min (0 : ℝ≥0) T = 0 := min_eq_left bot_le
      simp only [V,hω,if_true,hmin]
      have heq (n : ℕ) : (Vseq n).1 0 ω = z ω := (Vseq n).2.2.2 ω
      simp only [heq]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => z ω) atTop (𝓝 (z ω))).limUnder_eq
    · simp only [V,hω,if_false]
  let Vfin : IterPaths F z := ⟨V,hVm,hVc,hV0⟩
  let U := next Vfin
  refine ⟨Vfin,U,?_⟩
  filter_upwards [hAa,hn Vfin] with ω hω hU
  refine ⟨hU,fun t ht => ?_⟩
  obtain ⟨v,hvc,hv⟩ := hlim ω hω
  have hconv : TendstoUniformlyOn (fun n u => (Vseq n).1 u.toNNReal ω) (fun u => V u.toNNReal ω)
      atTop (Icc 0 (T : ℝ)) := by
    apply hv.congr_right
    intro u hu
    change v u = V u.toNNReal ω
    rw [hVread ω hω hv,min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu.2),Real.coe_toNNReal _ hu.1]
  have hbound (n : ℕ) : ‖(Vseq (n+1)).1 t ω - U.1 t ω‖ ≤ L *
      ∫ u in (0 : ℝ)..t, ‖(Vseq n).1 u.toNNReal ω - V u.toNNReal ω‖ :=
    hLip (Vseq n) Vfin (Vseq (n+1)) U ω (hAg ω hω n) hU t ht
  have htend : Tendsto (fun n => (Vseq (n+1)).1 t ω) atTop (𝓝 (U.1 t ω)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let C := 1+L*(t:ℝ)
    have hC : 0 < C := by dsimp [C]; positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv (δ/C) (div_pos hδ hC)] with n hn'
    rw [dist_eq_norm]
    have hi : (∫ u in (0 : ℝ)..t, ‖(Vseq n).1 u.toNNReal ω - V u.toNNReal ω‖) ≤ δ/C*(t:ℝ) := by
      rw [← show (∫ u in (0 : ℝ)..t, δ/C) = δ/C*(t:ℝ) by simp [smul_eq_mul] <;> ring]
      apply intervalIntegral.integral_mono_on t.2
        ((((Vseq n).2.2.1 ω).comp continuous_real_toNNReal |>.sub ((hVc ω).comp continuous_real_toNNReal)).norm.intervalIntegrable _ _)
        intervalIntegrable_const
      intro u hu
      have hh := hn' u ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.2 ht)⟩
      rw [dist_comm,dist_eq_norm] at hh
      exact hh.le
    have hlt : L*(δ/C*(t:ℝ)) < δ := by
      calc
        _ = (L*(t:ℝ)*δ)/C := by ring
        _ < δ := (div_lt_iff₀ hC).2 (by
          rw [show L*(t:ℝ)*δ = δ*C-δ by dsimp [C]; ring]; linarith)
    exact (hbound n).trans_lt ((mul_le_mul_of_nonneg_left hi hL).trans_lt hlt)
  have htend' : Tendsto (fun n => (Vseq n).1 t ω) atTop (𝓝 (V t ω)) := by
    simpa only [Real.toNNReal_coe] using hconv.tendsto_at
      (show (t:ℝ) ∈ Icc 0 (T:ℝ) from ⟨t.2,NNReal.coe_le_coe.2 ht⟩)
  exact tendsto_nhds_unique (htend'.comp (tendsto_add_atTop_nat 1)) htend

end IGBlueprint.Lib.N21_1Pair
