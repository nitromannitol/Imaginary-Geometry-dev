import IGBlueprint.Lib.MathlibAll
import IGBlueprint.Laws

/-!
# Node 8.4: lower limits of integrals along couplings

`coupled_low`: let `J n` couple `μ` with `ν n`, and let countably many kinds of bad pairs have `J n`
probability tending to zero. If the lower limit of `φ n (c' n)` is at least `ψ c` along all choices of
second points `c' n` which are eventually good with `c`, then the lower limit of `∫ φ n ∂ν n` is at least
`∫ ψ ∂μ`. All couplings are realized on one space by a randomization.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N8_4Fin

/-- Couplings with the same first marginal live on one space. -/
theorem realize {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {μ : Measure C}
    [IsProbabilityMeasure μ] {J : ℕ → Measure (C × C)} (hJ : ∀ n, (J n).map Prod.fst = μ) :
    ∃ Y : ℕ → C × unitInterval → C, (∀ n, Measurable (Y n)) ∧
      ∀ n, (μ.prod volume).map (fun z => (z.1, Y n z)) = J n := by
  have hC : Nonempty C := nonempty_of_isProbabilityMeasure μ
  have hP : ∀ n, IsProbabilityMeasure (J n) := fun n => by
    refine (Measure.isProbabilityMeasure_map_iff (f := Prod.fst) measurable_fst.aemeasurable).1 ?_
    rw [hJ n]; infer_instance
  choose f hf hfe using fun n => Kernel.exists_measurable_map_eq_unitInterval (J n).condKernel
  refine ⟨fun n z => f n z.1 z.2, hf, fun n => ?_⟩
  have h1 : (J n).fst = μ := hJ n
  have h2 : (J n).fst ⊗ₘ (J n).condKernel = J n := (J n).disintegrate _
  refine Measure.ext fun A hA => ?_
  have h3 : Measurable fun z : C × unitInterval => (z.1, f n z.1 z.2) := measurable_fst.prodMk (hf n)
  show (μ.prod volume).map (fun z : C × unitInterval => (z.1, f n z.1 z.2)) A = _
  rw [Measure.map_apply h3 hA, Measure.prod_apply (h3 hA)]
  conv_rhs => rw [← h2, h1, Measure.compProd_apply hA]
  refine lintegral_congr fun c => ?_
  have h4 : Measurable (f n c) := (hf n).comp measurable_prodMk_left
  rw [← hfe n c, Measure.map_apply h4 (measurable_prodMk_left hA)]
  rfl

theorem coupled_low {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {μ : Measure C}
    [IsProbabilityMeasure μ] {ν : ℕ → Measure C} {J : ℕ → Measure (C × C)}
    (hJ : ∀ n, (J n).map Prod.fst = μ ∧ (J n).map Prod.snd = ν n) {B : ℕ → ℕ → Set (C × C)}
    (hB : ∀ m, Tendsto (fun n => J n (B m n)) atTop (𝓝 0)) {φ : ℕ → C → ℝ≥0∞} {ψ : C → ℝ≥0∞}
    (hφm : ∀ n, AEMeasurable (φ n) (ν n)) {g : ℕ → C → Prop} (hg : ∀ n, ∀ᵐ c ∂ν n, g n c)
    (hconv : ∀ᵐ c ∂μ, ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ c' : ℕ → C, (∀ i, g (ns i) (c' i)) →
      (∀ m, ∀ᶠ i in atTop, (c, c' i) ∉ B m (ns i)) → ψ c ≤ liminf (fun i => φ (ns i) (c' i)) atTop) :
    ∫⁻ c, ψ c ∂μ ≤ liminf (fun n => ∫⁻ c, φ n c ∂ν n) atTop := by
  obtain ⟨Y, hY, hYJ⟩ := realize fun n => (hJ n).1
  set P : Measure (C × unitInterval) := μ.prod volume with hP
  have hYν : ∀ n, P.map (Y n) = ν n := fun n => by
    rw [← (hJ n).2, ← hYJ n, Measure.map_map measurable_snd (measurable_fst.prodMk (hY n))]
    rfl
  have hfst : P.map Prod.fst = μ := by rw [hP]; simp
  refine le_of_forall_lt fun a ha => ?_
  by_contra hno
  have hno' := not_lt.1 hno
  -- a subsequence along which the integrals stay small
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hfreq : ∃ᶠ n in atTop, ∫⁻ c, φ n c ∂ν n < b :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (hno'.trans_lt hab)
  have hsmall : ∀ i : ℕ, ∀ᶠ n in atTop, ∀ m ≤ i, J n (B m n) ≤ (2⁻¹ : ℝ≥0∞) ^ i := fun i => by
    have h : (0 : ℝ≥0∞) < 2⁻¹ ^ i := ENNReal.pow_pos (by simp) i
    exact (finite_le_nat i).eventually_all.2 fun m _ => (hB m).eventually (Iic_mem_nhds h)
  have hstep : ∀ i N : ℕ, ∃ n > N, ∫⁻ c, φ n c ∂ν n < b ∧ ∀ m ≤ i, J n (B m n) ≤ (2⁻¹ : ℝ≥0∞) ^ i :=
    fun i N => by
      obtain ⟨n, h1, h2, h3⟩ := (hfreq.and_eventually ((hsmall i).and (eventually_gt_atTop N))).exists
      exact ⟨n, h3, h1, h2⟩
  choose F hF1 hF2 hF3 using hstep
  let r : ℕ → ℕ := fun i => Nat.rec (F 0 0) (fun i n => F (i + 1) n) i
  have hrs : ∀ i, r (i + 1) = F (i + 1) (r i) := fun i => rfl
  have hr1 : StrictMono r := strictMono_nat_of_lt_succ fun i => by rw [hrs]; exact hF1 _ _
  have hr2 : ∀ i, ∫⁻ c, φ (r i) c ∂ν (r i) < b := fun i => by
    cases i
    · exact hF2 _ _
    · exact hF2 _ _
  have hr3 : ∀ i, ∀ m ≤ i, J (r i) (B m (r i)) ≤ (2⁻¹ : ℝ≥0∞) ^ i := fun i => by
    cases i
    · exact hF3 _ _
    · exact hF3 _ _
  -- almost surely the pairs are eventually good
  have hgood : ∀ᵐ z ∂P, ∀ m, ∀ᶠ i in atTop, (z.1, Y (r i) z) ∉ B m (r i) := by
    refine ae_all_iff.2 fun m => ?_
    have h1 : ∑' i, P {z | (z.1, Y (r (i + m)) z) ∈ B m (r (i + m))} ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ i) ?_ (ENNReal.tsum_le_tsum fun i => ?_)
      · rw [ENNReal.tsum_geometric]; simp
      · calc P {z | (z.1, Y (r (i + m)) z) ∈ B m (r (i + m))} ≤ J (r (i + m)) (B m (r (i + m))) := by
              conv_rhs => rw [← hYJ]
              exact Measure.le_map_apply (measurable_fst.prodMk (hY _)).aemeasurable _
          _ ≤ (2⁻¹ : ℝ≥0∞) ^ (i + m) := hr3 _ _ (Nat.le_add_left _ _)
          _ ≤ _ := pow_le_pow_of_le_one zero_le (by simp) (Nat.le_add_right _ _)
    have h2 := ae_iff.2 (measure_setOfPred_frequently_eq_zero h1)
    filter_upwards [h2] with z hz
    obtain ⟨N, hN⟩ := eventually_atTop.1 hz
    refine eventually_atTop.2 ⟨N + m, fun i hi => ?_⟩
    have h3 := hN (i - m) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h3
  have hreg : ∀ᵐ z ∂P, ∀ i, g (r i) (Y (r i) z) := ae_all_iff.2 fun i => by
    have := hg (r i)
    rw [← hYν] at this
    exact ae_of_ae_map (hY _).aemeasurable this
  have hpt : ∀ᵐ z ∂P, ψ z.1 ≤ liminf (fun i => φ (r i) (Y (r i) z)) atTop := by
    have h1 := hconv
    rw [← hfst] at h1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, hgood, hreg] with z h2 h3 h4
    exact h2 r hr1.tendsto_atTop (fun i => Y (r i) z) h4 h3
  have hmeas : ∀ i, AEMeasurable (fun z => φ (r i) (Y (r i) z)) P := fun i => by
    have := hφm (r i)
    rw [← hYν] at this
    exact this.comp_measurable (hY _)
  have key : ∫⁻ c, ψ c ∂μ ≤ b := by
    calc ∫⁻ c, ψ c ∂μ = ∫⁻ c, ψ c ∂P.map Prod.fst := by rw [hfst]
      _ ≤ ∫⁻ z, ψ z.1 ∂P := lintegral_map_le _ measurable_fst.aemeasurable
      _ ≤ ∫⁻ z, liminf (fun i => φ (r i) (Y (r i) z)) atTop ∂P := lintegral_mono_ae hpt
      _ ≤ liminf (fun i => ∫⁻ z, φ (r i) (Y (r i) z) ∂P) atTop := lintegral_liminf_le' hmeas
      _ ≤ b := by
          refine liminf_le_of_frequently_le' (.of_forall fun i => ?_)
          refine le_trans (le_of_eq ?_) (hr2 i).le
          have h1 := hφm (r i)
          rw [← hYν (r i)] at h1 ⊢
          exact (lintegral_map' h1 (hY _).aemeasurable).symm
  exact absurd key (not_le.2 hb)

end IGBlueprint.Lib.N8_4Fin
