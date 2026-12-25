import MoT.POIAG

/-!
# Marks at chosen points

The points `v i (n)`, `i < r`, are chosen by the projection `n`. With the test function
`f(x,y) = 1_B(x) ∑_i t 1{x = v i n} 1{y ∉ A i}`, reached as a limit over cells which are finite in number, the conditional Laplace functional
becomes `E(1_G(n) ∏ e^{-t N({v i n} × (A i)ᶜ)}) = E(1_G(n) ∏ ∫ e^{-t 1{y ∉ A i}} K(v i n, dy))`; then `t → ∞` and `B ↑ S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real Classical

namespace MoT.POIA

variable {Ω S T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] {M : Measure S} {P : Measure Ω}
  {K : Kernel S T} {N : Ω → Measure (S × T)}

/-- The test function: weight `t` on the marks outside `A i` of the points of `B` with `R i x`. -/
def tst {r : ℕ} (B : Set S) (t : ℝ≥0∞) (A : Fin r → Set T) (R : Fin r → Set S) (z : S × T) : ℝ≥0∞ :=
  ∑ i, t * (((R i) ∩ B) ×ˢ (A i)ᶜ).indicator 1 z

theorem measurable_tst {r : ℕ} {B : Set S} (hB : MeasurableSet B) (t : ℝ≥0∞) {A : Fin r → Set T} (hA : ∀ i, MeasurableSet (A i))
    {R : Fin r → Set S} (hR : ∀ i, MeasurableSet (R i)) : Measurable (tst B t A R) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_one.indicator (((hR i).inter hB).prod (hA i).compl)).const_mul _

omit [MeasurableSpace S] [MeasurableSpace T] in
theorem tst_le {r : ℕ} (B : Set S) (t : ℝ≥0∞) (A : Fin r → Set T) (R : Fin r → Set S) (x : S) (y : T) :
    tst B t A R (x, y) ≤ B.indicator (fun _ => r * t) x := by
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    calc tst B t A R (x, y) ≤ ∑ _i : Fin r, t := Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_right' (indicator_le_self' (f := (1 : S × T → ℝ≥0∞)) (fun _ _ => zero_le) _)
      _ = r * t := by simp
  · simp [tst, hx]

theorem gK_le [IsMarkovKernel K] {f : S × T → ℝ≥0∞} {x : S} {a : ℝ≥0∞} (h : ∀ y, f (x, y) ≤ a) : gK K f x ≤ a := by
  rw [← nexp_strictAnti.le_iff_ge, nexp_gK]
  simpa using lintegral_mono (μ := K x) fun y => nexp_antitone (h y)

theorem lintegral_tst {r : ℕ} {B : Set S} (hB : MeasurableSet B) (t : ℝ≥0∞) {A : Fin r → Set T} (hA : ∀ i, MeasurableSet (A i))
    {R : Fin r → Set S} (hR : ∀ i, MeasurableSet (R i)) (ν : Measure (S × T)) :
    ∫⁻ z, tst B t A R z ∂ν = ∑ i, t * ν (((R i) ∩ B) ×ˢ (A i)ᶜ) := by
  have hm : ∀ i, MeasurableSet (((R i) ∩ B) ×ˢ (A i)ᶜ) := fun i => ((hR i).inter hB).prod (hA i).compl
  unfold tst
  rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hm i)).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hm i)), lintegral_indicator_one (hm i)]

section Pts

variable [MeasurableSpace.CountablyGenerated S] [MeasurableSpace.SeparatesPoints S]

/-- The first `k` binary digits of a point. -/
def code (S : Type*) [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] (k : ℕ) (x : S) : Fin k → Bool := fun j =>
  MeasurableSpace.mapNatBool S x j

omit [MeasurableSpace.SeparatesPoints S] in
theorem measurable_code (k : ℕ) : Measurable (code S k) :=
  measurable_pi_iff.2 fun j => (measurable_pi_apply (j : ℕ)).comp (MeasurableSpace.measurable_mapNatBool S)

theorem code_eventually (x v : S) : ∀ᶠ k in atTop, (code S k x = code S k v ↔ x = v) := by
  by_cases h : x = v
  · simp [h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 fun h' => h (MeasurableSpace.injective_mapNatBool S h')
    filter_upwards [eventually_gt_atTop j] with k hk
    exact ⟨fun h' => absurd (congrFun h' ⟨j, hk⟩) hj, fun h' => absurd h' h⟩

theorem singl_meas (x : S) : MeasurableSet ({x} : Set S) := by
  have h1 : ({x} : Set S) = MeasurableSpace.mapNatBool S ⁻¹' {MeasurableSpace.mapNatBool S x} := by
    ext y
    exact ⟨fun h => congrArg _ h, fun h => MeasurableSpace.injective_mapNatBool S h⟩
  rw [h1]
  exact MeasurableSpace.measurable_mapNatBool S (measurableSet_singleton _)

/-- The conditional Laplace functional at the chosen points, for finite `t`, points in `B`, `M(B) < ∞`. -/
theorem marks_pts [SigmaFinite M] [IsMarkovKernel K] (h : IsPoisson N (M ⊗ₘ K) P) (hN : AEMeasurable N P) {r : ℕ}
    {v : Fin r → Measure S → S} (hv : ∀ i, Measurable (v i)) {G : Set (Measure S)} (hG : MeasurableSet G)
    {A : Fin r → Set T} (hA : ∀ i, MeasurableSet (A i)) {B : Set S} (hB : MeasurableSet B) (hBM : M B ≠ ⊤) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    AEMeasurable (fun ω => G.indicator 1 ((N ω).map Prod.fst) *
      nexp (∫⁻ z, tst B t A (fun i => {v i ((N ω).map Prod.fst)}) z ∂N ω)) P ∧
    AEMeasurable (fun ω => G.indicator 1 ((N ω).map Prod.fst) *
      nexp (∫⁻ x, gK K (tst B t A fun i => {v i ((N ω).map Prod.fst)}) x ∂(N ω).map Prod.fst)) P ∧
    ∫⁻ ω, G.indicator 1 ((N ω).map Prod.fst) * nexp (∫⁻ z, tst B t A (fun i => {v i ((N ω).map Prod.fst)}) z ∂N ω) ∂P =
      ∫⁻ ω, G.indicator 1 ((N ω).map Prod.fst) *
        nexp (∫⁻ x, gK K (tst B t A fun i => {v i ((N ω).map Prod.fst)}) x ∂(N ω).map Prod.fst) ∂P := by
  have := prob h
  have hn := isPoisson_fst h
  have hnm : AEMeasurable (fun ω => (N ω).map Prod.fst) P := measurable_fstM.comp_aemeasurable hN
  have hG1 : Measurable (G.indicator (1 : Measure S → ℝ≥0∞)) := measurable_one.indicator hG
  -- cells
  let R : (k : ℕ) → (Fin r → Fin k → Bool) → Fin r → Set S := fun k c i => {x | code S k x = c i}
  have hR : ∀ k c i, MeasurableSet (R k c i) := fun k c i => measurable_code k (measurableSet_singleton (c i))
  let c : (k : ℕ) → Measure S → Fin r → Fin k → Bool := fun k n i => code S k (v i n)
  have hc : ∀ k, Measurable (c k) := fun k => measurable_pi_iff.2 fun i => (measurable_code k).comp (hv i)
  have hcell := fun k => marks_cells h hN hG1 (hc k) (f := fun c => tst B t A (R k c)) fun c => measurable_tst hB t hA (hR k c)
  have hm : ∀ k c, Measurable (tst B t A (R k c)) := fun k c => measurable_tst hB t hA (hR k c)
  -- for each `x` the test functions are eventually the limit
  have hev : ∀ (n : Measure S) (x : S), ∀ᶠ k in atTop, ∀ y, tst B t A (R k (c k n)) (x, y) = tst B t A (fun i => {v i n}) (x, y) := by
    intro n x
    filter_upwards [eventually_all.2 fun i => code_eventually x (v i n)] with k hk y
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (x, y) ∈ ((R k (c k n) i) ∩ B) ×ˢ (A i)ᶜ ↔ (x, y) ∈ (({v i n} : Set S) ∩ B) ×ˢ (A i)ᶜ := by
      simp only [mem_prod, mem_inter_iff, mem_singleton_iff]
      rw [← hk i]
      rfl
    by_cases h2 : (x, y) ∈ (({v i n} : Set S) ∩ B) ×ˢ (A i)ᶜ
    · rw [indicator_of_mem h2, indicator_of_mem (h1.2 h2)]
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 (h1.1 h3)]
  have hBfin : ∀ᵐ ω ∂P, (N ω).map Prod.fst B < ⊤ := by
    filter_upwards [natCast_aux hn hB hBM] with ω ⟨k, hk⟩
    rw [hk]
    exact ENNReal.natCast_lt_top k
  have hdom : ∀ᵐ ω ∂P, ∫⁻ x, B.indicator (fun _ => (r : ℝ≥0∞) * t) x ∂(N ω).map Prod.fst ≠ ⊤ := by
    filter_upwards [hBfin] with ω hω
    rw [lintegral_indicator_const hB]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top r) ht) hω.ne
  have hBm : Measurable (B.indicator fun _ => (r : ℝ≥0∞) * t) := measurable_const.indicator hB
  have hle : ∀ (n : Measure S) (a : ℝ≥0∞), G.indicator 1 n * nexp a ≤ 1 := fun n a =>
    mul_le_one' (indicator_le_self' (f := (1 : Measure S → ℝ≥0∞)) (fun _ _ => zero_le) _) (nexp_le_one _)
  have mL : ∀ k, AEMeasurable (fun ω => G.indicator 1 ((N ω).map Prod.fst) *
      nexp (∫⁻ z, tst B t A (R k (c k ((N ω).map Prod.fst))) z ∂N ω)) P := by
    intro k
    have h1 : Measurable fun q : (Fin r → Fin k → Bool) × Measure (S × T) => nexp (∫⁻ z, tst B t A (R k q.1) z ∂q.2) :=
      measurable_from_prod_countable_right fun d => measurable_nexp_int (hm k d)
    exact (hG1.comp_aemeasurable hnm).mul (h1.comp_aemeasurable (((hc k).comp_aemeasurable hnm).prodMk hN))
  have tL : ∀ᵐ ω ∂P, Tendsto (fun k => G.indicator 1 ((N ω).map Prod.fst) *
      nexp (∫⁻ z, tst B t A (R k (c k ((N ω).map Prod.fst))) z ∂N ω)) atTop
      (𝓝 (G.indicator 1 ((N ω).map Prod.fst) * nexp (∫⁻ z, tst B t A (fun i => {v i ((N ω).map Prod.fst)}) z ∂N ω))) := by
      filter_upwards [hdom] with ω hω
      refine ENNReal.Tendsto.const_mul ((continuous_nexp.tendsto _).comp ?_) (Or.inr (by
        by_cases hx : (N ω).map Prod.fst ∈ G <;> simp [hx]))
      refine tendsto_lintegral_of_dominated_convergence (fun z => B.indicator (fun _ => (r : ℝ≥0∞) * t) z.1) (fun k => hm k _)
        (fun k => .of_forall fun z => tst_le B t A _ z.1 z.2) ?_ (.of_forall fun z => ?_)
      · rwa [lintegral_map hBm measurable_fst] at hω
      · exact tendsto_const_nhds.congr' ((hev _ z.1).mono fun k hk => (hk z.2).symm)
  have mR : ∀ k, AEMeasurable (fun ω => G.indicator 1 ((N ω).map Prod.fst) *
      nexp (∫⁻ x, gK K (tst B t A (R k (c k ((N ω).map Prod.fst)))) x ∂(N ω).map Prod.fst)) P := by
    intro k
    have h1 : Measurable fun q : (Fin r → Fin k → Bool) × Measure S => nexp (∫⁻ x, gK K (tst B t A (R k q.1)) x ∂q.2) :=
      measurable_from_prod_countable_right fun d => measurable_nexp_int (measurable_gK (hm k d))
    exact (hG1.comp_aemeasurable hnm).mul (h1.comp_aemeasurable (((hc k).comp_aemeasurable hnm).prodMk hnm))
  have tR : ∀ᵐ ω ∂P, Tendsto (fun k => G.indicator 1 ((N ω).map Prod.fst) *
      nexp (∫⁻ x, gK K (tst B t A (R k (c k ((N ω).map Prod.fst)))) x ∂(N ω).map Prod.fst)) atTop
      (𝓝 (G.indicator 1 ((N ω).map Prod.fst) *
        nexp (∫⁻ x, gK K (tst B t A fun i => {v i ((N ω).map Prod.fst)}) x ∂(N ω).map Prod.fst))) := by
      filter_upwards [hdom] with ω hω
      refine ENNReal.Tendsto.const_mul ((continuous_nexp.tendsto _).comp ?_) (Or.inr (by
        by_cases hx : (N ω).map Prod.fst ∈ G <;> simp [hx]))
      refine tendsto_lintegral_of_dominated_convergence (B.indicator fun _ => (r : ℝ≥0∞) * t) (fun k => measurable_gK (hm k _))
        (fun k => .of_forall fun x => gK_le fun y => tst_le B t A _ x y) hω (.of_forall fun x => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev ((N ω).map Prod.fst) x] with k hk
      simp only [gK, hk]
  have hL := tendsto_lintegral_of_dominated_convergence' (μ := P) (fun _ => 1) mL (fun k => .of_forall fun ω => hle _ _) (by simp) tL
  have hRt := tendsto_lintegral_of_dominated_convergence' (μ := P) (fun _ => 1) mR (fun k => .of_forall fun ω => hle _ _) (by simp) tR
  exact ⟨aemeasurable_of_tendsto_metrizable_ae atTop mL tL, aemeasurable_of_tendsto_metrizable_ae atTop mR tR,
    tendsto_nhds_unique hL (hRt.congr fun k => (hcell k).symm)⟩

/-- The right side at one configuration: `n` has simple points at the different `v i ∈ B`. -/
theorem gK_pts [IsMarkovKernel K] {r : ℕ} {v : Fin r → S} (hvi : Function.Injective v) {B : Set S} (hvB : ∀ i, v i ∈ B) {n : Measure S}
    (hn : ∀ i, n {v i} = 1) {A : Fin r → Set T} (hA : ∀ i, MeasurableSet (A i)) (t : ℝ≥0∞) :
    nexp (∫⁻ x, gK K (tst B t A fun i => {v i}) x ∂n) = ∏ i, (K (v i) (A i) + nexp t * K (v i) (A i)ᶜ) := by
  have h1 : ∀ x, gK K (tst B t A fun i => {v i}) x = ∑ i, gK K (tst B t A fun i => {v i}) (v i) * ({v i} : Set S).indicator 1 x := by
    intro x
    by_cases hx : ∃ j, x = v j
    · obtain ⟨j, rfl⟩ := hx
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hvi.ne hi.symm]) (by simp)]
      simp
    · push Not at hx
      have h2 : ∀ y, tst B t A (fun i => {v i}) (x, y) = 0 := fun y => by simp [tst, hx]
      have h3 : gK K (tst B t A fun i => {v i}) x = 0 := nonpos_iff_eq_zero.1 (gK_le fun y => (h2 y).le)
      rw [h3]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [indicator_of_notMem (by simpa using hx i), mul_zero]
  rw [lintegral_congr h1]
  rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (singl_meas _)).const_mul _, nexp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (singl_meas _)), lintegral_indicator_one (singl_meas _), hn j, mul_one, nexp_gK]
  have h2 : ∀ y, nexp (tst B t A (fun i => {v i}) (v j, y)) = (A j).indicator 1 y + nexp t * (A j)ᶜ.indicator 1 y := by
    intro y
    have h3 : tst B t A (fun i => {v i}) (v j, y) = t * (A j)ᶜ.indicator 1 y := by
      rw [tst, Finset.sum_eq_single j (fun i _ hi => by simp [hvi.ne hi.symm]) (by simp)]
      by_cases hy : y ∈ A j <;> simp [hy, hvB j]
    rw [h3]
    by_cases hy : y ∈ A j <;> simp [hy]
  simp_rw [h2]
  rw [lintegral_add_left (measurable_one.indicator (hA j)), lintegral_const_mul _ (measurable_one.indicator (hA j).compl),
    lintegral_indicator_one (hA j), lintegral_indicator_one (hA j).compl]

theorem tendsto_nexp_nat {a : ℝ≥0∞} : Tendsto (fun m : ℕ => nexp (m * a)) atTop (𝓝 (if a = 0 then 1 else 0)) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [ite_eq_right ha]
    have h1 : Tendsto (fun m : ℕ => (m : ℝ≥0∞) * a) atTop (𝓝 (⊤ * a)) :=
      ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top (.inl ENNReal.top_ne_zero)
    rw [ENNReal.top_mul ha] at h1
    simpa [Function.comp_def] using (continuous_nexp.tendsto _).comp h1

/-- **Marks at chosen points.** -/
theorem marks_aux [SigmaFinite M] [IsMarkovKernel K] (h : IsPoisson N (M ⊗ₘ K) P) (hN : AEMeasurable N P) {r : ℕ}
    {v : Fin r → Measure S → S} (hv : ∀ i, Measurable (v i))
    (hv1 : ∀ᵐ ω ∂P, ∀ i, (N ω).map Prod.fst {v i ((N ω).map Prod.fst)} = 1)
    (hvi : ∀ᵐ ω ∂P, Function.Injective fun i => v i ((N ω).map Prod.fst)) {G : Set (Measure S)} (hG : MeasurableSet G)
    {A : Fin r → Set T} (hA : ∀ i, MeasurableSet (A i)) :
    P {ω | (N ω).map Prod.fst ∈ G ∧ ∀ i, N ω ({v i ((N ω).map Prod.fst)} ×ˢ (A i)ᶜ) = 0} =
      ∫⁻ ω in {ω | (N ω).map Prod.fst ∈ G}, ∏ i, K (v i ((N ω).map Prod.fst)) (A i) ∂P := by
  have := prob h
  have hnm : AEMeasurable (fun ω => (N ω).map Prod.fst) P := measurable_fstM.comp_aemeasurable hN
  let B : ℕ → Set S := spanningSets M
  have hB : ∀ m, MeasurableSet (B m) := measurableSet_spanningSets M
  let Gm : ℕ → Set (Measure S) := fun m => G ∩ ⋂ i, v i ⁻¹' B m
  have hGm : ∀ m, MeasurableSet (Gm m) := fun m => hG.inter (MeasurableSet.iInter fun i => hv i (hB m))
  have key := fun m : ℕ => marks_pts h hN hv (hGm m) hA (hB m) (measure_spanningSets_lt_top M m).ne (ENNReal.natCast_ne_top m)
  have hle : ∀ (m : ℕ) (n : Measure S) (a : ℝ≥0∞), (Gm m).indicator 1 n * nexp a ≤ 1 := fun m n a =>
    mul_le_one' (indicator_le_self' (f := (1 : Measure S → ℝ≥0∞)) (fun _ _ => zero_le) _) (nexp_le_one _)
  have hevB : ∀ n : Measure S, ∀ᶠ m in atTop, ∀ i, v i n ∈ B m := fun n => eventually_all.2 fun i => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_spanningSets M).symm ▸ mem_univ (v i n) : v i n ∈ ⋃ m, spanningSets M m)
    filter_upwards [eventually_ge_atTop m] with m' hm'
    exact monotone_spanningSets M hm' hm
  have hevG : ∀ n : Measure S, ∀ᶠ m in atTop, (Gm m).indicator (1 : Measure S → ℝ≥0∞) n = G.indicator 1 n := fun n => by
    filter_upwards [hevB n] with m hm
    by_cases hn : n ∈ G
    · have h' : n ∈ Gm m := ⟨hn, mem_iInter.2 hm⟩
      rw [indicator_of_mem hn, indicator_of_mem h']
    · rw [indicator_of_notMem hn, indicator_of_notMem fun h' => hn h'.1]
  let E : Set Ω := {ω | (N ω).map Prod.fst ∈ G ∧ ∀ i, N ω ({v i ((N ω).map Prod.fst)} ×ˢ (A i)ᶜ) = 0}
  have tL : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (Gm m).indicator 1 ((N ω).map Prod.fst) *
      nexp (∫⁻ z, tst (B m) m A (fun i => {v i ((N ω).map Prod.fst)}) z ∂N ω)) atTop (𝓝 (E.indicator 1 ω)) := by
    refine .of_forall fun ω => ?_
    set n := (N ω).map Prod.fst with hn
    have h1 : Tendsto (fun m : ℕ => G.indicator (1 : Measure S → ℝ≥0∞) n * ∏ i, nexp (m * N ω ({v i n} ×ˢ (A i)ᶜ))) atTop
        (𝓝 (G.indicator 1 n * ∏ i, if N ω ({v i n} ×ˢ (A i)ᶜ) = 0 then 1 else 0)) := by
      refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => tendsto_nexp_nat) fun i _ => ?_)
        (Or.inr (by by_cases hx : n ∈ G <;> simp [hx]))
      split_ifs <;> simp
    have h2 : G.indicator (1 : Measure S → ℝ≥0∞) n * (∏ i, if N ω ({v i n} ×ˢ (A i)ᶜ) = 0 then 1 else 0) = E.indicator 1 ω := by
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω, indicator_of_mem hω.1, Finset.prod_eq_one fun i _ => ite_eq_left (hω.2 i)]
        simp
      · rw [indicator_of_notMem hω]
        by_cases hx : n ∈ G
        · obtain ⟨i, hi⟩ := not_forall.1 fun h' => hω ⟨hx, h'⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
        · simp [hx]
    rw [← h2]
    refine h1.congr' ?_
    filter_upwards [hevG n, hevB n] with m hm1 hm2
    rw [hm1, lintegral_tst (hB m) _ hA (fun i => singl_meas _), nexp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [inter_eq_left.2 (singleton_subset_iff.2 (hm2 i))]
  have tR : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (Gm m).indicator 1 ((N ω).map Prod.fst) *
      nexp (∫⁻ x, gK K (tst (B m) m A fun i => {v i ((N ω).map Prod.fst)}) x ∂(N ω).map Prod.fst)) atTop
      (𝓝 (G.indicator 1 ((N ω).map Prod.fst) * ∏ i, K (v i ((N ω).map Prod.fst)) (A i))) := by
    filter_upwards [hv1, hvi] with ω h1 h2
    set n := (N ω).map Prod.fst with hn
    have h3 : Tendsto (fun m : ℕ => nexp (m : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa using tendsto_nexp_nat (a := 1)
    have h4 : Tendsto (fun m : ℕ => G.indicator (1 : Measure S → ℝ≥0∞) n *
        ∏ i, (K (v i n) (A i) + nexp m * K (v i n) (A i)ᶜ)) atTop (𝓝 (G.indicator 1 n * ∏ i, K (v i n) (A i))) := by
      refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => ?_) fun i _ => measure_ne_top _ _)
        (Or.inr (by by_cases hx : n ∈ G <;> simp [hx]))
      simpa using (tendsto_const_nhds (x := K (v i n) (A i))).add
        (ENNReal.Tendsto.mul_const h3 (.inr (measure_ne_top (K (v i n)) (A i)ᶜ)))
    refine h4.congr' ?_
    filter_upwards [hevG n, hevB n] with m hm1 hm2
    rw [hm1, gK_pts h2 hm2 h1 hA]
  have hL := tendsto_lintegral_of_dominated_convergence' (μ := P) (fun _ => 1) (fun m => (key m).1)
    (fun m => .of_forall fun ω => hle m _ _) (by simp) tL
  have hR := tendsto_lintegral_of_dominated_convergence' (μ := P) (fun _ => 1) (fun m => (key m).2.1)
    (fun m => .of_forall fun ω => hle m _ _) (by simp) tR
  have hfin := tendsto_nhds_unique hL (hR.congr fun m => (key m).2.2.symm)
  have hEm : NullMeasurableSet E P := by
    have h1 : AEMeasurable (E.indicator (1 : Ω → ℝ≥0∞)) P := aemeasurable_of_tendsto_metrizable_ae atTop (fun m => (key m).1) tL
    have h2 : E = E.indicator (1 : Ω → ℝ≥0∞) ⁻¹' {1} := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [hω]
    rw [h2]
    exact h1.nullMeasurable (measurableSet_singleton 1)
  have hGn : NullMeasurableSet {ω | (N ω).map Prod.fst ∈ G} P := hnm.nullMeasurable hG
  rw [lintegral_indicator_one₀ hEm] at hfin
  rw [← lintegral_indicator₀ hGn]
  refine hfin.trans (lintegral_congr fun ω => ?_)
  by_cases hx : (N ω).map Prod.fst ∈ G
  · simp [hx]
  · simp [hx]

end Pts

end MoT.POIA
