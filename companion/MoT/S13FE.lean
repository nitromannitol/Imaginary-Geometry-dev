import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N80_4FinChn
import MoT.S13FA

/-! # 13-F, fifth part: charts chosen from the data and the revealed curves; the law `fanLaw` of `SrfFan` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13F

open IGBlueprint.Lib

variable {γ T y : ℝ} {ι : Type} {x : ι → ℝ}

attribute [local instance] LQGMetric.standardBorelSpace_distOn N56_3Fin.borel_curve

/-- If a function `Φ (z, u)` has the same law `ν` under almost every conditional law, it is independent of the
condition and has law `ν`. -/
theorem hasLaw_of_given {Ω Z U W : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace W]
    [Nonempty U] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Z} {G : Ω → U} {K : Z → Measure U} (h : Given P F G K)
    {Φ : Z × U → W} (hΦ : AEMeasurable Φ (P.map fun ω => (F ω, G ω))) {ν : Measure W} [IsProbabilityMeasure ν]
    (hK : ∀ᵐ z ∂P.map F, (K z).map (fun u => Φ (z, u)) = ν) :
    HasLawOn P (fun ω => (F ω, Φ (F ω, G ω))) ((P.map F).prod ν) := by
  obtain ⟨κ, hκ, hκK, hl⟩ := N1_1.map_pair_eq_compProd h
  have hpair : AEMeasurable (fun ω => (F ω, G ω)) P := h.1.prodMk h.2.1
  have hP : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff h.1).2 inferInstance
  have hm : AEMeasurable (fun q : Z × U => (q.1, Φ q)) (P.map fun ω => (F ω, G ω)) :=
    measurable_fst.aemeasurable.prodMk hΦ
  refine ⟨hm.comp_aemeasurable hpair, ?_⟩
  have hae : ∀ᵐ q ∂P.map F ⊗ₘ κ, Φ q = hΦ.mk Φ q := by rw [← hl]; exact hΦ.ae_eq_mk
  have h1 : P.map (fun ω => (F ω, Φ (F ω, G ω))) = (P.map F ⊗ₘ κ).map fun q => (q.1, hΦ.mk Φ q) := by
    rw [← hl, AEMeasurable.map_map_of_aemeasurable (measurable_fst.prodMk hΦ.measurable_mk).aemeasurable hpair]
    refine Measure.map_congr ?_
    filter_upwards [ae_of_ae_map hpair hΦ.ae_eq_mk] with ω hω
    exact Prod.ext rfl hω
  rw [h1]
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hS : Measurable fun q : Z × U => (q.1, hΦ.mk Φ q) := measurable_fst.prodMk hΦ.measurable_mk
  rw [Measure.map_apply hS (hA.prod hB), Measure.compProd_apply (hS (hA.prod hB)), Measure.prod_prod,
    mul_comm, ← setLIntegral_const, ← lintegral_indicator hA]
  · refine lintegral_congr_ae ?_
    filter_upwards [hκK, hK, Measure.ae_ae_of_ae_compProd hae] with z h2 h3 h4
    have h5 : (κ z).map (fun u => hΦ.mk Φ (z, u)) = ν := by
      rw [← h3, ← h2]
      exact Measure.map_congr (h4.mono fun u hu => hu.symm)
    by_cases hz : z ∈ A
    · have h6 : Measurable fun u => hΦ.mk Φ (z, u) := hΦ.measurable_mk.comp measurable_prodMk_left
      rw [indicator_of_mem hz, ← h5, Measure.map_apply h6 hB]
      congr 1
      ext u; simp [hz]
    · rw [indicator_of_notMem hz]
      convert measure_empty (μ := κ z)
      ext u; simp [hz]

theorem prob_raysLaw (hγ : γ ∈ Ioo 0 2) (T' : ℝ) {J : Type} (x' : J → ℝ) (hx : ∀ i, x' i ∈ Ioo 0 T') :
    IsProbabilityMeasure (raysLaw γ T' x') := by
  have := prob_fan hγ T'
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 fun i => measurable_ray hγ (hx i)).aemeasurable).2
    inferInstance

/-- Different components, in any charts: independent fans. -/
theorem CurvesGiven.law_family {s : Side} {c : Curve} {ν : Measure ({i // Beyond s y (x i)} → Curve)}
    (h : CurvesGiven γ T y x s c ν) {J : Type} [Countable J] (q : J → Pocket) (hq : ∀ j, (q j).ofChord c)
    (hs : ∀ j, (q j).side = s) (hi : Function.Injective (Pocket.dom ∘ q)) :
    HasLawOn ν (fun r j i => (q j).branch (r i))
      (Measure.infinitePi fun _ : J => raysLaw γ (width s T y) fun i : {i // Beyond s y (x i)} => subPos s y (x i)) := by
  have := h.prob
  have hm := fun j => (h.pocket (q j) (hq j) (hs j)).1
  refine ⟨aemeasurable_pi_iff.2 hm, ?_⟩
  have hind : iIndepFun (fun j (r : {i // Beyond s y (x i)} → Curve) i => (q j).branch (r i)) ν := by
    rw [iIndepFun_iff_finset]
    intro S
    have e := (S.equivFin).symm
    have h' := h.across S.card (fun j => q (e j).1) (fun j => ⟨hq _, hs _⟩) fun i j hij =>
      e.injective (Subtype.ext (hi hij))
    exact iIndepFun.of_precomp (g := e) e.surjective h'
  rw [hind.map_fun_eq_infinitePi_map₀' hm]
  congr 1
  funext j
  exact (h.pocket (q j) (hq j) (hs j)).2

/-! ### Agreement with `fanLaw` -/

/-- The position of the curve `j` of `fanLaw γ w`. -/
def pos {n : ℕ} (w : Fin (n + 1) → ℝ) (j : Fin n) : ℝ := ∑ i ∈ Finset.Iic j.castSucc, w i

theorem fanLaw_eq (γ : ℝ) {n : ℕ} (w : Fin (n + 1) → ℝ) : fanLaw γ w = raysLaw γ (∑ i, w i) (pos w) := rfl

theorem pos_mem {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) (j : Fin n) : pos w j ∈ Ioo 0 (∑ i, w i) := by
  refine ⟨Finset.sum_pos (fun i _ => hw i) ⟨j.castSucc, Finset.mem_Iic.2 le_rfl⟩, ?_⟩
  refine Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ (Fin.last n)) ?_ (hw _) fun i _ _ => (hw i).le
  rw [Finset.mem_Iic, not_le]
  exact Fin.castSucc_lt_last j

theorem pos_strictMono {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) : StrictMono (pos w) := by
  intro i j hij
  refine Finset.sum_lt_sum_of_subset (Finset.Iic_subset_Iic.2 (Fin.castSucc_le_castSucc_iff.2 hij.le))
    (Finset.mem_Iic.2 le_rfl) ?_ (hw _) fun i _ _ => (hw i).le
  rw [Finset.mem_Iic, not_le]
  exact Fin.castSucc_lt_castSucc_iff.2 hij

theorem line_measurable (hγ : γ ∈ Ioo 0 2) (T θ : ℝ) : Measurable ((fanData γ T).line (γ ^ 2) 0 θ) := by
  rw [show (fanData γ T).line (γ ^ 2) 0 θ = _ from funext (ExtMillerWu.line_shift _ θ)]
  exact (N15_6.fieldGraph_graphPath (flowing_sq hγ).1 (fan_ordered γ T θ)).1.comp (measurable_shift _)

theorem fanLaw_spec (hγ : γ ∈ Ioo 0 2) {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    (fanData γ (∑ i, w i)).valid ∧ IsProbabilityMeasure (fanLaw γ w) ∧
      ∀ θ, AEMeasurable ((fanData γ (∑ i, w i)).line (γ ^ 2) 0 θ) (fanData γ (∑ i, w i)).law :=
  ⟨fanData_valid _ _, prob_raysLaw hγ _ _ (pos_mem hw), fun θ => (line_measurable hγ _ θ).aemeasurable⟩

theorem fanLaw_one {W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    fanLaw γ ![W₁, W₂] = oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)) := by
  have e : ∑ i, (![W₁, W₂] : Fin 2 → ℝ) i = W₁ + W₂ := by simp
  have e1 : ∀ j, pos (![W₁, W₂] : Fin 2 → ℝ) j = W₁ := fun j => by
    fin_cases j
    show ∑ i ∈ Finset.Iic (0 : Fin 2), (![W₁, W₂] : Fin 2 → ℝ) i = W₁
    rw [show Finset.Iic (0 : Fin 2) = {0} by decide]
    simp
  have hx : W₁ ∈ Ioo 0 (W₁ + W₂) := ⟨h₁, by linarith⟩
  have h := (ray_law hγ hx).2
  rw [show W₁ + W₂ - W₁ - 2 = W₂ - 2 by ring] at h
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  rw [fanLaw_eq, e, raysLaw, oneCurve, ← h, Measure.map_map hc (measurable_ray hγ hx)]
  congr 1
  funext u j
  rw [e1]; rfl

end MoT.S13F
