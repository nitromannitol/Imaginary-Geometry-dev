import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.Lib.N8_4FinMir
import IGBlueprint.Lib.N43_1FinHalf
import MoT.SrfFan

/-!
# The fan of flow lines: it is a law, and one line is the curve of DMS 1.2

The two obligations `GEN.fanLaw_spec` and `GEN.fanLaw_one` of `SrfOpen.lean`, with the same wording, and
the law of a single line at any position (`hasLawOn_line`), text §13.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.SRO4

theorem fanData_valid (γ T : ℝ) : (fanData γ T).valid := by
  intro y hy
  have h0 : y ≠ 0 := by simpa [fanData] using hy
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [eventually_lt_nhds h] with z hz
    simp [fanData, h, hz]
  · filter_upwards [eventually_gt_nhds h] with z hz
    simp [fanData, not_lt.2 h.le, not_lt.2 hz.le]

/-- A line of a field with step boundary data is a measurable function of the field, for every angle. -/
theorem measurable_line {k : ℝ} (hk : 0 < k) (b : Steps) (θ : ℝ) : Measurable (b.line k 0 θ) := by
  have h1 := (N15_6.fieldGraph_graphPath hk (N5_2.word_ordered b k 0 θ)).1
  have e : b.line k 0 θ = graphPath k (b.word k 0 θ) ∘ N79Transfer.shift k 0 θ := by
    funext h
    show (graphPath k (b.word k 0 θ) (N79Transfer.shift k 0 θ h)).map (translate ((0 : ℝ) : ℂ)) = _
    simpa using N7_1L.map_translate_zero (graphPath k (b.word k 0 θ) (N79Transfer.shift k 0 θ h))
  rw [e]
  exact h1.comp (N79Transfer.measurable_shift k 0 θ)

theorem heights_adj {k l r y : ℝ} : (Word.adjacent l r).heights k y =
    if y < 0 then -lam k * (1 + l) else lam k * (1 + r) := by
  show InteractingSLE.forceBoundaryData _ _ _ _ _ _ = _
  unfold InteractingSLE.forceBoundaryData
  split_ifs with h
  · congr 2
    rw [Finset.filter_true_of_mem]
    · exact Fin.sum_univ_one _
    · intro i _; fin_cases i; exact h
  · congr 2
    rw [Finset.filter_true_of_mem]
    · exact Fin.sum_univ_one _
    · intro i _; fin_cases i; exact not_lt.1 h

/-- Text §13.1: the line at the position `x` in the fan of total weight `T` is an
`SLE_k(x - 2; T - x - 2)`. -/
theorem hasLawOn_line {γ T x : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hT : x < T) :
    HasLawOn (fanData γ T).law
      ((fanData γ T).line (γ ^ 2) 0 ((1 - x) * lam (γ ^ 2) / chi (γ ^ 2)))
      (adjLaw (γ ^ 2) (x - 2) (T - x - 2)) := by
  have hf : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hk := hf.1
  have hχ : chi (γ ^ 2) ≠ 0 := (N43_1Fin.chi_pos hf).ne'
  set b := fanData γ T with hb
  set k := γ ^ 2
  set θ := (1 - x) * lam k / chi k with hθ
  have hv : b.valid := fanData_valid γ T
  have ho := N5_2.word_ordered b k 0 θ
  have ha := N7_1.legal_adj (a := x - 2) (b := T - x - 2) (by linarith) (by linarith)
  have hh : ∀ y ∉ ({0} : Set ℝ), (Word.adjacent (x - 2) (T - x - 2)).heights k y =
      (b.word k 0 θ).heights k y := by
    intro y hy
    have hy0 : y ≠ 0 := hy
    rw [N5_2Fin.heights_value hk hv 0 θ hy0 (by simpa [hb, fanData] using hy0), heights_adj, hθ,
      div_mul_cancel₀ _ hχ]
    simp only [hb, fanData, add_zero]
    split_ifs <;> ring
  have hc := N8_4Fin.cum_of_heights hk ha.1 ho (finite_singleton 0) hh
  have hl : (b.word k 0 θ).legal := ⟨ho, fun s r hr => by rw [← hc s r hr]; exact ha.2 s r hr⟩
  have hr : (b.word k 0 θ).ready := N5_2.ready_of_legal hl
  obtain ⟨hs, hline⟩ := N79Transfer.field_law hk hv 0 θ hr
  obtain ⟨hGm, hG⟩ := N15_6.hasLawOn_graphPath hk ho
  refine ⟨(measurable_line hk b θ).aemeasurable, ?_⟩
  have e : b.line k 0 θ = graphPath k (b.word k 0 θ) ∘ N79Transfer.shift k 0 θ := by
    funext h
    rw [hline h]
    simpa using N7_1L.map_translate_zero (graphPath k (b.word k 0 θ) (N79Transfer.shift k 0 θ h))
  have hGm' := (N15_6.fieldGraph_graphPath hk ho).1
  rw [e, ← Measure.map_map hGm' (N79Transfer.measurable_shift k 0 θ), hs.2, hG]
  exact (N14_1.chordal_eq_of_cum hk ha.1 ho hc).symm

theorem measurable_fan {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (w : Fin (n + 1) → ℝ) :
    Measurable fun h (j : Fin n) => (fanData γ (∑ i, w i)).line (γ ^ 2) 0
      ((1 - ∑ i ∈ Finset.Iic j.castSucc, w i) * lam (γ ^ 2) / chi (γ ^ 2)) h :=
  Measurable.of_eval fun _ => measurable_line (by have := hγ.1; positivity) _ _

/-- The boundary data of the fan are admissible, the curves are measurable functions of the field. -/
theorem fanLaw_spec {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    (fanData γ (∑ i, w i)).valid ∧ IsProbabilityMeasure (fanLaw γ w) ∧
      ∀ θ, AEMeasurable ((fanData γ (∑ i, w i)).line (γ ^ 2) 0 θ) (fanData γ (∑ i, w i)).law := by
  have hv := fanData_valid γ (∑ i, w i)
  have := HalfDiscLine.prob_steps hv
  exact ⟨hv, (Measure.isProbabilityMeasure_map_iff (measurable_fan hγ w).aemeasurable).2 this,
    fun θ => (measurable_line (by have := hγ.1; positivity) _ θ).aemeasurable⟩

/-- The line `j` of the fan is an `SLE_k` whose weights are the total weights on its two sides. -/
theorem fanLaw_marginal {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 < w i) (j : Fin n) :
    (fanLaw γ w).map (fun c => c j) = adjLaw (γ ^ 2) (∑ i ∈ Finset.Iic j.castSucc, w i - 2)
      (∑ i, w i - ∑ i ∈ Finset.Iic j.castSucc, w i - 2) := by
  unfold fanLaw
  rw [Measure.map_map (measurable_pi_apply j) (measurable_fan hγ w)]
  refine (hasLawOn_line hγ (Finset.sum_pos (fun i _ => hw i) ⟨_, Finset.mem_Iic.2 le_rfl⟩) ?_).2
  exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ (Fin.last n))
    (fun h => absurd (Finset.mem_Iic.1 h) (not_le.2 (Fin.castSucc_lt_last j))) (hw _)
    fun i _ _ => (hw i).le

/-- For one curve the fan is the curve of DMS 1.2, so item 1.3 with `n = 1` is item 1.2. -/
theorem fanLaw_one {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    fanLaw γ ![W₁, W₂] = oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)) := by
  have hw : ∀ i, 0 < ![W₁, W₂] i := by intro i; fin_cases i <;> simpa
  have h := fanLaw_marginal hγ ![W₁, W₂] hw 0
  have e1 : ∑ i ∈ Finset.Iic (Fin.castSucc (0 : Fin 1)), ![W₁, W₂] i = W₁ := by
    rw [show Finset.Iic (Fin.castSucc (0 : Fin 1)) = {0} from by decide]; simp
  have e2 : ∑ i, ![W₁, W₂] i = W₁ + W₂ := by simp
  rw [e1, e2, show W₁ + W₂ - W₁ - 2 = W₂ - 2 by ring] at h
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := Measurable.of_eval fun _ => measurable_id
  unfold oneCurve
  rw [← h, Measure.map_map hc (measurable_pi_apply 0)]
  conv_lhs => rw [← Measure.map_id (μ := fanLaw γ ![W₁, W₂])]
  congr 1
  funext c i
  rw [Subsingleton.elim i 0]; rfl

end MoT.SRO4
