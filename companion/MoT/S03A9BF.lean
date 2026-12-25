import MoT.S03A9BE
import MoT.S03A8B

/-!
# A9b, part F: area and length

`area_dat`, `edge_dat`: the data of part E for a Gaussian field with a continuous `g`. `exists_ref`: a zero boundary field on the unit disk;
its mass on `B_{1/2}(0)`, and the length of its even part on `(-1/2, 1/2)`, are the references, with the negative moments of 3.A9a.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A9B

open MoT.Anc MoT.S03F1 MoT.S03F2 MoT.S03A1B MoT.S03A1A MoT.S03A2 MoT.S03A5

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {γ p : ℝ}

theorem fits_from {X : Type} [MetricSpace X] {S : Sch X} {A K : Set X} (H : S.Fits U A) (hK : IsCompact K) (hKA : K ⊆ A) :
    ∃ s₂ : ℝ, ∀ s ≥ s₂, ∀ t ∈ K, (s, t) ∈ S.ok U := eventually_atTop.1 (H.2 K hK hKA)

theorem area_dat {g : ℂ → ℂ → ℝ} {h : Ω → Fld U} (hg : Cont2 g (points U)) (H : IsGauss U (bulkKer g) P h) (hm : Measurable h)
    (hV : ∀ᵐ ω ∂P, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ (h ω)) (qArea γ (h ω))) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ points U) : Dat (areaS γ) volume P h (fun ω => qArea γ (h ω)) K ((areaS γ).lam ^ 2 * (1 + 0)) := by
  obtain ⟨s₂, h2⟩ := fits_from (areaS_fits γ U) hK hKU
  rw [← lk_zero] at H
  obtain ⟨Y, s₁, C, W⟩ := loc_two (fit_area γ) subset_rfl hg H hm hK (fun t ht => hKU ht) h2
  exact ⟨Y, s₁, C, points U, fun ω => areaSeq γ (h ω), W, hK, hKU, fun ω => area_rep γ (h ω),
    fun ω => (area_rep γ (h ω)).locFin (areaS_fits γ U), hV⟩

theorem edge_dat {J : Set ℝ} (hJ : FlatEdge U J) {g : ℂ → ℂ → ℝ} {h : Ω → Fld U} (hg : Cont2 g (points U ∪ onLine J))
    (H : IsGauss U (edgeKer g) P h) (hm : Measurable h)
    (hV : ∀ᵐ ω ∂P, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ (h ω)) (edgeLen γ J (h ω))) {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ J) : Dat (edgeS γ) volume P h (fun ω => edgeLen γ J (h ω)) K ((edgeS γ).lam ^ 2 * (1 + 1)) := by
  obtain ⟨s₂, h2⟩ := fits_from (edgeS_fits γ hJ) hK hKJ
  rw [← lk_one] at H
  obtain ⟨Y, s₁, C, W⟩ := loc_two (fit_edge γ) subset_union_left hg H hm hK (fun t ht => Or.inr (mem_image_of_mem _ (hKJ ht))) h2
  exact ⟨Y, s₁, C, J, fun ω => edgeSeq γ (h ω), W, hK, hKJ, fun ω => edge_rep γ (h ω) J,
    fun ω => (edge_rep γ (h ω) J).locFin (edgeS_fits γ hJ), hV⟩

/-- A zero boundary field on the unit disk exists. -/
theorem exists_ref : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW ((0 : ℝ) : ℂ) 1)),
    GFF P Z (fun _ => 0) := by
  obtain ⟨Z, h1, -⟩ := S03A8.cell_split S03A8.freeLaw_free (ι := Unit) (fun _ => ((0 : ℝ) : ℂ)) (fun _ => 1)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  exact ⟨_, _, _, Z (), S03S2.gff_iff_zb.2 ⟨S03A8.freeLaw_gauss.1, h1 ()⟩⟩

theorem zbg_cont {A : Set ℂ} {f : ℂ → ℂ} (hf : Continuous f) (h1 : ∀ z ∈ A, ‖z - (0 : ℝ)‖ < 1) (h2 : ∀ z ∈ A, ‖f z - (0 : ℝ)‖ < 1) :
    ContinuousOn (fun q : ℂ × ℂ => -zbg ((0 : ℝ) : ℂ) 1 q.1 (f q.2)) (A ×ˢ A) := by
  have h3 := (S03A1A.cont_log (f := fun q : ℂ × ℂ => ((1 : ℝ) : ℂ) ^ 2 - (q.1 - (0 : ℝ)) * star (f q.2 - (0 : ℝ))) (V := A ×ˢ A) (by fun_prop)
    (fun q hq => ball_ne (h1 _ hq.1) (h2 _ hq.2)) (Real.log 1)).neg
  exact h3

/-- **The bound with constants**, from the reference. -/
theorem finish {X : Type} [NormedAddCommGroup X] {F : X → ℝ → ℝ≥0∞} {K K₁ : Set X} {δ : ℝ} (hδ : 0 < δ) (hK : Metric.cthickening δ K ⊆ K₁)
    {m : ℝ≥0∞} (hm : m < ⊤)
    (H : ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ ∀ z r, 0 < r → r ≤ 1 → Metric.closedBall z r ⊆ K₁ → F z r ≤ ENNReal.ofReal (C₀ * r ^ (-D)) * m) :
    ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 r₀, F z r ≤ ENNReal.ofReal (C * r ^ (-D)) := by
  obtain ⟨C₀, D, h0, h⟩ := H
  refine ⟨C₀ * m.toReal, D, min 1 δ, lt_min one_pos hδ, fun z hz r hr => ?_⟩
  have h1 := hr.2.le.trans (min_le_left _ _)
  have h2 := hr.2.le.trans (min_le_right _ _)
  refine (h z r hr.1 h1 (((Metric.closedBall_subset_closedBall h2).trans (Metric.closedBall_subset_cthickening hz δ)).trans hK)).trans
    (le_of_eq ?_)
  have := Real.rpow_nonneg hr.1.le (-D)
  rw [mul_right_comm, ENNReal.ofReal_mul (p := C₀ * r ^ (-D)) (by positivity), ENNReal.ofReal_toReal hm.ne]

end MoT.S03A9B
