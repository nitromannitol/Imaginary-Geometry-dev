import IGBlueprint.Lib.N78_MufStg
import IGBlueprint.Lib.N78_MufPrd
import IGBlueprint.Lib.N78_1FinEvt

/-!
# Node 78.1, `LawStep`, part (a): the measure theory of one fibre

`core`: `rest_law` and `fibre_law` together. `of_law`: the coordinates of a sequence with a product law. `from_fibre`, `to_fibre`: between "almost every pair" and "almost every
`a`, then almost every `b`" (the first direction needs that the event is measurable).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint

variable {X Y₁ Y₂ C A B : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y₁] [StandardBorelSpace Y₁] [Nonempty Y₁]
  [MeasurableSpace Y₂] [StandardBorelSpace Y₂] [Nonempty Y₂] [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B] [StandardBorelSpace B]
  [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

/-- **One fibre.** The new law of the variables which are drawn again. -/
theorem core {N : Measure B} [IsProbabilityMeasure N] {S : B → Y₁} {tl : B → Y₂} (hV : AEMeasurable (fun b => (S b, tl b)) N) {Λ : Kernel (Y₁ × Y₂) X}
    [IsMarkovKernel Λ] {σ : B → X} (hσ : Measurable σ) (hσi : Function.Injective σ) (hid : N.map (fun b => ((S b, tl b), σ b)) = (N.map fun b => (S b, tl b)) ⊗ₘ Λ)
    {E : Set Y₁} (hE : MeasurableSet E) {T : B → ℕ → C} {c : B → C} (hT : AEMeasurable T (N.restrict {b | S b ∈ E})) (hc : AEMeasurable c (N.restrict {b | S b ∈ E}))
    (π : ℕ → Measure C) [∀ i, IsProbabilityMeasure (π i)] (L : Kernel Y₁ C) [IsMarkovKernel L]
    (hj : ∀ Φ : Y₁ × (ℕ → C) × C → ℝ≥0∞, Measurable Φ →
      ∫⁻ b in {b | S b ∈ E}, Φ (S b, T b, c b) ∂N = ∫⁻ b in {b | S b ∈ E}, ∫⁻ l, ∫⁻ v, Φ (S b, l, v) ∂L (S b) ∂Measure.infinitePi π ∂N)
    {I J : Set ℕ} (hIJ : Disjoint I J) (m₀ : ℕ) (d : C) {t : (ℕ → C) → Y₂} (ht : Measurable t)
    (htl : ∀ᵐ b ∂N.restrict {b | S b ∈ E}, tl b = t fun n => if n ∈ J then T b n else d) {W : X → ℕ → C} (hW : ∀ b, W (σ b) = put I m₀ d (T b, c b)) :
    ∀ᵐ b ∂N, S b ∈ E → AEMeasurable W (Λ (S b, tl b)) ∧
      (Λ (S b, tl b)).map W = Measure.infinitePi fun n => if n = m₀ then L (S b) else if n ∈ I then π n else Measure.dirac d := by
  obtain ⟨Θ, h1, h2, h3⟩ := rest_law (hV.fst.mono_measure Measure.restrict_le_self) hT hc π L hj hIJ m₀ d ht htl
  have hem : MeasurableEmbedding σ := hσ.measurableEmbedding hσi
  have hWm : AEMeasurable W ((N.restrict ((fun b => (S b, tl b)) ⁻¹' (Prod.fst ⁻¹' E))).map σ) :=
    hem.aemeasurable_map_iff.2 (((meas_put I m₀ d).comp_aemeasurable (hT.prodMk hc)).congr (ae_of_all _ fun b => (hW b).symm))
  have h4 := fibre_law (Θ := Θ) hV hσ hid (E := Prod.fst ⁻¹' E) (measurable_fst hE) hWm (by simp only [hW]; exact h3)
  filter_upwards [h4] with b hb hbE
  obtain ⟨a1, a2⟩ := hb hbE
  exact ⟨a1, a2.trans (h2 _)⟩

/-- The coordinates of a sequence with a product law. -/
theorem of_law {κ : Measure X} [IsProbabilityMeasure κ] {W : X → ℕ → C} (hW : AEMeasurable W κ) {ν : ℕ → Measure C} (hν : ∀ i, IsProbabilityMeasure (ν i))
    (h : κ.map W = Measure.infinitePi ν) {I : Set ℕ} {f : ℕ → X → C} (hf : ∀ n ∈ I, f n =ᵐ[κ] fun x => W x n) :
    (∀ n ∈ I, HasLawOn κ (f n) (ν n)) ∧ iIndepFun (fun (n : I) (x : X) => f n x) κ := by
  have h1 : ∀ n, AEMeasurable (fun x => W x n) κ := fun n => (measurable_pi_apply n).comp_aemeasurable hW
  have h2 : ∀ n, κ.map (fun x => W x n) = ν n := fun n => by
    have a := AEMeasurable.map_map_of_aemeasurable (μ := κ) (g := fun z : ℕ → C => z n) (measurable_pi_apply n).aemeasurable hW
    rw [h, Measure.infinitePi_map_eval] at a
    exact a.symm
  refine ⟨fun n hn => ⟨(h1 n).congr (hf n hn).symm, (Measure.map_congr (hf n hn)).trans (h2 n)⟩, ?_⟩
  have h3 : iIndepFun (fun (n : ℕ) x => W x n) κ := (iIndepFun_iff_map_fun_eq_infinitePi_map₀' h1).2 (by
    simp only [h2]; exact h)
  exact (h3.precomp (g := fun n : I => (n : ℕ)) Subtype.val_injective).congr fun n => (hf n n.2).symm

theorem to_fibre {μ : Measure A} [IsProbabilityMeasure μ] {K : Kernel A B} [IsMarkovKernel K] {P : Measure X} [IsProbabilityMeasure P] {τ : X → A × B} {σ : A × B → X}
    (hτ : Measurable τ) (hσ : Measurable σ) (hs : ∀ x, σ (τ x) = x) (hP : P.map τ = μ ⊗ₘ K) {Q : X → Prop} (h : ∀ᵐ x ∂P, Q x) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂K a, Q (σ (a, b)) := by
  refine Measure.ae_ae_of_ae_compProd (p := fun q => Q (σ q)) ?_
  rw [← hP]
  exact E3.ae_map_code P τ hτ.aemeasurable σ hσ Q (by simpa only [hs] using h)

theorem from_fibre {μ : Measure A} [IsProbabilityMeasure μ] {K : Kernel A B} [IsMarkovKernel K] {P : Measure X} [IsProbabilityMeasure P] {τ : X → A × B} {σ : A × B → X}
    (hτ : Measurable τ) (hσ : Measurable σ) (hs : ∀ x, σ (τ x) = x) (hP : P.map τ = μ ⊗ₘ K) {Q : X → Prop} (hQ : NullMeasurableSet {x | Q x} P)
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂K a, Q (σ (a, b))) : ∀ᵐ x ∂P, Q x := by
  obtain ⟨Q₀, hQs, hQ₀, he⟩ := hQ.exists_measurable_superset_ae_eq
  have h1 := to_fibre hτ hσ hs hP he
  have h2 : ∀ᵐ q ∂μ ⊗ₘ K, σ q ∈ Q₀ := Measure.ae_compProd_of_ae_ae (hσ hQ₀) (by
    filter_upwards [h] with a ha
    filter_upwards [ha] with b hb using hQs hb)
  rw [← hP] at h2
  filter_upwards [ae_of_ae_map hτ.aemeasurable h2, he] with x a1 a2
  rw [hs] at a1
  exact a2.mp a1

end IGBlueprint.Lib.N78_Muf
