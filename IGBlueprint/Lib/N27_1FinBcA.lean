import IGBlueprint.Lib.N27_5FinLRInd
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Node 27.1: infinitely many successes of independent helpers

`often_of_fibres`: let the readings `δ ω 0, δ ω 1, ...` be independent given `g ω`, and let the labels
`i (y (δ ω 0))` be chosen by a record `y` of the first one. If for almost every value of the record the
conditional chances of the chosen helpers have infinite sum, for almost every field and first ray over this
value, then infinitely many of the chosen helpers succeed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_2Fin (GivenL)
open IGBlueprint.Lib.N27_5FinLR (family_law)

/-- The second Borel-Cantelli lemma for coordinates. -/
theorem pi_often {N C : Type} [MeasurableSpace N] [MeasurableSpace C] {ν : Measure N} [IsProbabilityMeasure ν]
    {f : ℕ → N → C} (hf : ∀ j, Measurable (f j)) {D : ℕ → Set C} (hD : ∀ j, MeasurableSet (D j)) {i : ℕ → ℕ}
    (hi : Function.Injective i) (hs : ∑' n, (ν.map (f (i n))) (D (i n)) = ∞) :
    ∀ᵐ u ∂Measure.infinitePi fun _ : ℕ => ν, ∃ᶠ n in atTop, f (i n) (u (i n)) ∈ D (i n) := by
  let E : ℕ → Set (ℕ → N) := fun n => (fun u => f (i n) (u (i n))) ⁻¹' D (i n)
  have hm : ∀ n, Measurable fun u : ℕ → N => f (i n) (u (i n)) := fun n => (hf _).comp (measurable_pi_apply _)
  have hE : ∀ n, MeasurableSet (E n) := fun n => hm n (hD _)
  have h1 : iIndepFun (fun n (u : ℕ → N) => f (i n) (u (i n))) (Measure.infinitePi fun _ : ℕ => ν) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := f) hf).precomp hi
  have h2 : iIndepSet E (Measure.infinitePi fun _ : ℕ => ν) := by
    rw [iIndepSet_iff_meas_biInter hE]
    intro s
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 h1) s fun n _ => hD (i n)
  have h3 : ∀ n, (Measure.infinitePi fun _ : ℕ => ν) (E n) = (ν.map (f (i n))) (D (i n)) := fun n => by
    have h4 : (Measure.infinitePi fun _ : ℕ => ν).map (fun u => u (i n)) = ν :=
      Measure.infinitePi_map_eval (fun _ : ℕ => ν) (i n)
    rw [Measure.map_apply (hf _) (hD _)]
    conv_rhs => rw [← h4]
    rw [Measure.map_apply (measurable_pi_apply _) ((hf _) (hD _))]
    rfl
  have h5 := measure_limsup_eq_one hE h2 (by simp_rw [h3]; exact hs)
  have h6 := (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hE)).2 h5
  filter_upwards [compl_mem_ae_iff.2 h6] with u hu
  rw [compl_compl] at hu
  exact mem_limsup_iff_frequently_mem.1 hu

variable {Ω X A Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y]

/-- A property of countably many labels is measurable. -/
theorem meas_label {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W] {t : ℕ → Z → W}
    (ht : ∀ j, Measurable (t j)) {l : Z → ℕ} (hl : Measurable l) : Measurable fun z => t (l z) z := by
  have h1 : Measurable fun p : ℕ × Z => t p.1 p.2 := measurable_from_prod_countable_right ht
  exact h1.comp (hl.prodMk measurable_id)

theorem often_of_fibres [Nonempty A] [StandardBorelSpace A] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → X}
    {δ : Ω → ℕ → A} (hg : Measurable g) (hδ : Measurable δ) (hI : IndependentOver P g δ) {κ : ℕ → Kernel X A}
    [∀ j, IsMarkovKernel (κ j)] (hκ : ∀ j, GivenL P g (fun ω => δ ω (j + 1)) (κ j)) {B : ℕ → Set (A × A)}
    (hB : ∀ j, MeasurableSet (B j)) {y : A → Y} (hy : Measurable y) {i : Y → ℕ → ℕ} (hi : Measurable i)
    {K : Kernel Y (X × A)} [IsMarkovKernel K] (hK : GivenL P (fun ω => y (δ ω 0)) (fun ω => (g ω, δ ω 0)) K)
    {gd : Ω → Prop} (hinj : ∀ ω, gd ω → Function.Injective (i (y (δ ω 0))))
    (hsum : ∀ᵐ ω ∂P, gd ω → ∀ᵐ z ∂K (y (δ ω 0)),
      ∑' n, κ (i (y (δ ω 0)) n) z.1 {c | (z.2, c) ∈ B (i (y (δ ω 0)) n)} = ∞) :
    ∀ᵐ ω ∂P, gd ω → ∃ᶠ n in atTop, (δ ω 0, δ ω (i (y (δ ω 0)) n + 1)) ∈ B (i (y (δ ω 0)) n) := by
  -- the sum of the chances
  let Φ : Y → X × A → ℝ≥0∞ := fun v z => ∑' n, κ (i v n) z.1 {c | (z.2, c) ∈ B (i v n)}
  have hin : ∀ n, Measurable fun v : Y => i v n := fun n => (measurable_pi_apply n).comp hi
  have ht : ∀ j, Measurable fun z : X × A => κ j z.1 {c | (z.2, c) ∈ B j} := fun j => by
    have h1 : MeasurableSet {p : (X × A) × A | (p.1.2, p.2) ∈ B j} :=
      (measurable_fst.snd.prodMk measurable_snd) (hB j)
    exact Kernel.measurable_kernel_prodMk_left (κ := (κ j).comap Prod.fst measurable_fst) h1
  have hΦ : Measurable fun p : Y × (X × A) => Φ p.1 p.2 := Measurable.tsum fun n =>
    meas_label (t := fun j (p : Y × (X × A)) => κ j p.2.1 {c | (p.2.2, c) ∈ B j})
      (fun j => (ht j).comp measurable_snd) ((hin n).comp measurable_fst)
  let N : Set (Y × (X × A)) := {p | Φ p.1 p.2 ≠ ∞}
  have hN : MeasurableSet N := (hΦ (measurableSet_singleton ∞)).compl
  let Y₀ : Set Y := {v | K v (Prod.mk v ⁻¹' N) = 0}
  have hY₀ : MeasurableSet Y₀ := Kernel.measurable_kernel_prodMk_left hN (measurableSet_singleton 0)
  have hYm : Measurable fun ω => y (δ ω 0) := hy.comp ((measurable_pi_apply 0).comp hδ)
  have hπ : Measurable fun ω => (g ω, δ ω 0) := hg.prodMk ((measurable_pi_apply 0).comp hδ)
  have h1 : ∀ᵐ ω ∂P, ¬ ((y (δ ω 0), (g ω, δ ω 0)) ∈ N ∧ y (δ ω 0) ∈ Y₀) := by
    have h2 : MeasurableSet (N ∩ Prod.fst ⁻¹' Y₀) := hN.inter (measurable_fst hY₀)
    have h3 := hK.test ((N ∩ Prod.fst ⁻¹' Y₀).indicator 1) (measurable_one.indicator h2)
    have h4 : ∫⁻ ω, ∫⁻ c, (N ∩ Prod.fst ⁻¹' Y₀).indicator 1 (y (δ ω 0), c) ∂K (y (δ ω 0)) ∂P = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ω => ?_)
      by_cases hω : y (δ ω 0) ∈ Y₀
      · have h5 : (Prod.mk (y (δ ω 0)) ⁻¹' (N ∩ Prod.fst ⁻¹' Y₀)) = Prod.mk (y (δ ω 0)) ⁻¹' N := by
          ext c; simp [hω]
        have h6 : ∫⁻ c, (N ∩ Prod.fst ⁻¹' Y₀).indicator 1 (y (δ ω 0), c) ∂K (y (δ ω 0)) =
            K (y (δ ω 0)) (Prod.mk (y (δ ω 0)) ⁻¹' N) := by
          rw [← h5, ← lintegral_indicator_one (measurable_prodMk_left h2)]
          rfl
        exact h6.trans hω
      · refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun c => ?_)
        exact indicator_of_notMem (fun h => hω h.2) _
    rw [h4] at h3
    have h7 : Measurable fun ω => (y (δ ω 0), (g ω, δ ω 0)) := hYm.prodMk hπ
    have h8 : P ((fun ω => (y (δ ω 0), (g ω, δ ω 0))) ⁻¹' (N ∩ Prod.fst ⁻¹' Y₀)) = 0 := by
      rw [← lintegral_indicator_one (h7 h2)]
      exact h3
    exact measure_eq_zero_iff_ae_notMem.1 h8
  -- the helpers given the field and the first ray
  choose f hf hfκ using fun j => (κ j).exists_measurable_map_eq_unitInterval
  have hlaw := family_law hI (Φ := fun _ a => a) (fun _ => measurable_id) hκ hf hfκ
  let M : Set ((X × A) × (ℕ → A)) := {p | (Φ (y p.1.2) p.1 = ∞ ∧ Function.Injective (i (y p.1.2))) →
    ∃ᶠ n in atTop, (p.1.2, p.2 (i (y p.1.2) n)) ∈ B (i (y p.1.2) n)}
  have hyp : Measurable fun p : (X × A) × (ℕ → A) => y p.1.2 := hy.comp measurable_fst.snd
  have hM : MeasurableSet M := by
    refine MeasurableSet.himp (MeasurableSet.inter ?_ ?_) ?_
    · exact (hΦ.comp (hyp.prodMk measurable_fst)) (measurableSet_singleton ∞)
    · have : {p : (X × A) × (ℕ → A) | Function.Injective (i (y p.1.2))} =
          ⋂ a : ℕ, ⋂ b : ℕ, {p | i (y p.1.2) a = i (y p.1.2) b → a = b} := by
        ext p; simp [Function.Injective]
      show MeasurableSet {p : (X × A) × (ℕ → A) | Function.Injective (i (y p.1.2))}
      rw [this]
      refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
      refine MeasurableSet.himp ?_ (MeasurableSet.const _)
      exact measurableSet_eq_fun ((hin a).comp hyp) ((hin b).comp hyp)
    · have h2 : ∀ n, MeasurableSet {p : (X × A) × (ℕ → A) | (p.1.2, p.2 (i (y p.1.2) n)) ∈ B (i (y p.1.2) n)} :=
        fun n => by
        have h3 := meas_label (t := fun j (p : (X × A) × (ℕ → A)) => (p.1.2, p.2 j) ∈ B j)
          (fun j => measurableSet_setOfPred.1 ((measurable_fst.snd.prodMk
            ((measurable_pi_apply j).comp measurable_snd)) (hB j))) ((hin n).comp hyp)
        exact measurableSet_setOfPred.2 h3
      have h4 := MeasurableSet.measurableSet_limsup h2
      have h5 : limsup (fun n => {p : (X × A) × (ℕ → A) | (p.1.2, p.2 (i (y p.1.2) n)) ∈ B (i (y p.1.2) n)}) atTop =
          {p | ∃ᶠ n in atTop, (p.1.2, p.2 (i (y p.1.2) n)) ∈ B (i (y p.1.2) n)} := by
        ext p; exact mem_limsup_iff_frequently_mem
      rw [h5] at h4
      exact h4
  have hΨ : Measurable fun p : (X × A) × (ℕ → I) => (p.1, fun j => f j p.1.1 (p.2 j)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun j => (hf j).comp
      (measurable_fst.fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have h2 : ∀ᵐ ω ∂P, ((g ω, δ ω 0), fun j => δ ω (j + 1)) ∈ M := by
    have hm : Measurable fun ω => ((g ω, δ ω 0), fun j => δ ω (j + 1)) :=
      hπ.prodMk (measurable_pi_iff.2 fun j => (measurable_pi_apply (j + 1)).comp hδ)
    refine ae_of_ae_map (p := fun p => p ∈ M) hm.aemeasurable ?_
    rw [hlaw]
    refine (ae_map_iff (p := fun q => q ∈ M) hΨ.aemeasurable hM).2 ?_
    have : IsProbabilityMeasure (P.map fun ω => (g ω, δ ω 0)) :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (hΨ hM)).2 (ae_of_all _ fun z => ?_)
    by_cases hz : Φ (y z.2) z = ∞ ∧ Function.Injective (i (y z.2))
    · have h3 := pi_often (ν := (volume : Measure I)) (f := fun j => f j z.1)
        (fun j => (hf j).comp measurable_prodMk_left) (D := fun j => {c | (z.2, c) ∈ B j})
        (fun j => measurable_prodMk_left (hB j)) hz.2 (by simp_rw [hfκ]; exact hz.1)
      filter_upwards [h3] with u hu _ using hu
    · exact ae_of_all _ fun u h => (hz h).elim
  filter_upwards [h1, h2, hsum] with ω k1 k2 k3 hgd
  refine k2 ⟨?_, hinj ω hgd⟩
  by_contra hne
  refine k1 ⟨hne, ?_⟩
  have := k3 hgd
  exact measure_eq_zero_iff_ae_notMem.2 (this.mono fun z hz h => h hz)

end IGBlueprint.Lib.N27_1Fin
