import IGBlueprint.Lib.CoupledOn
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N17_2Couple
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Node 17.2: the root conclusion and the gluing of couplings

Answer `017-2`, §3.

* `couplings_of_coupledOn` (item 5): couplings carried by the closed relations
  `E_m = {Moves p.1 (ε/8) m ∨ fd ≤ ε}` for every `m` give, for every `ε`, a coupling with
  `J {ε < fd} ≤ ε` (continuity from above, since every curve moves only finitely often).
  `reverseLaw_eq_of_coupledOn` closes the node from such couplings.
* `coupledOn_moves_zero`: the base case `m = 0` of the chamber induction.
* `coupledOn_glue`: a coupling of two observations lifts to a coupling of the laws (conditional
  kernels on a standard Borel space). This is the step of the induction that passes from the
  pieces of a layout to the whole curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N17_2Root

open IGBlueprint IGBlueprint.Lib.CoupledOn IGBlueprint.Lib.N17_2Moves

/-- The closed relation of level `m`. -/
def E (ε : ℝ) (m : ℕ) : Set (Curve × Curve) :=
  {p | Moves p.1 (ε / 8) m ∨ p.1.fd p.2 ≤ ε}

/-- **Item 5.** -/
theorem couplings_of_coupledOn (Q P : Measure Curve) [IsProbabilityMeasure Q]
    (h : ∀ ε > 0, ∀ m : ℕ, CoupledOn (E ε m) Q P) :
    ∀ ε > 0, ∃ J : Measure (Curve × Curve), Coupling J Q P ∧
      J {p | ε < p.1.fd p.2} ≤ ENNReal.ofReal ε := by
  intro ε hε
  let s : ℕ → Set Curve := fun m => {c | Moves c (ε / 8) m}
  have hs : Antitone s := fun m m' hmm c hc => Moves_antitone c _ hmm hc
  have hinter : ⋂ m, s m = ∅ := by
    ext c
    simp only [s, mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
    exact exists_not_Moves c (by positivity)
  have ht := tendsto_measure_iInter_atTop (μ := Q)
    (fun m => (isClosed_moves (ε / 8) m).measurableSet.nullMeasurableSet) hs
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.1 ht) _ (ENNReal.ofReal_pos.2 hε)).exists
  obtain ⟨J, hJ, hJE⟩ := h ε hε m
  refine ⟨J, hJ, ?_⟩
  calc J {p | ε < p.1.fd p.2} ≤ J (Prod.fst ⁻¹' s m ∪ (E ε m)ᶜ) := by
        refine measure_mono fun p hp => ?_
        by_cases hmv : Moves p.1 (ε / 8) m
        · exact Or.inl hmv
        · right
          rintro (h' | h')
          · exact hmv h'
          · exact absurd h' (not_le.2 hp)
    _ ≤ J (Prod.fst ⁻¹' s m) + J (E ε m)ᶜ := measure_union_le _ _
    _ = Q (s m) := by
        rw [hJE, add_zero, ← Measure.map_apply measurable_fst
          (isClosed_moves (ε / 8) m).measurableSet, hJ.1]
    _ ≤ ENNReal.ofReal ε := hm

/-- Closing the node from the couplings at the root. -/
theorem reverseLaw_eq_of_coupledOn (P : Measure Curve) [IsProbabilityMeasure P]
    [IsProbabilityMeasure (reverseLaw P)]
    (h : ∀ ε > 0, ∀ m : ℕ, CoupledOn (E ε m) (reverseLaw P) P) : reverseLaw P = P :=
  N17_2Couple.reverseLaw_eq_of_couplings P (couplings_of_coupledOn _ _ h)

/-- **Base case** of the chamber induction. -/
theorem coupledOn_moves_zero (ε : ℝ) (μ ν : Measure Curve) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : CoupledOn (E ε 0) μ ν := by
  refine ⟨μ.prod ν, ⟨Measure.fst_prod, Measure.snd_prod⟩, ?_⟩
  have e : (E ε 0)ᶜ = ∅ := by
    ext p
    simp only [mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact Or.inl (moves_zero _ _)
  rw [e, measure_empty]

/-! ### Gluing couplings through observations -/

section Glue

variable {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Y]

theorem lintegral_condKernel (μ : Measure Ω) [IsProbabilityMeasure μ] (Y₀ : Ω → Y)
    (hY : Measurable Y₀) {B : Set Ω} (hB : MeasurableSet B) :
    ∫⁻ y, (μ.map fun c => (Y₀ c, c)).condKernel y B ∂(μ.map Y₀) = μ B := by
  have hm : Measurable fun c => (Y₀ c, c) := hY.prodMk measurable_id'
  have hρ : (μ.map fun c => (Y₀ c, c)).fst = μ.map Y₀ := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]
    rfl
  rw [← hρ, ← setLIntegral_univ, ← Measure.compProd_apply_prod MeasurableSet.univ hB,
    Measure.disintegrate, Measure.map_apply hm (MeasurableSet.univ.prod hB)]
  congr 1
  ext c
  simp

theorem ae_condKernel (μ : Measure Ω) [IsProbabilityMeasure μ] (Y₀ : Ω → Y) [MeasurableEq Y]
    (hY : Measurable Y₀) {G : Set Ω} (hG : MeasurableSet G) (h : μ Gᶜ = 0) :
    ∀ᵐ y ∂(μ.map Y₀), ∀ᵐ c ∂(μ.map fun c => (Y₀ c, c)).condKernel y, Y₀ c = y ∧ c ∈ G := by
  have hm : Measurable fun c => (Y₀ c, c) := hY.prodMk measurable_id'
  have hρ : (μ.map fun c => (Y₀ c, c)).fst = μ.map Y₀ := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]
    rfl
  have hS : MeasurableSet {x : Y × Ω | Y₀ x.2 = x.1 ∧ x.2 ∈ G} :=
    (measurableSet_eq_fun (hY.comp measurable_snd) measurable_fst).inter
      (measurable_snd hG)
  have h1 : ∀ᵐ x ∂(μ.map fun c => (Y₀ c, c)), Y₀ x.2 = x.1 ∧ x.2 ∈ G := by
    rw [ae_map_iff hm.aemeasurable hS]
    have hG' : ∀ᵐ c ∂μ, c ∈ G := by
      rw [ae_iff]
      exact h
    filter_upwards [hG'] with c hc
    exact ⟨rfl, hc⟩
  rw [← Measure.disintegrate (μ.map fun c => (Y₀ c, c))
    (μ.map fun c => (Y₀ c, c)).condKernel] at h1
  have h2 := Measure.ae_ae_of_ae_compProd h1
  rw [hρ] at h2
  exact h2

/-- **Gluing.** A coupling of the observations `Y₁`, `Y₂` carried by `R` gives a coupling of the
laws carried by `F`, when `R` forces `F` on full-measure sets. -/
theorem coupledOn_glue [MeasurableEq Y] (μ₁ μ₂ : Measure Ω) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (Y₁ Y₂ : Ω → Y) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    {R : Set (Y × Y)} {F : Set (Ω × Ω)} (hF : MeasurableSet F) {G₁ G₂ : Set Ω}
    (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂) (h₁ : μ₁ G₁ᶜ = 0) (h₂ : μ₂ G₂ᶜ = 0)
    (hRF : ∀ c ∈ G₁, ∀ c' ∈ G₂, (Y₁ c, Y₂ c') ∈ R → (c, c') ∈ F)
    (hR : CoupledOn R (μ₁.map Y₁) (μ₂.map Y₂)) : CoupledOn F μ₁ μ₂ := by
  obtain ⟨π, hπ, hπR⟩ := hR
  let κ₁ := (μ₁.map fun c => (Y₁ c, c)).condKernel
  let κ₂ := (μ₂.map fun c => (Y₂ c, c)).condKernel
  have hK : Measurable ⇑(κ₁ ∥ₖ κ₂) := (κ₁ ∥ₖ κ₂).measurable
  refine ⟨π.bind ⇑(κ₁ ∥ₖ κ₂), ⟨?_, ?_⟩, ?_⟩
  · ext B hB
    rw [Measure.map_apply measurable_fst hB, Measure.bind_apply (measurable_fst hB) hK.aemeasurable]
    have e : ∀ y : Y × Y, (κ₁ ∥ₖ κ₂) y (Prod.fst ⁻¹' B) = κ₁ y.1 B := fun y => by
      rw [← prod_univ, Kernel.parallelComp_apply_prod, measure_univ, mul_one]
    simp_rw [e]
    rw [← lintegral_map (κ₁.measurable_coe hB) measurable_fst, hπ.1,
      lintegral_condKernel μ₁ Y₁ hY₁ hB]
  · ext B hB
    rw [Measure.map_apply measurable_snd hB, Measure.bind_apply (measurable_snd hB) hK.aemeasurable]
    have e : ∀ y : Y × Y, (κ₁ ∥ₖ κ₂) y (Prod.snd ⁻¹' B) = κ₂ y.2 B := fun y => by
      rw [← univ_prod, Kernel.parallelComp_apply_prod, measure_univ, one_mul]
    simp_rw [e]
    rw [← lintegral_map (κ₂.measurable_coe hB) measurable_snd, hπ.2,
      lintegral_condKernel μ₂ Y₂ hY₂ hB]
  · rw [Measure.bind_apply hF.compl hK.aemeasurable]
    have a₁ := ae_of_ae_map measurable_fst.aemeasurable
      (hπ.1.symm ▸ ae_condKernel μ₁ Y₁ hY₁ hG₁ h₁)
    have a₂ := ae_of_ae_map measurable_snd.aemeasurable
      (hπ.2.symm ▸ ae_condKernel μ₂ Y₂ hY₂ hG₂ h₂)
    have aR : ∀ᵐ y ∂π, y ∈ R := by
      rw [ae_iff]
      exact hπR
    have h0 : (fun y => (κ₁ ∥ₖ κ₂) y Fᶜ) =ᵐ[π] fun _ => 0 := by
      filter_upwards [a₁, a₂, aR] with y hy₁ hy₂ hyR
      rw [Kernel.parallelComp_apply]
      have b₁ := (Measure.quasiMeasurePreserving_fst (μ := κ₁ y.1) (ν := κ₂ y.2)).ae hy₁
      have b₂ := (Measure.quasiMeasurePreserving_snd (μ := κ₁ y.1) (ν := κ₂ y.2)).ae hy₂
      have b : ∀ᵐ p ∂((κ₁ y.1).prod (κ₂ y.2)), p ∈ F := by
        filter_upwards [b₁, b₂] with p hp₁ hp₂
        refine hRF p.1 hp₁.2 p.2 hp₂.2 ?_
        rw [hp₁.1, hp₂.1]
        exact hyR
      exact ae_iff.1 b
    rw [lintegral_congr_ae h0, lintegral_zero]

end Glue

end IGBlueprint.Lib.N17_2Root
