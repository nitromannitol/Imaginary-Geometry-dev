import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Node 10.6, part F: moving one conditional law to a close one

`exists_splice`: two finite measures on `Z × C` with the same first marginal, the first at most the
second plus `e` on every set, are joined by a kernel that rarely moves the second coordinate.
`exists_join`: the resulting coupling of a random element with a prescribed conditional law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N10_6Fin

variable {Z C : Type} [MeasurableSpace Z] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

/-- The kernel keeping the point with probability `m`. -/
def keep (m : Z × C → ℝ≥0∞) (hm : Measurable m) (β : Kernel Z C) : Kernel (Z × C) C where
  toFun x := m x • Measure.dirac x.2 + (1 - m x) • β x.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    refine (hm.mul ?_).add ((measurable_const.sub hm).mul
      ((Kernel.measurable_coe β hB).comp measurable_fst))
    exact (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp measurable_snd)

omit [StandardBorelSpace C] [Nonempty C] in
theorem keep_apply (m : Z × C → ℝ≥0∞) (hm : Measurable m) (β : Kernel Z C) (x : Z × C) {B : Set C}
    (hB : MeasurableSet B) :
    keep m hm β x B = m x * B.indicator 1 x.2 + (1 - m x) * β x.1 B := by
  show (m x • Measure.dirac x.2 + (1 - m x) • β x.1) B = _
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hB]
  rfl

/-- **Joining two close measures with the same first marginal.** -/
theorem exists_splice {P₁ P₂ : Measure (Z × C)} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {e : ℝ≥0∞} (hfst : P₁.fst = P₂.fst)
    (hle : ∀ D : Set (Z × C), MeasurableSet D → P₁ D ≤ P₂ D + e) :
    ∃ θ : Kernel (Z × C) C, IsMarkovKernel θ ∧
      (∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B →
        ∫⁻ x in Prod.fst ⁻¹' A, θ x B ∂P₁ = P₂ (A ×ˢ B)) ∧
      ∫⁻ x, θ x {x.2}ᶜ ∂P₁ ≤ e := by
  set g := P₂.rnDeriv P₁ with hg
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  set m : Z × C → ℝ≥0∞ := fun x => min 1 (g x) with hm
  have hmm : Measurable m := measurable_const.min hgm
  have hm1 : ∀ x, m x ≤ 1 := fun x => min_le_left _ _
  set M := P₁.withDensity m with hM
  set ρ₁ := P₁.withDensity (fun x => 1 - m x) with hρ₁
  set ρ₂ := P₂.singularPart P₁ + P₁.withDensity (fun x => g x - m x) with hρ₂
  have h1 : P₁ = M + ρ₁ := by
    rw [hM, hρ₁, ← withDensity_add_left hmm]
    have : (m + fun x => 1 - m x) = 1 := funext fun x => add_tsub_cancel_of_le (hm1 x)
    rw [this, withDensity_one]
  have h2 : P₂ = M + ρ₂ := by
    have e1 : P₁.withDensity g = M + P₁.withDensity (fun x => g x - m x) := by
      rw [hM, ← withDensity_add_left hmm]
      congr 1
      exact funext fun x => (add_tsub_cancel_of_le (min_le_right _ _)).symm
    conv_lhs => rw [P₂.haveLebesgueDecomposition_add P₁, ← hg, e1]
    rw [hρ₂, add_left_comm]
  have hfM : IsFiniteMeasure M := isFiniteMeasure_of_le P₁ (by
    rw [Measure.le_iff]; intro s _; conv_rhs => rw [h1]
    exact le_self_add)
  have hf1 : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le P₁ (by
    rw [Measure.le_iff]; intro s _; conv_rhs => rw [h1]
    exact le_add_self)
  have hf2 : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le P₂ (by
    rw [Measure.le_iff]; intro s _; conv_rhs => rw [h2]
    exact le_add_self)
  have hmarg : ρ₁.fst = ρ₂.fst := by
    ext A hA
    have h3 := congrArg (fun ν : Measure Z => ν A) hfst
    simp only [Measure.fst_apply hA] at h3 ⊢
    have e1 : P₁ (Prod.fst ⁻¹' A) = M (Prod.fst ⁻¹' A) + ρ₁ (Prod.fst ⁻¹' A) := by
      conv_lhs => rw [h1]
      rfl
    have e2 : P₂ (Prod.fst ⁻¹' A) = M (Prod.fst ⁻¹' A) + ρ₂ (Prod.fst ⁻¹' A) := by
      conv_lhs => rw [h2]
      rfl
    rw [e1, e2] at h3
    exact (ENNReal.add_right_inj (measure_ne_top M _)).1 h3
  set β := ρ₂.condKernel with hβ
  refine ⟨keep m hmm β, ⟨fun x => ⟨?_⟩⟩, fun A B hA hB => ?_, ?_⟩
  · rw [keep_apply m hmm β x MeasurableSet.univ]
    simp [add_tsub_cancel_of_le (hm1 x)]
  · have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (Z × C)) := measurable_fst hA
    simp only [keep_apply m hmm β _ hB]
    have hmB : Measurable fun x : Z × C => m x * B.indicator (1 : C → ℝ≥0∞) x.2 :=
      hmm.mul ((measurable_one.indicator hB).comp measurable_snd)
    rw [lintegral_add_left hmB]
    have e1 : ∫⁻ x in Prod.fst ⁻¹' A, m x * B.indicator 1 x.2 ∂P₁ = M (A ×ˢ B) := by
      rw [hM, withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB),
        ← lintegral_indicator hA']
      refine lintegral_congr fun x => ?_
      by_cases hx : x.1 ∈ A <;> by_cases hy : x.2 ∈ B <;> simp [indicator, hx, hy]
    have hβm : Measurable fun x : Z × C => β x.1 B :=
      (Kernel.measurable_coe β hB).comp measurable_fst
    have e2 : ∫⁻ x in Prod.fst ⁻¹' A, (1 - m x) * β x.1 B ∂P₁ = ρ₂ (A ×ˢ B) := by
      have h3 : ∫⁻ x in Prod.fst ⁻¹' A, (1 - m x) * β x.1 B ∂P₁ =
          ∫⁻ x in Prod.fst ⁻¹' A, β x.1 B ∂ρ₁ := by
        have h1m : Measurable fun x : Z × C => 1 - m x := measurable_const.sub hmm
        rw [hρ₁, setLIntegral_withDensity_eq_setLIntegral_mul _ h1m hβm hA']
        rfl
      have h4 : ∫⁻ x in Prod.fst ⁻¹' A, β x.1 B ∂ρ₁ = ∫⁻ z in A, β z B ∂ρ₁.fst := by
        rw [Measure.fst, setLIntegral_map hA (Kernel.measurable_coe β hB) measurable_fst]
      rw [h3, h4, hmarg]
      conv_rhs => rw [← ρ₂.disintegrate ρ₂.condKernel]
      rw [Measure.compProd_apply_prod hA hB]
    rw [e1, e2]
    conv_rhs => rw [h2]
    rfl
  · obtain ⟨S, hS, hS1, hS2⟩ := Measure.mutuallySingular_singularPart P₂ P₁
    -- `S` is null for the singular part, `Sᶜ` for `P₁`
    set D : Set (Z × C) := {x | g x < 1} ∩ S with hD
    have hgm1 : MeasurableSet {x | g x < 1} := measurableSet_lt hgm measurable_const
    have hDm : MeasurableSet D := hgm1.inter hS
    have hb : ∫⁻ x, keep m hmm β x {x.2}ᶜ ∂P₁ ≤ ρ₁ univ := by
      rw [hρ₁, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine lintegral_mono fun x => ?_
      rw [keep_apply m hmm β x (measurableSet_singleton _).compl]
      have : ({x.2}ᶜ : Set C).indicator (1 : C → ℝ≥0∞) x.2 = 0 := by simp
      rw [this, mul_zero, zero_add]
      exact mul_le_of_le_one_right zero_le prob_le_one
    have hDc : ρ₁ Dᶜ = 0 := by
      have h3 : ρ₁ Dᶜ ≤ ρ₁ {x | g x < 1}ᶜ + ρ₁ Sᶜ := by
        rw [hD, compl_inter]; exact measure_union_le _ _
      have h4 : ρ₁ {x | g x < 1}ᶜ = 0 := by
        rw [hρ₁, withDensity_apply _ hgm1.compl]
        refine (setLIntegral_congr_fun hgm1.compl fun x hx => ?_).trans lintegral_zero
        have : 1 ≤ g x := not_lt.1 hx
        simp only [hm, min_eq_left this, tsub_self]
      have h5 : ρ₁ Sᶜ = 0 := withDensity_absolutelyContinuous _ _ hS2
      rw [h4, h5, add_zero] at h3
      exact le_antisymm h3 zero_le
    have hρ2D : ρ₂ D = 0 := by
      have h3 : P₂.singularPart P₁ D = 0 := measure_mono_null inter_subset_right hS1
      have h4 : P₁.withDensity (fun x => g x - m x) D = 0 := by
        refine measure_mono_null (inter_subset_left : D ⊆ {x | g x < 1}) ?_
        rw [withDensity_apply _ hgm1]
        refine (setLIntegral_congr_fun hgm1 fun x hx => ?_).trans lintegral_zero
        have : g x ≤ 1 := le_of_lt hx
        simp only [hm, min_eq_right this, tsub_self]
      rw [hρ₂, Measure.add_apply, h3, h4, add_zero]
    have hfin := hle D hDm
    have e1 : P₁ D = M D + ρ₁ D := by conv_lhs => rw [h1]
                                      rfl
    have e2 : P₂ D = M D := by
      conv_lhs => rw [h2]
      rw [Measure.add_apply, hρ2D, add_zero]
    rw [e1, e2] at hfin
    have h6 : ρ₁ D ≤ e := (ENNReal.add_le_add_iff_left (measure_ne_top M _)).1 hfin
    calc _ ≤ ρ₁ univ := hb
      _ ≤ ρ₁ D + ρ₁ Dᶜ := by rw [← union_compl_self D]; exact measure_union_le _ _
      _ ≤ e := by rw [hDc, add_zero]; exact h6

/-- **A coupling with a prescribed conditional law.** On `E` the pair `(cut, R)` has conditional
law `κ₁`, which is at most `κ₂ + e`. Then there is a second element with conditional law `κ₂` on
`E` that differs from `R` there with probability at most `e`. -/
theorem exists_join {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) {cut : Ω → Z} (hcut : Measurable cut) {R : Ω → C}
    (hR : Measurable R) (κ₁ κ₂ : Kernel Z C) [IsFiniteKernel κ₂] {e : ℝ≥0∞}
    (h₁ : ∀ D : Set (Z × C), MeasurableSet D → μ {a | a ∈ E ∧ (cut a, R a) ∈ D} =
      ∫⁻ a in E, κ₁ (cut a) (Prod.mk (cut a) ⁻¹' D) ∂μ)
    (hκ : ∀ᵐ a ∂μ, a ∈ E → IsProbabilityMeasure (κ₂ (cut a)) ∧
      ∀ B, MeasurableSet B → κ₁ (cut a) B ≤ κ₂ (cut a) B + e) :
    ∃ J : Measure (Ω × C), J.map Prod.fst = μ ∧
      (∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B →
        J {p | p.1 ∈ E ∧ cut p.1 ∈ A ∧ p.2 ∈ B} = ∫⁻ a in E ∩ cut ⁻¹' A, κ₂ (cut a) B ∂μ) ∧
      J {p | p.1 ∈ E ∧ R p.1 ≠ p.2} ≤ e := by
  set ν := μ.restrict E with hν
  set π : Ω → Z × C := fun a => (cut a, R a) with hπd
  have hπ : Measurable π := hcut.prodMk hR
  set P₁ := ν.map π with hP₁
  set P₂ := (ν.map cut) ⊗ₘ κ₂ with hP₂
  have hP₁f : IsFiniteMeasure P₁ := inferInstance
  have hP₁a : ∀ D : Set (Z × C), MeasurableSet D →
      P₁ D = ∫⁻ a in E, κ₁ (cut a) (Prod.mk (cut a) ⁻¹' D) ∂μ := fun D hD => by
    rw [hP₁, Measure.map_apply hπ hD, Measure.restrict_apply (hπ hD), ← h₁ D hD]
    congr 1
    ext a
    exact and_comm
  have hP₂a : ∀ D : Set (Z × C), MeasurableSet D →
      P₂ D = ∫⁻ a in E, κ₂ (cut a) (Prod.mk (cut a) ⁻¹' D) ∂μ := fun D hD => by
    rw [hP₂, Measure.compProd_apply hD, lintegral_map (Kernel.measurable_kernel_prodMk_left hD) hcut]
  have hfst : P₁.fst = P₂.fst := by
    ext A hA
    rw [Measure.fst_apply hA, Measure.fst_apply hA, hP₂a _ (measurable_fst hA), hP₁,
      Measure.map_apply hπ (measurable_fst hA)]
    have e1 : π ⁻¹' (Prod.fst ⁻¹' A) = cut ⁻¹' A := rfl
    rw [e1, ← lintegral_indicator_one (hcut hA)]
    refine lintegral_congr_ae ((ae_restrict_iff' hE).2 ?_)
    filter_upwards [hκ] with a h ha
    have := (h ha).1
    by_cases hc : cut a ∈ A
    · have e2 : Prod.mk (cut a) ⁻¹' (Prod.fst ⁻¹' A) = (univ : Set C) := by
        ext r; simp [hc]
      rw [e2, measure_univ]; simp [indicator, hc]
    · have e2 : Prod.mk (cut a) ⁻¹' (Prod.fst ⁻¹' A) = (∅ : Set C) := by
        ext r; simp [hc]
      rw [e2, measure_empty]; simp [indicator, hc]
  have hle : ∀ D : Set (Z × C), MeasurableSet D → P₁ D ≤ P₂ D + e := by
    intro D hD
    rw [hP₁a D hD, hP₂a D hD]
    have h3 : ∫⁻ a in E, κ₁ (cut a) (Prod.mk (cut a) ⁻¹' D) ∂μ ≤
        ∫⁻ a in E, (κ₂ (cut a) (Prod.mk (cut a) ⁻¹' D) + e) ∂μ := by
      refine lintegral_mono_ae ((ae_restrict_iff' hE).2 ?_)
      filter_upwards [hκ] with a h ha
      exact (h ha).2 _ (measurable_prodMk_left hD)
    refine h3.trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const]
    refine add_le_add le_rfl (mul_le_of_le_one_right zero_le ?_)
    rw [Measure.restrict_apply_univ]
    exact prob_le_one
  obtain ⟨θ, hθ, hθ1, hθ2⟩ := exists_splice hfst hle
  set J₁ := ν ⊗ₘ (θ.comap π hπ) with hJ₁
  set r₀ : C := Classical.arbitrary C
  have hr : Measurable fun a : Ω => (a, r₀) := measurable_id.prodMk measurable_const
  have hnull : ∀ T : Set (Ω × C), MeasurableSet T → T ⊆ {p | p.1 ∈ E} →
      (μ.restrict Eᶜ).map (fun a => (a, r₀)) T = 0 := by
    intro T hT hTE
    rw [Measure.map_apply hr hT, Measure.restrict_apply (hr hT)]
    have : (fun a => (a, r₀)) ⁻¹' T ∩ Eᶜ = ∅ := by
      ext a
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
      exact fun h => h.2 (hTE h.1)
    rw [this, measure_empty]
  refine ⟨J₁ + (μ.restrict Eᶜ).map fun a => (a, r₀), ?_, fun A B hA hB => ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hr]
    have e1 : J₁.map Prod.fst = ν := Measure.fst_compProd ν _
    have e2 : (Prod.fst ∘ fun a : Ω => (a, r₀)) = id := rfl
    rw [e1, e2, Measure.map_id, hν, Measure.restrict_add_restrict_compl hE]
  · have hT : MeasurableSet {p : Ω × C | p.1 ∈ E ∧ cut p.1 ∈ A ∧ p.2 ∈ B} :=
      (measurable_fst hE).inter ((hcut.comp measurable_fst hA).inter (measurable_snd hB))
    rw [Measure.add_apply, hnull _ hT (fun p hp => hp.1), add_zero, hJ₁, Measure.compProd_apply hT]
    have e1 : ∫⁻ a, (θ.comap π hπ) a (Prod.mk a ⁻¹' {p : Ω × C | p.1 ∈ E ∧ cut p.1 ∈ A ∧ p.2 ∈ B})
        ∂ν = ∫⁻ a in π ⁻¹' (Prod.fst ⁻¹' A), θ (π a) B ∂ν := by
      rw [← lintegral_indicator (hπ (measurable_fst hA))]
      refine lintegral_congr_ae ((ae_restrict_iff' hE).2 (Filter.Eventually.of_forall
        fun a ha => ?_))
      show θ (π a) _ = _
      by_cases hc : cut a ∈ A
      · have e2 : Prod.mk a ⁻¹' {p : Ω × C | p.1 ∈ E ∧ cut p.1 ∈ A ∧ p.2 ∈ B} = B := by
          ext r; simp [ha, hc]
        rw [e2, indicator_of_mem (show a ∈ π ⁻¹' (Prod.fst ⁻¹' A) from hc)]
      · have e2 : Prod.mk a ⁻¹' {p : Ω × C | p.1 ∈ E ∧ cut p.1 ∈ A ∧ p.2 ∈ B} = ∅ := by
          ext r; simp [hc]
        rw [e2, measure_empty, indicator_of_notMem (show a ∉ π ⁻¹' (Prod.fst ⁻¹' A) from hc)]
    rw [e1, ← setLIntegral_map (measurable_fst hA) (Kernel.measurable_coe θ hB) hπ, ← hP₁,
      hθ1 A B hA hB, hP₂a _ (hA.prod hB), inter_comm, ← Measure.restrict_restrict (hcut hA), ← hν,
      ← lintegral_indicator (hcut hA)]
    refine lintegral_congr fun a => ?_
    by_cases hc : cut a ∈ A
    · rw [indicator_of_mem (show a ∈ cut ⁻¹' A from hc), mk_preimage_prod_right hc]
    · rw [indicator_of_notMem (show a ∉ cut ⁻¹' A from hc), mk_preimage_prod_right_eq_empty hc,
        measure_empty]
  · have hT : MeasurableSet {p : Ω × C | p.1 ∈ E ∧ R p.1 ≠ p.2} :=
      (measurable_fst hE).inter (measurableSet_eq_fun (hR.comp measurable_fst) measurable_snd).compl
    rw [Measure.add_apply, hnull _ hT (fun p hp => hp.1), add_zero, hJ₁, Measure.compProd_apply hT]
    refine le_trans (le_of_eq ?_) hθ2
    rw [hP₁, lintegral_map ?_ hπ]
    · refine lintegral_congr_ae ((ae_restrict_iff' hE).2 (Filter.Eventually.of_forall
        fun a ha => ?_))
      show θ (π a) _ = θ (π a) _
      congr 1
      ext r
      simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h h' => h.2 h'.symm, fun h => ⟨ha, fun h' => h h'.symm⟩⟩
    · have hd : MeasurableSet {p : (Z × C) × C | p.2 ≠ p.1.2} :=
        (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)).compl
      exact Kernel.measurable_kernel_prodMk_left (κ := θ) hd

/-- `exists_join` with the conditional law tested on every measurable set of pairs. -/
theorem exists_join' {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) {cut : Ω → Z} (hcut : Measurable cut) {R : Ω → C}
    (hR : Measurable R) (κ₁ κ₂ : Kernel Z C) [IsFiniteKernel κ₂] {e : ℝ≥0∞}
    (h₁ : ∀ D : Set (Z × C), MeasurableSet D → μ {a | a ∈ E ∧ (cut a, R a) ∈ D} =
      ∫⁻ a in E, κ₁ (cut a) (Prod.mk (cut a) ⁻¹' D) ∂μ)
    (hκ : ∀ᵐ a ∂μ, a ∈ E → IsProbabilityMeasure (κ₂ (cut a)) ∧
      ∀ B, MeasurableSet B → κ₁ (cut a) B ≤ κ₂ (cut a) B + e) :
    ∃ J : Measure (Ω × C), J.map Prod.fst = μ ∧
      (∀ D : Set (Z × C), MeasurableSet D →
        J {p | p.1 ∈ E ∧ (cut p.1, p.2) ∈ D} =
          ∫⁻ a in E, κ₂ (cut a) (Prod.mk (cut a) ⁻¹' D) ∂μ) ∧
      J {p | p.1 ∈ E ∧ R p.1 ≠ p.2} ≤ e := by
  obtain ⟨J, h1, h2, h3⟩ := exists_join hE hcut hR κ₁ κ₂ h₁ hκ
  refine ⟨J, h1, fun D hD => ?_, h3⟩
  have hJ : IsFiniteMeasure J := by
    refine ⟨?_⟩
    have : J univ = μ univ := by
      rw [← h1, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    rw [this]; exact measure_lt_top _ _
  have hπ : Measurable fun p : Ω × C => (cut p.1, p.2) :=
    (hcut.comp measurable_fst).prodMk measurable_snd
  have hE' : MeasurableSet (Prod.fst ⁻¹' E : Set (Ω × C)) := measurable_fst hE
  have key : (J.restrict (Prod.fst ⁻¹' E)).map (fun p : Ω × C => (cut p.1, p.2)) =
      ((μ.restrict E).map cut) ⊗ₘ κ₂ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hπ (hA.prod hB), Measure.restrict_apply (hπ (hA.prod hB)),
      Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (Kernel.measurable_coe κ₂ hB) hcut, Measure.restrict_restrict (hcut hA),
      inter_comm (cut ⁻¹' A), ← h2 A B hA hB]
    congr 1
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]
    tauto
  have h4 := congrArg (fun ν : Measure (Z × C) => ν D) key
  rw [Measure.map_apply hπ hD, Measure.restrict_apply (hπ hD), Measure.compProd_apply hD,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hD) hcut] at h4
  rw [← h4]
  congr 1
  ext p
  exact and_comm

end IGBlueprint.Lib.N10_6Fin
