import IGBlueprint.Lib.N31_8FinDefs

/-!
# Node 31.8: two completions at once

`exists_coupling`: a small measure on pairs is part of a coupling of `μ` with itself. `complete`: the joint law of two independent
completions has marginals which are absolutely continuous to `μ`, so it is a countable sum of measures below couplings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ProbabilityTheory

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint

variable {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

theorem exists_coupling (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure (X × X)) (h₁ : ν.map Prod.fst ≤ μ)
    (h₂ : ν.map Prod.snd ≤ μ) : ∃ Q : Measure (X × X), IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧ Q.map Prod.snd = μ ∧ ν ≤ Q := by
  have m1 : ν.map Prod.fst univ = ν univ := by rw [Measure.map_apply measurable_fst .univ, preimage_univ]
  have m2 : ν.map Prod.snd univ = ν univ := by rw [Measure.map_apply measurable_snd .univ, preimage_univ]
  have f1 : IsFiniteMeasure (ν.map Prod.fst) := ⟨(h₁ univ).trans_lt (measure_lt_top μ _)⟩
  have f2 : IsFiniteMeasure (ν.map Prod.snd) := ⟨(h₂ univ).trans_lt (measure_lt_top μ _)⟩
  set a := μ - ν.map Prod.fst with ha
  set b := μ - ν.map Prod.snd with hb
  have ea : a + ν.map Prod.fst = μ := Measure.sub_add_cancel_of_le h₁
  have eb : b + ν.map Prod.snd = μ := Measure.sub_add_cancel_of_le h₂
  have ta : a univ = 1 - ν univ := by
    rw [ha, Measure.sub_apply .univ h₁, measure_univ, m1]
  have tb : b univ = 1 - ν univ := by
    rw [hb, Measure.sub_apply .univ h₂, measure_univ, m2]
  set c := 1 - ν univ with hc
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have fa : IsFiniteMeasure a := ⟨by rw [ta]; exact hct.lt_top⟩
  have fb : IsFiniteMeasure b := ⟨by rw [tb]; exact hct.lt_top⟩
  have key : ∀ d : Measure X, d univ = c → (c⁻¹ * c) • d = d := fun d hd => by
    by_cases h0 : c = 0
    · rw [h0] at hd; rw [Measure.measure_univ_eq_zero.1 hd, smul_zero]
    · rw [ENNReal.inv_mul_cancel h0 hct, one_smul]
  have q1 : (ν + c⁻¹ • a.prod b).map Prod.fst = μ := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, tb, smul_smul, key a ta, add_comm, ea]
  have q2 : (ν + c⁻¹ • a.prod b).map Prod.snd = μ := by
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, ta, smul_smul, key b tb, add_comm, eb]
  refine ⟨ν + c⁻¹ • a.prod b, ⟨?_⟩, q1, q2, Measure.le_add_right le_rfl⟩
  rw [← measure_univ (μ := μ), ← q1, Measure.map_apply measurable_fst .univ, preimage_univ]

/-- The part of a finite measure where its density is at most `n`. -/
theorem density_le (μ ν : Measure X) [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (h : ν ≪ μ) (n : ℕ) :
    ((n : ℝ≥0∞) + 1)⁻¹ • ν.restrict {x | ν.rnDeriv μ x ≤ n} ≤ μ := by
  have hE : MeasurableSet {x | ν.rnDeriv μ x ≤ n} := measurableSet_le (Measure.measurable_rnDeriv ν μ) measurable_const
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  have h1 : ν (A ∩ {x | ν.rnDeriv μ x ≤ n}) ≤ (n + 1) * μ A := by
    have h0 : ν (A ∩ {x | ν.rnDeriv μ x ≤ n}) = ∫⁻ x in A ∩ {x | ν.rnDeriv μ x ≤ n}, ν.rnDeriv μ x ∂μ := by
      rw [← withDensity_apply _ (hA.inter hE), Measure.withDensity_rnDeriv_eq ν μ h]
    rw [h0]
    calc ∫⁻ x in A ∩ {x | ν.rnDeriv μ x ≤ n}, ν.rnDeriv μ x ∂μ ≤ ∫⁻ _ in A ∩ {x | ν.rnDeriv μ x ≤ n}, (n : ℝ≥0∞) ∂μ :=
          setLIntegral_mono' (hA.inter hE) fun x hx => hx.2
      _ = n * μ (A ∩ {x | ν.rnDeriv μ x ≤ n}) := by rw [setLIntegral_const]
      _ ≤ (n + 1) * μ A := by gcongr; exacts [le_self_add, inter_subset_left]
  calc ((n : ℝ≥0∞) + 1)⁻¹ * ν (A ∩ {x | ν.rnDeriv μ x ≤ n}) ≤ ((n : ℝ≥0∞) + 1)⁻¹ * ((n + 1) * μ A) := by gcongr
    _ = μ A := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by finiteness), one_mul]

/-- What holds for couplings holds for measures with absolutely continuous marginals. -/
theorem ae_of_coupling (μ : Measure X) [IsProbabilityMeasure μ] (Q₀ : Measure (X × X)) [IsFiniteMeasure Q₀]
    (h₁ : Q₀.map Prod.fst ≪ μ) (h₂ : Q₀.map Prod.snd ≪ μ) {R : X × X → Prop}
    (hR : ∀ Q : Measure (X × X), IsProbabilityMeasure Q → Q.map Prod.fst = μ → Q.map Prod.snd = μ → ∀ᵐ p ∂Q, R p) :
    ∀ᵐ p ∂Q₀, R p := by
  set ν₁ := Q₀.map Prod.fst
  set ν₂ := Q₀.map Prod.snd
  have d1 := Measure.measurable_rnDeriv ν₁ μ
  have d2 := Measure.measurable_rnDeriv ν₂ μ
  let E₁ : ℕ → Set X := fun n => {x | ν₁.rnDeriv μ x ≤ n}
  let E₂ : ℕ → Set X := fun n => {x | ν₂.rnDeriv μ x ≤ n}
  have e1 : ∀ n, MeasurableSet (E₁ n) := fun n => measurableSet_le d1 measurable_const
  have e2 : ∀ n, MeasurableSet (E₂ n) := fun n => measurableSet_le d2 measurable_const
  have h3 : ∀ n, ∀ᵐ p ∂Q₀, p ∈ E₁ n ×ˢ E₂ n → R p := by
    intro n
    have hc0 : ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
    obtain ⟨Q, hQ, q1, q2, hle⟩ := exists_coupling μ (((n : ℝ≥0∞) + 1)⁻¹ • Q₀.restrict (E₁ n ×ˢ E₂ n))
      (by
        refine le_trans ?_ (density_le μ ν₁ h₁ n)
        rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.restrict_map measurable_fst (e1 n)]
        have h5 : E₁ n ×ˢ E₂ n ⊆ Prod.fst ⁻¹' E₁ n := fun p hp => hp.1
        have h6 := Measure.map_mono (Measure.restrict_mono h5 (le_refl Q₀)) measurable_fst
        gcongr)
      (by
        refine le_trans ?_ (density_le μ ν₂ h₂ n)
        rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.restrict_map measurable_snd (e2 n)]
        have h5 : E₁ n ×ˢ E₂ n ⊆ Prod.snd ⁻¹' E₂ n := fun p hp => hp.2
        have h6 := Measure.map_mono (Measure.restrict_mono h5 (le_refl Q₀)) measurable_snd
        gcongr)
    have h4 := ae_mono hle (hR Q hQ q1 q2)
    rw [Measure.ae_ennreal_smul_measure_eq hc0] at h4
    exact (ae_restrict_iff' ((e1 n).prod (e2 n))).1 h4
  have t1 : ∀ᵐ p ∂Q₀, ν₁.rnDeriv μ p.1 < ⊤ := ae_of_ae_map measurable_fst.aemeasurable (h₁.ae_le (Measure.rnDeriv_lt_top ν₁ μ))
  have t2 : ∀ᵐ p ∂Q₀, ν₂.rnDeriv μ p.2 < ⊤ := ae_of_ae_map measurable_snd.aemeasurable (h₂.ae_le (Measure.rnDeriv_lt_top ν₂ μ))
  filter_upwards [ae_all_iff.2 h3, t1, t2] with p hp p1 p2
  obtain ⟨n₁, hn₁⟩ := ENNReal.exists_nat_gt p1.ne
  obtain ⟨n₂, hn₂⟩ := ENNReal.exists_nat_gt p2.ne
  refine hp (max n₁ n₂) ⟨?_, ?_⟩
  · exact hn₁.le.trans (by exact_mod_cast le_max_left n₁ n₂)
  · exact hn₂.le.trans (by exact_mod_cast le_max_right n₁ n₂)

/-- A kernel for a conditional law. -/
theorem Given.exists_kernel {μ : Measure X} [IsProbabilityMeasure μ] {q : X → Y} {K : Y → Measure X} (h : Given μ q id K) :
    ∃ κ : Kernel Y X, IsMarkovKernel κ ∧ (∀ᵐ y ∂μ.map q, κ y = K y) ∧ κ ∘ₘ (μ.map q) = μ := by
  classical
  obtain ⟨hq, -, hK, hKp, hd⟩ := h
  have : Nonempty X := by
    by_contra hn; rw [not_nonempty_iff] at hn
    exact zero_ne_one' ℝ≥0∞ (by rw [← measure_univ (μ := μ), univ_eq_empty_iff.2 hn, measure_empty])
  obtain ⟨x₀⟩ := this
  have hs : MeasurableSet {y | hK.mk K y univ = 1} := (measurableSet_singleton _).preimage
    (Measure.measurable_measure.1 hK.measurable_mk univ .univ)
  let κ : Kernel Y X := ⟨fun y => if hK.mk K y univ = 1 then hK.mk K y else Measure.dirac x₀,
    Measurable.ite hs hK.measurable_mk measurable_const⟩
  have hκ : ∀ᵐ y ∂μ.map q, κ y = K y := by
    filter_upwards [hK.ae_eq_mk, hKp] with y hy hp
    show (if hK.mk K y univ = 1 then hK.mk K y else Measure.dirac x₀) = K y
    rw [← hy, ite_eq_left hp.measure_univ]
  refine ⟨κ, ⟨fun y => ?_⟩, hκ, ?_⟩
  · show IsProbabilityMeasure (if hK.mk K y univ = 1 then hK.mk K y else Measure.dirac x₀)
    split_ifs with h1
    · exact ⟨h1⟩
    · infer_instance
  · ext B hB
    rw [Measure.bind_apply hB κ.aemeasurable, lintegral_map' (κ.measurable_coe hB).aemeasurable hq]
    have h1 := hd univ B .univ hB
    simp only [mem_univ, true_and, id, preimage_univ, Measure.restrict_univ, ofPred_mem_eq] at h1
    rw [h1]
    exact lintegral_congr_ae ((ae_of_ae_map hq hκ).mono fun x hx => by show κ (q x) B = K (q x) B; rw [hx])

/-- **Step 2.** -/
theorem complete : Complete := by
  intro Ω X Y _ _ _ P _ μ _ q K₁ K₂ G₁ G₂ hK₁ hK₂ hG₁ hG₂ hac₁ hac₂ R hR S₁ S₂ hS₁ hS₂
  obtain ⟨κ₁, _, k1, c1⟩ := Given.exists_kernel hK₁
  obtain ⟨κ₂, _, k2, c2⟩ := Given.exists_kernel hK₂
  let η₁ := κ₁.comap (hG₁.mk G₁) hG₁.measurable_mk
  let η₂ := κ₂.comap (hG₂.mk G₂) hG₂.measurable_mk
  have marg : ∀ (κ : Kernel Y X) [IsMarkovKernel κ] (G : Ω → Y) (hG : AEMeasurable G P), κ ∘ₘ (μ.map q) = μ →
      P.map G ≪ μ.map q → (κ.comap (hG.mk G) hG.measurable_mk) ∘ₘ P ≪ μ := by
    intro κ _ G hG hc hac
    have h1 : (κ.comap (hG.mk G) hG.measurable_mk) ∘ₘ P = κ ∘ₘ (P.map G) := by
      rw [Measure.map_congr hG.ae_eq_mk]
      ext B hB
      rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.bind_apply hB (Kernel.aemeasurable _),
        lintegral_map (κ.measurable_coe hB) hG.measurable_mk]
      rfl
    rw [h1, ← hc]
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    rw [Measure.bind_apply hB (Kernel.aemeasurable _), lintegral_eq_zero_iff (κ.measurable_coe hB)] at h0 ⊢
    exact hac.ae_le h0
  have key := ae_of_coupling μ ((η₁ ×ₖ η₂) ∘ₘ P)
    (by
      rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
      exact marg κ₁ G₁ hG₁ c1 hac₁)
    (by
      rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
      exact marg κ₂ G₂ hG₂ c2 hac₂) (R := fun p => R p.1 p.2) hR
  filter_upwards [Measure.ae_ae_of_ae_comp key, hS₁, hS₂, ae_of_ae_map hG₁ (hac₁.ae_le k1), ae_of_ae_map hG₂ (hac₂.ae_le k2),
    hG₁.ae_eq_mk, hG₂.ae_eq_mk] with x hx s1 s2 e1 e2 g1 g2
  rw [Kernel.prod_apply] at hx
  have a1 : η₁ x = K₁ (G₁ x) := by rw [Kernel.comap_apply, ← g1, e1]
  have a2 : η₂ x = K₂ (G₂ x) := by rw [Kernel.comap_apply, ← g2, e2]
  rw [← a1] at s1
  rw [← a2] at s2
  have t1 : ∀ᵐ p ∂(η₁ x).prod (η₂ x), S₁ x p.1 := Measure.quasiMeasurePreserving_fst.ae s1
  have t2 : ∀ᵐ p ∂(η₁ x).prod (η₂ x), S₂ x p.2 := Measure.quasiMeasurePreserving_snd.ae s2
  obtain ⟨p, h1, h2, h3⟩ := (hx.and (t1.and t2)).exists
  exact ⟨p.1, p.2, h2, h3, h1⟩

end IGBlueprint.Lib.N31_8Fin
