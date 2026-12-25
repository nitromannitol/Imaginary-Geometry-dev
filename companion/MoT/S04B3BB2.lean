import MoT.S04B3BB

/-!
# B3b, part B2: the law of the first mark

`map_first`: the marks `m v` at the labels `v ∈ J` form a Poisson process of intensity `dv ⊗ n`, `0 < n A < ∞`. If the random variable `Z` is `g` of the mark
of the first label with mark in `A` (whenever there is such a first label), then the law of `Z` is the image under `g` of `n` conditioned on `A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.S04B3B

variable {S : Type*} [MeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : Measure S} {A : Set S}

/-- **The first point.** -/
theorem map_first {T : Type*} [MeasurableSpace T] [IsProbabilityMeasure P] [SFinite n] {J : Ω → Set ℝ≥0} {m : Ω → ℝ≥0 → S}
    (h : IsPoisson (fun ω => markMeasure (J ω) (m ω)) (leb.prod n) P) (hA : MeasurableSet A) (h0 : n A ≠ 0) (hf : n A ≠ ⊤)
    {g : S → T} (hg : Measurable g) {Z : Ω → T} (hZ : AEMeasurable Z P)
    (hZg : ∀ᵐ ω ∂P, ∀ v ∈ J ω, m ω v ∈ A → (∀ v' ∈ J ω, v' < v → m ω v' ∉ A) → Z ω = g (m ω v)) :
    (n.restrict A).map g = n A • P.map Z := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ≥0, (α : ℝ≥0∞) = n A := ⟨_, ENNReal.coe_toNNReal hf⟩
  have hα0 : 0 < (α : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h1 => h0 (by rw [← hα, h1]; rfl))
  have key : ∀ C, MeasurableSet C → (n.restrict A).map g C ≤ (n A • P.map Z) C := by
    intro C hC
    set B := A ∩ g ⁻¹' C with hBd
    have hB : MeasurableSet B := hA.inter (hg hC)
    have hBA : B ⊆ A := inter_subset_left
    have hBf : n B ≠ ⊤ := ((measure_mono hBA).trans_lt (lt_top_iff_ne_top.2 hf)).ne
    obtain ⟨β, hβ⟩ : ∃ β : ℝ≥0, (β : ℝ≥0∞) = n B := ⟨_, ENNReal.coe_toNNReal hBf⟩
    rw [Measure.map_apply hg hC, Measure.restrict_apply (hg hC), inter_comm, ← hBd, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply_of_aemeasurable hZ hC, ← hβ, ← hα]
    have hge : ∀ e : ℝ≥0, 0 < e → ENNReal.ofReal (β / α - e * β) ≤ P (Z ⁻¹' C) := by
      intro e he
      have he0 : (0 : ℝ) < e := NNReal.coe_pos.2 he
      set N : Ω → Measure (ℝ≥0 × S) := fun ω => markMeasure (J ω) (m ω)
      have hE := fun k => prob_Ev (e := e) h hA hB hBA hα.symm hβ.symm k
      have mI : ∀ a b : ℝ≥0, ∀ {C' : Set S}, MeasurableSet C' → MeasurableSet (Ico a b ×ˢ C') := fun a b _ h1 => measurableSet_Ico.prod h1
      have hfirst : ∀ k ω, ω ∈ Ev N A B e k → ∃ v ∈ J ω, v ∈ Ico (k * e) ((k + 1) * e) ∧ m ω v ∈ B ∧ ∀ v' ∈ J ω, v' < v → m ω v' ∉ A := by
        rintro k ω ⟨h1, h2, h3⟩
        obtain ⟨v, hv, hvT, hu⟩ := mark_one (mI _ _ hB) h2
        refine ⟨v, hv, hvT.1, hvT.2, fun v' hv' hlt hA' => ?_⟩
        rcases lt_or_ge v' (k * e) with h4 | h4
        · exact (mark_zero (measurableSet_Iio.prod hA)).1 h1 v' hv' ⟨h4, hA'⟩
        · have h5 : v' ∈ Ico (k * e) ((k + 1) * e) := ⟨h4, hlt.trans hvT.1.2⟩
          by_cases h6 : m ω v' ∈ B
          · exact hlt.ne (hu v' hv' ⟨h5, h6⟩)
          · exact (mark_zero (mI _ _ (hA.diff hB))).1 h3 v' hv' ⟨h5, hA', h6⟩
      have hdisj : Pairwise (Function.onFun Disjoint (Ev N A B e)) := by
        have h1 : ∀ k l, k < l → Disjoint (Ev N A B e k) (Ev N A B e l) := fun k l hkl => by
          refine Set.disjoint_left.2 fun ω h1 h2 => ?_
          obtain ⟨v, hv, hvI, hvB, -⟩ := hfirst k ω h1
          refine (mark_zero (measurableSet_Iio.prod hA)).1 h2.1 v hv ⟨hvI.2.trans_le ?_, hBA hvB⟩
          gcongr
          exact_mod_cast hkl
        intro k l hkl
        rcases lt_or_gt_of_ne hkl with h2 | h2
        · exact h1 k l h2
        · exact (h1 l k h2).symm
      set q := Real.exp (-(e * α : ℝ)) with hq
      have hq0 : 0 < q := Real.exp_pos _
      have hx : 0 < (e : ℝ) * α := mul_pos he0 hα0
      have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
      have hsum : P (⋃ k, Ev N A B e k) = ENNReal.ofReal ((1 - q)⁻¹ * (e * β * q)) := by
        rw [measure_iUnion₀ (fun i j hij => (hdisj hij).aedisjoint) fun k => (hE k).2]
        simp only [(hE _).1]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((summable_geometric_of_lt_one hq0.le hq1).mul_right _), tsum_mul_right,
          tsum_geometric_of_lt_one hq0.le hq1]
      have hle : P (⋃ k, Ev N A B e k) ≤ P (Z ⁻¹' C) := by
        refine measure_mono_ae ?_
        filter_upwards [hZg] with ω hω h1
        obtain ⟨k, hk⟩ := mem_iUnion.1 h1
        obtain ⟨v, hv, -, hvB, hvf⟩ := hfirst k ω hk
        show Z ω ∈ C
        rw [hω v hv (hBA hvB) hvf]; exact hvB.2
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hsum ▸ hle)
      have h1 : 1 - q ≤ e * α := by have := Real.add_one_le_exp (-(e * α : ℝ)); linarith
      have h2 : ((e : ℝ) * α)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ (by linarith) h1
      have h3 : (1 - q)⁻¹ * (e * β * q) = e * β * ((1 - q)⁻¹ - 1) := by
        have h0 : 1 - q ≠ 0 := by linarith
        field_simp; ring
      have h4 : (β : ℝ) / α - e * β = e * β * (((e : ℝ) * α)⁻¹ - 1) := by field_simp
      rw [h3, h4]
      gcongr
    have hlim : ENNReal.ofReal ((β : ℝ) / α) ≤ P (Z ⁻¹' C) := by
      have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal ((β : ℝ) / α - (1 / ((k : ℝ) + 1)) * β)) atTop (𝓝 (ENNReal.ofReal ((β : ℝ) / α - 0 * β))) :=
        ENNReal.tendsto_ofReal (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _))
      rw [zero_mul, sub_zero] at h1
      refine le_of_tendsto h1 (Eventually.of_forall fun k => ?_)
      have h2 := hge (1 / ((k : ℝ≥0) + 1)) (by positivity)
      push_cast at h2; exact h2
    calc (β : ℝ≥0∞) = α * ENNReal.ofReal ((β : ℝ) / α) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := α), ← ENNReal.ofReal_mul hα0.le, mul_div_cancel₀ _ hα0.ne', ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := mul_le_mul_right hlim _
  have hprob : (P.map Z) univ = 1 := by
    rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, preimage_univ, measure_univ]
  have hu : (n.restrict A).map g univ = n A := by
    rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hfin : IsFiniteMeasure ((n.restrict A).map g) := ⟨by rw [hu]; exact lt_top_iff_ne_top.2 hf⟩
  refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 key) ?_
  rw [hu, Measure.smul_apply, hprob, smul_eq_mul, mul_one]

end MoT.S04B3B
