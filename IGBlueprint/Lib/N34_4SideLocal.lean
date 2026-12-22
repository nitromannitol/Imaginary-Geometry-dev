import IGBlueprint.Lib.N29_1Y
import IGBlueprint.Lib.N29_5Jordan

/-! A side of a proper line is locally connected at every point of the line. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair chart arcOf)
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

theorem side_locally {f : ℝ → ℂ} (hf : ProperLine f) {S S' : Set ℂ} (hS : SidePair f S S')
    (t : ℝ) {B : Set ℂ} (hB : B ∈ 𝓝 (f t)) :
    ∃ M ∈ 𝓝 (f t), ∃ T : Set ℂ, IsPreconnected T ∧ S ∩ M ⊆ T ∧ T ⊆ S ∩ B := by
  obtain ⟨hSo, hSo', hdisj, hcov⟩ := hS.props hf
  obtain ⟨-, -, -, -, hUc, hDc, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩, hfr⟩ := hf.sides'
  have hfacts : IsPreconnected S ∧ range f ⊆ closure S ∧ S'.Nonempty ∧ S.Nonempty ∧
      (∀ R : ℝ, ∃ z ∈ S, R ≤ ‖z‖) := by
    have hfar₁ : ∀ R : ℝ, ∃ z ∈ upSet f, R ≤ ‖z‖ := fun R => by
      refine ⟨((max Y₁ R : ℝ) : ℂ) * Complex.I, hY₁ _ (le_max_left _ _), ?_⟩
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (le_max_right _ _).trans (le_abs_self _)
    have hfar₂ : ∀ R : ℝ, ∃ z ∈ downSet f, R ≤ ‖z‖ := fun R => by
      refine ⟨((min Y₂ (-R) : ℝ) : ℂ) * Complex.I, hY₂ _ (min_le_left _ _), ?_⟩
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have := min_le_right Y₂ (-R)
      exact le_trans (by linarith) (neg_le_abs _)
    have hne₁ : (upSet f).Nonempty := (hfar₁ 0).imp fun _ h => h.1
    have hne₂ : (downSet f).Nonempty := (hfar₂ 0).imp fun _ h => h.1
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hUc, hfr.trans inter_subset_left, hne₂, hne₁, hfar₁⟩
    · exact ⟨hDc, hfr.trans inter_subset_right, hne₁, hne₂, hfar₂⟩
  obtain ⟨hSc, hfrS, ⟨w₀, hw₀⟩, hSne, hfar⟩ := hfacts
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hSo' w₀ hw₀
  have hw₀f : ∀ s, f s ≠ w₀ := fun s h => by
    have : w₀ ∈ S ∪ S' := Or.inr hw₀
    rw [hcov] at this
    exact this ⟨s, h⟩
  have hfarw : ∀ z ∈ S, ρ ≤ ‖z - w₀‖ := fun z hz => by
    by_contra h
    exact Set.disjoint_left.1 hdisj hz (hball (by rwa [mem_ball, dist_eq_norm, ← not_le]))
  have hSw : ∀ z ∈ S, z ≠ w₀ := fun z hz h => by
    have := hfarw z hz
    rw [h, sub_self, norm_zero] at this
    linarith
  -- the Möbius chart, scaled into the unit disk
  set r : ℝ := ρ / 2 with hr
  have hr0 : 0 < r := half_pos hρ
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  set χ : ℂ → ℂ := fun z => (r : ℂ) * chart w₀ z with hχ
  set ψ : ℂ → ℂ := fun ζ => (ζ / r)⁻¹ + w₀ with hψ
  have hψχ : ∀ z, z ≠ w₀ → ψ (χ z) = z := fun z _ => by
    simp only [hψ, hχ, chart, mul_div_cancel_left₀ _ hrC, inv_inv, sub_add_cancel]
  have hχψ : ∀ ζ, χ (ψ ζ) = ζ := fun ζ => by
    simp only [hχ, hψ, N29_1.chart_inv, mul_div_cancel₀ _ hrC]
  have hψne : ∀ ζ, ζ ≠ 0 → ψ ζ ≠ w₀ := fun ζ hζ h => by
    have : (ζ / r)⁻¹ = 0 := by
      have := congrArg (fun x => x - w₀) h
      simpa [hψ] using this
    exact hζ (by simpa [hrC] using this)
  have hχc : ∀ z, z ≠ w₀ → ContinuousAt χ z := fun z hz =>
    continuousAt_const.mul (N29_1.continuousAt_chart hz)
  have hψc : ∀ ζ, ζ ≠ 0 → ContinuousAt ψ ζ := fun ζ hζ => by
    refine (ContinuousAt.inv₀ (continuousAt_id.div_const _) ?_).add continuousAt_const
    exact div_ne_zero hζ hrC
  have hχ0 : ∀ z, z ≠ w₀ → χ z ≠ 0 := fun z hz h => by
    rcases mul_eq_zero.1 h with h | h
    · exact hrC h
    · exact hz (N29_1.chart_eq_zero_iff.1 h)
  set U : Set ℂ := χ '' S with hU
  have hUmem : ∀ ζ, ζ ∈ U ↔ ζ ≠ 0 ∧ ψ ζ ∈ S := by
    intro ζ
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hχ0 z (hSw z hz), by rw [hψχ z (hSw z hz)]; exact hz⟩
    · rintro ⟨-, h⟩
      exact ⟨ψ ζ, h, hχψ ζ⟩
  have hUo : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun ζ hζ => ?_
    obtain ⟨h0, h1⟩ := (hUmem ζ).1 hζ
    filter_upwards [isOpen_ne.mem_nhds h0, (hψc ζ h0).preimage_mem_nhds (hSo.mem_nhds h1)]
      with ξ hξ0 hξ
    exact (hUmem ξ).2 ⟨hξ0, hξ⟩
  have hUconn : IsConnected U :=
    ⟨hSne.image _, hSc.image _ fun z hz => (hχc z (hSw z hz)).continuousWithinAt⟩
  have hUb : U ⊆ ball 0 1 := by
    rintro ζ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff]
    have h1 := hfarw z hz
    have h2 : 0 < ‖z - w₀‖ := hρ.trans_le h1
    show ‖(r:ℂ) * (z - w₀)⁻¹‖ < 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      ← div_eq_mul_inv, div_lt_one h2]
    linarith [half_lt_self hρ]
  -- the image of the line is a Jordan curve
  set Γ : Set ℂ := insert 0 (χ '' range f) with hΓ
  have hΓJ : IsJordanCurve Γ := by
    set g₁ : ℝ → ℂ := fun s => f (-s) with hg₁
    set g₂ : ℝ → ℂ := fun s => f s with hg₂
    have hn₁ : Tendsto (fun s => ‖g₁ s‖) atTop atTop :=
      hf.tendsto_norm_atBot.comp tendsto_neg_atTop_atBot
    have hu : IsArcFrom (arcOf w₀ g₁) 0 (chart w₀ (g₁ 0)) :=
      N29_1.isArcFrom_arcOf (hf.cont.comp continuous_neg) hn₁
        (fun a _ b _ h => neg_injective (hf.inj h)) (fun s _ => hw₀f _)
    have hv : IsArcFrom (arcOf w₀ g₂) 0 (chart w₀ (g₂ 0)) :=
      N29_1.isArcFrom_arcOf hf.cont hf.tendsto_norm_atTop (fun a _ b _ h => hf.inj h)
        (fun s _ => hw₀f _)
    have h0 : g₁ 0 = g₂ 0 := by simp only [hg₁, hg₂, neg_zero]
    rw [h0] at hu
    have huv : arc (arcOf w₀ g₁) ∩ arc (arcOf w₀ g₂) ⊆ {0, chart w₀ (g₂ 0)} := by
      rintro ζ ⟨h1, h2⟩
      rcases N29_1.mem_arc_arcOf h1 with h | ⟨a, ha, h1⟩
      · exact Or.inl h
      rcases N29_1.mem_arc_arcOf h2 with h | ⟨b, hb, h2⟩
      · exact Or.inl h
      have hab : -a = b := hf.inj (N29_1.chart_inj.1 (h1.symm.trans h2))
      have : b = 0 := by linarith
      right
      rw [mem_singleton_iff, h2, this]
    have hJ := isJordanCurve_arc_union hu hv huv
    have hchart : arc (arcOf w₀ g₁) ∪ arc (arcOf w₀ g₂) = insert 0 (chart w₀ '' range f) := by
      ext ζ
      constructor
      · rintro (h | h)
        · rcases N29_1.mem_arc_arcOf h with h | ⟨a, -, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨f (-a), mem_range_self _, h.symm⟩
        · rcases N29_1.mem_arc_arcOf h with h | ⟨a, -, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨f a, mem_range_self _, h.symm⟩
      · rintro (h | ⟨z, ⟨a, rfl⟩, h⟩)
        · rw [h]; exact Or.inl N29_1.zero_mem_arc
        rcases le_total a 0 with ha | ha
        · left
          have := N29_1.chart_mem_arc (w₀ := w₀) (g := g₁) (neg_nonneg.2 ha)
          rw [show g₁ (-a) = f a by simp only [hg₁, neg_neg], h] at this
          exact this
        · right
          have := N29_1.chart_mem_arc (w₀ := w₀) (g := g₂) ha
          rw [show g₂ a = f a from rfl, h] at this
          exact this
    rw [hchart] at hJ
    obtain ⟨γ, hγc, hγi, hγr⟩ := hJ
    refine ⟨fun x => (r : ℂ) * γ x, continuousOn_const.mul hγc, fun a ha b hb h =>
      hγi ha hb (mul_left_cancel₀ hrC h), ?_⟩
    rw [show (fun x => (r : ℂ) * γ x) '' sphere (0:ℂ) 1
      = (fun ζ => (r:ℂ) * ζ) '' (γ '' sphere (0:ℂ) 1) by rw [image_image], hγr,
      image_insert_eq, image_image, mul_zero]
  have hfrU : frontier U = Γ := by
    rw [hUo.frontier_eq]
    apply Subset.antisymm
    · rintro ζ ⟨hcl, hnm⟩
      by_cases h0 : ζ = 0
      · exact Or.inl h0
      right
      by_contra hc
      have h1 : ψ ζ ∉ range f := fun h => hc ⟨ψ ζ, h, hχψ ζ⟩
      have h2 : ψ ζ ∈ closure S := by
        have := (hψc ζ h0).continuousWithinAt.mem_closure_image hcl
        refine closure_mono ?_ this
        rintro z ⟨ξ, hξ, rfl⟩
        exact ((hUmem ξ).1 hξ).2
      have h3 : ψ ζ ∈ S ∪ S' := by rw [hcov]; exact h1
      rcases h3 with h3 | h3
      · exact hnm ((hUmem ζ).2 ⟨h0, h3⟩)
      · exact Set.disjoint_left.1 (hdisj.closure_left hSo') h2 h3
    · rintro ζ (h0 | ⟨z, ⟨s, rfl⟩, rfl⟩)
      · subst h0
        refine ⟨Metric.mem_closure_iff.2 fun ε hε => ?_,
          fun h => ((hUmem 0).1 h).1 rfl⟩
        obtain ⟨z, hz, hzn⟩ := hfar (‖w₀‖ + r / ε + 1)
        refine ⟨χ z, ⟨z, hz, rfl⟩, ?_⟩
        have h1 : r / ε < ‖z - w₀‖ := by
          have := norm_sub_norm_le z w₀
          linarith
        have h2 : 0 < ‖z - w₀‖ := hρ.trans_le (hfarw z hz)
        rw [dist_zero_left]
        show ‖(r:ℂ) * (z - w₀)⁻¹‖ < ε
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          ← div_eq_mul_inv, div_lt_iff₀ h2]
        rw [div_lt_iff₀ hε] at h1
        linarith
      · refine ⟨(hχc _ (hw₀f s)).continuousWithinAt.mem_closure_image
          (hfrS (mem_range_self s)), fun h => ?_⟩
        have h1 := ((hUmem _).1 h).2
        rw [hψχ _ (hw₀f s)] at h1
        have : f s ∈ S ∪ S' := Or.inl h1
        rw [hcov] at this
        exact this (mem_range_self s)
  have hp : χ (f t) ∈ Γ := Or.inr ⟨f t, mem_range_self t, rfl⟩
  have hp0 : χ (f t) ≠ 0 := hχ0 _ (hw₀f t)
  have hN : {ζ | ψ ζ ∈ B} ∩ {0}ᶜ ∈ 𝓝 (χ (f t)) := by
    refine inter_mem ((hψc _ hp0).preimage_mem_nhds ?_) (isOpen_ne.mem_nhds hp0)
    rwa [hψχ _ (hw₀f t)]
  obtain ⟨M, hM, T, hTc, hMT, hTU⟩ :=
    (N29_5.jordan_domain hΓJ hUo hUconn hUb hfrU).2 _ hp _ hN
  refine ⟨(χ ⁻¹' M) ∩ {w₀}ᶜ, inter_mem ((hχc _ (hw₀f t)).preimage_mem_nhds hM)
    (isOpen_ne.mem_nhds (hw₀f t)), ψ '' T, ?_, ?_, ?_⟩
  · refine hTc.image _ fun ζ hζ => (hψc ζ ?_).continuousWithinAt
    exact (hTU hζ).2.2
  · rintro z ⟨hz, hzM, hzw⟩
    exact ⟨χ z, hMT ⟨⟨z, hz, rfl⟩, hzM⟩, hψχ z hzw⟩
  · rintro z ⟨ζ, hζ, rfl⟩
    obtain ⟨h1, h2, -⟩ := hTU hζ
    exact ⟨((hUmem ζ).1 h1).2, h2⟩

end IGBlueprint.Lib.N34_4
