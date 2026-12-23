import IGBlueprint.Lib.ExtWangWuLevelCut
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N7_1Check

/-! # The words of a line and of its reversed line

If the field `h` has the law of the word `w` and the negated exchanged field has the law of `w'`,
then the marks and heights of the two words correspond under `x ↦ -1/x` (`Turned`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin
open InteractingSLE (IsBoundedHarmonicExtension IsGFFWithBoundaryData)

/-- The marks and heights of `w` and `w'` correspond under `x ↦ -1/x`, with the opposite sign. -/
def Turned (w w' : Word) : Prop :=
  ∀ x : ℝ, x ≠ 0 → (x ∈ w.marks ↔ -x⁻¹ ∈ w'.marks) ∧
    (x ∉ w.marks → w.heights 4 x = -(w'.heights 4 (-x⁻¹)))

/-- The bounded harmonic extension of the data is determined by the field. -/
theorem ext_unique {μ : Measure HField} [IsProbabilityMeasure μ] {T : HField → HField}
    {f g : ℝ → ℝ} {S S' : Set ℝ} (h1 : IsGFFWithBoundaryData μ T f S)
    (h2 : IsGFFWithBoundaryData μ T g S') {u v : ℂ → ℝ} (hu : IsBoundedHarmonicExtension f S u)
    (hv : IsBoundedHarmonicExtension g S' v) : EqOn u v H := by
  have p1 := h1.2 u hu
  have p2 := h2.2 v hv
  have hcu : ContinuousOn u H := fun z hz => (hu.1 z hz).1.continuousAt.continuousWithinAt
  have hcv : ContinuousOn v H := fun z hz => (hv.1 z hz).1.continuousAt.continuousWithinAt
  have hH : IsOpen (H : Set ℂ) := QuantumZipper.isOpen_H
  have hae := hH.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := fun z => u z - v z)
    ((hcu.sub hcv).locallyIntegrableOn hH.measurableSet) (fun φ hφ hφK hφU => by
      let ψ : HTest := ⟨φ, hφ, hφK, hφU⟩
      have e1 := p1.centered ψ
      have e2 := p2.centered ψ
      have i1 : Integrable (fun ω => T ω ψ - ∫ z, u z * ψ z) μ :=
        ((p1.gaussian.hasGaussianLaw_eval ψ).memLp_two).integrable one_le_two
      have i2 : Integrable (fun ω => T ω ψ - ∫ z, v z * ψ z) μ :=
        ((p2.gaussian.hasGaussianLaw_eval ψ).memLp_two).integrable one_le_two
      have e3 : ∫ ω, ((T ω ψ - ∫ z, v z * ψ z) - (T ω ψ - ∫ z, u z * ψ z)) ∂μ = 0 := by
        rw [integral_sub i2 i1, e1, e2, sub_zero]
      have e4 : (∫ z, u z * ψ z) - ∫ z, v z * ψ z = 0 := by
        have : (fun ω => (T ω ψ - ∫ z, v z * ψ z) - (T ω ψ - ∫ z, u z * ψ z)) =
            fun _ : HField => (∫ z, u z * ψ z) - ∫ z, v z * ψ z := by funext ω; ring
        rw [this, integral_const, probReal_univ, one_smul] at e3
        exact e3
      have loc : ∀ {m : ℂ → ℝ}, ContinuousOn m H → Integrable fun z => m z * ψ z := by
        intro m hm
        have hm' : ContinuousOn (fun z => m z * ψ z) H := hm.mul hφ.continuous.continuousOn
        have hs : Function.support (fun z => m z * ψ z) ⊆ tsupport φ := fun z hz =>
          subset_tsupport _ fun h0 => hz (by
            show m z * φ z = 0
            rw [h0, mul_zero])
        exact (integrableOn_iff_integrable_of_support_subset hs).1
          ((hm'.mono hφU).integrableOn_compact hφK)
      show ∫ z, φ z • (u z - v z) = 0
      rw [← integral_sub (loc hcu) (loc hcv)] at e4
      rw [← e4]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show φ z * (u z - v z) = u z * φ z - v z * φ z
      ring)
  have h' : (fun z => u z - v z) =ᵐ[volume.restrict H] fun _ => 0 :=
    (ae_restrict_iff' hH.measurableSet).2 hae
  have := Measure.eqOn_open_of_ae_eq h' hH (hcu.sub hcv) continuousOn_const
  exact fun z hz => sub_eq_zero.1 (this hz)

theorem gaussian_of_map {μ : Measure HField} {T : HField → HField} (hT : Measurable T)
    {X : HTest → HField → ℝ} (hX : ∀ φ, Measurable (X φ)) (h : IsGaussianProcess X (μ.map T)) :
    IsGaussianProcess (fun φ f => X φ (T f)) μ where
  hasGaussianLaw I := by
    have hm : Measurable fun f => I.restrict fun φ => X φ f :=
      measurable_pi_iff.2 fun i => hX i
    refine ⟨(hm.comp hT).aemeasurable, ?_⟩
    have hG := (h.hasGaussianLaw I).isGaussian_map
    rw [Measure.map_map hm hT] at hG
    exact hG

theorem neBot_H (x : ℝ) : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [InteractingSLE.closure_H]
  exact (Complex.ofReal_im x).ge

/-- **Two readings of the data of one field agree off the marks.** -/
theorem data_unique {μ : Measure HField} [IsProbabilityMeasure μ] {T : HField → HField}
    {f g : ℝ → ℝ} {S S' : Set ℝ} (h1 : IsGFFWithBoundaryData μ T f S)
    (h2 : IsGFFWithBoundaryData μ T g S') {u v : ℂ → ℝ} (hu : IsBoundedHarmonicExtension f S u)
    (hv : IsBoundedHarmonicExtension g S' v) {x : ℝ} (hx : x ∉ S) (hx' : x ∉ S') : f x = g x := by
  have := neBot_H x
  refine tendsto_nhds_unique (hu.2.2 x hx) ((hv.2.2 x hx').congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (ext_unique h1 h2 hu hv hz).symm

theorem tendsto_negInv_lt {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun z : ℝ => -z⁻¹) (𝓝[<] y) (𝓝[<] (-y⁻¹)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((tendsto_inv₀ hy).neg).mono_left nhdsWithin_le_nhds, ?_⟩
  rcases lt_or_gt_of_ne hy with h | h
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z < y := hz
    exact neg_lt_neg ((inv_lt_inv_of_neg h (hz'.trans h)).2 hz')
  · filter_upwards [Ioo_mem_nhdsLT h] with z hz
    exact neg_lt_neg ((inv_lt_inv₀ h hz.1).2 hz.2)

theorem tendsto_negInv_gt {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun z : ℝ => -z⁻¹) (𝓝[>] y) (𝓝[>] (-y⁻¹)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((tendsto_inv₀ hy).neg).mono_left nhdsWithin_le_nhds, ?_⟩
  rcases lt_or_gt_of_ne hy with h | h
  · filter_upwards [Ioo_mem_nhdsGT h] with z hz
    exact neg_lt_neg ((inv_lt_inv_of_neg hz.2 h).2 hz.1)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : y < z := hz
    exact neg_lt_neg ((inv_lt_inv₀ (h.trans hz') h).2 hz')

/-- **The words of a line and of its reversed line correspond.** -/
theorem turned_of_law {b b' : Steps} (hb : b.valid) (hb' : b'.valid)
    (h : ((b.word 4 0 0).field 4).map N7_1F.turn = (b'.word 4 0 0).field 4) :
    Turned (b.word 4 0 0) (b'.word 4 0 0) := by
  set w := b.word 4 0 0 with hw
  set w' := b'.word 4 0 0 with hw'
  have ho : w.ordered := word_ordered b 4 0 0
  have h4 : (0 : ℝ) < 4 := by norm_num
  -- one field with two readings
  have := N7_1F.isProb_word 4 w
  have := N7_1F.isProb_word 4 w'
  have g1 := N7_1F.gff_check 4 w ho
  have g2 : IsGFFWithBoundaryData (w.field 4) N7_1F.turn (w'.heights 4) w'.marks := by
    have h3 := N7_1F.gff_word 4 w'
    refine ⟨N7_1F.measurable_turn, fun u hu => ?_⟩
    have h5 := h3.2 u hu
    rw [← h] at h5
    exact ⟨fun φ => (h5.measurable φ).comp N7_1F.measurable_turn,
      gaussian_of_map N7_1F.measurable_turn h5.measurable h5.gaussian,
      fun φ => by
        rw [← h5.centered φ, integral_map N7_1F.measurable_turn.aemeasurable
          (h5.measurable φ).aestronglyMeasurable]
        rfl,
      fun φ ψ => by
        rw [← h5.covariance_eq φ ψ, covariance_map
          (h5.measurable φ).aestronglyMeasurable (h5.measurable ψ).aestronglyMeasurable
          N7_1F.measurable_turn.aemeasurable]
        rfl⟩
  have key : ∀ y : ℝ, y ≠ 0 → y ∉ w.check.marks → y ∉ w'.marks →
      w'.heights 4 y = -(w.heights 4 (-y⁻¹)) := by
    intro y hy h1 h2
    rw [← N7_1H.heights_check w ho 4 hy]
    exact data_unique g2 g1 (N37_3.mean_spec 4 w') (N37_3.mean_spec 4 w.check) h2 h1
  have hoff : ∀ y : ℝ, ∀ᶠ z in 𝓝[≠] y, z ∉ w.check.marks ∧ z ∉ w'.marks := by
    intro y
    have h1 : ∀ v : Word, ∀ᶠ z in 𝓝[≠] y, z ∉ v.marks := fun v => by
      have h2 : (v.marks \ {y})ᶜ ∈ 𝓝 y :=
        ((N5_2Fin.finite_marks v).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 rfl
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hzy hzm
      exact hz ⟨hzm, hzy⟩
    exact (h1 _).and (h1 _)
  have hne : ∀ y : ℝ, y ≠ 0 → ∀ᶠ z in 𝓝 y, z ≠ 0 := fun y hy => isOpen_ne.mem_nhds hy
  have hL : ∀ y : ℝ, y ≠ 0 → limL b'.value y = -(limL b.value (-y⁻¹)) := by
    intro y hy
    have h1 := heights_near_left h4 hb' 0 0 y
    have h2 := (tendsto_negInv_lt hy).eventually (heights_near_left h4 hb 0 0 (-y⁻¹))
    obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((h1.and h2).and
      (nhdsWithin_mono y (fun z (hz : z < y) => ne_of_lt hz) (hoff y))).and
        (nhdsWithin_le_nhds (hne y hy))).exists
    simp only [add_zero, zero_mul] at h1 h2
    rw [← h1, ← h2]
    exact key z h4 h3.1 h3.2
  have hR : ∀ y : ℝ, y ≠ 0 → limR b'.value y = -(limR b.value (-y⁻¹)) := by
    intro y hy
    have h1 := heights_near_right h4 hb' 0 0 y
    have h2 := (tendsto_negInv_gt hy).eventually (heights_near_right h4 hb 0 0 (-y⁻¹))
    obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((h1.and h2).and
      (nhdsWithin_mono y (fun z (hz : y < z) => ne_of_gt hz) (hoff y))).and
        (nhdsWithin_le_nhds (hne y hy))).exists
    simp only [add_zero, zero_mul] at h1 h2
    rw [← h1, ← h2]
    exact key z h4 h3.1 h3.2
  intro x hx
  have hx' : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx)
  have e : -(-x⁻¹)⁻¹ = x := by rw [inv_neg, inv_inv, neg_neg]
  have h1 := hL _ hx'
  have h2 := hR _ hx'
  rw [e] at h1 h2
  constructor
  · rw [word_marks hb, word_marks hb', add_zero, add_zero, h1, h2, neg_inj.ne]
    exact or_congr (iff_of_false hx hx') Iff.rfl
  · intro hm
    have hm' : -x⁻¹ ∉ w'.marks := by
      rw [word_marks hb', add_zero, h1, h2, neg_inj.ne]
      rw [word_marks hb, add_zero] at hm
      exact fun h => hm (h.imp (fun h => absurd h hx') id)
    rw [word_heights h4 hb 0 0 hm, word_heights h4 hb' 0 0 hm', add_zero, add_zero, zero_mul,
      add_zero, add_zero, h2, neg_neg]

/-- The marks of the reversed word. -/
theorem mem_marks_check (w : Word) {y : ℝ} (hy : y ≠ 0) :
    y ∈ w.check.marks ↔ -y⁻¹ ∈ w.marks := by
  constructor
  · intro h
    rw [N7_1H.mem_marks] at h ⊢
    refine Or.inr ?_
    have aux : ∀ l : Marks, ∀ t : ℝ, (∃ m ∈ (0, t) :: ((l.filter (fun m => m.1 ≠ 0)).reverse.map
        (fun m => (-(m.1)⁻¹, -m.2))), m.1 = y) → ∃ m ∈ l, m.1 = -y⁻¹ := by
      rintro l t ⟨m, hm, hmy⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd hmy.symm hy
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
        have h1 := (List.mem_filter.1 (List.mem_reverse.1 hm')).1
        refine ⟨m', h1, ?_⟩
        rw [← hmy]
        simp
    rcases h with h | h | h
    · exact absurd h hy
    · exact Or.inr (aux _ _ h)
    · exact Or.inl (aux _ _ h)
  · intro h
    by_contra hn
    exact (N7_1H.notMem_marks_check w hn).2 h

end IGBlueprint.Lib.ExtWangWuLevel
