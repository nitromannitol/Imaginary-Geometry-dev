import IGBlueprint.Lib.N27_1FinTra

/-!
# Node 25.6, landing: almost every sample of a comparable field has a companion chord

`companion`: two samples are read by maps into one standard Borel space, and the law of the first reading is absolutely
continuous with respect to the law of the second one. Then almost every point of the first sample has a companion with the
same reading in a given set of full measure. `companion_chord`: the case of the segments of a chord in nested caps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N25_6Land

open IGBlueprint

theorem companion {Ω₁ Ω₂ Y : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    [Nonempty Ω₂] [MeasurableSpace Y] [StandardBorelSpace Y] {κ : Measure Ω₁} {μ : Measure Ω₂}
    [IsProbabilityMeasure μ] {S₁ : Ω₁ → Y} {S₂ : Ω₂ → Y} (h₁ : AEMeasurable S₁ κ) (h₂ : AEMeasurable S₂ μ)
    (hac : κ.map S₁ ≪ μ.map S₂) {Z : Set Ω₂} (hZ : ∀ᵐ c ∂μ, c ∈ Z) :
    ∀ᵐ x ∂κ, ∃ c ∈ Z, S₂ c = S₁ x := by
  set R := h₂.mk S₂ with hR
  have hRm : Measurable R := h₂.measurable_mk
  -- a Borel set of full measure on which the reading is Borel
  set N := toMeasurable μ {c | ¬ (c ∈ Z ∧ S₂ c = R c)} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (hZ.and h₂.ae_eq_mk)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hgoodN : ∀ c ∉ N, c ∈ Z ∧ S₂ c = R c := fun c hc => by
    by_contra h; exact hc (subset_toMeasurable _ _ h)
  set ν := μ.map R with hν
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 inferInstance
  let κ' : Kernel Y Ω₂ := condDistrib id R μ
  have hdis : ν ⊗ₘ κ' = μ.map fun c => (R c, c) :=
    compProd_map_condDistrib (X := R) (Y := (id : Ω₂ → Ω₂)) (μ := μ) hRm.aemeasurable aemeasurable_id
  have hRi : Measurable fun c : Ω₂ => (R c, c) := hRm.prodMk measurable_id
  set A : Set (Y × Ω₂) := {q | R q.2 = q.1} ∩ Prod.snd ⁻¹' Nᶜ with hA
  have hAm : MeasurableSet A :=
    (measurableSet_eq_fun (hRm.comp measurable_snd) measurable_fst).inter (measurable_snd hNm.compl)
  have h1 : (ν ⊗ₘ κ') Aᶜ = 0 := by
    rw [hdis, Measure.map_apply hRi hAm.compl]
    refine measure_mono_null (fun c hc => ?_) hN0
    by_contra h
    exact hc ⟨rfl, h⟩
  rw [Measure.compProd_apply hAm.compl] at h1
  have h2 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hAm.compl)).1 h1
  have h3 : ∀ᵐ y ∂ν, ∃ c, c ∉ N ∧ R c = y := by
    filter_upwards [h2] with y hy
    have h4 : κ' y (Prod.mk y ⁻¹' Aᶜ) = 0 := hy
    have h5 : κ' y (Prod.mk y ⁻¹' A) ≠ 0 := fun h6 => by
      have h7 := measure_union_le (μ := κ' y) (Prod.mk y ⁻¹' A) (Prod.mk y ⁻¹' Aᶜ)
      rw [h4, h6, ← preimage_union, union_compl_self, preimage_univ, measure_univ] at h7
      simp at h7
    obtain ⟨c, hc⟩ := nonempty_of_measure_ne_zero h5
    exact ⟨c, hc.2, hc.1⟩
  have hνe : ν = μ.map S₂ := Measure.map_congr h₂.ae_eq_mk.symm
  rw [hνe] at h3
  filter_upwards [ae_of_ae_map h₁ (hac.ae_le h3)] with x hx
  obtain ⟨c, hc, he⟩ := hx
  obtain ⟨h7, h8⟩ := hgoodN c hc
  exact ⟨c, h7, h8.trans he⟩

theorem companion_chord {k : ℝ} (hk : 0 < k) {B : Launch} {N : ℕ → Nest} {Ob : Window} (hOb : Ob ≤ hWin)
    (hN : ∀ n, (N n).valid) (hB : ∀ n, B.valid (N n))
    (hmid : ∀ n, MapsTo (localCoord B.embed) (points (N n).middle.inside) (points Ob))
    {Ω₁ : Type} [MeasurableSpace Ω₁] {κ : Measure Ω₁} {X : Ω₁ → Fld Ob} (hX : AEMeasurable X κ)
    {E : ℕ → Ω₁ → Curve}
    (hE : ∀ n, ∃ G, Measurable G ∧ (∀ᵐ x ∂κ, E n x =
      G (coordField (N n).middle.inside (localCoord B.embed) B.arg (chi k) (X x))) ∧
      B.agreement (N n) k G)
    (hac : κ.map X ≪ ((B.word.field k).map (restrictField Ob)))
    {Z : Set Curve} (hZ : ∀ᵐ c ∂chordal k B.word, c ∈ Z) :
    ∀ᵐ x ∂κ, ∃ c ∈ Z, ∀ n, B.segment (N n) c = E n x := by
  have hord : B.word.ordered := (hB 0).1.1
  have hP := N4_1.isProbabilityMeasure_paired hk hord
  have hsf : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hso : StandardBorelSpace (Fld Ob) := LQGMetric.standardBorelSpace_distOn Ob
  have hfst := N15_6.paired_fst hk hord
  have hsnd : (paired k B.word).map Prod.snd = B.word.field k := N4_1.paired_snd' hk hord
  have hne : Nonempty (Curve × HField) := nonempty_of_isProbabilityMeasure (paired k B.word)
  choose G hG hGE hGB using hE
  have hin : ∀ n, points (N n).middle.inside ⊆ points (N n).outer.inside := fun n =>
    N4_1.middle_subset_outer (hN n)
  have hd : ∀ n, DifferentiableOn ℂ (localCoord B.embed) (points (N n).middle.inside) := fun n =>
    (hB n).2.2.2.2.2.2.1.mono (hin n)
  have hi : ∀ n, InjOn (localCoord B.embed) (points (N n).middle.inside) := fun n =>
    (N4_1.injOn_localCoord (hB n)).mono (hin n)
  have ha : ∀ n, ContinuousOn B.arg (points (N n).middle.inside) := fun n =>
    (hB n).2.2.2.2.2.2.2.1.1.mono (hin n)
  let Ψ : Fld Ob → ℕ → Curve := fun ξ n =>
    G n (coordField (N n).middle.inside (localCoord B.embed) B.arg (chi k) ξ)
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun n => (hG n).comp
    (N25_6Fin.measurable_pull (hd n) (hi n) (hmid n) (continuousOn_const.mul (ha n)))
  have hS₂ : (fun q : Curve × HField => fun n => B.segment (N n) q.1) =ᵐ[paired k B.word]
      fun q => Ψ (restrictField Ob q.2) := by
    have h1 := ae_all_iff.2 fun n => (hGB n).1
    filter_upwards [h1] with q hq
    funext n
    show _ = G n (coordField _ _ _ _ (restrictField Ob q.2))
    rw [N14_1.coordField_restrict_ambient hOb (chi k) (hd n) (hi n) (hmid n) (ha n) q.2]
    exact (hq n).symm
  have hS₁ : (fun x => fun n => E n x) =ᵐ[κ] fun x => Ψ (X x) := by
    filter_upwards [ae_all_iff.2 hGE] with x hx
    funext n; exact hx n
  have hr := N2_3R.measurable_restrictField hOb
  have hm₂ : AEMeasurable (fun q : Curve × HField => fun n => B.segment (N n) q.1) (paired k B.word) :=
    ⟨_, hΨ.comp (hr.comp measurable_snd), hS₂⟩
  have hm₁ : AEMeasurable (fun x => fun n => E n x) κ := (hΨ.comp_aemeasurable hX).congr hS₁.symm
  have hac' : (κ.map fun x => fun n => E n x) ≪
      (paired k B.word).map (fun q : Curve × HField => fun n => B.segment (N n) q.1) := by
    rw [Measure.map_congr hS₂, Measure.map_congr hS₁]
    have e1 : (paired k B.word).map (fun q : Curve × HField => Ψ (restrictField Ob q.2)) =
        ((B.word.field k).map (restrictField Ob)).map Ψ := by
      rw [← hsnd, Measure.map_map hr measurable_snd, Measure.map_map hΨ (hr.comp measurable_snd)]
      rfl
    have e2 : κ.map (fun x => Ψ (X x)) = (κ.map X).map Ψ :=
      (AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hX).symm
    rw [e1, e2]
    exact hac.map hΨ
  have hZ' : ∀ᵐ q ∂paired k B.word, q ∈ Prod.fst ⁻¹' Z := by
    rw [← hfst] at hZ
    exact ae_of_ae_map measurable_fst.aemeasurable hZ
  filter_upwards [companion hm₁ hm₂ hac' hZ'] with x hx
  obtain ⟨q, hq, he⟩ := hx
  exact ⟨q.1, hq, fun n => congrFun he n⟩

end IGBlueprint.Lib.N25_6Land
