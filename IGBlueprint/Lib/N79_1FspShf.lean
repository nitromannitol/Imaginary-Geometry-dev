import IGBlueprint.Lib.N79_1FspKno
import IGBlueprint.Lib.N28_2P3MeaInv
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.S30Observation

/-!
# Node 79.1, `PlaneStep`: a shift by a known integer

`green_shift`: the conditional law of a field with the mean `M` gives the one of the field shifted by a number which is known, with the shifted mean. `known_int`: an integer which is
determined by the data is, off a null set, measurable for the σ-algebra read from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

variable {Ω H C : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace C] [StandardBorelSpace C] {P : Measure Ω} [IsFiniteMeasure P]

theorem known_int (hP : StdAe P) {G : Ω → H} (hG : AEMeasurable G P) {c : H → C} (hc : Measurable c) {E : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E) {m : Ω → ℤ}
    (hm : AEMeasurable m P) (h : ∀ x ∈ E, ∀ y ∈ E, c (G x) = c (G y) → m x = m y) :
    ∃ m' : Ω → ℤ, Measurable[readSigma P G] m' ∧ m =ᵐ[P] m' := by
  refine ⟨hm.mk m, @measurable_to_countable' ℤ Ω _ _ (readSigma P G) _ fun n => ?_, hm.ae_eq_mk⟩
  refine mem_readSigma.2 ⟨hm.measurable_mk (measurableSet_singleton n), known_iff.1 ?_⟩
  refine known_det hP hG hc (E := E ∩ {x | m x = hm.mk m x}) (hE.and hm.ae_eq_mk) (hm.measurable_mk (measurableSet_singleton n)).nullMeasurableSet ?_
  intro x hx y hy he hxn
  have hxn : hm.mk m x = n := hxn
  show hm.mk m y = n
  rw [← show m y = _ from hy.2, ← h x hx.1 y hy.1 he, show m x = _ from hx.2, hxn]

theorem green_shift {U : Window} (h𝒢 : 𝒢 ≤ mΩ) {h M : Ω → Fld U} (hh : AEMeasurable h P) {A : Ω → Set ℂ} (g : GreenGiven P 𝒢 h M A)
    {κ κ' : Ω → ℝ} (hκ : Measurable[𝒢] κ') (he : κ =ᵐ[P] κ') : GreenGiven P 𝒢 (fun x => shift (h x) (κ x)) (fun x => shift (M x) (κ x)) A := by
  obtain ⟨g1, g2, g3⟩ := g
  have hs : Measurable fun q : Fld U × ℝ => shift q.1 q.2 := N28_2P3.measurable_shift_joint measurable_fst measurable_snd
  have hκm : Measurable κ' := hκ.mono h𝒢 le_rfl
  refine ⟨(hs.comp_aemeasurable (g1.prodMk hκm.aemeasurable)).congr ?_, fun B hB => ?_, fun φ => ?_⟩
  · filter_upwards [he] with x hx
    show shift (M x) (κ' x) = _
    rw [hx]
  · -- the pair of the mean and the number is known
    have hpair : ∀ S : Set (Fld U × ℝ), MeasurableSet S → Known P 𝒢 {x | (M x, κ' x) ∈ S} := by
      intro S hS
      induction S, hS using MeasurableSpace.induction_on_inter (generateFrom_prod.symm) isPiSystem_prod with
      | empty => exact ⟨∅, @MeasurableSet.empty _ 𝒢, ae_of_all _ fun x => Iff.rfl⟩
      | basic S hS =>
        obtain ⟨S₁, h1, S₂, h2, rfl⟩ := hS
        obtain ⟨B', hB', hb⟩ := g2 S₁ h1
        exact ⟨B' ∩ κ' ⁻¹' S₂, @MeasurableSet.inter _ 𝒢 _ _ hB' (hκ h2), hb.mono fun x hx => and_congr hx Iff.rfl⟩
      | compl S _ ih =>
        obtain ⟨B', hB', hb⟩ := ih
        exact ⟨B'ᶜ, @MeasurableSet.compl _ _ 𝒢 hB', hb.mono fun x hx => not_congr hx⟩
      | iUnion f _ _ ih =>
        choose B' hB' hb using ih
        refine ⟨⋃ i, B' i, @MeasurableSet.iUnion _ _ 𝒢 _ _ hB', (ae_all_iff.2 hb).mono fun x hx => ?_⟩
        simp only [mem_ofPred_eq, mem_iUnion]
        exact exists_congr hx
    obtain ⟨B', hB', hb⟩ := hpair _ (hs hB)
    refine ⟨B', hB', ?_⟩
    filter_upwards [hb, he] with x h1 h2
    show shift (M x) (κ x) ∈ B ↔ _
    rw [h2]; exact h1
  · set I : ℝ := mass φ
    have e1 : (fun x => cis (shift (h x) (κ x) φ)) =ᵐ[P] fun x => cis (κ' x * I) * cis (h x φ) := by
      filter_upwards [he] with x hx
      rw [N25_2Pin.shift_apply, hx]
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcis : Measurable fun x : ℝ => cis x := by unfold cis; fun_prop
    have hn : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I x
    have m1 : StronglyMeasurable[𝒢] fun x => cis (κ' x * I) := (hcis.comp (hκ.mul_const I)).stronglyMeasurable
    have m2 : Integrable (fun x => cis (h x φ)) P := by
      refine Integrable.of_bound (C := 1) (hcis.comp_aemeasurable ((N25_2.measurable_fld_iff.1 measurable_id φ).comp_aemeasurable hh)).aestronglyMeasurable (ae_of_all _ fun x => (hn _).le)
    have e2 := condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℂ) h𝒢 m1 m2 1 (ae_of_all _ fun x => (hn _).le)
    refine (condExp_congr_ae e1).trans (e2.trans ?_)
    filter_upwards [g3 φ, he] with x h1 h2
    show cis (κ' x * I) * _ = _
    rw [h1, N25_2Pin.shift_apply, h2]
    unfold charGaussian cis
    rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- The value of a shifted harmonic field. -/
theorem hvalue_shift {U : Window} {M : Fld U} {A : Set ℂ} (hA : IsOpen A) (hAU : A ⊆ points U) (hM : HarmonicDist M A) (c : ℝ) :
    HarmonicDist (shift M c) A ∧ ∀ z ∈ A, hvalue (shift M c) z = hvalue M z + c := by
  obtain ⟨g, hg, hr⟩ := hM
  have hg' : Harmonic A fun z => g z + c := hg.add fun z _ => InnerProductSpace.harmonicAt_const c
  have hr' : Represents (shift M c) A fun z => g z + c := fun φ hφ => by
    have hi : Integrable fun z => g z * φ z := by
      have hc : ContinuousOn g A := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
      have := (hc.mono (subset_refl A)).mul φ.contDiff.continuous.continuousOn
      have hsupp : HasCompactSupport fun z => g z * φ z := φ.hasCompactSupport.mul_left
      refine (continuous_iff_continuousAt.2 fun z => ?_).integrable_of_hasCompactSupport hsupp
      by_cases hz : z ∈ tsupport φ
      · exact this.continuousAt (hA.mem_nhds (hφ hz))
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    have h2 : Integrable fun z => c * φ z := (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    rw [N25_2Pin.shift_apply, hr φ hφ]
    show _ + c * ∫ z, φ z = _
    rw [← integral_const_mul, ← integral_add hi h2]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  refine ⟨⟨_, hg', hr'⟩, fun z hz => ?_⟩
  rw [N26_2.hvalue_eq hA hAU hg' hr' hz, N26_2.hvalue_eq hA hAU hg hr hz]

end IGBlueprint.Lib.N79_1Fsp
