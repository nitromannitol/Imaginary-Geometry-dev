import IGBlueprint.Lib.PrintedP5B9b
import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.N29_8PlaneGreen
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N25_2GffLaw
import Mathlib.Probability.ConditionalProbability

/-!
# Theorem 1.7 of Imaginary Geometry IV: the outer boundary clause for a split under the law on an event

`offOuter_of_splitMean_whole` asks that the field have the free field law under the law of the split. In the
assembly the split is under the law conditioned on an event `E`. Off `E` the window is taken empty and the field is
put on the record; then it is a split under the free field law itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedP5

open IGBlueprint

private theorem ae_on_of_ae_cond {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    (hE : MeasurableSet E) (hfin : P E ≠ ⊤) {p : Ω → Prop} (h : ∀ᵐ x ∂(ProbabilityTheory.cond P E), p x) :
    ∀ᵐ x ∂P, x ∈ E → p x :=
  (ae_restrict_iff' hE).1 ((Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hfin)).ae_le h)

/-- The events which agree on `E` with an event of `G`. -/
@[instance_reducible] private def agreeOn {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (E : Set Ω) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[mΩ] s ∧ ∃ t, MeasurableSet[G] t ∧ ∀ᵐ x ∂P, x ∈ E → (x ∈ s ↔ x ∈ t)
  measurableSet_empty := ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty Ω G, ae_of_all _ fun _ _ => Iff.rfl⟩
  measurableSet_compl s := fun ⟨hs, t, ht, h⟩ =>
    ⟨hs.compl, tᶜ, ht.compl, h.mono fun _ hx hE => not_congr (hx hE)⟩
  measurableSet_iUnion f hf := by
    choose hs t ht h using hf
    refine ⟨MeasurableSet.iUnion hs, ⋃ n, t n, MeasurableSet.iUnion ht, ?_⟩
    filter_upwards [ae_all_iff.2 h] with x hx hE
    simp only [mem_iUnion]
    exact exists_congr fun n => hx n hE

private theorem readSigma_agreeOn {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) : @readSigma Ω Ω mΩ (agreeOn G P E) P id = agreeOn G P E := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun s hs => ?_) fun s hs => ?_
  · obtain ⟨hsm, B, hB, hsB⟩ := hs
    obtain ⟨W, hW, rfl⟩ := hB
    obtain ⟨_, t, ht, hWt⟩ := hW
    refine ⟨hsm, t, ht, ?_⟩
    filter_upwards [hsB, hWt] with x a b hx
    exact a.trans (b hx)
  · exact MeasurableSpace.measurableSet_generateFrom ⟨hs.1, s, ⟨s, hs, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩

/-- **The outer clause on an event.** The field has the free field law under `P` and `M` splits it off the sets
`K` under the law conditioned on `E`. Then `M` has the outer data almost surely on `E`. -/
theorem offOuter_of_splitMean_cond {U : Window} {m : ℂ → ℝ} (hU : Greenian U) (hUt : U ≠ ⊤)
    (hm : Harmonic (points U) m) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h M : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m)) {X : Type} [MeasurableSpace X] {S : Ω → X}
    {A : Ω → Window} {E : Set Ω} (hE : MeasurableSet E)
    (hM : SplitMean (Background.proper U m) (ProbabilityTheory.cond P E) (readSigma P S) h A M) {K : Ω → Set ℂ}
    (hK : ∀ᵐ x ∂P, x ∈ E → points (A x) = points U \ K x) :
    ∀ᵐ x ∂P, x ∈ E → offOuter U m (K x) (M x) := by
  classical
  by_cases hE0 : P E = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with x hx h
    exact absurd h hx
  have hQ : IsProbabilityMeasure (ProbabilityTheory.cond P E) := cond_isProbabilityMeasure hE0
  have hc0 : (P E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P E)
  have hct : (P E)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hE0
  obtain ⟨hRA, hMm, hRM, hharm, hGG⟩ := hM
  obtain ⟨_, _, hGce⟩ := hGG
  obtain ⟨h₁, hh₁m, hae⟩ := hh.1
  have hMr : AEMeasurable M (P.restrict E) := hMm.mono_ac (Measure.absolutelyContinuous_smul hc0)
  have hAr : AEMeasurable A (P.restrict E) := hRA.1.mono_ac (Measure.absolutelyContinuous_smul hc0)
  let M' : Ω → Fld U := E.piecewise (hMr.mk M) h₁
  let A' : Ω → Window := E.piecewise (hAr.mk A) fun _ => ⊥
  have hM'm : Measurable M' := hMr.measurable_mk.piecewise hE hh₁m
  have hA'm : Measurable A' := hAr.measurable_mk.piecewise hE measurable_const
  have hMeq : ∀ᵐ x ∂P, x ∈ E → M' x = M x := by
    filter_upwards [(ae_restrict_iff' hE).1 hMr.ae_eq_mk] with x hx hxE
    rw [hx hxE]
    exact E.piecewise_eq_of_mem _ _ hxE
  have hAeq : ∀ᵐ x ∂P, x ∈ E → A' x = A x := by
    filter_upwards [(ae_restrict_iff' hE).1 hAr.ae_eq_mk] with x hx hxE
    rw [hx hxE]
    exact E.piecewise_eq_of_mem _ _ hxE
  have known : ∀ (Y : Type) [MeasurableSpace Y] (F F' : Ω → Y), Measurable F' →
      (∀ᵐ x ∂P, x ∈ E → F' x = F x) →
      (∀ B, MeasurableSet B → Known (ProbabilityTheory.cond P E) (readSigma P S) (F ⁻¹' B)) →
      ∀ B, MeasurableSet B → Known P (agreeOn (readSigma P S) P E) (F' ⁻¹' B) := by
    intro Y _ F F' hF' heq hk B hB
    obtain ⟨t, ht, htF⟩ := hk B hB
    refine ⟨F' ⁻¹' B, ⟨hF' hB, t, ht, ?_⟩, ae_of_all _ fun _ => Iff.rfl⟩
    filter_upwards [ae_on_of_ae_cond hE (measure_ne_top P E) htF, heq] with x a b hx
    show F' x ∈ B ↔ x ∈ t
    rw [b hx]
    exact a hx
  -- the split under the free field law
  have hM' : SplitMean (Background.proper U m) P (@readSigma Ω Ω mΩ (agreeOn (readSigma P S) P E) P id)
      h₁ A' M' := by
    rw [readSigma_agreeOn (readSigma P S) P E]
    refine ⟨⟨hA'm.aemeasurable, known _ A A' hA'm hAeq hRA.2⟩, hM'm.aemeasurable,
      ⟨hM'm.aemeasurable, known _ M M' hM'm hMeq hRM.2⟩, ?_, ?_⟩
    · filter_upwards [ae_on_of_ae_cond hE (measure_ne_top P E) hharm, hMeq, hAeq] with x a b c
      by_cases hx : x ∈ E
      · rw [b hx, c hx]
        exact a hx
      · have e : A' x = ⊥ := E.piecewise_eq_of_notMem _ _ hx
        refine ⟨0, fun z hz => ?_, fun φ hφ => ?_⟩
        · rw [e] at hz
          exact hz.elim
        · have h0 : φ = 0 := TestFunction.ext fun z => image_eq_zero_of_notMem_tsupport fun hz => by
            have := hφ hz
            rw [e] at this
            exact this.elim
          subst h0
          simp
          try exact map_zero (M' x)
    · refine ⟨aemeasurable_const, fun B hB => ⟨(fun _ : Ω => (0 : Fld U)) ⁻¹' B,
        ⟨measurable_const hB, _, @measurable_const (Fld U) Ω _ (readSigma P S) 0 B hB,
          ae_of_all _ fun _ _ => Iff.rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩, fun φ => ?_⟩
      have hGle : readSigma P S ≤ mΩ := MeasurableSpace.generateFrom_le fun s hs => hs.1
      have hle : agreeOn (readSigma P S) P E ≤ mΩ := fun s hs => hs.1
      let f : Ω → ℂ := fun x => cis ((h₁ x - M' x) φ)
      have hsub : Measurable fun x => (h₁ x - M' x) φ :=
        ((LQGMetric.measurable_distOn_apply φ).comp hh₁m).sub ((LQGMetric.measurable_distOn_apply φ).comp hM'm)
      have hfm : Measurable f :=
        Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp hsub).mul_const Complex.I)
      have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x => le_of_eq (Complex.norm_exp_ofReal_mul_I _)
      have hfP : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hf1)
      have hfQ : Integrable f (ProbabilityTheory.cond P E) :=
        Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hf1)
      let g₀ : Ω → ℂ := condExp (readSigma P S) (ProbabilityTheory.cond P E) f
      let g : Ω → ℂ := E.piecewise g₀ fun _ => 1
      have hg₀m : StronglyMeasurable[readSigma P S] g₀ := stronglyMeasurable_condExp
      have hgm : StronglyMeasurable[agreeOn (readSigma P S) P E] g := by
        refine (show @Measurable Ω ℂ (agreeOn (readSigma P S) P E) _ g from fun B hB => ?_).stronglyMeasurable
        refine ⟨((hg₀m.mono hGle).measurable.piecewise hE measurable_const) hB, g₀ ⁻¹' B,
          hg₀m.measurable hB, ae_of_all _ fun x hx => ?_⟩
        show g x ∈ B ↔ g₀ x ∈ B
        rw [show g x = g₀ x from E.piecewise_eq_of_mem _ _ hx]
      have hgP : Integrable g P :=
        Integrable.piecewise hE ((integrable_smul_measure hc0 hct).1 integrable_condExp)
          (integrable_const (1 : ℂ)).integrableOn
      have key : g =ᵐ[P] condExp (agreeOn (readSigma P S) P E) P f := by
        refine ae_eq_condExp_of_forall_setIntegral_eq hle hfP (fun s _ _ => hgP.integrableOn)
          (fun s hs _ => ?_) hgm.aestronglyMeasurable
        obtain ⟨hsm, t, ht, hst⟩ := hs
        rw [← integral_inter_add_diff hE hgP.integrableOn, ← integral_inter_add_diff hE hfP.integrableOn]
        congr 1
        · have e : (s ∩ E : Set Ω) =ᵐ[P] (t ∩ E : Set Ω) := by
            filter_upwards [hst] with x hx
            exact propext ⟨fun h => ⟨(hx h.2).1 h.1, h.2⟩, fun h => ⟨(hx h.2).2 h.1, h.2⟩⟩
          rw [setIntegral_congr_set e, setIntegral_congr_set e]
          have htm : MeasurableSet t := hGle t ht
          have h1 : ∫ x in t, g₀ x ∂(ProbabilityTheory.cond P E) = ∫ x in t, f x ∂(ProbabilityTheory.cond P E) :=
            setIntegral_condExp hGle hfQ ht
          have h2 : ∀ F : Ω → ℂ, ∫ x in t, F x ∂(ProbabilityTheory.cond P E)
              = ((P E)⁻¹).toReal • ∫ x in t ∩ E, F x ∂P := fun F => by
            show ∫ x, F x ∂(((P E)⁻¹ • P.restrict E).restrict t) = _
            rw [Measure.restrict_smul, Measure.restrict_restrict htm, integral_smul_measure]
          rw [h2, h2] at h1
          have eg : ∫ x in t ∩ E, g x ∂P = ∫ x in t ∩ E, g₀ x ∂P :=
            setIntegral_congr_fun (htm.inter hE) fun x hx => E.piecewise_eq_of_mem _ _ hx.2
          rw [eg]
          exact (smul_right_inj (ENNReal.toReal_ne_zero.2 ⟨hc0, hct⟩)).1 h1
        · refine setIntegral_congr_fun (hsm.diff hE) fun x hx => ?_
          have e1 : g x = 1 := E.piecewise_eq_of_notMem _ _ hx.2
          have e2 : M' x = h₁ x := E.piecewise_eq_of_notMem _ _ hx.2
          show g x = cis ((h₁ x - M' x) φ)
          rw [e1, e2, sub_self]
          show (1 : ℂ) = cis 0
          simp [cis]
      refine key.symm.trans ?_
      have hff : f =ᵐ[ProbabilityTheory.cond P E] fun x => cis ((h x - M x) φ) := by
        have a1 : h =ᵐ[ProbabilityTheory.cond P E] h₁ := (cond_absolutelyContinuous).ae_eq hae
        have a2 : M =ᵐ[ProbabilityTheory.cond P E] hMr.mk M := Measure.ae_smul_measure hMr.ae_eq_mk _
        filter_upwards [a1, a2, ae_cond_mem hE] with x b1 b2 b3
        show cis ((h₁ x - M' x) φ) = cis ((h x - M x) φ)
        rw [b1, b2, show M' x = hMr.mk M x from E.piecewise_eq_of_mem _ _ b3]
      have hg₀ := ae_on_of_ae_cond hE (measure_ne_top P E) ((condExp_congr_ae hff).trans (hGce φ))
      filter_upwards [hg₀, hAeq] with x a b
      by_cases hx : x ∈ E
      · rw [show g x = g₀ x from E.piecewise_eq_of_mem _ _ hx]
        show g₀ x = charGaussian 0 (greenCov (points (A' x)) φ φ)
        rw [b hx]
        exact a hx
      · rw [show g x = 1 from E.piecewise_eq_of_notMem _ _ hx]
        have e : points (A' x) = ∅ := by
          rw [show A' x = ⊥ from E.piecewise_eq_of_notMem _ _ hx]
          rfl
        show (1 : ℂ) = charGaussian 0 (greenCov (points (A' x)) φ φ)
        rw [e, IGBlueprint.Lib.N29_8Plane.greenCov_empty]
        simp [charGaussian]
  let K' : Ω → Set ℂ := fun x => if x ∈ E then K x else points U
  have hK' : ∀ᵐ x ∂P, points (A' x) = points U \ K' x := by
    filter_upwards [hK, hAeq] with x a b
    by_cases hx : x ∈ E
    · rw [b hx, a hx]
      simp [K', hx]
    · rw [show A' x = ⊥ from E.piecewise_eq_of_notMem _ _ hx]
      simp only [K', if_neg hx, Set.sdiff_self]
      rfl
  have hh' : HasLawOn P h₁ (gffLaw U m) := ⟨hh₁m.aemeasurable, (Measure.map_congr hae.symm).trans hh.2⟩
  have res := @offOuter_of_splitMean_whole U m hU hUt hm Ω mΩ P _ h₁ M' hh' Ω (agreeOn (readSigma P S) P E) id
    A' hM' K' hK'
  filter_upwards [res, hMeq] with x a b hx
  have e : K' x = K x := if_pos hx
  rw [e, b hx] at a
  exact a

/-- **The form of the assembly**, proper domain and plane together: the field is the identity on the space of the
field. -/
theorem offOuter_of_splitStopped {b : Background} {p : Seed} (hb : offCoreFits b p) [IsFiniteMeasure b.law]
    {X : Type} [MeasurableSpace X] {S : Fld b.U → X} {A : Fld b.U → Window} {M : Fld b.U → Fld b.U}
    {E : Set (Fld b.U)} (hE : MeasurableSet E)
    (hM : SplitMean b (ProbabilityTheory.cond b.law E) (readSigma b.law S) id A M) {K : Fld b.U → Set ℂ}
    (hK : ∀ᵐ f ∂b.law, f ∈ E → points (A f) = points b.U \ K f) :
    ∀ᵐ f ∂b.law, f ∈ E → offOuter b.U b.m (K f) (M f) := by
  by_cases hU : b.U = ⊤
  · filter_upwards [ae_on_of_ae_cond hE (measure_ne_top _ _) hM.2.2.2.1, hK] with f h1 h2 hf
    refine ⟨?_, fun h => absurd hU h⟩
    rw [← h2 hf]
    exact h1 hf
  have hv : b.valid := by
    rcases hb with h | h
    · exact h.1.1
    · exact absurd (by rw [h]; rfl : b.U = ⊤) hU
  rcases hv with ⟨hG, _, hm, hg⟩ | ⟨h, _⟩
  swap
  · exact absurd h hU
  have hlaw : b.law = gffLaw b.U b.m := if_neg hU
  have hml : LocallyIntegrableOn b.m (points b.U) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt)
      b.U.isOpen.measurableSet
  haveI : IsProbabilityMeasure b.law := hlaw ▸ (IGBlueprint.Lib.N25_2.gff_gffLaw hG.2 hml).1
  have hM' : SplitMean (Background.proper b.U b.m) (ProbabilityTheory.cond b.law E) (readSigma b.law S) id A M := by
    cases b
    cases hg
    exact hM
  exact offOuter_of_splitMean_cond hG hU hm (h := id)
    (⟨aemeasurable_id, Measure.map_id.trans hlaw⟩ : HasLawOn b.law id (gffLaw b.U b.m)) hE hM' hK

end IGBlueprint.PrintedP5
