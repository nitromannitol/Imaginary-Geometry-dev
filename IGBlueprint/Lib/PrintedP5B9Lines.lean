import IGBlueprint.Lib.PrintedP5B9Defs
import IGBlueprint.Lib.PrintedP5B9bCond
import IGBlueprint.Lib.PrintedP5Carry
import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.PrintedP5Means
import IGBlueprint.Lib.PrintedP5P8dCommon
import IGBlueprint.Lib.PrintedP5SizeCut
import IGBlueprint.Lib.PrintedP5HeightRead
import IGBlueprint.Lib.PrintedP5HeightMean
import IGBlueprint.Lib.PrintedP5Near
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.PrintedP5CanonArc
import IGBlueprint.Lib.PrintedP5ArcRead
import IGBlueprint.Lib.PrintedP5CommonArc
import IGBlueprint.Lib.PrintedP5B8Steps
import IGBlueprint.Lib.PrintedP5B8Var
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N30_2FinReflect
import IGBlueprint.Lib.N4_1CorrA

/-!
# Line 2 whole and line 1 at a stopping time: the outer data and the values on the lines

A mean which splits the field off line 2 and off line 1 up to the size `T`, on the event `q ≤ T`, has the outer
data there, and it has the flow line values on line 1 up to the size `T` and on all of line 2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt)

namespace PrintedP5B9Lines

private theorem ae_on_of_cond {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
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

private theorem pin_measurable {b : Background} {p : Seed} (hb : offCoreFits b p) (hk : flowing p.q) :
    Measurable (b.gauge.pin : Fld b.U → Fld b.U) := by
  by_cases hne : (points b.U).Nonempty
  · by_cases htop : b.U = ⊤
    · obtain ⟨r, hr, hg⟩ := plane_of_core hb hk htop
      rw [hg]
      exact Lib.N25_2Pin.measurable_pin_turns hne hr
    · have hg : b.gauge = .absolute := by
        rcases valid_of_core hb hk with h | h
        · exact h.2.2.2
        · exact absurd h.1 htop
      rw [hg]
      exact measurable_id
  · have : Subsingleton (Fld b.U) := by
      refine ⟨fun x y => Lib.N25_2Pin.fld_ext fun φ => ?_⟩
      have h0 : φ = 0 := by
        refine DFunLike.ext _ _ fun z => ?_
        exact image_eq_zero_of_notMem_tsupport fun hz => hne ⟨z, φ.tsupport_subset hz⟩
      rw [h0, map_zero, map_zero]
    intro s _
    exact Set.Subsingleton.measurableSet fun x _ y _ => Subsingleton.elim x y

/-- A split of the field under the law on `E₀`, with the record `D`, is a split under the free field law on every
event `E` inside `E₀` which is read from the record: off `E` the window is empty and the field is put on the
record. -/
private theorem split_on {b : Background} {p : Seed} (hb : offCoreFits b p) (hk : flowing p.q)
    [IsProbabilityMeasure b.law] {X : Type} [MeasurableSpace X] {D : Fld b.U → X} {A : Fld b.U → Window}
    {M : Fld b.U → Fld b.U} {E E₀ : Set (Fld b.U)} (hE : MeasurableSet E) (hE₀ : MeasurableSet E₀)
    (hEE : E ⊆ E₀) (hEk : Known b.law (observed D) E) (h0 : b.law E₀ ≠ 0)
    (hM : SplitMean b (ProbabilityTheory.cond b.law E₀) (readSigma b.law D) id A M) :
    ∃ (A' : Fld b.U → Window) (M' : Fld b.U → Fld b.U),
      (∀ᵐ f ∂b.law, f ∈ E → A' f = A f ∧ M' f = M f) ∧ (∀ f, f ∉ E → A' f = ⊥) ∧
      SplitMean b b.law (agreeOn (readSigma b.law D) b.law E) id A' M' := by
  classical
  have hQ : IsProbabilityMeasure (ProbabilityTheory.cond b.law E₀) := cond_isProbabilityMeasure h0
  have hc0 : (b.law E₀)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ E₀)
  have hct : (b.law E₀)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  obtain ⟨hRA, hMm, hRM, hharm, hGG⟩ := hM
  obtain ⟨_, _, hGce⟩ := hGG
  have hMr : AEMeasurable M (b.law.restrict E₀) := hMm.mono_ac (Measure.absolutelyContinuous_smul hc0)
  have hAr : AEMeasurable A (b.law.restrict E₀) := hRA.1.mono_ac (Measure.absolutelyContinuous_smul hc0)
  let M' : Fld b.U → Fld b.U := E.piecewise (hMr.mk M) id
  let A' : Fld b.U → Window := E.piecewise (hAr.mk A) fun _ => ⊥
  have hM'm : Measurable M' := hMr.measurable_mk.piecewise hE measurable_id
  have hA'm : Measurable A' := hAr.measurable_mk.piecewise hE measurable_const
  have hMeq : ∀ᵐ f ∂b.law, f ∈ E → M' f = M f := by
    filter_upwards [(ae_restrict_iff' hE₀).1 hMr.ae_eq_mk] with f hf hfE
    rw [hf (hEE hfE)]
    exact E.piecewise_eq_of_mem _ _ hfE
  have hAeq : ∀ᵐ f ∂b.law, f ∈ E → A' f = A f := by
    filter_upwards [(ae_restrict_iff' hE₀).1 hAr.ae_eq_mk] with f hf hfE
    rw [hf (hEE hfE)]
    exact E.piecewise_eq_of_mem _ _ hfE
  have hGle : readSigma b.law D ≤ (inferInstance : MeasurableSpace (Fld b.U)) :=
    MeasurableSpace.generateFrom_le fun s hs => hs.1
  have hle : agreeOn (readSigma b.law D) b.law E ≤ (inferInstance : MeasurableSpace (Fld b.U)) :=
    fun s hs => hs.1
  have hEG : MeasurableSet[readSigma b.law D] E := MeasurableSpace.measurableSet_generateFrom ⟨hE, hEk⟩
  have known : ∀ (Y : Type) [MeasurableSpace Y] (F F' : Fld b.U → Y), Measurable F' →
      (∀ᵐ f ∂b.law, f ∈ E → F' f = F f) →
      (∀ B, MeasurableSet B → Known (ProbabilityTheory.cond b.law E₀) (readSigma b.law D) (F ⁻¹' B)) →
      ∀ B, MeasurableSet B → Known b.law (agreeOn (readSigma b.law D) b.law E) (F' ⁻¹' B) := by
    intro Y _ F F' hF' heq hkn B hB
    obtain ⟨t, ht, htF⟩ := hkn B hB
    refine ⟨F' ⁻¹' B, ⟨hF' hB, t, ht, ?_⟩, ae_of_all _ fun _ => Iff.rfl⟩
    filter_upwards [ae_on_of_cond hE₀ (measure_ne_top _ E₀) htF, heq] with f a c hf
    show F' f ∈ B ↔ f ∈ t
    rw [c hf]
    exact a (hEE hf)
  have hpin := pin_measurable hb hk
  refine ⟨A', M', ?_, fun f hf => E.piecewise_eq_of_notMem _ _ hf, ?_⟩
  · filter_upwards [hAeq, hMeq] with f a c hf
    exact ⟨a hf, c hf⟩
  refine ⟨⟨hA'm.aemeasurable, known _ A A' hA'm hAeq hRA.2⟩, hM'm.aemeasurable,
    ⟨(hpin.comp hM'm).aemeasurable, known _ (b.gauge.pin ∘ M) (b.gauge.pin ∘ M') (hpin.comp hM'm)
      (hMeq.mono fun f h hf => congrArg b.gauge.pin (h hf)) hRM.2⟩, ?_, ?_⟩
  · filter_upwards [ae_on_of_cond hE₀ (measure_ne_top _ E₀) hharm, hMeq, hAeq] with f a c d
    by_cases hf : f ∈ E
    · rw [c hf, d hf]
      exact a (hEE hf)
    · have e : A' f = ⊥ := E.piecewise_eq_of_notMem _ _ hf
      refine ⟨0, fun z hz => ?_, fun φ hφ => ?_⟩
      · rw [e] at hz
        exact hz.elim
      · have h1 : φ = 0 := TestFunction.ext fun z => image_eq_zero_of_notMem_tsupport fun hz => by
          have := hφ hz
          rw [e] at this
          exact this.elim
        subst h1
        simp
        try exact map_zero (M' f)
  · refine ⟨aemeasurable_const, fun B hB => ⟨(fun _ : Fld b.U => (0 : Fld b.U)) ⁻¹' B,
      ⟨measurable_const hB, _, @measurable_const (Fld b.U) (Fld b.U) _ (readSigma b.law D) 0 B hB,
        ae_of_all _ fun _ _ => Iff.rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩, fun φ => ?_⟩
    let g : Fld b.U → ℂ := fun f => cis ((id f - M' f) φ)
    have hsub : Measurable fun f : Fld b.U => (id f - M' f) φ :=
      ((LQGMetric.measurable_distOn_apply φ).comp measurable_id).sub
        ((LQGMetric.measurable_distOn_apply φ).comp hM'm)
    have hgm : Measurable g :=
      Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp hsub).mul_const Complex.I)
    have hg1 : ∀ f, ‖g f‖ ≤ 1 := fun f => le_of_eq (Complex.norm_exp_ofReal_mul_I _)
    have hgP : Integrable g b.law := Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ hg1)
    have hgQ : Integrable g (ProbabilityTheory.cond b.law E₀) :=
      Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ hg1)
    let k₀ : Fld b.U → ℂ := condExp (readSigma b.law D) (ProbabilityTheory.cond b.law E₀) g
    let k : Fld b.U → ℂ := E.piecewise k₀ fun _ => 1
    have hk₀m : StronglyMeasurable[readSigma b.law D] k₀ := stronglyMeasurable_condExp
    have hkm : StronglyMeasurable[agreeOn (readSigma b.law D) b.law E] k := by
      refine (show @Measurable (Fld b.U) ℂ (agreeOn (readSigma b.law D) b.law E) _ k from fun B hB => ?_
        ).stronglyMeasurable
      refine ⟨((hk₀m.mono hGle).measurable.piecewise hE measurable_const) hB, k₀ ⁻¹' B,
        hk₀m.measurable hB, ae_of_all _ fun f hf => ?_⟩
      show k f ∈ B ↔ k₀ f ∈ B
      rw [show k f = k₀ f from E.piecewise_eq_of_mem _ _ hf]
    have hk₀i : IntegrableOn k₀ E b.law :=
      (show IntegrableOn k₀ E₀ b.law from (integrable_smul_measure hc0 hct).1 integrable_condExp).mono_set hEE
    have hkP : Integrable k b.law := Integrable.piecewise hE hk₀i (integrable_const (1 : ℂ)).integrableOn
    have key : k =ᵐ[b.law] condExp (agreeOn (readSigma b.law D) b.law E) b.law g := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hle hgP (fun s _ _ => hkP.integrableOn)
        (fun s hs _ => ?_) hkm.aestronglyMeasurable
      obtain ⟨hsm, t, ht, hst⟩ := hs
      rw [← integral_inter_add_sdiff hE hkP.integrableOn, ← integral_inter_add_sdiff hE hgP.integrableOn]
      congr 1
      · have e : (s ∩ E : Set (Fld b.U)) =ᵐ[b.law] (t ∩ E : Set (Fld b.U)) := by
          filter_upwards [hst] with f hf
          exact propext ⟨fun h => ⟨(hf h.2).1 h.1, h.2⟩, fun h => ⟨(hf h.2).2 h.1, h.2⟩⟩
        rw [setIntegral_congr_set e, setIntegral_congr_set e]
        have htE : MeasurableSet[readSigma b.law D] (t ∩ E) := ht.inter hEG
        have htm : MeasurableSet (t ∩ E) := hGle _ htE
        have h1 : ∫ f in t ∩ E, k₀ f ∂(ProbabilityTheory.cond b.law E₀)
            = ∫ f in t ∩ E, g f ∂(ProbabilityTheory.cond b.law E₀) := setIntegral_condExp hGle hgQ htE
        have h2 : ∀ F : Fld b.U → ℂ, ∫ f in t ∩ E, F f ∂(ProbabilityTheory.cond b.law E₀)
            = ((b.law E₀)⁻¹).toReal • ∫ f in t ∩ E, F f ∂b.law := fun F => by
          show ∫ f, F f ∂(((b.law E₀)⁻¹ • b.law.restrict E₀).restrict (t ∩ E)) = _
          rw [Measure.restrict_smul, Measure.restrict_restrict htm,
            inter_eq_self_of_subset_left (inter_subset_right.trans hEE), integral_smul_measure]
        rw [h2, h2] at h1
        have eg : ∫ f in t ∩ E, k f ∂b.law = ∫ f in t ∩ E, k₀ f ∂b.law :=
          setIntegral_congr_fun htm fun f hf => E.piecewise_eq_of_mem _ _ hf.2
        rw [eg]
        exact (smul_right_inj (ENNReal.toReal_ne_zero.2 ⟨hc0, hct⟩)).1 h1
      · refine setIntegral_congr_fun (hsm.diff hE) fun f hf => ?_
        have e1 : k f = 1 := E.piecewise_eq_of_notMem _ _ hf.2
        have e2 : M' f = id f := E.piecewise_eq_of_notMem _ _ hf.2
        show k f = cis ((id f - M' f) φ)
        rw [e1, e2, sub_self]
        show (1 : ℂ) = cis 0
        simp [cis]
    refine key.symm.trans ?_
    have hff : g =ᵐ[b.law.restrict E] fun f => cis ((id f - M f) φ) := by
      filter_upwards [(ae_restrict_iff' hE).2 hMeq] with f c
      show cis ((id f - M' f) φ) = cis ((id f - M f) φ)
      rw [c]
    have hce : ∀ᵐ f ∂b.law, f ∈ E → k₀ f = charGaussian 0 (greenCov (points (A f)) φ φ) := by
      have h3 := ae_on_of_cond hE₀ (measure_ne_top _ E₀) (hGce φ)
      let g₁ : Fld b.U → ℂ := fun f => cis ((id f - M f) φ)
      have a2 : M =ᵐ[ProbabilityTheory.cond b.law E₀] hMr.mk M := Measure.ae_smul_measure hMr.ae_eq_mk _
      have a3 : ∀ᵐ f ∂(ProbabilityTheory.cond b.law E₀), f ∈ E → M' f = M f :=
        cond_absolutelyContinuous.ae_le hMeq
      have hg₁Q : Integrable g₁ (ProbabilityTheory.cond b.law E₀) := by
        have hm₂ : Measurable fun f : Fld b.U => (id f - hMr.mk M f) φ :=
          ((LQGMetric.measurable_distOn_apply φ).comp measurable_id).sub
            ((LQGMetric.measurable_distOn_apply φ).comp hMr.measurable_mk)
        have hm₃ : Measurable fun f : Fld b.U => cis ((id f - hMr.mk M f) φ) :=
          Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp hm₂).mul_const Complex.I)
        have i : Integrable (fun f => cis ((id f - hMr.mk M f) φ)) (ProbabilityTheory.cond b.law E₀) :=
          Integrable.of_bound hm₃.aestronglyMeasurable 1
            (ae_of_all _ fun f => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
        refine i.congr ?_
        filter_upwards [a2] with f hf
        show _ = cis ((id f - M f) φ)
        rw [← hf]
      have a4 : E.indicator g =ᵐ[ProbabilityTheory.cond b.law E₀] E.indicator g₁ := by
        filter_upwards [a3] with f c
        by_cases hf : f ∈ E
        · rw [indicator_of_mem hf, indicator_of_mem hf]
          show cis ((id f - M' f) φ) = cis ((id f - M f) φ)
          rw [c hf]
        · rw [indicator_of_notMem hf, indicator_of_notMem hf]
      have h4 : E.indicator k₀ =ᵐ[ProbabilityTheory.cond b.law E₀]
          E.indicator (condExp (readSigma b.law D) (ProbabilityTheory.cond b.law E₀) g₁) :=
        (condExp_indicator hgQ hEG).symm.trans ((condExp_congr_ae a4).trans (condExp_indicator hg₁Q hEG))
      filter_upwards [h3, ae_on_of_cond hE₀ (measure_ne_top _ E₀) h4] with f a c hf
      have c' := c (hEE hf)
      rw [indicator_of_mem hf, indicator_of_mem hf] at c'
      exact c'.trans (a (hEE hf))
    filter_upwards [hce, hAeq] with f a c
    by_cases hf : f ∈ E
    · rw [show k f = k₀ f from E.piecewise_eq_of_mem _ _ hf]
      show k₀ f = charGaussian 0 (greenCov (points (A' f)) φ φ)
      rw [c hf]
      exact a hf
    · rw [show k f = 1 from E.piecewise_eq_of_notMem _ _ hf]
      have e : points (A' f) = ∅ := by
        rw [show A' f = ⊥ from E.piecewise_eq_of_notMem _ _ hf]
        rfl
      show (1 : ℂ) = charGaussian 0 (greenCov (points (A' f)) φ φ)
      rw [e, IGBlueprint.Lib.N29_8Plane.greenCov_empty]
      simp [charGaussian]


/-- A line stopped at some size has a compact, hence closed, set of points. -/
theorem isClosed_offSet_stopped {a : OffRay} (ha : Continuous a.u) (s : ℝ) :
    IsClosed (offSet (offStopped a s)) := by
  have e : (offStopped a s).finiteTrace = a.u '' Icc 0 (offTime a s) := by
    unfold Curve.finiteTrace offStopped
    have h0 : 0 ≤ offTime a s := Real.sInf_nonneg fun _ h => h.1
    rw [Lib.N46_1.trace_liftedPart a ha h0]
    exact preimage_image_eq _ OnePoint.coe_injective
  unfold offSet
  rw [e]
  exact ((isCompact_Icc.image ha).image Complex.continuous_exp).isClosed

/-- The set made by line 2 whole and line 1 stopped is closed, since line 1 is continuous. -/
theorem isClosed_offBoth {b : Background} {F₁ F₂ : Fld b.U → OffRay} {T : Fld b.U → ℝ} {f : Fld b.U}
    (hf : Continuous (F₁ f).u) : IsClosed (offBoth (stoppedLines b F₁ F₂ T f)) := by
  refine isClosed_closure.union ?_
  unfold offHit
  split_ifs
  · exact isClosed_offSet_stopped hf _
  · exact isClosed_empty

/-- The values on the lines pass from the mean of one stopped line to the mean off both lines, on an event on which
the stopped line and its mean up to the gauge are functions of the record. -/
private theorem carry {b : Background} {p : Seed} (hb : offCoreFits b p) (hk : p.q < 4) (hp : p.good)
    [IsProbabilityMeasure b.law] {u : ℂ} {v₀ : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v₀ F)
    {R : Fld b.U → ℝ} {M₁ : Fld b.U → Fld b.U} (hM₁ : LineMean b F R M₁)
    {X : Type} [MeasurableSpace X] {D : Fld b.U → X} (hD : AEMeasurable D b.law) {A : Fld b.U → Window}
    {S : Fld b.U → Set ℂ} (hA : ∀ᵐ f ∂b.law, points (A f) = points b.U \ S f)
    {E E₀ : Set (Fld b.U)} (hE : MeasurableSet E) (hE₀ : MeasurableSet E₀) (hEE : E ⊆ E₀)
    (hEk : Known b.law (observed D) E) {M : Fld b.U → Fld b.U}
    (hM : SplitMean b (ProbabilityTheory.cond b.law E₀) (readSigma b.law D) id A M)
    {φ : X → Curve} (hφ : Measurable φ) (hX : ∀ᵐ f ∂b.law, f ∈ E → offStopped (F f) (R f) = φ (D f))
    {ψ : X → Fld b.U} (hψ : Measurable ψ) (hY : ∀ᵐ f ∂b.law, f ∈ E → b.gauge.pin (M₁ f) = ψ (D f))
    (hK : ∀ᵐ f ∂b.law, f ∈ E → offSet (offStopped (F f) (R f)) ⊆ S f) :
    ∀ᵐ f ∂b.law, f ∈ E → ∀ (J : Set ℝ) (v c : ℝ), (∀ t ∈ J, (F f).pos t ∈ offSet (offStopped (F f) (R f))) →
      offLine p (F f) J v c (offSet (offStopped (F f) (R f))) (M₁ f) → offLine p (F f) J v c (S f) (M f) := by
  classical
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  by_cases h0 : b.law E₀ = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with f hf h
    exact absurd (hEE h) hf
  obtain ⟨A', M', hAM, hbot, hsplit⟩ := split_on hb hflow hE hE₀ hEE hEk h0 hM
  have hXm : AEMeasurable (fun f => offStopped (F f) (R f)) b.law := hM₁.reads.1
  set c : Fld b.U → Curve := hXm.mk _ with hc
  have hcm : Measurable c := hXm.measurable_mk
  have hcx : ∀ᵐ f ∂b.law, offStopped (F f) (R f) = c f := hXm.ae_eq_mk
  have hgood : ∀ᵐ f ∂b.law, offStopped (F f) (R f) = c f ∧ Continuous (F f).u ∧ range (F f).pos ⊆ points b.U := by
    filter_upwards [hcx, line_good hF] with f h1 h2
    exact ⟨h1, h2.1.1, h2.2.trans sdiff_subset⟩
  set G₀ : Set (Fld b.U) := (toMeasurable b.law {f | ¬ (offStopped (F f) (R f) = c f ∧ Continuous (F f).u ∧
    range (F f).pos ⊆ points b.U)})ᶜ with hG₀
  have hG₀m : MeasurableSet G₀ := (measurableSet_toMeasurable _ _).compl
  have hG₀ae : ∀ᵐ f ∂b.law, f ∈ G₀ := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 hgood
  have hG₀p : ∀ f ∈ G₀, offStopped (F f) (R f) = c f ∧ Continuous (F f).u ∧ range (F f).pos ⊆ points b.U :=
    fun f hf => by
      by_contra h
      exact hf (subset_toMeasurable _ _ h)
  set K : Fld b.U → Set ℂ := fun f => if f ∈ G₀ then offSet (c f) else ∅ with hKdef
  have hKG : ∀ f ∈ G₀, K f = offSet (offStopped (F f) (R f)) := fun f hf => by
    rw [(hG₀p f hf).1]
    exact ite_eq_left hf
  have hKcl : ∀ f, IsClosed (K f) := fun f => by
    by_cases hf : f ∈ G₀
    · rw [hKG f hf]
      exact isClosed_offSet_stopped (hG₀p f hf).2.1 _
    · rw [show K f = ∅ from ite_eq_right hf]
      exact isClosed_empty
  have hKc : ∀ f, IsPreconnected (K f) := fun f => by
    by_cases hf : f ∈ G₀
    · rw [hKG f hf, offSet_stopped (hG₀p f hf).2.1]
      exact isPreconnected_Icc.image _ (Complex.continuous_exp.comp (hG₀p f hf).2.1).continuousOn
    · rw [show K f = ∅ from ite_eq_right hf]
      exact isPreconnected_empty
  have hm₁ := hM₁.mean
  set Z : Fld b.U → Curve × Fld b.U := fun h => (offStopped (F h) (R h), b.gauge.pin (M₁ h)) with hZ
  have hKm : ∀ (z : ℂ) (t : ℝ), MeasurableSet[readSigma b.law Z] {f | Disjoint (Metric.closedBall z t) (K f)} := by
    intro z t
    have hW : MeasurableSet {d : Curve | Disjoint (offSet d) (Metric.closedBall z t)} :=
      measurableSet_disjoint_offSet Metric.isClosed_closedBall
    have e : {f | Disjoint (Metric.closedBall z t) (K f)}
        = G₀ᶜ ∪ c ⁻¹' {d : Curve | Disjoint (offSet d) (Metric.closedBall z t)} := by
      ext f
      show Disjoint (Metric.closedBall z t) (K f) ↔ f ∉ G₀ ∨ Disjoint (offSet (c f)) (Metric.closedBall z t)
      by_cases hf : f ∈ G₀
      · have k : K f = offSet (c f) := ite_eq_left hf
        rw [k, disjoint_comm]
        exact ⟨Or.inr, fun h => h.resolve_left (not_not.2 hf)⟩
      · have k : K f = ∅ := ite_eq_right hf
        rw [k]
        exact ⟨fun _ => Or.inl hf, fun _ => Set.disjoint_empty _⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨?_, ?_⟩
    · rw [e]
      exact hG₀m.compl.union (hcm hW)
    · refine ⟨Z ⁻¹'
        (Prod.fst ⁻¹' {d : Curve | Disjoint (offSet d) (Metric.closedBall z t)}),
        ⟨_, measurable_fst hW, rfl⟩, ?_⟩
      filter_upwards [hG₀ae, hcx] with f h1 h2
      show Disjoint (Metric.closedBall z t) (K f) ↔ Disjoint (offSet (offStopped (F f) (R f))) _
      rw [hKG f h1, disjoint_comm]
  have hpinm := pin_measurable hb hflow
  have hg : readSigma b.law Z ≤ agreeOn (readSigma b.law D) b.law E := by
    refine MeasurableSpace.generateFrom_le fun s hs => ?_
    obtain ⟨hsm, B, ⟨W, hW, rfl⟩, hsB⟩ := hs
    set t : Set (Fld b.U) := (fun f => (φ (hD.mk D f), ψ (hD.mk D f))) ⁻¹' W with ht
    have htm : MeasurableSet t := ((hφ.prodMk hψ).comp hD.measurable_mk) hW
    have htD : ∀ᵐ f ∂b.law, f ∈ t ↔ (φ (D f), ψ (D f)) ∈ W := by
      filter_upwards [hD.ae_eq_mk] with f hf
      rw [ht, mem_preimage, ← hf]
    refine ⟨hsm, t, MeasurableSpace.measurableSet_generateFrom ⟨htm, ?_⟩, ?_⟩
    · exact ⟨D ⁻¹' ((fun x => (φ x, ψ x)) ⁻¹' W), ⟨_, (hφ.prodMk hψ) hW, rfl⟩, htD⟩
    · filter_upwards [hsB, htD, hX, hY] with f h1 h2 h3 h4 hf
      rw [h1, h2, mem_preimage]
      show (offStopped (F f) (R f), b.gauge.pin (M₁ f)) ∈ W ↔ _
      rw [h3 hf, h4 hf]
  have ha : agreeOn (readSigma b.law D) b.law E ≤ (inferInstance : MeasurableSpace (Fld b.U)) := fun s hs => hs.1
  have hs : ∀ᵐ f ∂b.law, A' f ≤ win (points b.U \ offSet (offStopped (F f) (R f))) ∧
      win (points b.U \ offSet (offStopped (F f) (R f))) ≤ b.U := by
    filter_upwards [hG₀ae, hA, hAM, hK] with f h1 h2 h3 h4
    have ho : IsOpen (points b.U \ offSet (offStopped (F f) (R f))) :=
      b.U.isOpen.sdiff (isClosed_offSet_stopped (hG₀p f h1).2.1 _)
    refine ⟨?_, fun z hz => (interior_subset hz).1⟩
    by_cases hf : f ∈ E
    · intro z hz
      rw [(h3 hf).1] at hz
      have hz' : z ∈ points b.U \ S f := h2 ▸ hz
      show z ∈ interior (points b.U \ offSet (offStopped (F f) (R f)))
      rw [ho.interior_eq]
      exact ⟨hz'.1, fun h => hz'.2 (h4 hf h)⟩
    · rw [hbot f hf]
      exact bot_le
  have hKA : ∀ᵐ f ∂b.law, b.wall (win (points b.U \ offSet (offStopped (F f) (R f)))) = K f := by
    filter_upwards [hG₀ae] with f h1
    have ho : IsOpen (points b.U \ offSet (offStopped (F f) (R f))) :=
      b.U.isOpen.sdiff (isClosed_offSet_stopped (hG₀p f h1).2.1 _)
    have hsub : offSet (offStopped (F f) (R f)) ⊆ points b.U := by
      rw [offSet_stopped (hG₀p f h1).2.1]
      exact (image_subset_range _ _).trans (hG₀p f h1).2.2
    rw [hKG f h1]
    show points b.U \ interior (points b.U \ offSet (offStopped (F f) (R f))) = _
    rw [ho.interior_eq, Set.sdiff_sdiff_right_self]
    exact inter_eq_self_of_subset_right hsub
  have res := PrintedIV.offLine_larger p (readSigma b.law Z) (agreeOn (readSigma b.law D) b.law E) b.law hg ha (h := id)
    aemeasurable_id hs hm₁ hsplit hKcl hKc hKm hKA
  filter_upwards [res, hG₀ae, hA, hAM, hK] with f h1 h2 h3 h4 h5 hf J v c' hJ hoff
  have hKf := hKG f h2
  have hpts : points (A' f) = points b.U \ S f := by
    rw [(h4 hf).1]
    exact h3
  have := h1 (F f) J v c' (S f) (by rw [hKf]; exact hJ) (by rw [hKf]; exact h5 hf) hpts (by rw [hKf]; exact hoff)
  rwa [(h4 hf).2] at this

/-- A stopping time of a line, cut at a positive size, is again a stopping time which the line reaches. -/
private theorem lineStop_min {b : Background} {F : Fld b.U → OffRay} (hF : ∀ᵐ f ∂b.law, Arcy (F f))
    {T : Fld b.U → ℝ} (hT : LineStop b F T) {s : ℝ} (hs : 0 < s) : LineStop b F (fun f => min (T f) s) := by
  refine ⟨⟨hT.1.1.min aemeasurable_const, fun t => ?_⟩, ?_⟩
  · by_cases hst : s ≤ t
    · have e : {f | min (T f) s ≤ t} = univ := eq_univ_of_forall fun f => (min_le_right _ _).trans hst
      rw [e]
      exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => Iff.rfl⟩
    · have e : {f | min (T f) s ≤ t} = {f | T f ≤ t} := by
        ext f
        exact min_le_iff.trans (or_iff_left hst)
      rw [e]
      exact hT.1.2 t
  · filter_upwards [hF, hT.2] with f ha h
    refine ⟨lt_min h.1 hs, ?_⟩
    rcases le_total (T f) s with h1 | h1
    · rw [min_eq_left h1]
      exact h.2
    · rw [min_eq_right h1]
      obtain ⟨t, ht, he⟩ := h.2
      obtain ⟨m, hm, hme⟩ := intermediate_value_Icc ht (size_cont ha.1 t)
        (show s ∈ Icc ((F f).size 0) ((F f).size t) from ⟨(size_start ha.1).trans_le hs.le, h1.trans_eq he.symm⟩)
      exact ⟨m, hm.1, hme⟩

/-- A size below a reached size is reached. -/
private theorem hit_below {a : OffRay} (ha : Continuous a.u) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = s) : ∃ t : ℝ, 0 ≤ t ∧ a.size t = r := by
  obtain ⟨t, ht, he⟩ := hs
  obtain ⟨m, hm, hme⟩ := intermediate_value_Icc ht (size_cont ha t)
    (show r ∈ Icc (a.size 0) (a.size t) from ⟨(size_start ha).trans_le hr, hrs.trans_eq he.symm⟩)
  exact ⟨m, hm.1, hme⟩

private theorem size_le_size {a : OffRay} (ha : Arcy a) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    a.size s ≤ a.size t := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (size_lt ha hs h).le

private theorem time_le {a : OffRay} (ha : Arcy a) {s t : ℝ} (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = s)
    (h : a.size t ≤ s) : t ≤ offTime a s := by
  have h1 := (offTime_least ha.1 hs).1
  by_contra hn
  exact ((size_lt ha h1.1 (not_le.1 hn)).trans_le h).ne h1.2

private theorem meas_some : Measurable (some : Curve → Option Curve) := by
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · have e : (some : Curve → Option Curve) ⁻¹' {none} = ∅ := by
      ext
      simp
    rw [e]
    exact MeasurableSet.empty
  · rwa [preimage_image_eq _ (Option.some_injective _)]

/-! ### Arcs which end at the stop -/

/-- Away from a time `t` of the open arc the boundary of a smaller chart stays at times before a time `r < t`. -/
private theorem times_below {a : OffRay} (hu : Continuous a.u) {s t R R' : ℝ} (hR' : 0 < R') (h : R' < R)
    (hi : InjOn a.pos (Icc s t)) {G : ℂ → ℂ} (hG : ContinuousOn G (closure (halfDisk R)))
    (hGr : ∀ y ∈ Ioo (-R) R, ∃ m ∈ Ioo s t, G y = a.u m) :
    ∃ r ∈ Ioo s t, ∀ y ∈ Ioo (-R') R', ∃ m ∈ Ioo s r, G y = a.u m := by
  have hin : ∀ y ∈ Icc (-R') R', y ∈ Ioo (-R) R := fun y hy => ⟨by linarith [hy.1], hy.2.trans_lt h⟩
  set Q : Set (ℝ × ℝ) := Icc (-R') R' ×ˢ Icc s t with hQ
  have hg : ContinuousOn (fun z : ℝ × ℝ => G z.1 - a.u z.2) Q := by
    refine ContinuousOn.sub ?_ (hu.comp continuous_snd).continuousOn
    refine hG.comp (Complex.continuous_ofReal.comp continuous_fst).continuousOn fun z hz => ?_
    exact Lib.N30_4Fin.real_mem_closure (hin _ hz.1)
  have hcl : IsClosed (Q ∩ (fun z : ℝ × ℝ => G z.1 - a.u z.2) ⁻¹' {0}) :=
    hg.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_singleton
  have hcp : IsCompact (Prod.snd '' (Q ∩ (fun z : ℝ × ℝ => G z.1 - a.u z.2) ⁻¹' {0})) :=
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl inter_subset_left).image continuous_snd
  have hmem : ∀ y ∈ Icc (-R') R', ∀ m ∈ Ioo s t, G y = a.u m →
      m ∈ Prod.snd '' (Q ∩ (fun z : ℝ × ℝ => G z.1 - a.u z.2) ⁻¹' {0}) := fun y hy m hm e =>
    ⟨(y, m), ⟨⟨hy, Ioo_subset_Icc_self hm⟩, sub_eq_zero.2 e⟩, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-R') R' := ⟨by linarith, hR'.le⟩
  obtain ⟨m₁, hm₁, e₁⟩ := hGr 0 (hin 0 h0)
  obtain ⟨m₀, ⟨⟨y₀, t₀⟩, ⟨hz, he⟩, rfl⟩, hmax⟩ := hcp.exists_isGreatest ⟨m₁, hmem 0 h0 m₁ hm₁ e₁⟩
  obtain ⟨m, hm, e⟩ := hGr y₀ (hin y₀ hz.1)
  have he' : G y₀ = a.u t₀ := sub_eq_zero.1 he
  have htm : t₀ = m := hi hz.2 (Ioo_subset_Icc_self hm) (show Complex.exp (a.u t₀) = Complex.exp (a.u m) by
    rw [← he', ← e])
  have ht₀ : t₀ ∈ Ioo s t := htm ▸ hm
  refine ⟨(t₀ + t) / 2, ⟨by linarith [ht₀.1, ht₀.2], by linarith [ht₀.2]⟩, fun y hy => ?_⟩
  have hy' : y ∈ Icc (-R') R' := Ioo_subset_Icc_self hy
  obtain ⟨m', hm', e'⟩ := hGr y (hin y hy')
  have hle : m' ≤ t₀ := hmax (hmem y hy' m' hm' e')
  exact ⟨m', ⟨hm'.1, by linarith [ht₀.2]⟩, e'⟩

private theorem odd_add {r : ℝ} {g₁ g₂ g : ℂ → ℝ} (h₁ : oddAcross r g₁) (h₂ : oddAcross r g₂)
    (e : ∀ z ∈ halfDisk r, g z = g₁ z + g₂ z) : oddAcross r g := by
  obtain ⟨u₁, a1, b1, c1⟩ := h₁
  obtain ⟨u₂, a2, b2, c2⟩ := h₂
  refine ⟨fun z => u₁ z + u₂ z, fun z hz => (a1 z hz).add (a2 z hz), fun z hz => ?_, fun w hw => ?_⟩
  · show u₁ z + u₂ z = g z
    rw [e z hz, b1 hz, b2 hz]
  · show u₁ (star w) + u₂ (star w) = -(u₁ w + u₂ w)
    rw [c1 w hw, c2 w hw, neg_add]

/-- Two functions which are both odd across and differ by a constant are equal. -/
private theorem odd_const {r d : ℝ} (hr : 0 < r) {g₁ g₂ : ℂ → ℝ} (h₁ : oddAcross r g₁) (h₂ : oddAcross r g₂)
    (e : ∀ z ∈ halfDisk r, g₁ z = g₂ z + d) : d = 0 := by
  obtain ⟨u₁, a1, b1, c1⟩ := h₁
  obtain ⟨u₂, a2, b2, c2⟩ := h₂
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hz : u₁ 0 - u₂ 0 = 0 := by
    have k1 := c1 0 h0
    have k2 := c2 0 h0
    rw [star_zero] at k1 k2
    linarith
  have hcl : ((0 : ℝ) : ℂ) ∈ closure (halfDisk r) := Lib.N30_4Fin.real_mem_closure ⟨neg_lt_zero.2 hr, hr⟩
  rw [Complex.ofReal_zero] at hcl
  have : (𝓝[halfDisk r] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have t1 : Tendsto (fun z => u₁ z - u₂ z) (𝓝[halfDisk r] (0 : ℂ)) (𝓝 (u₁ 0 - u₂ 0)) :=
    ((a1 0 h0).1.continuousAt.sub (a2 0 h0).1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun z => u₁ z - u₂ z) (𝓝[halfDisk r] (0 : ℂ)) (𝓝 d) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz'
    rw [b1 hz', b2 hz', e z hz']
    ring
  rw [← tendsto_nhds_unique t1 t2, hz]

/-- Two canonical rays through arcs of one line which start together: near the shorter arc the means differ by one
multiple of the period. -/
private theorem diff_const {p : Seed} (hk0 : 0 < p.q) (hk : p.q < 4) {a : OffRay} (ha : Continuous a.u)
    {s r t : ℝ} (hsr : s < r) (hrt : r ≤ t) (hi : InjOn a.pos (Icc s t)) {E E' : PlaneRay} {T T' : ℝ}
    (hE : E.canonicalTo T) (hp : E.prefixTo T = (a.piece s t).map (translate (-a.pos s)))
    (hE' : E'.canonicalTo T') (hp' : E'.prefixTo T' = (a.piece s r).map (translate (-a.pos s))) :
    ∃ N : ℤ, ∀ m ∈ Ioo s r, Tendsto
      (fun z => E'.mean (Seed.flow p.q 0 0) T' (z - a.pos s) - E.mean (Seed.flow p.q 0 0) T (z - a.pos s))
      (𝓝[(a.pos '' Icc s r)ᶜ] (a.pos m)) (𝓝 (N * period p.q)) := by
  have hxc : Continuous a.pos := Complex.continuous_exp.comp ha
  have hir : InjOn a.pos (Icc s r) := hi.mono (Icc_subset_Icc le_rfl hrt)
  have q1 := hp.trans (piece_moved (hsr.le.trans hrt) hxc.continuousOn (a.pos s))
  have q2 := hp'.trans (piece_moved hsr.le hxc.continuousOn (a.pos s))
  let Q : ℤ → ℝ → Prop := fun N m => Tendsto
    (fun z => E'.mean (Seed.flow p.q 0 0) T' (z - a.pos s) - E.mean (Seed.flow p.q 0 0) T (z - a.pos s))
    (𝓝[(a.pos '' Icc s r)ᶜ] (a.pos m)) (𝓝 (N * period p.q))
  have harc : ∀ m ∈ Ioo s r, ArcAt (a.pos '' Icc s r) a.pos m := fun m hm =>
    ⟨s, r, hm, hxc.continuousOn, hir, Eventually.of_forall fun _ => Iff.rfl⟩
  have loc : ∀ m ∈ Ioo s r, ∃ N, ∀ᶠ n in 𝓝 m, Q N n := fun m hm => by
    have A₁ : Runs E' T' (a.pos s) a.pos m := canon_arcRay hE' hxc.continuousOn hir q2 hm
    have A₂ : Runs E T (a.pos s) a.pos m :=
      canon_arcRay hE hxc.continuousOn hi q1 ⟨hm.1, hm.2.trans_le hrt⟩
    obtain ⟨N, a₀, b₀, hm₀, -, -, W, hWo, hWm, -, hKW, lim⟩ :=
      rays_at (commonArc hk0 hk) (harc m hm) (univ_mem (f := 𝓝 (a.pos m))) A₁ A₂
    refine ⟨N, ?_⟩
    filter_upwards [hxc.continuousAt.eventually (hWo.mem_nhds hWm), Ioo_mem_nhds hm₀.1 hm₀.2,
      Ioo_mem_nhds hm.1 hm.2] with n h1 h2 h3
    show Tendsto _ (𝓝[(a.pos '' Icc s r)ᶜ] (a.pos n)) _
    rw [off_congr (Filter.mem_of_superset (hWo.mem_nhds h1) fun y hy => hKW y hy)]
    exact lim _ h1 (mem_image_of_mem _ (Ioo_subset_Icc_self h2))
  have uniq : ∀ m ∈ Ioo s r, ∀ N N', Q N m → Q N' m → N = N' := fun m hm N N' h1 h2 => by
    have : (𝓝[(a.pos '' Icc s r)ᶜ] (a.pos m)).NeBot := (harc m hm).neBot
    have h3 := tendsto_nhds_unique h1 h2
    exact Int.cast_injective (mul_right_cancel₀ (Lib.N26_1.period_pos ⟨hk0, hk⟩).ne' h3)
  obtain ⟨m₀, hm₀⟩ := nonempty_Ioo.2 hsr
  choose! J hJ using loc
  have hc : ContinuousOn J (Ioo s r) := fun m hm => by
    refine (continuousWithinAt_const (b := J m)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ m hm), self_mem_nhdsWithin] with n h1 h2
    exact uniq n h2 _ _ (hJ n h2).self_of_nhds h1
  refine ⟨J m₀, fun m hm => ?_⟩
  rw [isPreconnected_Ioo.constant hc hm₀ hm]
  exact (hJ m hm).self_of_nhds

/-- **Arcs which end at a time.** If the values hold on all arcs which end before the time `t`, then they hold on the
arc from `s` to `t`, for every canonical ray of that arc. -/
private theorem offArc_end {U : Window} {p : Seed} (hk0 : 0 < p.q) (hk : p.q < 4) {a : OffRay}
    (ha : Continuous a.u) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (hi : InjOn a.pos (Icc s t)) {v : ℝ} {S : Set ℂ}
    {M : Fld U} (hS : a.pos '' Icc 0 t ⊆ S) (h : ∀ r < t, offLine p a (Icc 0 r) v 0 S M)
    {E : PlaneRay} {T : ℝ} (hE : E.canonicalTo T) (hbk : E.hasBanks (Seed.flow p.q 0 0) T)
    (hp : E.prefixTo T = (a.piece s t).map (translate (-a.pos s))) :
    ∃ n : ℤ, offArc p a s t E T (0 + n * period p.q - v) S M := by
  have hxc : Continuous a.pos := Complex.continuous_exp.comp ha
  have hout : ∀ z, z ∉ a.pos '' Icc s t → z - a.pos s ∈ E.outside T := fun z hz h1 => by
    have along : Along E T (fun m => a.pos m + -a.pos s) s t :=
      ⟨hE.1, hst, (hxc.add continuous_const).continuousOn, fun m hm n hn he => hi hm hn (add_right_cancel he),
        hp.trans (piece_moved hst.le hxc.continuousOn (a.pos s))⟩
    have h2 : z - a.pos s ∈ (fun m => a.pos m + -a.pos s) '' Icc s t := along.trace_eq ▸ h1
    obtain ⟨m, hm, he⟩ := h2
    have he' : a.pos m + -a.pos s = z - a.pos s := he
    exact hz ⟨m, hm, by linear_combination he'⟩
  have hsubS : ∀ r, r ≤ t → a.pos '' Icc s r ⊆ S := fun r hr =>
    (image_mono (Icc_subset_Icc hs0 hr)).trans hS
  have hstep : ∀ r ∈ Ioo s t, ∃ d : ℤ, ∀ (f G : ℂ → ℂ) (R : ℝ), 0 < R →
      ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
      DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points U \ S) →
      ContinuousOn G (closure (halfDisk R)) → (∀ z ∈ closure (halfDisk R), Complex.exp (G z) = f z) →
      (∀ y ∈ Ioo (-R) R, ∃ m ∈ Ioo s r, G y = a.u m) →
      ∀ ρ ∈ Ioo 0 R, oddAcross ρ (fun z => hvalue M (f z) - (E.mean (Seed.flow p.q 0 0) T (f z - a.pos s) +
        p.A * (G z).im + p.b * (G z).re + (0 + d * period p.q - v))) := by
    intro r hr
    obtain ⟨E', T', n', k1, k2, k3, k4⟩ := h r hr.2 s r hr.1 (Icc_subset_Icc hs0 le_rfl)
      (hi.mono (Icc_subset_Icc le_rfl hr.2.le))
    obtain ⟨N, hN⟩ := diff_const hk0 hk ha hr.1 hr.2.le hi hE hp k1 k3
    refine ⟨n' + N, fun f G R hR hfc hfi hfd hfm hGc hGe hGr ρ hρ => ?_⟩
    have hf : Lib.N30_4Fin.Chart f R := ⟨hR, hfc, hfi, hfd⟩
    have h1 := k4 f G R hR hfc hfi hfd hfm hGc hGe hGr ρ hρ
    have h2 : oddAcross ρ (fun z => E'.mean (Seed.flow p.q 0 0) T' (f z - a.pos s) -
        E.mean (Seed.flow p.q 0 0) T (f z - a.pos s) - N * period p.q) := by
      have along' : Along E' T' (fun m => a.pos m + -a.pos s) s r :=
        ⟨k1.1, hr.1, (hxc.add continuous_const).continuousOn,
          fun m hm n hn he => hi (Icc_subset_Icc le_rfl hr.2.le hm) (Icc_subset_Icc le_rfl hr.2.le hn)
            (add_right_cancel he), k3.trans (piece_moved hr.1.le hxc.continuousOn (a.pos s))⟩
      have hout' : ∀ z, z ∉ a.pos '' Icc s r → z - a.pos s ∈ E'.outside T' := fun z hz h1 => by
        have h3 : z - a.pos s ∈ (fun m => a.pos m + -a.pos s) '' Icc s r := along'.trace_eq ▸ h1
        obtain ⟨m, hm, he⟩ := h3
        have he' : a.pos m + -a.pos s = z - a.pos s := he
        exact hz ⟨m, hm, by linear_combination he'⟩
      refine Lib.N30_4Fin.odd_of_tendsto (R := R) (fun z hz => ?_) (fun y hy => ?_) hρ
      · have han : AnalyticAt ℂ f z := hfd.analyticAt ((Lib.N30_2Fin.isOpen_halfDisk R).mem_nhds hz)
        have m1 : f z ∉ a.pos '' Icc s r := fun h3 => (hfm hz).2 (hsubS r hr.2.le h3)
        have m2 : f z ∉ a.pos '' Icc s t := fun h3 => (hfm hz).2 (hsubS t le_rfl h3)
        have a1 : InnerProductSpace.HarmonicAt (fun z => E'.mean (Seed.flow p.q 0 0) T' (f z - a.pos s)) z :=
          Lib.N4_1.harmonicAt_comp (f := fun z => f z - a.pos s) (k2.1 _ (hout' _ m1)) (han.sub analyticAt_const)
        have a2 : InnerProductSpace.HarmonicAt (fun z => E.mean (Seed.flow p.q 0 0) T (f z - a.pos s)) z :=
          Lib.N4_1.harmonicAt_comp (f := fun z => f z - a.pos s) (hbk.1 _ (hout _ m2)) (han.sub analyticAt_const)
        exact (a1.sub a2).sub (InnerProductSpace.harmonicAt_const _)
      · obtain ⟨m, hm, he⟩ := hGr y hy
        have hfy : f (y : ℂ) = a.pos m := by
          rw [← hGe _ (Lib.N30_4Fin.real_mem_closure hy), he]; rfl
        have Tf : Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝[(a.pos '' Icc s r)ᶜ] (a.pos m)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hfy ▸ hf.tendsto hy, ?_⟩
          filter_upwards [Lib.N30_2Fin.halfDisk_mem_nhdsWithin hy] with z hz h3
          exact (hfm hz).2 (hsubS r hr.2.le h3)
        have key := ((hN m hm).comp Tf).sub_const ((N : ℝ) * period p.q)
        rw [sub_self] at key
        exact key
    refine odd_add h1 h2 fun z _ => ?_
    push_cast
    ring
  choose! d hd using hstep
  by_cases hex : ∃ r ∈ Ioo s t, ∃ (f G : ℂ → ℂ) (R : ℝ), 0 < R ∧
      ContinuousOn f (closure (halfDisk R)) ∧ InjOn f (closure (halfDisk R)) ∧
      DifferentiableOn ℂ f (halfDisk R) ∧ MapsTo f (halfDisk R) (points U \ S) ∧
      ContinuousOn G (closure (halfDisk R)) ∧ (∀ z ∈ closure (halfDisk R), Complex.exp (G z) = f z) ∧
      (∀ y ∈ Ioo (-R) R, ∃ m ∈ Ioo s r, G y = a.u m)
  · obtain ⟨r₀, hr₀, f₀, G₀, R₀, i1, i2, i3, i4, i5, i6, i7, i8⟩ := hex
    refine ⟨d r₀, fun f G R hR hfc hfi hfd hfm hGc hGe hGr ρ hρ => ?_⟩
    have hR' : (ρ + R) / 2 < R := by linarith [hρ.2]
    have hR'0 : 0 < (ρ + R) / 2 := by linarith [hρ.1]
    obtain ⟨r₁, hr₁, ht₁⟩ := times_below ha hR'0 hR' hi hGc hGr
    set r := max r₀ r₁ with hr
    have hrm : r ∈ Ioo s t := ⟨hr₀.1.trans_le (le_max_left _ _), max_lt hr₀.2 hr₁.2⟩
    have hcl : closure (halfDisk ((ρ + R) / 2)) ⊆ closure (halfDisk R) :=
      closure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hR'.le))
    have hop : halfDisk ((ρ + R) / 2) ⊆ halfDisk R :=
      inter_subset_inter_right _ (Metric.ball_subset_ball hR'.le)
    have main := hd r hrm f G _ hR'0 (hfc.mono hcl) (hfi.mono hcl) (hfd.mono hop) (hfm.mono_left hop)
      (hGc.mono hcl) (fun z hz => hGe z (hcl hz))
      (fun y hy => by
        obtain ⟨m, hm, e⟩ := ht₁ y hy
        exact ⟨m, ⟨hm.1, hm.2.trans_le (le_max_right _ _)⟩, e⟩)
      ρ ⟨hρ.1, by linarith [hρ.2]⟩
    have h0ρ : R₀ / 2 ∈ Ioo 0 R₀ := ⟨by linarith, by linarith⟩
    have e1 := hd r₀ hr₀ f₀ G₀ R₀ i1 i2 i3 i4 i5 i6 i7 i8 _ h0ρ
    have e2 := hd r hrm f₀ G₀ R₀ i1 i2 i3 i4 i5 i6 i7
      (fun y hy => by
        obtain ⟨m, hm, e⟩ := i8 y hy
        exact ⟨m, ⟨hm.1, hm.2.trans_le (le_max_left _ _)⟩, e⟩) _ h0ρ
    have hdd := odd_const (d := (0 + d r * period p.q - v) - (0 + d r₀ * period p.q - v)) h0ρ.1 e1 e2
      fun z _ => by ring
    have e : (0 + d r₀ * period p.q - v : ℝ) = 0 + d r * period p.q - v := by linarith
    rw [e]
    exact main
  · refine ⟨0, fun f G R hR hfc hfi hfd hfm hGc hGe hGr ρ hρ => (hex ?_).elim⟩
    have hR' : R / 2 < R := by linarith
    obtain ⟨r, hr, ht⟩ := times_below ha (half_pos hR) hR' hi hGc hGr
    have hcl : closure (halfDisk (R / 2)) ⊆ closure (halfDisk R) :=
      closure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hR'.le))
    have hop : halfDisk (R / 2) ⊆ halfDisk R := inter_subset_inter_right _ (Metric.ball_subset_ball hR'.le)
    exact ⟨r, hr, f, G, R / 2, half_pos hR, hfc.mono hcl, hfi.mono hcl, hfd.mono hop, hfm.mono_left hop,
      hGc.mono hcl, fun z hz => hGe z (hcl hz), ht⟩

/-! ### Reference sizes and records -/

private theorem meas_isSome : MeasurableSet {o : Option Curve | o ≠ none} :=
  (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _) : MeasurableSet ({none} : Set (Option Curve))).compl

private def unit (j : ℕ) : ℚ := 1 / (j + 1)

private theorem cast_unit (j : ℕ) : (unit j : ℝ) = 1 / ((j : ℝ) + 1) := by
  simp [unit]

/-- The index of the reference size at most `c`, read from the samples of a line. -/
private def idx (c : ℝ) (X : ℚ → Option Curve) : ℕ :=
  sInf {j : ℕ | 1 / ((j : ℝ) + 1) ≤ c ∧ X (unit j) ≠ none}

private theorem measurable_idx (c : ℝ) : Measurable (idx c) := by
  have hm : ∀ j : ℕ, MeasurableSet {X : ℚ → Option Curve | 1 / ((j : ℝ) + 1) ≤ c ∧ X (unit j) ≠ none} :=
    fun j => (MeasurableSet.const _).inter (meas_isSome.preimage (measurable_pi_apply (unit j)))
  refine measurable_to_countable' fun k => ?_
  have e : idx c ⁻¹' {k} =
      ({X : ℚ → Option Curve | 1 / ((k : ℝ) + 1) ≤ c ∧ X (unit k) ≠ none} ∩
        ⋂ m : ℕ, ⋂ _ : m < k, {X | 1 / ((m : ℝ) + 1) ≤ c ∧ X (unit m) ≠ none}ᶜ) ∪
      ({_X : ℚ → Option Curve | k = 0} ∩
        ⋂ m : ℕ, {X | 1 / ((m : ℝ) + 1) ≤ c ∧ X (unit m) ≠ none}ᶜ) := by
    ext X
    set S : Set ℕ := {j : ℕ | 1 / ((j : ℝ) + 1) ≤ c ∧ X (unit j) ≠ none} with hS
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    show sInf S = k ↔ (k ∈ S ∧ ∀ m < k, m ∉ S) ∨ (k = 0 ∧ ∀ m, m ∉ S)
    constructor
    · intro h
      rcases S.eq_empty_or_nonempty with he | he
      · rw [he, Nat.sInf_empty] at h
        exact Or.inr ⟨h.symm, fun m => by rw [he]; exact notMem_empty m⟩
      · exact Or.inl ⟨h ▸ Nat.sInf_mem he, fun m hm => Nat.notMem_of_lt_sInf (h.symm ▸ hm)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine le_antisymm (Nat.sInf_le h1) (le_of_not_gt fun h => h2 _ h (Nat.sInf_mem ⟨k, h1⟩))
      · rw [eq_empty_of_forall_notMem h2, Nat.sInf_empty, h1]
  rw [e]
  refine ((hm k).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hm m).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (hm m).compl))

private theorem sample_ne (a : OffRay) (j : ℕ) :
    a.sample (unit j) ≠ none ↔ ∃ t : ℝ, 0 ≤ t ∧ a.size t = 1 / ((j : ℝ) + 1) := by
  unfold OffRay.sample
  rw [cast_unit]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => Option.some_ne_none _⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

private theorem refSize_idx (a : OffRay) (c : ℝ) : refSize a c = 1 / ((idx c a.sample : ℝ) + 1) := by
  unfold refSize idx
  simp only [sample_ne]

private theorem aemeasurable_height {U : Window} {P : Measure (Fld U)} {F : Fld U → OffRay}
    (hs : AEMeasurable (fun f => (F f).sample) P) {N : ℝ → Fld U → ℤ} (hN : ∀ q, Measurable (N q)) (c : ℝ) :
    AEMeasurable (fun f => N (refSize (F f) c) f) P := by
  have h : Measurable fun t : Fld U × ℕ => N (1 / ((t.2 : ℝ) + 1)) t.1 :=
    measurable_from_prod_countable_left fun j =>
      show Measurable fun x => N (1 / ((j : ℝ) + 1)) x from hN _
  have h2 := h.comp_aemeasurable (aemeasurable_id.prodMk ((measurable_idx c).comp_aemeasurable hs))
  refine h2.congr (ae_of_all _ fun f => ?_)
  show N _ f = N _ f
  rw [refSize_idx]
  rfl

/-- That a stopping time of a line is at least `s` can be read from the line. -/
private theorem stop_ge {b : Background} {F : Fld b.U → OffRay} {R : Fld b.U → ℝ} (hR : LineStop b F R) (s : ℝ) :
    ∃ W : ℚ → Set (ℚ → Option Curve), (∀ m, MeasurableSet (W m)) ∧
      ∀ᵐ f ∂b.law, (s ≤ R f ↔ ∀ m : ℚ, (m : ℝ) < s → offPast (F f) m ∉ W m) := by
  have h : ∀ m : ℚ, ∃ W : Set (ℚ → Option Curve), MeasurableSet W ∧
      ∀ᵐ f ∂b.law, (R f ≤ m ↔ offPast (F f) m ∈ W) := by
    intro m
    obtain ⟨B, ⟨W, hW, rfl⟩, h⟩ := hR.1.2 m
    exact ⟨W, hW, h⟩
  choose W hW hae using h
  refine ⟨W, hW, ?_⟩
  filter_upwards [ae_all_iff.2 hae] with f hf
  constructor
  · intro h1 m hm h2
    exact absurd (h1.trans ((hf m).2 h2)) (not_le.2 hm)
  · intro h1
    by_contra h2
    obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (not_le.1 h2)
    exact h1 m hm2 ((hf m).1 hm1.le)

private theorem meas_getD : Measurable fun t : Option Curve × Curve => t.1.getD t.2 := by
  intro A hA
  have e : (fun t : Option Curve × Curve => t.1.getD t.2) ⁻¹' A
      = (Prod.fst ⁻¹' {none} ∩ Prod.snd ⁻¹' A) ∪ Prod.fst ⁻¹' (some '' A) := by
    ext ⟨o, d⟩
    cases o <;> simp
  rw [e]
  have h1 : MeasurableSet ({none} : Set (Option Curve)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have h2 : MeasurableSet (some '' A : Set (Option Curve)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hA, rfl⟩)
  exact ((measurable_fst h1).inter (measurable_snd hA)).union (measurable_fst h2)

/-- **The outer data.** On the event `q ≤ T` the mean has the outer data off the two lines. -/
theorem outer {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {u₁ : ℂ} {v₁ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁)
    {T : Fld b.U → ℝ} (hTm : Measurable T) {N₁ N₂ : ℝ → Fld b.U → ℤ} {q : ℝ} {M : Fld b.U → Fld b.U}
    (hM : SplitStopped b F₁ F₂ T N₁ N₂ q M) :
    ∀ᵐ f ∂b.law, q ≤ T f → offOuter b.U b.m (offBoth (stoppedLines b F₁ F₂ T f)) (M f) := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (hb.imp (fun h => h.1) id) hp ⟨hp.1, hk⟩
  refine offOuter_of_splitStopped hb (E := {f | q ≤ T f}) (measurableSet_le measurable_const hTm) hM ?_
  filter_upwards [hF₁.2] with f hf _
  exact (b.U.isOpen.sdiff (isClosed_offBoth (F₂ := F₂) (T := T) hf.1.1.1)).interior_eq

/-- **Line 1.** On the event `q ≤ T` the mean has the flow line values on line 1 up to the size `T`. -/
theorem lineOne {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (_hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (_hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (_hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (_he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (hTm : Measurable T)
    (_hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (hq : 0 < q) (M : Fld b.U → Fld b.U) (hM : SplitStopped b F₁ F₂ T N₁ N₂ q M) :
    ∀ᵐ f ∂b.law, q ≤ T f →
      offLine p (F₁ f) (Icc 0 (offTime (F₁ f) (T f))) v₁ 0 (offBoth (stoppedLines b F₁ F₂ T f)) (M f) := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (hb.imp (fun h => h.1) id) hp ⟨hp.1, hk⟩
  set E₀ : Set (Fld b.U) := {f | q ≤ T f} with hE₀
  have hE₀m : MeasurableSet E₀ := measurableSet_le measurable_const hTm
  set D := stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q) with hDdef
  have hD : AEMeasurable D b.law := by
    refine (PrintedP5B8Steps.aemeasurable_stoppedLines hF₁ hF₂ hTm hTr).prodMk ?_
    have m1 := aemeasurable_height (PrintedP5B8Steps.aemeasurable_sample hF₁) hN.fst.meas q
    have m2 := aemeasurable_height (PrintedP5B8Steps.aemeasurable_sample hF₂) hN.snd.meas 1
    by_cases hU : b.U = ⊤
    · have e : stoppedHeights b F₁ F₂ N₁ N₂ q
          = fun f => (N₁ (refSize (F₁ f) q) f - N₂ (refSize (F₂ f) 1) f, 0) := funext fun f => by
        unfold stoppedHeights seenHeights
        rw [ite_eq_left hU]
      rw [e]
      exact (m1.sub m2).prodMk aemeasurable_const
    · have e : stoppedHeights b F₁ F₂ N₁ N₂ q
          = fun f => (N₁ (refSize (F₁ f) q) f, N₂ (refSize (F₂ f) 1) f) := funext fun f => by
        unfold stoppedHeights seenHeights
        rw [ite_eq_right hU]
      rw [e]
      exact m1.prodMk m2
  set S : Fld b.U → Set ℂ := fun f => offBoth (stoppedLines b F₁ F₂ T f) with hS
  have hA : ∀ᵐ f ∂b.law, points (win (points b.U \ S f)) = points b.U \ S f := by
    filter_upwards [hF₁.2] with f hf
    exact (b.U.isOpen.sdiff (isClosed_offBoth (F₂ := F₂) (T := T) hf.1.1.1)).interior_eq
  -- the reference size of line 1 on the event `q ≤ T`
  set j₀ : ℕ := sInf {j : ℕ | 1 / ((j : ℝ) + 1) ≤ q} with hj₀
  have hj₀m : 1 / ((j₀ : ℝ) + 1) ≤ q := by
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hq
    exact Nat.sInf_mem (s := {j : ℕ | 1 / ((j : ℝ) + 1) ≤ q}) ⟨j, hj.le⟩
  set q₀ : ℝ := 1 / ((j₀ : ℝ) + 1) with hq₀
  have hq₀0 : 0 < q₀ := by positivity
  have href : ∀ᵐ f ∂b.law, q ≤ T f → refSize (F₁ f) q = q₀ := by
    filter_upwards [line_good hF₁, hTr] with f h1 h2 hqT
    have e : {j : ℕ | 1 / ((j : ℝ) + 1) ≤ q ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = 1 / ((j : ℝ) + 1)}
        = {j : ℕ | 1 / ((j : ℝ) + 1) ≤ q} :=
      Set.ext fun j => ⟨fun h => h.1, fun h => ⟨h, hit_below h1.1.1 (by positivity) (h.trans hqT) h2⟩⟩
    unfold refSize
    rw [e]
  have key : ∀ (s0 : ℚ) (n : ℕ), ∀ᵐ f ∂b.law, q₀ ≤ (s0 : ℝ) → q ≤ T f → (s0 : ℝ) ≤ T f → (s0 : ℝ) ≤ T₁ n f →
      offLine p (F₁ f) (Icc 0 (offTime (F₁ f) s0)) v₁ 0 (S f) (M f) := by
    intro s0 n
    by_cases h0s : ¬ q₀ ≤ (s0 : ℝ)
    · exact ae_of_all _ fun f h1 => (h0s h1).elim
    have h0s' : q₀ ≤ (s0 : ℝ) := not_not.1 h0s
    have hs00 : (0 : ℝ) < s0 := hq₀0.trans_le h0s'
    set R : Fld b.U → ℝ := fun f => min (T₁ n f) s0 with hRdef
    have hR : LineStop b F₁ R := lineStop_min ((line_good hF₁).mono fun f h => h.1) (hT₁ n) hs00
    obtain ⟨W, hW, hae⟩ := stop_ge (hT₁ n) s0
    have hTmk := (hT₁ n).1.1
    set T' : Fld b.U → ℝ := hTmk.mk _ with hT'
    set E : Set (Fld b.U) := E₀ ∩ ({f | (s0 : ℝ) ≤ T f} ∩ {f | (s0 : ℝ) ≤ T' f}) with hEdef
    have hEm : MeasurableSet E :=
      hE₀m.inter ((measurableSet_le measurable_const hTm).inter
        (measurableSet_le measurable_const hTmk.measurable_mk))
    have hcut : ∀ r : ℚ, ∃ C : Curve → Curve, Measurable C ∧ ∀ a : OffRay, Continuous a.u →
        ∀ s ≥ max (r : ℝ) 0, (∃ t : ℝ, 0 ≤ t ∧ a.size t = s) →
          offStopped a (max (r : ℝ) 0) = C (offStopped a s) :=
      fun r => exists_cut (le_max_right _ _)
    choose C hCm hC using hcut
    set Ψ : ℚ → Curve → (ℚ → Option Curve) :=
      fun m c r => if (r : ℝ) ≤ (m : ℝ) ∧ 0 ≤ (r : ℝ) then some (C r c) else none with hΨ
    have hΨm : ∀ m, Measurable (Ψ m) := fun m => by
      refine Measurable.of_eval fun r => ?_
      by_cases h : (r : ℝ) ≤ (m : ℝ) ∧ 0 ≤ (r : ℝ)
      · simp only [hΨ, ite_eq_left h]
        exact meas_some.comp (hCm r)
      · simp only [hΨ, ite_eq_right h]
        exact measurable_const
    have hcx : Measurable fun x : (((ℚ → Option Curve) × Curve)) × ℤ × ℤ => x.1.2 :=
      measurable_snd.comp measurable_fst
    set Y : Set ((((ℚ → Option Curve) × Curve)) × ℤ × ℤ) :=
      {x | q ≤ curveSize x.1.2} ∩ ({x | (s0 : ℝ) ≤ curveSize x.1.2} ∩
        ⋂ m : ℚ, ⋂ _ : (m : ℝ) < s0, {x | Ψ m x.1.2 ∉ W m}) with hY
    have hYm : MeasurableSet Y :=
      (measurableSet_le measurable_const (measurable_curveSize.comp hcx)).inter
        ((measurableSet_le measurable_const (measurable_curveSize.comp hcx)).inter
          (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (((hΨm m).comp hcx) (hW m)).compl))
    have hsize : ∀ᵐ f ∂b.law, curveSize (D f).1.2 = T f := by
      filter_upwards [line_good hF₁, hTr] with f h2 h3
      exact curveSize_stopped h2.1.1 h3
    have hpast : ∀ᵐ f ∂b.law, (s0 : ℝ) ≤ T f → ∀ m : ℚ, (m : ℝ) < s0 →
        offPast (F₁ f) m = Ψ m (offStopped (F₁ f) (T f)) := by
      filter_upwards [line_good hF₁, hTr] with f h1 h2 hsT m hm
      have ha := h1.1
      funext r
      show (if (r : ℝ) ≤ (m : ℝ) then (F₁ f).sample r else none)
        = if (r : ℝ) ≤ (m : ℝ) ∧ 0 ≤ (r : ℝ) then some (C r (offStopped (F₁ f) (T f))) else none
      by_cases hr : (r : ℝ) ≤ (m : ℝ)
      · rw [ite_eq_left hr]
        by_cases hr0 : 0 ≤ (r : ℝ)
        · have hrT : (r : ℝ) ≤ T f := (hr.trans hm.le).trans hsT
          have e : (F₁ f).sample r = some (offStopped (F₁ f) r) := ite_eq_left (hit_below ha.1 hr0 hrT h2)
          have e2 := hC r (F₁ f) ha.1 (T f) (max_le hrT (hr0.trans hrT)) h2
          rw [max_eq_left hr0] at e2
          rw [ite_eq_left ⟨hr, hr0⟩, e, e2]
        · rw [ite_eq_right fun h => hr0 h.2]
          refine ite_eq_right fun h => hr0 ?_
          obtain ⟨t, ht, e⟩ := h
          have k := size_le_size ha le_rfl ht
          rwa [size_start ha.1, e] at k
      · rw [ite_eq_right hr, ite_eq_right fun h => hr h.1]
    have hEk : Known b.law (observed D) E := by
      refine ⟨D ⁻¹' Y, ⟨Y, hYm, rfl⟩, ?_⟩
      filter_upwards [hsize, hae, hTmk.ae_eq_mk, hpast] with f h1 h2 h3 h4
      have e1 : (D f).1.2 = offStopped (F₁ f) (T f) := rfl
      have h5 : (s0 : ℝ) ≤ T f → ((s0 : ℝ) ≤ T' f ↔
          ∀ m : ℚ, (m : ℝ) < s0 → Ψ m (offStopped (F₁ f) (T f)) ∉ W m) := fun hsT => by
        have h3' : T₁ n f = T' f := h3
        rw [← h3', h2]
        exact forall₂_congr fun m hm => by rw [h4 hsT m hm]
      simp only [hEdef, hY, hE₀, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_iInter, h1]
      rw [e1]
      exact and_congr_right fun _ => and_congr_right h5
    have hE : ∀ᵐ f ∂b.law, f ∈ E → q ≤ T f ∧ (s0 : ℝ) ≤ T f ∧ R f = s0 := by
      filter_upwards [hTmk.ae_eq_mk] with f h2 hf
      obtain ⟨k1, k2, k3⟩ := hf
      refine ⟨k1, k2, min_eq_right ?_⟩
      have h2' : T₁ n f = T' f := h2
      rw [h2']
      exact k3
    obtain ⟨M₁, hM₁⟩ := exists_lineMean hb hp hk h0 hu₁ hF₁ hR
    obtain ⟨g, hg, hge⟩ := mean_of_height hb hp hk h0 hu₁ hF₁ hN.fst hR hM₁ hq₀0
    set φ : (((ℚ → Option Curve) × Curve)) × ℤ × ℤ → Curve := fun x => C s0 x.1.2 with hφdef
    have hφ : Measurable φ := (hCm s0).comp hcx
    have hX : ∀ᵐ f ∂b.law, f ∈ E → offStopped (F₁ f) (R f) = φ (D f) := by
      filter_upwards [hE, line_good hF₁, hTr] with f h1 h2 h3 hf
      have k := h1 hf
      have e := hC s0 (F₁ f) h2.1.1 (T f) (max_le k.2.1 (hs00.le.trans k.2.1)) h3
      rw [max_eq_left hs00.le] at e
      rw [k.2.2]
      exact e
    set ψ : (((ℚ → Option Curve) × Curve)) × ℤ × ℤ → Fld b.U :=
      fun x => g (φ x, if b.U = ⊤ then 0 else x.2.1) with hψdef
    have hψ : Measurable ψ := by
      refine hg.comp (hφ.prodMk ?_)
      split_ifs
      · exact measurable_const
      · exact measurable_fst.comp measurable_snd
    have hYM : ∀ᵐ f ∂b.law, f ∈ E → b.gauge.pin (M₁ f) = ψ (D f) := by
      filter_upwards [hge, hE, hX, href] with f h1 h2 h3 h4 hf
      have k : q₀ ≤ R f := by
        rw [(h2 hf).2.2]
        exact h0s'
      rw [h1 k, h3 hf]
      show g (φ (D f), _) = g (φ (D f), _)
      congr 2
      by_cases hU : b.U = ⊤
      · rw [ite_eq_left hU, ite_eq_left hU]
      · have e : (D f).2.1 = N₁ (refSize (F₁ f) q) f := by
          show (seenHeights b (N₁ (refSize (F₁ f) q) f) (N₂ (refSize (F₂ f) 1) f)).1 = _
          unfold seenHeights
          rw [ite_eq_right hU]
        rw [ite_eq_right hU, ite_eq_right hU, e, h4 (h2 hf).1]
    have hK : ∀ᵐ f ∂b.law, f ∈ E → offSet (offStopped (F₁ f) (R f)) ⊆ S f := by
      filter_upwards [hE, line_good hF₁, hTr] with f h1 h2 h3 hf
      have k := h1 hf
      have ha := h2.1
      have hT1 := (offTime_least ha.1 h3).1
      have hT0 : 0 < offTime (F₁ f) (T f) := by
        rcases hT1.1.eq_or_lt with h | h
        · have h' := hT1.2
          rw [← h, size_start ha.1] at h'
          linarith [k.2.1]
        · exact h
      have eK : offHit (offStopped (F₁ f) (T f)) = (F₁ f).pos '' Icc 0 (offTime (F₁ f) (T f)) := by
        have e := PrintedP5B8Var.offHit_reached ha hT0
        rwa [hT1.2] at e
      rw [k.2.2]
      refine Subset.trans ?_ (subset_union_right (s := offWhole (F₂ f).sample))
      show _ ⊆ offHit (offStopped (F₁ f) (T f))
      rw [eK, offSet_stopped ha.1]
      exact image_mono (Icc_subset_Icc le_rfl
        (le_offTime ha h3 ((offTime_least ha.1 (hit_below ha.1 hs00.le k.2.1 h3)).1.2.le.trans k.2.1)))
    have res := carry hb hk hp hF₁ hM₁ hD (A := fun f => win (points b.U \ S f)) (S := S) hA hEm hE₀m
      inter_subset_left hEk (M := M) hM hφ hX hψ hYM hK
    obtain ⟨m, -, -, hread⟩ := hN.fst.line R hR M₁ hM₁
    filter_upwards [res, hread _ hq₀0, hE, line_good hF₁, hTmk.ae_eq_mk] with
      f h1 h2 h3 h4 h6 _ hqT hsT hsT1
    have hfE : f ∈ E := by
      refine ⟨hqT, hsT, ?_⟩
      have h6' : T₁ n f = T' f := h6
      show (s0 : ℝ) ≤ T' f
      rw [← h6']
      exact hsT1
    have hRf := (h3 hfE).2.2
    have k : q₀ ≤ R f := by
      rw [hRf]
      exact h0s'
    have hoff := offLine_shift (h2 k).offLine (-(N₁ q₀ f + m f))
    have ec : (((N₁ q₀ f + m f : ℤ) : ℝ) * period p.q + ((-(N₁ q₀ f + m f) : ℤ) : ℝ) * period p.q) = 0 := by
      push_cast
      ring
    rw [ec, hRf] at hoff
    have := h1 hfE (Icc 0 (offTime (F₁ f) s0)) v₁ 0 (fun t ht => by
      rw [hRf, offSet_stopped h4.1.1]
      exact mem_image_of_mem _ ht)
    rw [hRf] at this
    exact this hoff
  have all : ∀ᵐ f ∂b.law, ∀ (s0 : ℚ) (n : ℕ), q₀ ≤ (s0 : ℝ) → q ≤ T f → (s0 : ℝ) ≤ T f → (s0 : ℝ) ≤ T₁ n f →
      offLine p (F₁ f) (Icc 0 (offTime (F₁ f) s0)) v₁ 0 (S f) (M f) :=
    ae_all_iff.2 fun s0 => ae_all_iff.2 fun n => key s0 n
  -- the values for the stopped line itself, which give the rays of the arcs that end at the stop
  have whole : ∀ n, ∃ M₁ : Fld b.U → Fld b.U, ∃ m : Fld b.U → ℤ, ∀ᵐ f ∂b.law, q₀ ≤ T₁ n f →
      offRead p W₁ q₀ (F₁ f) (Icc 0 (offTime (F₁ f) (T₁ n f))) v₁ ((N₁ q₀ f + m f : ℤ) * period p.q)
        (offSet (offStopped (F₁ f) (T₁ n f))) (M₁ f) := by
    intro n
    obtain ⟨M₁, hM₁⟩ := exists_lineMean hb hp hk h0 hu₁ hF₁ (hT₁ n)
    obtain ⟨m, -, -, hread⟩ := hN.fst.line (T₁ n) (hT₁ n) M₁ hM₁
    exact ⟨M₁, m, hread _ hq₀0⟩
  choose M₁ m hwhole using whole
  filter_upwards [all, line_good hF₁, he₁, hTr, ae_all_iff.2 hwhole,
    ae_all_iff.2 fun n => (hT₁ n).2] with f h1 h2 h3 h4 h5 h6 hqT
  have ha := h2.1
  set ts := offTime (F₁ f) (T f) with hts
  have hts1 := (offTime_least ha.1 h4).1
  have hq₀T : q₀ ≤ T f := hj₀m.trans hqT
  -- every arc which ends before the stop
  have before : ∀ r < ts, offLine p (F₁ f) (Icc 0 r) v₁ 0 (S f) (M f) := by
    intro r hr s r' hsr hJ hi
    have h0s : 0 ≤ s := (hJ (left_mem_Icc.2 hsr.le)).1
    have h0r : 0 ≤ r' := h0s.trans hsr.le
    have hr'ts : r' < ts := (hJ (right_mem_Icc.2 hsr.le)).2.trans_lt hr
    obtain ⟨tq, htq, htqe⟩ := hit_below ha.1 hq₀0.le hq₀T h4
    set t' : ℝ := (max r' 0 + ts) / 2 with ht'
    have hm0 : max r' 0 = r' := max_eq_left h0r
    have hrt : r' < t' := by rw [ht', hm0]; linarith
    have htt : t' < ts := by rw [ht', hm0]; linarith
    have h0t : 0 ≤ t' := h0r.trans hrt.le
    have hlt : (F₁ f).size t' < T f := (size_lt ha h0t htt).trans_eq hts1.2
    have hcase : ∃ s0 : ℚ, q₀ ≤ (s0 : ℝ) ∧ (s0 : ℝ) ≤ T f ∧ (F₁ f).size r' ≤ s0 ∧
        ∃ t'' : ℝ, 0 ≤ t'' ∧ (s0 : ℝ) ≤ (F₁ f).size t'' := by
      by_cases hlow : (F₁ f).size r' < q₀
      · refine ⟨unit j₀, (cast_unit j₀).ge, (cast_unit j₀).le.trans hq₀T, ?_, tq, htq, ?_⟩
        · rw [cast_unit]
          exact hlow.le
        · rw [cast_unit]
          exact htqe.ge
      · obtain ⟨s0, hs1, hs2⟩ := exists_rat_btwn (size_lt ha h0r hrt)
        exact ⟨s0, (not_lt.1 hlow).trans hs1.le, (hs2.trans hlt).le, hs1.le, t', h0t, hs2.le⟩
    obtain ⟨s0, k1, k2, k3, t'', ht'', k4⟩ := hcase
    obtain ⟨n, hn⟩ := (h3 t'' ht'').exists
    have hs00 : (0 : ℝ) ≤ s0 := hq₀0.le.trans k1
    have hreach := hit_below ha.1 hs00 k2 h4
    have hrs : r' ≤ offTime (F₁ f) s0 := le_offTime ha hreach k3
    exact h1 s0 n k1 hqT k2 (k4.trans hn) s r' hsr (Icc_subset_Icc h0s hrs) hi
  -- every arc up to the stop
  intro s r hsr hJ hi
  have h0s : 0 ≤ s := (hJ (left_mem_Icc.2 hsr.le)).1
  have hrts : r ≤ ts := (hJ (right_mem_Icc.2 hsr.le)).2
  rcases hrts.lt_or_eq with hlt | heq
  · exact before r hlt s r hsr (Icc_subset_Icc h0s le_rfl) hi
  -- the arc ends at the stop: its ray is read from a mean of a longer stopped line
  obtain ⟨tq, htq, htqe⟩ := hit_below ha.1 hq₀0.le hq₀T h4
  have h0r : 0 ≤ r := h0s.trans hsr.le
  set t' : ℝ := max r tq + 1 with ht'
  have hrt : r < t' := by linarith [le_max_left r tq]
  have htt : tq < t' := by linarith [le_max_right r tq]
  have h0t : 0 ≤ t' := h0r.trans hrt.le
  obtain ⟨n, hn⟩ := (h3 t' h0t).exists
  have hq₀n : q₀ ≤ T₁ n f := (htqe.ge.trans (size_lt ha htq htt).le).trans hn
  have hreach : ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T₁ n f := (h6 n).2
  have hrn : r ≤ offTime (F₁ f) (T₁ n f) := le_offTime ha hreach ((size_lt ha h0r hrt).le.trans hn)
  obtain ⟨c1, c2, c3, -⟩ := h5 n hq₀n s r hsr (Icc_subset_Icc h0s hrn) hi
  have hSsub : (F₁ f).pos '' Icc 0 r ⊆ S f := by
    have hT0 : 0 < ts := h0s.trans_lt (hsr.trans_le hrts)
    have eK : offHit (offStopped (F₁ f) (T f)) = (F₁ f).pos '' Icc 0 ts := by
      have e := PrintedP5B8Var.offHit_reached ha hT0
      rwa [hts1.2] at e
    refine Subset.trans ?_ (subset_union_right (s := offWhole (F₂ f).sample))
    show _ ⊆ offHit (offStopped (F₁ f) (T f))
    rw [eK, heq]
  obtain ⟨k, hk'⟩ := offArc_end hp.1 hk ha.1 h0s hsr hi (v := v₁) (M := M f) hSsub
    (fun r' hr' => before r' (hr'.trans_eq heq)) c1 c2 c3
  exact ⟨_, _, k, c1, c2, c3, hk'⟩

/-- **Line 2.** On the event `q ≤ T` the mean has the flow line values on all of line 2. -/
theorem lineTwo {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (_hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (_hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (_hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (_he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (hTm : Measurable T)
    (_hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (_hq : 0 < q) (M : Fld b.U → Fld b.U) (hM : SplitStopped b F₁ F₂ T N₁ N₂ q M) :
    ∀ᵐ f ∂b.law, q ≤ T f →
      offLine p (F₂ f) (Ici 0) v₂ 0 (offBoth (stoppedLines b F₁ F₂ T f)) (M f) := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (hb.imp (fun h => h.1) id) hp ⟨hp.1, hk⟩
  set E₀ : Set (Fld b.U) := {f | q ≤ T f} with hE₀
  have hE₀m : MeasurableSet E₀ := measurableSet_le measurable_const hTm
  set D := stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q) with hDdef
  have hD : AEMeasurable D b.law := by
    refine (PrintedP5B8Steps.aemeasurable_stoppedLines hF₁ hF₂ hTm hTr).prodMk ?_
    have m1 := aemeasurable_height (PrintedP5B8Steps.aemeasurable_sample hF₁) hN.fst.meas q
    have m2 := aemeasurable_height (PrintedP5B8Steps.aemeasurable_sample hF₂) hN.snd.meas 1
    by_cases hU : b.U = ⊤
    · have e : stoppedHeights b F₁ F₂ N₁ N₂ q
          = fun f => (N₁ (refSize (F₁ f) q) f - N₂ (refSize (F₂ f) 1) f, 0) := funext fun f => by
        unfold stoppedHeights seenHeights
        rw [ite_eq_left hU]
      rw [e]
      exact (m1.sub m2).prodMk aemeasurable_const
    · have e : stoppedHeights b F₁ F₂ N₁ N₂ q
          = fun f => (N₁ (refSize (F₁ f) q) f, N₂ (refSize (F₂ f) 1) f) := funext fun f => by
        unfold stoppedHeights seenHeights
        rw [ite_eq_right hU]
      rw [e]
      exact m1.prodMk m2
  set S : Fld b.U → Set ℂ := fun f => offBoth (stoppedLines b F₁ F₂ T f) with hS
  have hA : ∀ᵐ f ∂b.law, points (win (points b.U \ S f)) = points b.U \ S f := by
    filter_upwards [hF₁.2] with f hf
    exact (b.U.isOpen.sdiff (isClosed_offBoth (F₂ := F₂) (T := T) hf.1.1.1)).interior_eq
  have key : ∀ (s0 : ℚ) (j n : ℕ), ∀ᵐ f ∂b.law, 0 < (s0 : ℝ) → 1 / ((j : ℝ) + 1) ≤ s0 → q ≤ T f →
      idx 1 (F₂ f).sample = j → (F₂ f).sample (unit j) ≠ none → (s0 : ℝ) ≤ T₂ n f →
      offLine p (F₂ f) (Icc 0 (offTime (F₂ f) s0)) v₂ 0 (S f) (M f) := by
    intro s0 j n
    by_cases h0s : ¬ (0 < (s0 : ℝ) ∧ 1 / ((j : ℝ) + 1) ≤ s0)
    · exact ae_of_all _ fun f h1 h2 => (h0s ⟨h1, h2⟩).elim
    have h0s' := not_not.1 h0s
    set R : Fld b.U → ℝ := fun f => min (T₂ n f) s0 with hRdef
    have hR : LineStop b F₂ R := lineStop_min ((line_good hF₂).mono fun f h => h.1) (hT₂ n) h0s'.1
    obtain ⟨W, hW, hae⟩ := stop_ge (hT₂ n) s0
    have hTmk := (hT₂ n).1.1
    set T' : Fld b.U → ℝ := hTmk.mk _ with hT'
    have hDm := hD.measurable_mk
    set Dm := hD.mk D with hDmdef
    set E : Set (Fld b.U) := E₀ ∩ ({f | idx 1 (Dm f).1.1 = j} ∩ {f | (Dm f).1.1 (unit j) ≠ none} ∩
      {f | (s0 : ℝ) ≤ T' f}) with hEdef
    have hsm : Measurable fun f => (Dm f).1.1 := measurable_fst.comp (measurable_fst.comp hDm)
    have hEm : MeasurableSet E :=
      hE₀m.inter (((((measurable_idx 1).comp hsm) (measurableSet_singleton j)).inter
        (meas_isSome.preimage ((measurable_pi_apply (unit j)).comp hsm))).inter
        (measurableSet_le measurable_const hTmk.measurable_mk))
    have hDs : ∀ᵐ f ∂b.law, (Dm f).1.1 = (F₂ f).sample ∧ curveSize (Dm f).1.2 = T f := by
      filter_upwards [hD.ae_eq_mk, line_good hF₁, hTr] with f h1 h2 h3
      have h1' : D f = Dm f := h1
      rw [← h1']
      exact ⟨rfl, curveSize_stopped h2.1.1 h3⟩
    set Φ : ℚ → (ℚ → Option Curve) → (ℚ → Option Curve) :=
      fun m X r => if (r : ℝ) ≤ (m : ℝ) then X r else none with hΦ
    have hΦm : ∀ m, Measurable (Φ m) := fun m => by
      refine Measurable.of_eval fun r => ?_
      by_cases h : (r : ℝ) ≤ (m : ℝ)
      · simp only [hΦ, ite_eq_left h]
        exact measurable_pi_apply r
      · simp only [hΦ, ite_eq_right h]
        exact measurable_const
    set Y : Set ((((ℚ → Option Curve) × Curve)) × ℤ × ℤ) :=
      {x | q ≤ curveSize x.1.2} ∩ ({x | idx 1 x.1.1 = j} ∩ {x | x.1.1 (unit j) ≠ none} ∩
        ⋂ m : ℚ, ⋂ _ : (m : ℝ) < s0, {x | Φ m x.1.1 ∉ W m}) with hY
    have hxs : Measurable fun x : (((ℚ → Option Curve) × Curve)) × ℤ × ℤ => x.1.1 :=
      measurable_fst.comp measurable_fst
    have hYm : MeasurableSet Y :=
      (measurableSet_le measurable_const (measurable_curveSize.comp (measurable_snd.comp measurable_fst))).inter
        (((((measurable_idx 1).comp hxs) (measurableSet_singleton j)).inter
          (meas_isSome.preimage ((measurable_pi_apply (unit j)).comp hxs))).inter
          (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (((hΦm m).comp hxs) (hW m)).compl))
    have hEk : Known b.law (observed D) E := by
      refine ⟨D ⁻¹' Y, ⟨Y, hYm, rfl⟩, ?_⟩
      filter_upwards [hDs, hD.ae_eq_mk, hae, hTmk.ae_eq_mk] with f h1 h2 h3 h4
      have e1 : (D f).1.1 = (F₂ f).sample := rfl
      have e2 : curveSize (D f).1.2 = T f := by rw [h2]; exact h1.2
      have h3' : (s0 : ℝ) ≤ T' f ↔ ∀ m : ℚ, (m : ℝ) < s0 → Φ m (F₂ f).sample ∉ W m := by
        have h4' : T₂ n f = T' f := h4
        rw [← h4']
        exact h3
      simp only [hEdef, hY, hE₀, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_iInter, e1, e2, h1.1, h3']
    have hE : ∀ᵐ f ∂b.law, f ∈ E → q ≤ T f ∧ idx 1 (F₂ f).sample = j ∧
        (∃ t : ℝ, 0 ≤ t ∧ (F₂ f).size t = 1 / ((j : ℝ) + 1)) ∧ R f = s0 := by
      filter_upwards [hDs, hTmk.ae_eq_mk] with f h1 h2 hf
      obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := hf
      rw [mem_ofPred_eq, h1.1] at k2 k3
      refine ⟨k1, k2, (sample_ne _ _).1 k3, min_eq_right ?_⟩
      have h2' : T₂ n f = T' f := h2
      rw [h2']
      exact k4
    have hreach : ∀ᵐ f ∂b.law, f ∈ E → ∃ t : ℝ, 0 ≤ t ∧ (F₂ f).size t = s0 := by
      filter_upwards [hE, hR.2] with f h1 h2 hf
      obtain ⟨t, ht, e⟩ := h2.2
      exact ⟨t, ht, e.trans (h1 hf).2.2.2⟩
    obtain ⟨M₁, hM₁⟩ := exists_lineMean hb hp hk h0 hu₂ hF₂ hR
    have hq' : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨g, hg, hge⟩ := mean_of_height hb hp hk h0 hu₂ hF₂ hN.snd hR hM₁ hq'
    set φ : (((ℚ → Option Curve) × Curve)) × ℤ × ℤ → Curve := fun x => (x.1.1 s0).getD x.1.2 with hφdef
    have hφ : Measurable φ :=
      meas_getD.comp (((measurable_pi_apply s0).comp hxs).prodMk (measurable_snd.comp measurable_fst))
    have hX : ∀ᵐ f ∂b.law, f ∈ E → offStopped (F₂ f) (R f) = φ (D f) := by
      filter_upwards [hE, hreach] with f h1 h2 hf
      have e : (F₂ f).sample s0 = some (offStopped (F₂ f) s0) := ite_eq_left (h2 hf)
      show _ = ((F₂ f).sample s0).getD _
      rw [e, (h1 hf).2.2.2]
      rfl
    set ψ : (((ℚ → Option Curve) × Curve)) × ℤ × ℤ → Fld b.U :=
      fun x => g (φ x, if b.U = ⊤ then 0 else x.2.2) with hψdef
    have hψ : Measurable ψ := by
      refine hg.comp (hφ.prodMk ?_)
      split_ifs
      · exact measurable_const
      · exact measurable_snd.comp measurable_snd
    have href : ∀ᵐ f ∂b.law, f ∈ E → refSize (F₂ f) 1 = 1 / ((j : ℝ) + 1) := by
      filter_upwards [hE] with f h1 hf
      rw [refSize_idx, (h1 hf).2.1]
    have hYM : ∀ᵐ f ∂b.law, f ∈ E → b.gauge.pin (M₁ f) = ψ (D f) := by
      filter_upwards [hge, hE, hX, href] with f h1 h2 h3 h4 hf
      have k : 1 / ((j : ℝ) + 1) ≤ R f := by
        rw [(h2 hf).2.2.2]
        exact h0s'.2
      rw [h1 k, h3 hf]
      show g (φ (D f), _) = g (φ (D f), _)
      congr 2
      by_cases hU : b.U = ⊤
      · rw [ite_eq_left hU, ite_eq_left hU]
      · have e : (D f).2.2 = N₂ (refSize (F₂ f) 1) f := by
          show (seenHeights b (N₁ (refSize (F₁ f) q) f) (N₂ (refSize (F₂ f) 1) f)).2 = _
          unfold seenHeights
          rw [ite_eq_right hU]
        rw [ite_eq_right hU, ite_eq_right hU, e, h4 hf]
    have hK : ∀ᵐ f ∂b.law, f ∈ E → offSet (offStopped (F₂ f) (R f)) ⊆ S f := by
      filter_upwards [hE, hreach] with f h1 h2 hf
      have e : (F₂ f).sample s0 = some (offStopped (F₂ f) s0) := ite_eq_left (h2 hf)
      rw [(h1 hf).2.2.2]
      refine Subset.trans ?_ subset_union_left
      refine Subset.trans ?_ subset_closure
      intro z hz
      exact mem_iUnion.2 ⟨s0, mem_iUnion₂.2 ⟨_, e, hz⟩⟩
    have res := carry hb hk hp hF₂ hM₁ hD (A := fun f => win (points b.U \ S f)) (S := S) hA hEm hE₀m
      inter_subset_left hEk (M := M) hM hφ hX hψ hYM hK
    obtain ⟨m, -, -, hread⟩ := hN.snd.line R hR M₁ hM₁
    filter_upwards [res, hread _ hq', hE, line_good hF₂, hDs, hTmk.ae_eq_mk, href] with
      f h1 h2 h3 h4 h5 h6 h7 _ _ hqT hidx hsm' hsT
    have hfE : f ∈ E := by
      refine ⟨hqT, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ofPred_eq, h5.1]
        exact hidx
      · rw [mem_ofPred_eq, h5.1]
        exact hsm'
      · have h6' : T₂ n f = T' f := h6
        show (s0 : ℝ) ≤ T' f
        rw [← h6']
        exact hsT
    have hRf := (h3 hfE).2.2.2
    have k : 1 / ((j : ℝ) + 1) ≤ R f := by
      rw [hRf]
      exact h0s'.2
    have hoff := offLine_shift (h2 k).offLine (-(N₂ (1 / ((j : ℝ) + 1)) f + m f))
    have ec : (((N₂ (1 / ((j : ℝ) + 1)) f + m f : ℤ) : ℝ) * period p.q
        + ((-(N₂ (1 / ((j : ℝ) + 1)) f + m f) : ℤ) : ℝ) * period p.q) = 0 := by
      push_cast
      ring
    rw [ec, hRf] at hoff
    have := h1 hfE (Icc 0 (offTime (F₂ f) s0)) v₂ 0 (fun t ht => by
      rw [hRf, offSet_stopped h4.1.1]
      exact mem_image_of_mem _ ht)
    rw [hRf] at this
    exact this hoff
  have all : ∀ᵐ f ∂b.law, ∀ (s0 : ℚ) (j n : ℕ), 0 < (s0 : ℝ) → 1 / ((j : ℝ) + 1) ≤ s0 → q ≤ T f →
      idx 1 (F₂ f).sample = j → (F₂ f).sample (unit j) ≠ none → (s0 : ℝ) ≤ T₂ n f →
      offLine p (F₂ f) (Icc 0 (offTime (F₂ f) s0)) v₂ 0 (S f) (M f) :=
    ae_all_iff.2 fun s0 => ae_all_iff.2 fun j => ae_all_iff.2 fun n => key s0 j n
  filter_upwards [all, line_good hF₂, he₂, (hT₂ 0).2] with f h1 h2 h3 h4 hqT
  have ha := h2.1
  intro s r hsr hJ hi
  have h0s : 0 ≤ s := hJ (left_mem_Icc.2 hsr.le)
  have h0r : 0 ≤ r := h0s.trans hsr.le
  -- the first reference size which the line reaches
  set J : Set ℕ := {j : ℕ | 1 / ((j : ℝ) + 1) ≤ 1 ∧ (F₂ f).sample (unit j) ≠ none} with hJdef
  have hJne : J.Nonempty := by
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min h4.1 one_pos)
    refine ⟨j, (hj.le.trans (min_le_right _ _)), (sample_ne _ _).2 ?_⟩
    exact hit_below ha.1 (by positivity) (hj.le.trans (min_le_left _ _)) h4.2
  have hjm : sInf J ∈ J := Nat.sInf_mem hJne
  set j := sInf J with hj
  obtain ⟨tj, htj, htje⟩ := (sample_ne _ _).1 hjm.2
  set t' : ℝ := max r tj + 1 with ht'
  have hrt : r < t' := by linarith [le_max_left r tj]
  have htt : tj < t' := by linarith [le_max_right r tj]
  have h1t : max ((F₂ f).size r) (1 / ((j : ℝ) + 1)) < (F₂ f).size t' :=
    max_lt (size_lt ha h0r hrt) (htje ▸ size_lt ha htj htt)
  obtain ⟨s0, hs1, hs2⟩ := exists_rat_btwn h1t
  obtain ⟨n, hn⟩ := (h3 t' (h0r.trans hrt.le)).exists
  have hs0 : (0 : ℝ) < s0 := lt_trans (by positivity) (lt_of_le_of_lt (le_max_right _ _) hs1)
  have hreach : ∃ t : ℝ, 0 ≤ t ∧ (F₂ f).size t = s0 :=
    hit_below ha.1 hs0.le hs2.le ⟨t', h0r.trans hrt.le, rfl⟩
  have hrs : r ≤ offTime (F₂ f) s0 := le_offTime ha hreach (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hs1))
  exact h1 s0 j n hs0 (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs1)) hqT rfl hjm.2 (hs2.le.trans hn)
    s r hsr (Icc_subset_Icc h0s hrs) hi

end PrintedP5B9Lines

open PrintedP5B9Lines in
/-- Every mean which splits the field on the event `q ≤ T` has the outer data there, and the flow
line values on line 1 up to the size `T` and on all of line 2. -/
theorem lines_stopped {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (hTm : Measurable T)
    (hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (hq : 0 < q) (M : Fld b.U → Fld b.U) (hM : SplitStopped b F₁ F₂ T N₁ N₂ q M) :
    ∀ᵐ f ∂b.law, q ≤ T f →
      let S := offBoth (stoppedLines b F₁ F₂ T f)
      offOuter b.U b.m S (M f) ∧
        offLine p (F₁ f) (Icc 0 (offTime (F₁ f) (T f))) v₁ 0 S (M f) ∧
        offLine p (F₂ f) (Ici 0) v₂ 0 S (M f) := by
  filter_upwards [outer hb hp hk hF₁ hTm hM,
    lineOne hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hTm hT hTr hq M hM,
    lineTwo hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hTm hT hTr hq M hM] with f h1 h2 h3 hf
  exact ⟨h1 hf, h2 hf, h3 hf⟩

end IGBlueprint.PrintedP5
