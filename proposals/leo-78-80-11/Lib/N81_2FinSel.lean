import IGBlueprint.Lib.N81_2FinSelA

/-!
# Node 81.2: the selected transitions of the deep trials, part 2

Taken over from `81.2/Root81_2Initial4.lean` of the other group (lines 2957 to 3610), text and names unchanged; what the library has already is left out.
-/

section SelSupplier3
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.SelSupplier3
open IGBlueprint IGBlueprint.AnnularCut

/-! ## One family of trials -/

/-- What one deep family gives: trial level facts and the joint law of (data cut, crossing). -/
structure Family (p : PairParameters) (ν : Measure (OuterObservation × DirectedPair))
    (Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut) (cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut)
    (L : ℝ) where
  P : Measure OuterTrial
  prob : IsProbabilityMeasure P
  law : P.map (fun x => (x.observation, x.full)) = ν
  facts : ∀ᵐ x ∂P, x.success ∧ Good p x.data ∧ x.data.stubMark ∧ x.data.outer = x.observation ∧
    L < x.data.modulus
  κ : Kernel AnnularCut DirectedPair
  markov : IsMarkovKernel κ
  joint : (P.map OuterTrial.data) ⊗ₘ κ = P.map (fun x => (x.data, x.crossing))
  data_aemeas : AEMeasurable OuterTrial.data P
  cross_aemeas : AEMeasurable OuterTrial.crossing P
  sel : ∀ᵐ x ∂P, κ x.data = x.data.selected p
  psiae : ∀ s : ℝ, ∀ᵐ x ∂P, s ∈ Ioo 0 x.data.modulus → ∀ᵐ h ∂x.data.gaussian p,
    x.data.crossing (x.data.experiment p h) → x.data.unselectedGrowth p s h = Ψ s (x.data, x.data.experiment p h)
  psisucc : ∀ s : ℝ, ∀ᵐ x ∂P, s ∈ Ioo 0 x.data.modulus →
    Ψ s (x.data, x.crossing) = cutAt s (x.observation, x.full)

theorem family (p : PairParameters) (hp : p.good) (h791 : T791) (ν : Measure (OuterObservation × DirectedPair))
    (hν : IsProbabilityMeasure ν) (Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut)
    (cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut) (L : ℝ) (R : Measure OuterTrial)
    (hRf : IsFiniteMeasure R) (hok : OuterTrial.observationKernel p R)
    (hdeep : ∀ᵐ x ∂ R, x.test = true → L < x.data.modulus)
    (hlaw : (normalize (R.restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν)
    (h1Ψ : ∀ s : ℝ, ∀ᵐ x ∂ R, x.success → s ∈ Ioo 0 x.data.modulus → ∀ᵐ h ∂x.data.gaussian p,
      x.data.crossing (x.data.experiment p h) → x.data.unselectedGrowth p s h = Ψ s (x.data, x.data.experiment p h))
    (h2Ψ : ∀ s : ℝ, ∀ᵐ x ∂ R, x.success → s ∈ Ioo 0 x.data.modulus →
      Ψ s (x.data, x.crossing) = cutAt s (x.observation, x.full)) :
    Nonempty (Family p ν Ψ cutAt L) := by
  obtain ⟨-, htR, hm, hcond, -⟩ := hok
  set S := R.restrict {x : OuterTrial | x.test = true} with hS
  have hne : normalize S ≠ 0 := by
    intro h0
    rw [h0, Measure.map_zero] at hlaw
    exact IsProbabilityMeasure.ne_zero ν hlaw.symm
  have hmeas : Measurable (fun x : OuterTrial => (x.observation, x.full)) :=
    trial_tuple.fst.prodMk trial_tuple.snd.snd.snd.snd.fst
  have hprob : IsProbabilityMeasure (normalize S) := by
    refine ⟨?_⟩
    have h1 : (normalize S) univ = ν univ := by
      rw [← hlaw, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ]
    rw [h1, measure_univ]
  have hac : normalize S ≪ S := by
    unfold normalize
    exact Measure.smul_absolutelyContinuous
  have hfacts : ∀ᵐ x ∂normalize S, x.success ∧ Good p x.data ∧ x.data.stubMark ∧
      x.data.outer = x.observation ∧ L < x.data.modulus := by
    refine hac.ae_le ?_
    have h2 : ∀ᵐ x ∂S, x.test = true := ae_restrict_mem test_set
    filter_upwards [h2, ae_restrict_of_ae htR, hm, ae_restrict_of_ae hdeep] with x a b c d
    have hsu := b.1 a
    obtain ⟨hobs, hmk, hsep, hstub, -⟩ := id hsu
    exact ⟨hsu, ⟨hmk, hsep, hobs ▸ c⟩, hstub, hobs.symm, d a⟩
  obtain ⟨K, hK, htwo⟩ := hcond
  have : Nonempty DirectedPair := ⟨(Curve.const (pt 0), Curve.const (pt 0))⟩
  obtain ⟨κ, hM, hae, hjoint⟩ := given_kernel hK
  refine ⟨⟨normalize S, hprob, hlaw, hfacts, κ, hM, hjoint, hK.1, hK.2.1, ?_, fun s => ?_, fun s => ?_⟩⟩
  have h3 : ∀ᵐ d ∂(normalize S).map OuterTrial.data, d.twoRules p (κ d) := by
    filter_upwards [htwo, hae] with d a b
    rw [b]; exact a
  filter_upwards [ae_of_ae_map hK.1 h3, hfacts] with x a b
  exact (h791 p _ hp b.2.1.1 b.2.1.2.1 b.2.1.2.2).2.2.2.2.1 _ a
  · filter_upwards [hac.ae_le (ae_restrict_of_ae (h1Ψ s)), hfacts] with x a b
    exact a b.1
  · filter_upwards [hac.ae_le (ae_restrict_of_ae (h2Ψ s)), hfacts] with x a b
    exact a b.1

/-! ## cut_map (law form), levels, identity -/

section Main
variable {p : PairParameters} (hp : p.good) (h791 : T791) (h801 : T801) (hGB : GoodBorelAE p) (hCB : CrossingBorel)
  (hGP : GaussianProb p)
  {ν : Measure (OuterObservation × DirectedPair)} (hD : DeepTrials p ν)
  {κ : OuterObservation → Measure DirectedPair} (hκ : Disint ν κ)
  {Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut} {cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut}
  (hΨ : ∀ s, Measurable (Ψ s)) (hcut : ∀ s, Measurable (cutAt s))

/-- The law of the cut of modulus `s` given the observation. -/
def cutKernel (hκ : Disint ν κ) (hcut : ∀ s, Measurable (cutAt s)) (s : ℝ) :
    Kernel OuterObservation AnnularCut where
  toFun M := (κ M).map (fun y => cutAt s (M, y))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hm : ∀ M : OuterObservation, Measurable fun y : DirectedPair => cutAt s (M, y) :=
      fun M => (hcut s).comp measurable_prodMk_left
    simp only [Measure.map_apply (hm _) hA]
    have : ∀ M, IsProbabilityMeasure (κ M) := hκ.1
    let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
    have : IsMarkovKernel k := ⟨hκ.1⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := k) ((hcut s) hA)

theorem cutKernel_markov (s : ℝ) : IsMarkovKernel (cutKernel hκ hcut s) := by
  refine ⟨fun M => ?_⟩
  have := hκ.1 M
  have hm : Measurable fun y : DirectedPair => cutAt s (M, y) := (hcut s).comp measurable_prodMk_left
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this

theorem cut_disint (s : ℝ) {f : OuterObservation × AnnularCut → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ M, ∫⁻ J, f (M, J) ∂cutKernel hκ hcut s M ∂ν.map Prod.fst = ∫⁻ z, f (z.1, cutAt s z) ∂ν := by
  have hm : Measurable fun M : OuterObservation => (κ M).map (Prod.mk M) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.map_apply measurable_prodMk_left hA]
    let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
    have : IsMarkovKernel k := ⟨hκ.1⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := k) hA
  have hF : Measurable fun z : OuterObservation × DirectedPair => f (z.1, cutAt s z) :=
    hf.comp (measurable_fst.prodMk (hcut s))
  conv_rhs => rw [hκ.2.2]
  rw [Measure.lintegral_bind hm.aemeasurable hF.aemeasurable]
  refine lintegral_congr fun M => ?_
  have hc : Measurable fun y : DirectedPair => cutAt s (M, y) := (hcut s).comp measurable_prodMk_left
  change ∫⁻ J, f (M, J) ∂(κ M).map (fun y => cutAt s (M, y)) = _
  rw [lintegral_map (show Measurable fun J => f (M, J) from hf.comp measurable_prodMk_left) hc,
    lintegral_map hF measurable_prodMk_left]

include hp h791 hGB hCB hGP hκ hcut hΨ

/-- cut_map in the form that is used: the law of the cut given the data cut is the weighted growth law. -/
theorem cut_law {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) {f : OuterObservation × AnnularCut → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ M, ∫⁻ J, f (M, J) ∂cutKernel hκ hcut s M ∂ν.map Prod.fst =
      ∫⁻ x, ∫⁻ J, f (x.data.outer, J) ∂selectedGrowth p x.data s ∂F.P := by
  have := F.prob
  have := F.markov
  have hmeas : Measurable (fun x : OuterTrial => (x.observation, x.full)) :=
    trial_tuple.fst.prodMk trial_tuple.snd.snd.snd.snd.fst
  have hF : Measurable fun z : OuterObservation × DirectedPair => f (z.1, cutAt s z) :=
    hf.comp (measurable_fst.prodMk (hcut s))
  set Q : AnnularCut × DirectedPair → ℝ≥0∞ := fun w => f (w.1.outer, Ψ s w) with hQ
  have hQm : Measurable Q := hf.comp ((meas_outer.comp measurable_fst).prodMk (hΨ s))
  have h1 : ∫⁻ z, f (z.1, cutAt s z) ∂ν = ∫⁻ x, Q (x.data, x.crossing) ∂F.P := by
    refine ((congrArg (fun μ : Measure (OuterObservation × DirectedPair) => ∫⁻ z, f (z.1, cutAt s z) ∂μ)
      F.law.symm).trans (lintegral_map hF hmeas)).trans ?_
    refine lintegral_congr_ae ?_
    filter_upwards [F.facts, F.psisucc s] with x hx hsc
    have hsx : s ∈ Ioo 0 x.data.modulus := ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩
    change f (x.observation, cutAt s (x.observation, x.full)) = f (x.data.outer, Ψ s (x.data, x.crossing))
    rw [hsc hsx, hx.2.2.2.1]
  have h2 : ∫⁻ x, Q (x.data, x.crossing) ∂F.P = ∫⁻ d, ∫⁻ y, Q (d, y) ∂F.κ d ∂F.P.map OuterTrial.data := by
    rw [← lintegral_map' hQm.aemeasurable (F.data_aemeas.prodMk F.cross_aemeas), ← F.joint,
      Measure.lintegral_compProd hQm]
  have h3 : ∫⁻ d, ∫⁻ y, Q (d, y) ∂F.κ d ∂F.P.map OuterTrial.data =
      ∫⁻ x, ∫⁻ y, Q (x.data, y) ∂F.κ x.data ∂F.P :=
    lintegral_map' (Measurable.lintegral_kernel_prod_right (κ := F.κ) (f := fun d y => Q (d, y)) hQm).aemeasurable F.data_aemeas
  rw [cut_disint hκ hcut s hf, h1, h2, h3]
  refine lintegral_congr_ae ?_
  filter_upwards [F.facts, F.sel, hsep, F.psiae s] with x hx hk hsx hae
  have hmod : s ∈ Ioo 0 x.data.modulus := ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩
  have hsm := selected_map hp h791 hGB hCB hGP (hΨ s) hx.2.1 hmod hsx
    (hae hmod)
  have hg : Measurable fun y : DirectedPair => Ψ s (x.data, y) := (hΨ s).comp measurable_prodMk_left
  rw [hk, ← hsm, lintegral_map (show Measurable fun J => f (x.data.outer, J) from
    hf.comp measurable_prodMk_left) hg]

/-- A null set for the law of the cut is null for the weighted growth law of almost every data cut, and conversely
for measurable sets. -/
theorem transfer {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) (hmsel : AEMeasurable (fun x : OuterTrial => selectedGrowth p x.data s) F.P)
    {H : Set AnnularCut} (hH : MeasurableSet H) :
    ((cutKernel hκ hcut s) ∘ₘ (ν.map Prod.fst)) H = 0 ↔ ∀ᵐ x ∂F.P, selectedGrowth p x.data s H = 0 := by
  have h := cut_law hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep
    (f := fun w => H.indicator 1 w.2) ((measurable_one.indicator hH).comp measurable_snd)
  simp only [lintegral_indicator_one hH] at h
  rw [Measure.bind_apply hH (cutKernel hκ hcut s).aemeasurable, h]
  exact lintegral_eq_zero_iff' ((Measure.measurable_coe hH).comp_aemeasurable hmsel)

omit hp h791 hGB hCB hGP hΨ in
theorem to_fibres (s : ℝ) {Q : AnnularCut → Prop}
    (h : ∀ᵐ J ∂(cutKernel hκ hcut s) ∘ₘ (ν.map Prod.fst), Q J) :
    ∀ᵐ M ∂ν.map Prod.fst, ∀ᵐ J ∂cutKernel hκ hcut s M, Q J := by
  obtain ⟨H, hsub, hH, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hH (cutKernel hκ hcut s).aemeasurable,
    lintegral_eq_zero_iff ((cutKernel hκ hcut s).measurable_coe hH)] at h0
  filter_upwards [h0] with M hM
  exact ae_iff.2 (measure_mono_null hsub hM)

omit hp h791 hGB hCB hGP hΨ hcut hκ in
theorem sel_aemeas (hΨ : ∀ s, Measurable (Ψ s)) {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ}
    (h : ∀ᵐ x ∂F.P, (F.κ x.data).map (fun y => Ψ s (x.data, y)) = selectedGrowth p x.data s) :
    AEMeasurable (fun x : OuterTrial => selectedGrowth p x.data s) F.P := by
  have := F.markov
  have hm : Measurable fun d : AnnularCut => (F.κ d).map (fun y => Ψ s (d, y)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hg : ∀ d : AnnularCut, Measurable fun y : DirectedPair => Ψ s (d, y) :=
      fun d => (hΨ s).comp measurable_prodMk_left
    simp only [Measure.map_apply (hg _) hA]
    exact Kernel.measurable_kernel_prodMk_left (κ := F.κ) ((hΨ s) hA)
  exact (hm.comp_aemeasurable F.data_aemeas).congr h

omit hκ hcut in
theorem sel_eq (hΨ : ∀ s, Measurable (Ψ s)) {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) :
    ∀ᵐ x ∂F.P, (F.κ x.data).map (fun y => Ψ s (x.data, y)) = selectedGrowth p x.data s := by
  filter_upwards [F.facts, F.sel, hsep, F.psiae s] with x hx hk hsx hae
  have hmod : s ∈ Ioo 0 x.data.modulus := ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩
  rw [hk]
  exact selected_map hp h791 hGB hCB hGP (hΨ s) hx.2.1 hmod hsx
    (hae hmod)

omit hκ hcut hΨ hCB hGP in
include h801 in
/-- For almost every level, growth of almost every data cut to that level is separated. -/
theorem levels_ae {L : ℝ} (F : Family p ν Ψ cutAt L) :
    ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂F.P, s ∈ Ioo 0 x.data.modulus → Sep p x.data s := by
  have := F.prob
  have hdm : AEMeasurable OuterTrial.data F.P := F.data_aemeas
  set d := hdm.mk OuterTrial.data with hd
  have hdmeas : Measurable d := hdm.measurable_mk
  have hde : OuterTrial.data =ᵐ[F.P] d := hdm.ae_eq_mk
  have hK : ∀ K : ℕ, ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) K)), ∀ᵐ x ∂F.P,
      s ∈ Ioo 0 x.data.modulus → Sep p x.data s := by
    intro K
    set lam := volume.restrict (Ioc (0 : ℝ) K) with hlam
    set Io := {w : OuterTrial × ℝ | w.2 ∈ Ioo 0 (d w.1).modulus} with hIo
    have hIom : MeasurableSet Io := by
      have h1 : MeasurableSet {w : OuterTrial × ℝ | 0 < w.2} := measurableSet_lt measurable_const measurable_snd
      have h2 : MeasurableSet {w : OuterTrial × ℝ | w.2 < (d w.1).modulus} :=
        measurableSet_lt measurable_snd (meas_modulus.comp (hdmeas.comp measurable_fst))
      exact h1.inter h2
    set m := (F.P.prod lam).restrict Io with hm
    set φ := fun w : OuterTrial × ℝ => (d w.1, w.2) with hφ
    have hφm : Measurable φ := (hdmeas.comp measurable_fst).prodMk measurable_snd
    have hdfst : ∀ᵐ w ∂F.P.prod lam, w.1.data = d w.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := F.P) (ν := lam)).ae hde
    have hgood : ∀ᵐ w ∂F.P.prod lam, Good p (d w.1) := by
      have h0 : ∀ᵐ x ∂F.P, Good p (d x) := by
        filter_upwards [F.facts, hde] with x hx he
        rw [← he]; exact hx.2.1
      exact (Measure.quasiMeasurePreserving_fst (μ := F.P) (ν := lam)).ae h0
    have hR : ∀ᵐ z ∂m.map φ, z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧ z.2 ∈ Ioo 0 z.1.modulus := by
      have : IsFiniteMeasure lam := by rw [hlam]; infer_instance
      have : IsFiniteMeasure m := by rw [hm]; infer_instance
      have hset : NullMeasurableSet {z : AnnularCut × ℝ | Good p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus} (m.map φ) := by
        have h1 : MeasurableSet {z : AnnularCut × ℝ | 0 < z.2} := measurableSet_lt measurable_const measurable_snd
        have h2 : MeasurableSet {z : AnnularCut × ℝ | z.2 < z.1.modulus} :=
          measurableSet_lt measurable_snd (meas_modulus.comp measurable_fst)
        exact (good_null_fst hGB _).inter (h1.inter h2).nullMeasurableSet
      have h1 : ∀ᵐ z ∂m.map φ, Good p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus := by
        refine ae_map_null hφm.aemeasurable hset ?_
        filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hIom] with w a b
        exact ⟨a, b⟩
      filter_upwards [h1] with z hz
      exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2, hz.2⟩
    have hex : ∃ I : AnnularCut, Good p I := by
      have : (ae F.P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero F.P)
      obtain ⟨x, hx⟩ := F.facts.exists
      exact ⟨x.data, hx.2.1⟩
    obtain ⟨I0, hI0⟩ := hex
    have hgm : AnnularCut.growthMeasurable p := (h791 p I0 hp hI0.1 hI0.2.1 hI0.2.2).2.2.2.2.2.2.1
    have hmeas := (hgm (m.map φ) inferInstance hR).1
    have hmeas' : AEMeasurable (fun w : OuterTrial × ℝ => (d w.1).growthLaw p w.2) m :=
      hmeas.comp_measurable hφm
    set g := fun w : OuterTrial × ℝ => (d w.1).growthLaw p w.2 {J | J.separated}ᶜ with hg
    have hgae : AEMeasurable g m :=
      (Measure.measurable_coe meas_separated.compl).comp_aemeasurable hmeas'
    set g' := hgae.mk g with hg'
    have hg'm : Measurable g' := hgae.measurable_mk
    have hgg : ∀ᵐ x ∂F.P, ∀ᵐ s ∂lam, (x, s) ∈ Io → g (x, s) = g' (x, s) :=
      Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hIom).1 hgae.ae_eq_mk)
    have hzero : ∀ᵐ x ∂F.P, ∀ᵐ s ∂lam, (x, s) ∈ Io → g (x, s) = 0 := by
      filter_upwards [F.facts, hde] with x hx he
      have hI : Good p x.data := hx.2.1
      have h3 := (h801 p hp x.data.outer hI.1.1 hI.2.2).2.2 x.data hI.1 hI.2.1 rfl
      have h4 : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo 0 x.data.modulus → g (x, s) = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioo] at h3
        filter_upwards [h3] with s hs hmem
        have h5 : Sep p x.data s := by
          refine (ae_map_iff (growth_aemeas hp h791 hI hmem) meas_separated).2 ?_
          filter_upwards [hs hmem] with h hh using hh.1
        have h6 := ae_iff.1 h5
        change (d x).growthLaw p s {J | J.separated}ᶜ = 0
        rw [← he]; exact h6
      filter_upwards [ae_restrict_of_ae h4] with s hs hmem
      have : s ∈ Ioo 0 x.data.modulus := by rw [he]; exact hmem
      exact hs this
    have hz' : ∀ᵐ w ∂F.P.prod lam, w ∈ Io → g' w = 0 := by
      have hset : MeasurableSet {w : OuterTrial × ℝ | w ∈ Io → g' w = 0} := by
        have e : {w : OuterTrial × ℝ | w ∈ Io → g' w = 0} = Ioᶜ ∪ g' ⁻¹' {0} := by
          ext w
          simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff]
          tauto
        rw [e]
        exact hIom.compl.union (hg'm (measurableSet_singleton 0))
      refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
      filter_upwards [hgg, hzero] with x a b
      filter_upwards [a, b] with s a b hmem
      rw [← a hmem]; exact b hmem
    have hnull : (F.P.prod lam) {w | w ∈ Io ∧ g w ≠ 0} = 0 := by
      have h1 : ∀ᵐ w ∂F.P.prod lam, w ∈ Io → g w = 0 := by
        filter_upwards [(ae_restrict_iff' hIom).1 hgae.ae_eq_mk, hz'] with w a b hmem
        rw [a hmem]; exact b hmem
      have h2 := ae_iff.1 h1
      simpa only [Classical.not_imp] using h2
    have hsw : ∀ᵐ w ∂lam.prod F.P, w.swap ∈ Io → g w.swap = 0 := by
      obtain ⟨H, hsub, hH, h0⟩ := exists_measurable_superset_of_null hnull
      have h1 : (lam.prod F.P) (Prod.swap ⁻¹' H) = 0 := by
        rw [← Measure.map_apply measurable_swap hH, Measure.prod_swap]
        exact h0
      refine ae_iff.2 (measure_mono_null (fun w hw => ?_) h1)
      rw [mem_setOf_eq, Classical.not_imp] at hw
      exact hsub hw
    filter_upwards [Measure.ae_ae_of_ae_prod hsw] with s hs
    filter_upwards [hs, hde] with x a he hmem
    have hw : (x, s) ∈ Io := by change s ∈ Ioo 0 (d x).modulus; rw [← he]; exact hmem
    have h0 := a hw
    refine ae_iff.2 ?_
    change (d x).growthLaw p s {J | J.separated}ᶜ = 0 at h0
    rw [← he] at h0
    exact h0
  have hall : ∀ K : ℕ, ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) K → ∀ᵐ x ∂F.P,
      s ∈ Ioo 0 x.data.modulus → Sep p x.data s :=
    fun K => (ae_restrict_iff' measurableSet_Ioc).1 (hK K)
  filter_upwards [ae_all_iff.2 hall] with s hs
  by_cases h0 : 0 < s
  · obtain ⟨K, hK⟩ := exists_nat_ge s
    exact hs K ⟨h0, hK⟩
  · exact Filter.Eventually.of_forall fun x hx => absurd hx.1 h0

omit hκ hcut hΨ hCB hGP in
include h801 hD in
/-- levels: levels tending to infinity at which growth of the data cuts of every family is separated. -/
theorem levels (s0 : ℝ) (F : ∀ N : ℕ, Family p ν Ψ cutAt N) :
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop atTop ∧ s0 ≤ s 0 ∧ (∀ n, 0 < s n) ∧
      ∀ n N, ∀ᵐ x ∂(F N).P, s n ∈ Ioo 0 x.data.modulus → Sep p x.data (s n) := by
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), ∀ N : ℕ, ∀ᵐ x ∂(F N).P,
      s ∈ Ioo 0 x.data.modulus → Sep p x.data s :=
    ae_all_iff.2 fun N => levels_ae hp h791 h801 hGB (F N)
  have hpick : ∀ a : ℝ, ∃ s ∈ Ioo a (a+1), ∀ N : ℕ, ∀ᵐ x ∂(F N).P,
      s ∈ Ioo 0 x.data.modulus → Sep p x.data s := by
    intro a
    have h1 : (ae (volume.restrict (Ioo a (a+1)))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      simp
    obtain ⟨s, hs1, hs2⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo a (a+1))).and
      (ae_restrict_of_ae hae)).exists
    exact ⟨s, hs1, hs2⟩
  choose pick hpick1 hpick2 using hpick
  let s : ℕ → ℝ := fun n => Nat.rec (pick (max s0 0)) (fun _ a => pick (a+1)) n
  have h0 : s 0 = pick (max s0 0) := rfl
  have hsucc : ∀ n, s (n+1) = pick (s n + 1) := fun n => rfl
  have hstep : ∀ n, s n + 1 < s (n+1) := fun n => by
    rw [hsucc]; exact (hpick1 _).1
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun n => by linarith [hstep n]
  have hs00 : max s0 0 < s 0 := by rw [h0]; exact (hpick1 _).1
  have hge : ∀ n : ℕ, (n : ℝ) ≤ s n := by
    intro n
    induction n with
    | zero => simpa using le_of_lt (lt_of_le_of_lt (le_max_right s0 0) hs00)
    | succ n ih =>
      push_cast
      linarith [hstep n]
  refine ⟨s, hmono, tendsto_atTop_mono hge tendsto_natCast_atTop_atTop,
    le_of_lt (lt_of_le_of_lt (le_max_left s0 0) hs00), fun n => ?_, fun n N => ?_⟩
  · exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right s0 0) hs00) (hmono.monotone (Nat.zero_le n))
  · cases n with
    | zero => exact hpick2 _ N
    | succ n => exact hpick2 _ N

include hD in
/-- The cuts of level `s` are good, lie over their observation and have modulus `s`. -/
theorem fibres {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) :
    ∀ᵐ M ∂ν.map Prod.fst, ∀ᵐ J ∂cutKernel hκ hcut s M, Good p J ∧ J.outer = M ∧ J.modulus = s := by
  have := F.prob
  have hν : IsProbabilityMeasure ν := hD.1
  set m := ν.map Prod.fst with hmd
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hν
  have hMs := cutKernel_markov hκ hcut s
  have hdata : ∀ᵐ x ∂F.P, Good p x.data ∧ s ∈ Ioo 0 x.data.modulus ∧ Sep p x.data s := by
    filter_upwards [F.facts, hsep] with x hx a
    exact ⟨hx.2.1, ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩, a⟩
  have hac : ∀ x : OuterTrial, selectedGrowth p x.data s ≪ x.data.growthLaw p s :=
    fun x => withDensity_absolutelyContinuous _ _
  have hm1 := sel_aemeas hΨ F (sel_eq hp h791 hGB hCB hGP hΨ hΨ F hs hsL hsep)
  set q := (cutKernel hκ hcut s) ∘ₘ m with hq
  have hqf : IsFiniteMeasure q := by rw [hq]; infer_instance
  obtain ⟨G, hGm, hGS, hGae⟩ := hGB (fun _ => q) (fun _ => hqf)
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hGae 0))
  have hN := (transfer hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep hm1 hNm).1 hN0
  set W := {w : OuterObservation × AnnularCut |
    ¬ (w.2 ∈ G ∧ w.2.separated ∧ w.2.outer = w.1 ∧ w.2.modulus = s)} with hW
  have hWm : MeasurableSet W := by
    have h1 : MeasurableSet {w : OuterObservation × AnnularCut | w.2.outer = w.1} :=
      ((meas_outer.comp measurable_snd).prodMk measurable_fst) outer_diag
    exact ((measurable_snd hGm).inter ((measurable_snd meas_separated).inter
      (h1.inter ((meas_modulus.comp measurable_snd) (measurableSet_singleton s))))).compl
  have h := cut_law hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep
    (f := W.indicator 1) (measurable_one.indicator hWm)
  have h0 : ∫⁻ x, ∫⁻ J, W.indicator 1 (x.data.outer, J) ∂selectedGrowth p x.data s ∂F.P = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hdata, hN] with x hx hNx
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hnN : ∀ᵐ J ∂selectedGrowth p x.data s, J ∉ N := measure_eq_zero_iff_ae_notMem.1 hNx
    filter_upwards [(hac x).ae_le (grown_good hp h791 hGB hGP hx.1 hx.2.1 hx.2.2), hnN] with J hJ hJN
    refine indicator_of_notMem (s := W) (a := (x.data.outer, J)) (fun hw => ?_) _
    have hJG : J ∈ G := by_contra fun hn => hJN (hsub fun h => hn (h hJ.1.1 hJ.1.2.2))
    exact hw ⟨hJG, hJ.1.2.1, hJ.2.1, hJ.2.2⟩
  have h1 : (m ⊗ₘ cutKernel hκ hcut s) W = 0 := by
    rw [← lintegral_indicator_one hWm, Measure.lintegral_compProd (measurable_one.indicator hWm), h, h0]
  have h2 : ∀ᵐ w ∂m ⊗ₘ cutKernel hκ hcut s, w ∉ W := measure_eq_zero_iff_ae_notMem.1 h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with M hM
  filter_upwards [hM] with J hJ
  have a := not_not.1 hJ
  exact ⟨⟨(hGS a.1).1, a.2.1, (hGS a.1).2⟩, a.2.2⟩

omit h801 in
include hD in
/-- identity: the law of a lower cut is the weighted growth of the law of a higher cut. -/
theorem identity {L : ℝ} (F : Family p ν Ψ cutAt L) {s u : ℝ} (hu : 0 < u) (hus : u < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) (hsepu : ∀ᵐ x ∂F.P, Sep p x.data u) :
    (∀ᵐ M ∂ν.map Prod.fst, ∀ᵐ J ∂cutKernel hκ hcut s M, Good p J ∧ J.outer = M ∧ J.modulus = s ∧ Sep p J u) ∧
    ∀ᵐ M ∂ν.map Prod.fst,
      cutKernel hκ hcut u M = Measure.bind (cutKernel hκ hcut s M) (fun I => selectedGrowth p I u) := by
  have := F.prob
  have := F.markov
  have hν : IsProbabilityMeasure ν := hD.1
  have hs : 0 < s := hu.trans hus
  have huL : u ≤ L := hus.le.trans hsL
  have hm1 := sel_aemeas hΨ F (sel_eq hp h791 hGB hCB hGP hΨ hΨ F hs hsL hsep)
  set m := ν.map Prod.fst with hmd
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hν
  have hMs := cutKernel_markov hκ hcut s
  have hMu := cutKernel_markov hκ hcut u
  set q := (cutKernel hκ hcut s) ∘ₘ m with hq
  have hqprob : IsProbabilityMeasure q := by rw [hq]; infer_instance
  -- per data cut facts
  have hdata : ∀ᵐ x ∂F.P, Good p x.data ∧ s ∈ Ioo 0 x.data.modulus ∧ Sep p x.data s ∧ Sep p x.data u := by
    filter_upwards [F.facts, hsep, hsepu] with x hx a b
    exact ⟨hx.2.1, ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩, a, b⟩
  have hfrom : ∀ {Q : AnnularCut → Prop}, (∀ᵐ J ∂q, Q J) → ∀ᵐ x ∂F.P, ∀ᵐ J ∂selectedGrowth p x.data s, Q J := by
    intro Q h
    obtain ⟨H, hsub, hH, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    have h1 := (transfer hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep hm1 hH).1 h0
    filter_upwards [h1] with x hx
    exact ae_iff.2 (measure_mono_null hsub hx)
  have hto : ∀ H : Set AnnularCut, MeasurableSet H → (∀ᵐ x ∂F.P, selectedGrowth p x.data s H = 0) → q H = 0 :=
    fun H hH h => (transfer hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep hm1 hH).2 h
  have hac : ∀ x : OuterTrial, selectedGrowth p x.data s ≪ x.data.growthLaw p s :=
    fun x => withDensity_absolutelyContinuous _ _
  have hfib := fibres hp h791 hGB hCB hGP hD hκ hΨ hcut F hs hsL hsep
  have hqgood : ∀ᵐ J ∂q, Good p J ∧ J.modulus = s := by
    obtain ⟨G, hGm, hGS, hGae⟩ := hGB (fun _ => q) (fun _ => inferInstance)
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hGae 0))
    set T := G ∩ {J : AnnularCut | J.separated} ∩ {J | J.modulus = s} with hT
    have hTm : MeasurableSet T := (hGm.inter meas_separated).inter (meas_modulus (measurableSet_singleton s))
    have h1 : ∀ᵐ J ∂q, J ∈ T := by
      refine ae_iff.2 (hto _ hTm.compl ?_)
      filter_upwards [hdata, (transfer hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep hm1 hNm).1 hN0] with x hx hNx
      have hnN : ∀ᵐ J ∂selectedGrowth p x.data s, J ∉ N := measure_eq_zero_iff_ae_notMem.1 hNx
      refine ae_iff.1 (?_ : ∀ᵐ J ∂selectedGrowth p x.data s, J ∈ T)
      filter_upwards [(hac x).ae_le (grown_good hp h791 hGB hGP hx.1 hx.2.1 hx.2.2.1), hnN] with J hJ hJN
      have hJG : J ∈ G := by_contra fun hn => hJN (hsub fun h => hn (h hJ.1.1 hJ.1.2.2))
      exact ⟨⟨hJG, hJ.1.2.1⟩, hJ.2.2⟩
    filter_upwards [h1] with J hJ
    exact ⟨⟨(hGS hJ.1.1).1, hJ.1.2, (hGS hJ.1.1).2⟩, hJ.2⟩
  -- growth from the cuts of level s, as a measurable kernel
  have hex : ∃ I0 : AnnularCut, Good p I0 := by
    have : (ae F.P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero F.P)
    obtain ⟨x, hx⟩ := F.facts.exists
    exact ⟨x.data, hx.2.1⟩
  obtain ⟨I0, hI0⟩ := hex
  have hgm : AnnularCut.growthMeasurable p := (h791 p I0 hp hI0.1 hI0.2.1 hI0.2.2).2.2.2.2.2.2.1
  have hpair : ∀ v : ℝ, Measurable fun J : AnnularCut => (J, v) := fun v => measurable_prodMk_right
  have hlevel : ∀ (r : Measure AnnularCut) [IsFiniteMeasure r] (v : ℝ), (∀ᵐ J ∂r, Good p J ∧ v ∈ Ioo 0 J.modulus) →
      ∀ᵐ z ∂r.map (fun J => (J, v)), z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧
        z.2 ∈ Ioo 0 z.1.modulus := by
    intro r _ v h
    have hset : NullMeasurableSet {z : AnnularCut × ℝ | Good p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus}
        (r.map fun J => (J, v)) := by
      have h1 : MeasurableSet {z : AnnularCut × ℝ | 0 < z.2} := measurableSet_lt measurable_const measurable_snd
      have h2 : MeasurableSet {z : AnnularCut × ℝ | z.2 < z.1.modulus} :=
        measurableSet_lt measurable_snd (meas_modulus.comp measurable_fst)
      exact (good_null_fst hGB _).inter (h1.inter h2).nullMeasurableSet
    have h1 : ∀ᵐ z ∂r.map (fun J => (J, v)), Good p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus :=
      ae_map_null (hpair v).aemeasurable hset h
    filter_upwards [h1] with z hz
    exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2, hz.2⟩
  have hqu : ∀ᵐ J ∂q, Good p J ∧ u ∈ Ioo 0 J.modulus := by
    filter_upwards [hqgood] with J hJ
    exact ⟨hJ.1, hu, hus.trans_eq hJ.2.symm⟩
  have hRq : IsFiniteMeasure (q.map fun J => (J, u)) := inferInstance
  have hgrow : AEMeasurable (fun J : AnnularCut => J.growthLaw p u) q :=
    (hgm _ hRq (hlevel q u hqu)).1.comp_measurable (hpair u)
  have hsp : AEMeasurable (fun J : AnnularCut => J.successProbability p) q :=
    (hgm _ hRq (hlevel q u hqu)).2.comp_measurable (hpair u)
  set g := hgrow.mk _ with hgd
  have hgmeas : Measurable g := hgrow.measurable_mk
  have hge : ∀ᵐ J ∂q, J.growthLaw p u = g J := hgrow.ae_eq_mk
  set E := {J : AnnularCut | g J univ ≤ 1} with hEd
  have hE : MeasurableSet E :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hgmeas) measurableSet_Iic
  let g1 : Kernel AnnularCut AnnularCut := ⟨E.piecewise g (fun _ => 0),
    Measurable.piecewise hE hgmeas measurable_const⟩
  have hg1fin : IsFiniteKernel g1 := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun J => ?_⟩⟩
    change (E.piecewise g (fun _ => 0) J) univ ≤ 1
    by_cases hJ : J ∈ E
    · rw [piecewise_eq_of_mem _ _ _ hJ]; exact hJ
    · rw [piecewise_eq_of_notMem _ _ _ hJ]; simp
  have hg1 : ∀ᵐ J ∂q, g1 J = J.growthLaw p u := by
    filter_upwards [hge, hqu] with J he hJ
    have huni : J.growthLaw p u univ = 1 := by
      have := hGP J hJ.1.1
      unfold AnnularCut.growthLaw
      rw [Measure.map_apply_of_aemeasurable (growth_aemeas hp h791 hJ.1 hJ.2) MeasurableSet.univ,
        preimage_univ, measure_univ]
    have hmem : J ∈ E := by change g J univ ≤ 1; rw [← he, huni]
    change E.piecewise g (fun _ => 0) J = _
    rw [piecewise_eq_of_mem _ _ _ hmem, he]
  set q' := g1 ∘ₘ q with hq'
  have hq'fin : IsFiniteMeasure q' := by rw [hq']; infer_instance
  have hgrown : ∀ᵐ J ∂q, Sep p J u := by
    set ns := fun J : AnnularCut => g1 J {J' | J'.separated}ᶜ with hns
    have hnsm : Measurable ns := g1.measurable_coe meas_separated.compl
    have h1 : ∀ᵐ J ∂q, ns J = 0 := by
      refine ae_iff.2 (hto _ (hnsm (measurableSet_singleton 0)).compl ?_)
      filter_upwards [hdata, hfrom hg1] with x hx h1
      have h2 := (compose hp h791 hGB hCB hGP hx.1 hx.2.1 ⟨hu, hus⟩ hx.2.2.1 hx.2.2.2).1
      refine ae_iff.1 ?_
      filter_upwards [(hac x).ae_le h2, h1] with J a b
      change g1 J {J' | J'.separated}ᶜ = 0
      rw [b]
      exact ae_iff.1 a
    filter_upwards [h1, hg1] with J a b
    refine ae_iff.2 ?_
    change J.growthLaw p u {J' | J'.separated}ᶜ = 0
    rw [← b]; exact a
  have hgrowngood : ∀ᵐ J' ∂q', Good p J' ∧ u/2 ∈ Ioo 0 J'.modulus := by
    obtain ⟨G, hGm, hGS, hGae⟩ := hGB (fun _ => q') (fun _ => hq'fin)
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hGae 0))
    rw [hq', Measure.bind_apply hNm g1.aemeasurable, lintegral_eq_zero_iff (g1.measurable_coe hNm)] at hN0
    set T := G ∩ {J : AnnularCut | J.separated} ∩ {J | J.modulus = u} with hT
    have hTm : MeasurableSet T := (hGm.inter meas_separated).inter (meas_modulus (measurableSet_singleton u))
    have h1 : q' Tᶜ = 0 := by
      rw [hq', Measure.bind_apply hTm.compl g1.aemeasurable]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hg1, hgrown, hqu, hN0] with J a b c d
      have hnN : ∀ᵐ J' ∂g1 J, J' ∉ N := measure_eq_zero_iff_ae_notMem.1 d
      change g1 J Tᶜ = 0
      rw [a] at hnN ⊢
      refine ae_iff.1 (?_ : ∀ᵐ J' ∂J.growthLaw p u, J' ∈ T)
      filter_upwards [grown_good hp h791 hGB hGP c.1 c.2 b, hnN] with J' hJ' hJN
      have hJG : J' ∈ G := by_contra fun hn => hJN (hsub fun h => hn (h hJ'.1.1 hJ'.1.2.2))
      exact ⟨⟨hJG, hJ'.1.2.1⟩, hJ'.2.2⟩
    have h2 : ∀ᵐ J' ∂q', J' ∈ T := ae_iff.2 h1
    filter_upwards [h2] with J' hJ'
    refine ⟨⟨(hGS hJ'.1.1).1, hJ'.1.2, (hGS hJ'.1.1).2⟩, by positivity, ?_⟩
    rw [hJ'.2]; linarith
  have hsp' : AEMeasurable (fun J : AnnularCut => J.successProbability p) q' :=
    (hgm _ inferInstance (hlevel q' (u/2) hgrowngood)).2.comp_measurable (hpair (u/2))
  set h1 := hsp.mk _ with hh1
  set h2 := hsp'.mk _ with hh2
  have h1m : Measurable h1 := hsp.measurable_mk
  have h2m : Measurable h2 := hsp'.measurable_mk
  let dens : AnnularCut → AnnularCut → ℝ≥0∞ := fun J J' => h2 J' / h1 J
  have hdens : Measurable (Function.uncurry dens) :=
    (h2m.comp measurable_snd).div (h1m.comp measurable_fst)
  set k := Kernel.withDensity g1 dens with hk
  have hkval : ∀ᵐ J ∂q, k J = selectedGrowth p J u := by
    have hbad : ∀ᵐ J ∂q, ∀ᵐ J' ∂g1 J, J'.successProbability p = h2 J' := by
      obtain ⟨H, hsub, hH, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hsp'.ae_eq_mk)
      rw [hq', Measure.bind_apply hH g1.aemeasurable, lintegral_eq_zero_iff (g1.measurable_coe hH)] at h0
      filter_upwards [h0] with J hJ
      exact ae_iff.2 (measure_mono_null hsub hJ)
    filter_upwards [hbad, hsp.ae_eq_mk, hg1] with J a b c
    rw [hk, Kernel.withDensity_apply _ hdens, c, selectedGrowth]
    refine withDensity_congr_ae ?_
    rw [c] at a
    filter_upwards [a] with J' hJ'
    change h2 J' / h1 J = J'.successProbability p / J.successProbability p
    rw [← hJ', hh1, ← b]
  set E3 := {J : AnnularCut | k J univ ≤ 1} with hE3d
  have hE3 : MeasurableSet E3 := (k.measurable_coe MeasurableSet.univ) measurableSet_Iic
  let k3 : Kernel AnnularCut AnnularCut := ⟨E3.piecewise k (fun _ => 0),
    Measurable.piecewise hE3 k.measurable measurable_const⟩
  have hk3fin : IsFiniteKernel k3 := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun J => ?_⟩⟩
    change (E3.piecewise k (fun _ => 0) J) univ ≤ 1
    by_cases hJ : J ∈ E3
    · rw [piecewise_eq_of_mem _ _ _ hJ]; exact hJ
    · rw [piecewise_eq_of_notMem _ _ _ hJ]; simp
  have hk3 : ∀ᵐ J ∂q, k3 J = selectedGrowth p J u := by
    filter_upwards [hkval, hqu, hgrown] with J a b c
    have huni : selectedGrowth p J u univ = 1 := by
      have hsj := success_on hp h791 hGB hCB hGP b.1 b.2 c
      have h5 := hsj.2 univ MeasurableSet.univ
      rw [preimage_univ, univ_inter, Measure.restrict_univ] at h5
      rw [selectedGrowth, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const'' _ hsj.1, ← h5]
      exact ENNReal.mul_inv_cancel (sp_pos hp h791 b.1).ne' (sp_ne_top hGP b.1)
    have hmem : J ∈ E3 := by change k J univ ≤ 1; rw [a, huni]
    change E3.piecewise k (fun _ => 0) J = _
    rw [piecewise_eq_of_mem _ _ _ hmem, a]
  have hfibk : ∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut s M, k3 J = selectedGrowth p J u :=
    to_fibres hκ hcut s hk3
  have hfibsep : ∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut s M, Sep p J u := to_fibres hκ hcut s hgrown
  refine ⟨?_, ?_⟩
  · filter_upwards [hfib, hfibsep] with M a b
    filter_upwards [a, b] with J a b
    exact ⟨a.1, a.2.1, a.2.2, b⟩
  set η := k3 ∘ₖ cutKernel hκ hcut s with hη
  have hηfin : IsFiniteKernel η := by rw [hη]; infer_instance
  have hcomp : m ⊗ₘ cutKernel hκ hcut u = m ⊗ₘ η := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hA hB]
    have f1 : Measurable fun w : OuterObservation × AnnularCut => (A.indicator 1 w.1 : ℝ≥0∞) * B.indicator 1 w.2 :=
      by
        refine Measurable.mul ?_ ?_
        exacts [(measurable_one.indicator hA).comp measurable_fst, (measurable_one.indicator hB).comp measurable_snd]
    have f2 : Measurable fun w : OuterObservation × AnnularCut => (A.indicator 1 w.1 : ℝ≥0∞) * k3 w.2 B :=
      by
        refine Measurable.mul ?_ ?_
        exacts [(measurable_one.indicator hA).comp measurable_fst, (k3.measurable_coe hB).comp measurable_snd]
    have l1 := cut_law hp h791 hGB hCB hGP hκ hΨ hcut F hu huL hsepu f1
    have l2 := cut_law hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep f2
    have e1 : ∫⁻ M in A, cutKernel hκ hcut u M B ∂m =
        ∫⁻ M, ∫⁻ J, A.indicator 1 M * B.indicator 1 J ∂cutKernel hκ hcut u M ∂m := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun M => ?_
      rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]
      by_cases hM : M ∈ A <;> simp [hM]
    have e2 : ∫⁻ M in A, η M B ∂m =
        ∫⁻ M, ∫⁻ J, A.indicator 1 M * k3 J B ∂cutKernel hκ hcut s M ∂m := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun M => ?_
      rw [lintegral_const_mul _ (k3.measurable_coe hB)]
      by_cases hM : M ∈ A <;> simp [hM, hη, Kernel.comp_apply' _ _ _ hB]
    rw [e1, e2, l1, l2]
    refine lintegral_congr_ae ?_
    filter_upwards [hdata, hfrom hk3] with x hx h5
    have h6 := (compose hp h791 hGB hCB hGP hx.1 hx.2.1 ⟨hu, hus⟩ hx.2.2.1 hx.2.2.2).2 B hB
    change ∫⁻ J, A.indicator 1 x.data.outer * B.indicator 1 J ∂selectedGrowth p x.data u =
      ∫⁻ J, A.indicator 1 x.data.outer * k3 J B ∂selectedGrowth p x.data s
    rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB,
      lintegral_const_mul _ (k3.measurable_coe hB), ← h6]
    refine congrArg _ (lintegral_congr_ae ?_)
    filter_upwards [h5] with J hJ
    rw [hJ]
  have heq : ∀ᵐ M ∂m, cutKernel hκ hcut u M = η M := Kernel.ae_eq_of_compProd_eq hcomp
  filter_upwards [heq, hfibk] with M a b
  rw [a, hη, Kernel.comp_apply]
  exact Measure.bind_congr_right b

end Main


end IGBlueprint.SelSupplier3
end
end SelSupplier3
