import IGBlueprint.Lib.N11_1FinObs
import IGBlueprint.Lib.N11_1FinCan
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N15_6

/-! # Node 11.1: the records and the observation of the two experiments

`exchange`: from the first five statements, the joint law of record and observation in the second experiment
is that of the first one with a density of the observation. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinDefs

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff (Pos)
open IGBlueprint.Lib.N4_1Parts

/-- **Gluing.** Two laws with the same law of an observation have a joint law with equal observations. -/
theorem glue {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : X → Z) (hf : Measurable f) (g : Y → Z) (hg : Measurable g)
    (hobs : μ.map f = ν.map g) :
    ∃ J : Measure (X × Y), IsProbabilityMeasure J ∧ J.map Prod.fst = μ ∧
      J.map Prod.snd = ν ∧ ∀ᵐ z ∂J, f z.1 = g z.2 := by
  let Ψ := fun y => (g y,y)
  have hΨ : Measurable Ψ := hg.prodMk measurable_id
  let Q := ν.map Ψ
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  let K := Q.condKernel
  have : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel Q.condKernel)
  have hQfst : Q.fst = ν.map g := by
    change (ν.map Ψ).map Prod.fst = _
    rw [Measure.map_map measurable_fst hΨ]
    rfl
  have hQsnd : Q.map Prod.snd = ν := by
    rw [show Q = ν.map Ψ from rfl,Measure.map_map measurable_snd hΨ]
    exact Measure.map_id
  let J := μ ⊗ₘ (K.comap f hf)
  let Φ := fun z : X × Y => (f z.1,z.2)
  have hΦ : Measurable Φ := (hf.comp measurable_fst).prodMk measurable_snd
  have hJ : J.map Φ = (μ.map f) ⊗ₘ K := by
    ext S hS
    rw [Measure.map_apply hΦ hS,show J = μ ⊗ₘ (K.comap f hf) from rfl,
      Measure.compProd_apply (hΦ hS),Measure.compProd_apply hS,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) hS) hf]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply]
    rfl
  have hQ : J.map Φ = Q := by
    rw [hJ, hobs, ← hQfst]
    exact Q.disintegrate K
  have hright : J.map Prod.snd = ν := by
    rw [← hQsnd,← show (J.map Φ).map Prod.snd = J.map Prod.snd from
      (Measure.map_map measurable_snd hΦ).trans rfl, hQ]
  have hE : MeasurableSet {z : Z × Y | z.1 = g z.2} :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have hQae : ∀ᵐ z ∂Q, z.1 = g z.2 := (ae_map_iff hΨ.aemeasurable hE).2 (ae_of_all _ fun _ => rfl)
  refine ⟨J,inferInstanceAs (IsProbabilityMeasure (μ ⊗ₘ K.comap f hf)),Measure.fst_compProd μ _,hright,?_⟩
  rw [← hQ] at hQae
  exact ae_of_ae_map hΦ.aemeasurable hQae

theorem map_weight {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y}
    (hf : Measurable f) {d : Y → ℝ≥0∞} (hd : Measurable d) :
    (μ.withDensity (d ∘ f)).map f = (μ.map f).withDensity d := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hd hf]
  rfl

/-- The coupled law is the image of a standard space. -/
theorem exists_std {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Ω → Stage × HField), Measurable X ∧ P.map X = coupled k w := by
  obtain ⟨Ω, m, hs, P, hP, 𝓕, W, VL, VR, B, ζ, h, hC⟩ := N11_1FinKer.exists_canon hk hw
  have hne : Nonempty Ω := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    exact IsProbabilityMeasure.ne_zero P (Measure.eq_zero_of_isEmpty P)
  exact ⟨Ω, m, hs, hne, P, hP, _, (N11_1FinKer.good_of_coupling hk hw hC).meas.prodMk hC.2.1,
    N11_1FinKer.law_of_coupling hk hw hC⟩

theorem isProb_coupled {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (coupled k w) := by
  obtain ⟨Ω, m, hs, hne, P, hP, X, hX, e⟩ := exists_std hk hw
  rw [← e]
  exact (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance

section Abstract

variable {X U Y : Type} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]

/-- The mass of a set of records with observations. -/
theorem mass_eq {ρ : Measure X} {c : Set X} {r : X → U} {o : X → Y} (ho : Measurable o)
    (h1 : NullMeasurableSet c ρ) (h2 : AEMeasurable r (ρ.restrict c)) {A : Set (U × Y)}
    (hA : MeasurableSet A) :
    NullMeasurableSet {p | p ∈ c ∧ (r p, o p) ∈ A} ρ ∧
      (ρ.restrict c).map (fun p => (r p, o p)) A = ρ {p | p ∈ c ∧ (r p, o p) ∈ A} := by
  have h3 : AEMeasurable (fun p => (r p, o p)) (ρ.restrict c) := h2.prodMk ho.aemeasurable
  have h4 := h3.nullMeasurableSet_preimage hA
  have h5 := (nullMeasurableSet_restrict h1).1 h4
  have e : {p | p ∈ c ∧ (r p, o p) ∈ A} = (fun p => (r p, o p)) ⁻¹' A ∩ c := by
    ext p; exact and_comm
  refine ⟨by rw [e]; exact h5, ?_⟩
  rw [Measure.map_apply_of_aemeasurable h3 hA, Measure.restrict_apply₀ h4, e]

theorem transfer {ρ0 ρ1 : Measure X} {J : Measure (X × X)} {D : Y → ℝ≥0∞} {r0 r1 : X → U}
    {o0 o1 : X → Y} {c0 c1 : Set X} (hD : Measurable D) (ho0 : Measurable o0) (ho1 : Measurable o1)
    (k1 : J.map Prod.fst = ρ0.withDensity (D ∘ o0)) (k2 : J.map Prod.snd = ρ1)
    (k3 : ∀ᵐ p ∂J, o0 p.1 = o1 p.2)
    (k4 : ∀ᵐ p ∂J, (p.1 ∈ c0 ↔ p.2 ∈ c1) ∧ (p.1 ∈ c0 → r0 p.1 = r1 p.2))
    (n0 : NullMeasurableSet c0 ρ0) (n1 : NullMeasurableSet c1 ρ1)
    (m0 : AEMeasurable r0 (ρ0.restrict c0)) (m1 : AEMeasurable r1 (ρ1.restrict c1)) :
    (ρ1.restrict c1).map (fun p => (r1 p, o1 p)) =
      ((ρ0.restrict c0).map fun p => (r0 p, o0 p)).withDensity fun p => D p.2 := by
  ext A hA
  obtain ⟨n0', a0⟩ := mass_eq ho0 n0 m0 hA
  obtain ⟨n1', a1⟩ := mass_eq ho1 n1 m1 hA
  have hac : J.map Prod.fst ≪ ρ0 := by
    rw [k1]; exact withDensity_absolutelyContinuous _ _
  have e1 : ρ1 {p | p ∈ c1 ∧ (r1 p, o1 p) ∈ A} =
      J (Prod.snd ⁻¹' {p | p ∈ c1 ∧ (r1 p, o1 p) ∈ A}) := by
    rw [← k2]
    exact Measure.map_apply₀ measurable_snd.aemeasurable (by rw [k2]; exact n1')
  have e2 : J (Prod.snd ⁻¹' {p | p ∈ c1 ∧ (r1 p, o1 p) ∈ A}) =
      J (Prod.fst ⁻¹' {p | p ∈ c0 ∧ (r0 p, o0 p) ∈ A}) := by
    refine measure_congr ?_
    filter_upwards [k3, k4] with p hp hq
    refine propext ?_
    show (p.2 ∈ c1 ∧ (r1 p.2, o1 p.2) ∈ A) ↔ (p.1 ∈ c0 ∧ (r0 p.1, o0 p.1) ∈ A)
    rw [← hq.1]
    refine and_congr_right fun hc => ?_
    rw [hq.2 hc, hp]
  have e3 : J (Prod.fst ⁻¹' {p | p ∈ c0 ∧ (r0 p, o0 p) ∈ A}) =
      (ρ0.withDensity (D ∘ o0)) {p | p ∈ c0 ∧ (r0 p, o0 p) ∈ A} := by
    rw [← k1]
    exact (Measure.map_apply₀ measurable_fst.aemeasurable (n0'.mono_ac hac)).symm
  rw [a1, e1, e2, e3, withDensity_apply₀ _ n0', withDensity_apply _ hA]
  have h3 : AEMeasurable (fun p => (r0 p, o0 p)) (ρ0.restrict c0) := m0.prodMk ho0.aemeasurable
  have hD3 : Measurable fun p : U × Y => D p.2 := hD.comp measurable_snd
  rw [← lintegral_indicator hA, lintegral_map' (hD3.indicator hA).aemeasurable h3,
    ← lintegral_indicator₀ n0', ← lintegral_indicator₀ n0]
  refine lintegral_congr fun p => ?_
  by_cases h5 : p ∈ c0
  · by_cases h6 : (r0 p, o0 p) ∈ A
    · simp [indicator, h5, h6]
    · simp [indicator, h5, h6]
  · simp [indicator, h5]

/-- Two weighted laws of observations have a joint law. -/
theorem exists_join {V Ω : Type} [MeasurableSpace V] [MeasurableEq V] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] {ρ0 ρ1 : Measure X} [IsProbabilityMeasure ρ1]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} (hZ : Measurable Z) (hZe : P.map Z = ρ0)
    {T0 T1 : X → V} (h0 : Measurable T0) (h1 : Measurable T1) {d : V → ℝ≥0∞} (hd : Measurable d)
    (he : ρ1.map T1 = (ρ0.map T0).withDensity d) :
    ∃ J : Measure (X × X), IsProbabilityMeasure J ∧ J.map Prod.fst = ρ0.withDensity (d ∘ T0) ∧
      J.map Prod.snd = ρ1 ∧ ∀ᵐ p ∂J, T0 p.1 = T1 p.2 := by
  let P' := P.withDensity ((d ∘ T0) ∘ Z)
  have e1 : P'.map Z = ρ0.withDensity (d ∘ T0) := by
    rw [← hZe]; exact map_weight hZ (hd.comp h0)
  have e2 : P'.map (T0 ∘ Z) = ρ1.map T1 := by
    rw [← Measure.map_map h0 hZ, e1, he]
    exact map_weight h0 hd
  have hP' : IsProbabilityMeasure P' := by
    have : IsProbabilityMeasure (P'.map (T0 ∘ Z)) := by
      rw [e2]; exact (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff (h0.comp hZ).aemeasurable).1 this
  obtain ⟨J, hJ, j1, j2, j3⟩ := glue ρ1 P' T1 h1 (T0 ∘ Z) (h0.comp hZ) e2.symm
  let Φ : X × Ω → X × X := fun z => (Z z.2, z.1)
  have hΦ : Measurable Φ := (hZ.comp measurable_snd).prodMk measurable_fst
  refine ⟨J.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 hJ, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ, ← e1, ← j2, Measure.map_map hZ measurable_snd]
    rfl
  · rw [Measure.map_map measurable_snd hΦ, ← j1]
    rfl
  · refine (ae_map_iff hΦ.aemeasurable (measurableSet_eq_fun (h0.comp measurable_fst)
      (h1.comp measurable_snd))).2 ?_
    filter_upwards [j3] with z hz
    exact hz.symm

theorem snd_weight {V W : Type} [MeasurableSpace V] [MeasurableSpace W] {μ ν : Measure X}
    {f g : X → V × W} (hf : Measurable f) (hg : Measurable g) {D : W → ℝ≥0∞} (hD : Measurable D)
    (h : μ.map f = (ν.map g).withDensity fun p => D p.2) :
    μ.map (fun x => (f x).2) = (ν.map fun x => (g x).2).withDensity D := by
  have h1 := congrArg (Measure.map Prod.snd) h
  rw [Measure.map_map measurable_snd hf] at h1
  have h2 := map_weight (μ := ν.map g) (f := Prod.snd) measurable_snd hD
  rw [Measure.map_map measurable_snd hg] at h2
  exact h1.trans h2

end Abstract

/-- Measurability of the records on the level of the stages. -/
theorem pull_meas {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {c : Set Curve} {r : Curve → Curve}
    (h1 : NullMeasurableSet c (chordal k w)) (h2 : AEMeasurable r ((chordal k w).restrict c)) :
    NullMeasurableSet {p : Stage × HField | p.1.path ∈ c} (coupled k w) ∧
      AEMeasurable (fun p : Stage × HField => r p.1.path)
        ((coupled k w).restrict {p | p.1.path ∈ c}) ∧
      ((coupled k w).restrict {p | p.1.path ∈ c}).map (fun p => r p.1.path) =
        ((chordal k w).restrict c).map r := by
  have hp : AEMeasurable (fun p : Stage × HField => p.1.path) (coupled k w) :=
    measurable_fst.comp_aemeasurable (N4_1.aemeasurable_pathPair hk hw)
  have e : (coupled k w).map (fun p => p.1.path) = chordal k w := by
    have hs : (coupled k w).map Prod.fst = stageLaw k w := N15_6.coupled_fst hk hw
    have h3 : AEMeasurable Stage.path ((coupled k w).map Prod.fst) := by
      rw [hs]; exact PathMeasurable.aemeasurable_path hk hw
    unfold chordal
    rw [← hs, AEMeasurable.map_map_of_aemeasurable h3 measurable_fst.aemeasurable]
    rfl
  have hq : Measure.QuasiMeasurePreserving (hp.mk _) (coupled k w) (chordal k w) :=
    ⟨hp.measurable_mk, by rw [← e, Measure.map_congr hp.ae_eq_mk]⟩
  have hc : ({p : Stage × HField | p.1.path ∈ c} : Set _) =ᵐ[coupled k w] hp.mk _ ⁻¹' c := by
    filter_upwards [hp.ae_eq_mk] with p hp'
    exact propext (by show p.1.path ∈ c ↔ hp.mk _ p ∈ c; rw [← hp'])
  have n1 : NullMeasurableSet {p : Stage × HField | p.1.path ∈ c} (coupled k w) :=
    (h1.preimage hq).congr hc.symm
  have e2 : ((coupled k w).restrict {p | p.1.path ∈ c}).map (hp.mk _) = (chordal k w).restrict c := by
    obtain ⟨c', -, hc', hcc⟩ := h1.exists_measurable_superset_ae_eq
    rw [Measure.restrict_congr_set hc, ← Measure.restrict_congr_set hcc,
      ← Measure.restrict_congr_set (hq.preimage_ae_eq hcc),
      ← Measure.restrict_map hp.measurable_mk hc', ← Measure.map_congr hp.ae_eq_mk, e]
  have h4 : AEMeasurable (r ∘ hp.mk _) ((coupled k w).restrict {p | p.1.path ∈ c}) :=
    AEMeasurable.comp_measurable (by rw [e2]; exact h2) hp.measurable_mk
  have h5 : (r ∘ hp.mk _) =ᵐ[(coupled k w).restrict {p | p.1.path ∈ c}] fun p => r p.1.path := by
    filter_upwards [ae_restrict_of_ae hp.ae_eq_mk] with p hp'
    exact (congrArg r hp').symm
  refine ⟨n1, h4.congr h5, ?_⟩
  rw [← Measure.map_congr h5, ← e2, AEMeasurable.map_map_of_aemeasurable (by rw [e2]; exact h2)
    hp.measurable_mk.aemeasurable]

/-- The records are the first marginal of the joint law. -/
theorem joint_fst {k : ℝ} (hk : 0 < k) {n : ℕ} {P : Partition n} (hw : P.d.w.ordered) {S : PrefixStop}
    (ho : Measurable (obs k P)) (h1 : NullMeasurableSet {c | P.confined S c} (chordal k P.d.w))
    (h2 : AEMeasurable (P.read S) ((chordal k P.d.w).restrict {c | P.confined S c})) :
    (joint k P S).map Prod.fst = P.records k S := by
  obtain ⟨-, a2, a3⟩ := pull_meas hk hw h1 h2
  have h3 : AEMeasurable (fun p : Stage × HField => (P.read S p.1.path, obs k P p.2))
      ((coupled k P.d.w).restrict {p | P.confined S p.1.path}) :=
    AEMeasurable.prodMk a2 (ho.comp measurable_snd).aemeasurable
  exact (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h3).trans a3

/-- **The exchange of the two experiments.** -/
theorem exchange (H1 : Start) (H2 : PhaseOne) (H3 : Step) (H4 : Finish) (H5 : CapDensity) (H6 : Readout)
    {k δ B : ℝ} {n N : ℕ} (hk : ordinary k) (hδ : 0 < δ) {C : Comparison n} (hC : C.valid N B δ) :
    ∃ D : Row n → ℝ≥0∞, Pos D ∧
      initial k (C.A true) = (initial k (C.A false)).withDensity D ∧
      joint k (C.A true) C.S = (joint k (C.A false) C.S).withDensity fun p => D p.2 := by
  obtain ⟨s, m, hs, hm⟩ := H1 k δ B n N hk hδ C hC
  have hag := H3 H2 k s hk hs
  have hfin := H4 k δ B n N hk hδ C hC s m hs hm
  obtain ⟨D, hD, hDe⟩ := H5 k δ B n N hk hδ C hC s m hs hm
  have hv := hC.2.2.2.1
  have ho : ∀ t, Measurable (obs k (C.A t)) := fun t => measurable_obs (hv t)
  have hr : ∀ t, Measurable (s.read k t) := measurable_read hs
  have hw : ∀ t, (C.A t).d.w.ordered := fun t => (hv t).1.1.1
  have hg : ∀ t, Measurable fun u : HField => (s.read k t u, obs k (C.A t) u) :=
    fun t => (hr t).prodMk (ho t)
  refine ⟨D, hD, snd_weight (hg true) (hg false) hD.1 hDe, ?_⟩
  have p1 := isProb_coupled hk.1 (hw true)
  obtain ⟨Ω, _, _, _, P, hP, X, hX, hXe⟩ := exists_std hk.1 (hw false)
  have hTe : ∀ t, (coupled k (C.A t).d.w).map (fun p => (s.read k t p.2, obs k (C.A t) p.2)) =
      ((C.A t).d.w.field k).map fun u => (s.read k t u, obs k (C.A t) u) := fun t => by
    rw [← N4_1.coupled_snd' hk.1 (hw t), Measure.map_map (hg t) measurable_snd]
    rfl
  obtain ⟨J, hJ, j1, j2, j3⟩ := exists_join hX hXe ((hg false).comp measurable_snd)
    ((hg true).comp measurable_snd) (d := fun p => D p.2) (hD.1.comp measurable_snd)
    ((hTe true).trans (by rw [hDe]; exact congrArg (fun μ => Measure.withDensity μ _) (hTe false).symm))
  have hjo : s.Joined k J := by
    refine ⟨hJ, ?_, ?_, ?_⟩
    · rw [j1, hm.word false]; exact withDensity_absolutelyContinuous _ _
    · rw [j2, hm.word true]
    · filter_upwards [j3] with p hp using congrArg Prod.fst hp
  have k4 := hfin _ hjo (hag _ hjo)
  obtain ⟨c0, c1, -, -⟩ := H6 k δ B n N hk hδ (C.A false) C.S (hv false) hC.1
  obtain ⟨c0', c1', -, -⟩ := H6 k δ B n N hk hδ (C.A true) C.S (hv true) hC.1
  obtain ⟨c0, c1, -⟩ := pull_meas hk.1 (hw false) c0 c1
  obtain ⟨c0', c1', -⟩ := pull_meas hk.1 (hw true) c0' c1'
  exact transfer hD.1 ((ho false).comp measurable_snd) ((ho true).comp measurable_snd) j1 j2
    (j3.mono fun p hp => congrArg Prod.snd hp) k4 c0 c0' c1 c1'

end IGBlueprint.Lib.N11_1FinDefs
