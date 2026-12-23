import IGBlueprint.Lib.N11_1RepDefs
import IGBlueprint.Lib.N11_1FinAsmC
import IGBlueprint.Lib.N11_1WidRAsm

/-! # Node 11.1 for wider gates with bank means: the logarithm of the density and the bank means -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Wid.N11_1Rep

open IGBlueprint.Lib.N11_1Rep

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs (PhaseOne Step measurable_read pull_meas transfer exists_join exists_std isProb_coupled snd_weight)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row obs Start Finish CapDensity initial measurable_obs)

variable {n N : ℕ} {k δ B : ℝ}

/-- **The exchange of the two experiments.** -/
theorem exchange (H1 : Start) (H2 : PhaseOne) (H3 : Step) (H4 : Finish) (H5 : CapDensity)
    (hk : ordinary k) (hδ : 0 < δ) {C : Comparison n} (hC : C.valid N B δ)
    (h1 : ∀ t, NullMeasurableSet {c | (C.A t).confined C.S c} (chordal k (C.A t).d.w))
    (h2 : ∀ t, AEMeasurable ((C.A t).read C.S)
      ((chordal k (C.A t).d.w).restrict {c | (C.A t).confined C.S c})) :
    ∃ D : Row n → ℝ≥0∞, Pos D ∧
      initial k (C.A true) = (initial k (C.A false)).withDensity D ∧
      N11_1FinDefs.joint k (C.A true) C.S =
        (N11_1FinDefs.joint k (C.A false) C.S).withDensity fun p => D p.2 := by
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
  have a0 := pull_meas hk.1 (hw false) (h1 false) (h2 false)
  have a1 := pull_meas hk.1 (hw true) (h1 true) (h2 true)
  exact transfer hD.1 ((ho false).comp measurable_snd) ((ho true).comp measurable_snd) j1 j2
    (j3.mono fun p hp => congrArg Prod.snd hp) k4 a0.1 a1.1 a0.2.1 a1.2.1

theorem finite_records (hk : 0 < k) {P : Partition n} (hP : P.valid N B δ) (S : PrefixStop) :
    IsFiniteMeasure (P.records k S) := by
  have : IsProbabilityMeasure (chordal k P.d.w) := StageLaw.isProbabilityMeasure_chordal hk hP.1.1.1
  unfold Partition.records
  infer_instance

/-- The kernel of the field given the record satisfies the clause on the bank means. -/
theorem given_of (hk : 0 < k) {P : Partition n} (hP : P.valid N B δ) {S : PrefixStop} {A : Set Curve}
    (hA : MeasurableSet A) (h1 : NullMeasurableSet {c | P.confined S c} (chordal k P.d.w))
    (h2 : AEMeasurable (P.read S) ((chordal k P.d.w).restrict {c | P.confined S c}))
    {K : Kernel Curve HField} [IsMarkovKernel K]
    (h : whole k P S = (P.records k S).compProd K) :
    Given ((paired k P.d.w).restrict {x | P.confined S x.1 ∧ P.read S x.1 ∈ A})
      (fun x => P.read S x.1) Prod.snd K := by
  obtain ⟨a1, a2, -⟩ := whole_eq hk hP.1.1.1 h1 h2
  have a3 : AEMeasurable (fun x : Curve × HField => P.read S x.1)
      ((paired k P.d.w).restrict {x | P.confined S x.1}) := measurable_fst.comp_aemeasurable a1
  set μ := (paired k P.d.w).restrict {x : Curve × HField | P.confined S x.1} with hμ
  have hAn : NullMeasurableSet {x : Curve × HField | P.read S x.1 ∈ A} μ :=
    a3.nullMeasurableSet_preimage hA
  have e1 : (paired k P.d.w).restrict {x | P.confined S x.1 ∧ P.read S x.1 ∈ A} =
      μ.restrict {x | P.read S x.1 ∈ A} := by
    rw [hμ, Measure.restrict_restrict₀ hAn]
    congr 1
    ext x; exact and_comm
  have hf := finite_records hk hP S
  have e2 : μ.map (fun x => P.read S x.1) = P.records k S := by
    have := congrArg (Measure.map Prod.fst) h
    unfold whole at this
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable a1] at this
    exact this.trans (Measure.fst_compProd _ _)
  rw [e1]
  refine ⟨a3.mono_measure Measure.restrict_le_self, measurable_snd.aemeasurable,
    K.measurable.aemeasurable, ae_of_all _ fun _ => inferInstance, fun U V hU hV => ?_⟩
  have hs : MeasurableSet ((U ∩ A) ×ˢ V) := (hU.inter hA).prod hV
  have h3 := congrArg (fun ν : Measure (Curve × HField) => ν ((U ∩ A) ×ˢ V)) h
  rw [Measure.compProd_apply_prod (hU.inter hA) hV] at h3
  unfold whole at h3
  rw [Measure.map_apply_of_aemeasurable a1 hs] at h3
  have hUn : NullMeasurableSet ((fun x : Curve × HField => P.read S x.1) ⁻¹' U) μ :=
    a3.nullMeasurableSet_preimage hU
  rw [Measure.restrict_apply₀' hAn, Measure.restrict_restrict₀ (hUn.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
  rw [show {x : Curve × HField | P.read S x.1 ∈ U ∧ x.2 ∈ V} ∩ {x | P.read S x.1 ∈ A} =
    (fun x : Curve × HField => (P.read S x.1, x.2)) ⁻¹' (U ∩ A) ×ˢ V by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod]; tauto, h3, ← e2]
  have hm : Measurable fun c => K c V := K.measurable_coe hV
  rw [Measure.restrict_map_of_aemeasurable a3 (hU.inter hA),
    lintegral_map' hm.aemeasurable (a3.mono_measure Measure.restrict_le_self)]
  rfl

theorem exists_ratio (H : All) (hk : ordinary k) (hδ : 0 < δ) {C : Comparison n} (hC : C.valid N B δ) :
    ∃ (g : Curve → ℝ) (ok : Set Curve) (K : Bool → Curve → Measure HField) (m : Bool → Curve → ℂ → ℝ),
      logDensity (C.law k true) (C.law k false) g ∧ bankMeans C k ok m ∧ MeasurableSet ok ∧
      (∀ᵐ c ∂C.law k false, c ∈ ok) ∧
      ∀ c ∈ ok, Fac k C c (g c) (fun t => K t c) (fun t => m t c) := by
  have hv := hC.2.2.2.1
  have hrd := fun t => H.read H.conv k δ B n N hk hδ (C.A t) C.S (hv t) hC.1
  choose h1 h2 h3 K hK d f using hrd
  obtain ⟨D, hD, z1, z2⟩ := exchange H.start H.one H.step H.fin H.cap hk hδ hC h1 h2
  have fin := fun t => finite_records hk.1 (hv t) C.S
  rw [joint_eq hk.1 (hv true) (h1 true) (h2 true) (d true),
    joint_eq hk.1 (hv false) (h1 false) (h2 false) (d false)] at z2
  have hKm := fun t => Kernel.IsMarkovKernel.map (K t) (measurable_obs (k := k) (hv t))
  obtain ⟨r1, r2, r3⟩ := ratio hD z2
  set r : Curve → ℝ≥0∞ := fun e => ∫⁻ y, D y ∂((K false).map (obs k (C.A false))) e with hr
  have hac : (C.A true).records k C.S ≪ (C.A false).records k C.S := by
    rw [r2]; exact withDensity_absolutelyContinuous _ _
  have hac' : (C.A false).records k C.S ≪ (C.A true).records k C.S := by
    rw [r2]
    exact withDensity_absolutelyContinuous' r1.aemeasurable (r3.mono fun e he => he.1)
  let m : Bool → Curve → ℂ → ℝ := fun t e =>
    if h : ∃ m, Law k (C.A t) e (K t e) m then h.choose else 0
  have hm : ∀ t e, (∃ m, Law k (C.A t) e (K t e) m) → Law k (C.A t) e (K t e) (m t e) := fun t e h => by
    show Law k (C.A t) e (K t e) (if h : ∃ m, Law k (C.A t) e (K t e) m then h.choose else 0)
    rw [dite_eq_left h]
    exact h.choose_spec
  have hall : ∀ᵐ e ∂(C.A false).records k C.S,
      Fac k C e (Real.log (r e).toReal) (fun t => K t e) (fun t => m t e) := by
    filter_upwards [r3, f false, hac'.ae_le (f true)] with e he hf0 hf1
    refine ⟨fun t => by cases t; exacts [hm _ _ hf0, hm _ _ hf1], ?_⟩
    have h0 : (r e).toNNReal ≠ 0 := ENNReal.toNNReal_ne_zero.2 ⟨he.1, he.2.1⟩
    have h3 := aff_tilt hD h0 z1 (by rw [ENNReal.coe_toNNReal he.2.1]; exact he.2.2)
    rw [Kernel.map_apply _ (measurable_obs (hv _)), Kernel.map_apply _ (measurable_obs (hv _))] at h3
    unfold af
    rw [h3, ENNReal.toReal_mul]
    congr 1
    have h4 : 0 < (r e).toReal := ENNReal.toReal_pos he.1 he.2.1
    rw [ENNReal.coe_toReal, Real.coe_sqrt, Real.exp_half, Real.exp_log h4]
    rfl
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_measurable_superset_of_null hall
  have hle : C.law k false ≪ (C.A false).records k C.S := Measure.restrict_le_self.absolutelyContinuous
  have hok : ∀ c ∈ sᶜ, Fac k C c (Real.log (r c).toReal) (fun t => K t c) (fun t => m t c) :=
    fun c hc => by
      by_contra h
      exact hc (hs1 h)
  refine ⟨fun e => Real.log (r e).toReal, sᶜ, fun t => K t, m, ⟨Real.measurable_log.comp r1.ennreal_toReal,
    ⟨hac.restrict _, hac'.restrict _⟩, ?_⟩, fun t => ?_, hs2.compl, ?_, hok⟩
  · unfold Comparison.law weight
    rw [r2, restrict_withDensity hC.2.1]
    refine withDensity_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [r3] with e he
    show r e = ENNReal.ofReal (Real.exp (Real.log (r e).toReal))
    rw [Real.exp_log (ENNReal.toReal_pos he.1 he.2.1), ENNReal.ofReal_toReal he.2.1]
  · refine ⟨K t, given_of hk.1 (hv t) hC.2.1 (h1 t) (h2 t) (d t), fun c hc => ?_⟩
    obtain ⟨a, T, -, -, e, hM, hL⟩ := ((hok c hc).1 t).run
    refine ⟨?_, fun φ hφ => ⟨(hL φ hφ).1, (hL φ hφ).2.1⟩⟩
    have := hM.harm
    rw [← e] at this
    exact this
  · exact hle.ae_le (measure_eq_zero_iff_ae_notMem.1 hs3)

end IGBlueprint.Lib.Wid.N11_1Rep
