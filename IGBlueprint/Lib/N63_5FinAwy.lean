import IGBlueprint.Lib.N63_5FinJnt
import IGBlueprint.Lib.N68_2FinPol
import IGBlueprint.Lib.N68_3FinFlp
import IGBlueprint.Lib.N67_2FinClo

/-!
# Node 63.5: more facts at the random target of a clean host

`Stx`: with the stops and their exchange (`Stp`), the banks do not come over infinity, and the stops of the pair of the exchanged field exist and do not come over infinity.
`stx_every`: this holds almost surely for each clean host.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (J)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

variable {K : ℝ} {w : Word}

theorem hit_null {B : Set (ℂ × Sph)} (hB : MeasurableSet B) (μ : Measure (ℂ × RawCurve)) [IsFiniteMeasure μ] :
    NullMeasurableSet {p : ℂ × RawCurve | ∃ t : I, (p.1, p.2 t) ∈ B} μ := by
  refine QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet ?_ μ
  have hE : MeasurableSet {q : (ℂ × RawCurve) × I | (q.1.1, q.1.2 q.2) ∈ B} := by
    have c1 : Continuous fun q : (ℂ × RawCurve) × I => q.1.2 q.2 := ContinuousEval.continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have c2 : Continuous fun q : (ℂ × RawCurve) × I => (q.1.1, q.1.2 q.2) := (continuous_fst.comp continuous_fst).prodMk c1
    exact c2.measurable hB
  exact N29_12Fin.analytic_proj hE.analyticSet

/-- The banks do not come over infinity. -/
def Awy (v : ℂ) (Z : BankPair) : Prop := pole ∉ coverIn v '' Z.rim

theorem awy_iff (v : ℂ) (Z : BankPair) : Awy v Z ↔ ∀ s : Side, ¬ ∃ t : I, (v, (Z s).rep t) ∈ {p : ℂ × Sph | coverIn p.1 p.2 = pole} := by
  constructor
  · rintro h s ⟨t, ht⟩
    refine h ⟨(Z s).rep t, ?_, ht⟩
    cases s
    · exact .inl (N17_2Chart.rep_mem_trace _ t)
    · exact .inr (N17_2Chart.rep_mem_trace _ t)
  · rintro h ⟨x, hx | hx, e⟩
    · obtain ⟨t, ht, rfl⟩ := hx
      exact h .left ⟨⟨t, ht⟩, by rw [← run_proj]; exact e⟩
    · obtain ⟨t, ht, rfl⟩ := hx
      exact h .right ⟨⟨t, ht⟩, by rw [← run_proj]; exact e⟩

theorem awy_null {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {v : Ω → ℂ} {Z : Ω → BankPair} (hv : AEMeasurable v P) (hZ : AEMeasurable Z P) :
    NullMeasurableSet {ω | Awy (v ω) (Z ω)} P := by
  have hB : MeasurableSet {p : ℂ × Sph | coverIn p.1 p.2 = pole} := meas_cov (measurableSet_singleton pole)
  have h1 := NullMeasurableSet.iInter fun s : Side => (null_pre (pair_aem hv ((measurable_pi_apply s).comp_aemeasurable hZ)) (hit_null hB _)).compl
  refine (congrArg (NullMeasurableSet · P) (Set.ext fun ω => ?_)).mpr h1
  rw [mem_iInter]; exact awy_iff _ _

/-- **The banks at a random target do not come over infinity.** -/
theorem awy_prod (h35 : N51_1Fin.Open35_3) (h66 : Used66_3) (hK : narrow K) (hw : w.branching K) (hw' : w.stoppedProfile K)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ∀ᵐ v ∂ν, v ∈ H) : ∀ᵐ p ∂ν.prod (w.field K), Awy p.1 (geometricBanks K w p.1 p.2) := by
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨hm, hs⟩ := shape_prod h35 hK hw (fun u hu => shape_ex h66 hK hw hu) hν
  refine ae_prod_null (p := fun p : ℂ × HField => Awy p.1 (geometricBanks K w p.1 p.2)) (awy_null measurable_fst.aemeasurable hm) ?_
  filter_upwards [hν, Measure.ae_ae_of_ae_prod hs] with v hv hv'
  filter_upwards [N68_2Fin.poleStep h35 K w v hK hw' hv, hv'] with g h3 h4
  exact h3 h4.2

/-! ### The exchanged field -/

/-- **From the pair to the exchanged field.** -/
theorem pair_prod (h67 : Open67_1) (hK : narrow K) {Q : ℂ × HField → Prop}
    (h : (criticalPair K).stoppedProfile K → (criticalPair K).branching K → ∀ ν : Measure ℂ, IsFiniteMeasure ν → (∀ᵐ v ∂ν, v ∈ H) → ∀ᵐ p ∂ν.prod ((criticalPair K).field K), Q p)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ∀ᵐ v ∂ν, v ∈ H) :
    ∀ᵐ p ∂ν.prod (Word.bare.field K), Q (localCoord exchange p.1, exchangeSigned K p.2) := by
  have hc : Word.bare.complement K = criticalPair K := N36_2Fin.bare_compl K
  have hb : Word.bare.stoppedProfile K := by
    refine ⟨N36_2Fin.bare_legal, fun e r _ => ?_⟩
    rw [N36_2Fin.bare_cum']
    exact ⟨by norm_num, by unfold avoid; linarith [hK.1]⟩
  have hu0 : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  obtain ⟨p1, p2, -⟩ := h67 K .bare Complex.I hK hb hu0
  rw [hc] at p1 p2
  have i1 : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K _
  have i2 : IsProbabilityMeasure ((criticalPair K).field K) := N7_1F.isProb_word K _
  have hν' : ∀ᵐ v ∂ν.map (localCoord exchange), v ∈ H :=
    (ae_map_iff meas_exch.aemeasurable (isOpen_lt continuous_const Complex.continuous_im).measurableSet).2 (hν.mono fun v => exch_H)
  obtain ⟨e1, e2⟩ := exch_ae (K := K) p2 (ν := ν)
  have l2 := h p1 (N49_5Fin.branching_of hK (Or.inr rfl)) (ν.map (localCoord exchange)) inferInstance hν'
  rw [← e2] at l2
  exact ae_of_ae_map e1 l2

/-- The arms of a word do not come over infinity. -/
theorem arm_awy {u : ℂ} {g : HField} (hu : u ∈ H) (hZ : properShape K w u g (geometricBanks K w u g)) (hl : stoppingLaw K w u g) (hA : Awy u (geometricBanks K w u g)) (s : Side) :
    pole ∉ (stoppedArm K w u g s).trace := by
  obtain ⟨τ, α, x, hF⟩ := N68_3Fin.foot_of hu hZ hl s
  have h1 := N67_2Fin.part_facts (N56_9Fin.ban_of hZ hu s).cont le_rfl hF.time.1.le hF.time.2.le
  rw [hF.arm, h1.2.2]
  rintro ⟨x, ⟨t, ht, rfl⟩, e⟩
  refine hA ⟨_, N68_3Fin.Bks.rim s ⟨t, ⟨ht.1, ht.2.trans hF.time.2.le⟩, rfl⟩, e⟩

/-- What is used at one target. -/
structure Stx (K : ℝ) (u : ℂ) (g : HField) : Prop where
  stp : Stp K u g
  awy : Awy u (geometricBanks K .bare u g)
  law : stoppingLaw K (criticalPair K) (localCoord exchange u) (exchangeSigned K g)
  arm : ∀ s, pole ∉ (stoppedArm K (criticalPair K) (localCoord exchange u) (exchangeSigned K g) s).trace

/-- **These facts hold almost surely for each clean host.** -/
theorem stx_every (hI : Inp) (h66 : Used66_3) (h67 : Open67_1) : Every fun d => Stx d.K d.q d.g := by
  refine every_prod hI (Φ := Stx) fun K hK ν hν h => ?_
  have hb : Word.bare.stoppedProfile K := by
    refine ⟨N36_2Fin.bare_legal, fun e r _ => ?_⟩
    rw [N36_2Fin.bare_cum']
    exact ⟨by norm_num, by unfold avoid; linarith [hK.1]⟩
  have h1 := pair_prod (Q := fun p => stoppingLaw K (criticalPair K) p.1 p.2 ∧ ∀ s, pole ∉ (stoppedArm K (criticalPair K) p.1 p.2 s).trace) h67 hK
    (fun p1 b2 ν' i' h' => by
      filter_upwards [law_prod hI.h353 h66 h67 hK b2 p1 h', awy_prod hI.h353 h66 hK b2 p1 h'] with p a b
      exact ⟨a.2.2, arm_awy a.1 a.2.1 a.2.2 b⟩) h
  filter_upwards [stp_prod hI.h353 h66 h67 hK h, awy_prod hI.h353 h66 hK (N49_5Fin.branching_of hK (Or.inl rfl)) hb h, h1] with p a b c
  exact ⟨a, b, c.1, c.2⟩

end IGBlueprint.Lib.N63_5Fin
