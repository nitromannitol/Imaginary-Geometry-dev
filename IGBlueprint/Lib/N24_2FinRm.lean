import IGBlueprint.Lib.N24_2FinCore
import IGBlueprint.Lib.N21_2FinFst
import IGBlueprint.Lib.N21_1PairRecordCode
import IGBlueprint.Lib.N21_2FinShift

/-!
# Node 24.2: characters read on the record at a stop

`ρ` is a path law carried by good paths and `R` a measurable version of the record at `τ`.
`char_int`: two pair laws with the same conditional characters over the surviving set have the same
characters over the record events on which the test survives. `char_transfer` is the converse.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.RMk (Rec)

/-- The survival of a compact set is a Borel property of the code and the time. -/
theorem measurableSet_dm2 {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {p : RadialCode × ℝ≥0 | K ⊆ dm p.2 p.1} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨c, hcK, hcc, hcd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
    have hcne : c.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl
      simp at hcd; exact hne.ne_empty hcd
    obtain ⟨z, rfl⟩ := hcc.exists_eq_range hcne
    have : {p : RadialCode × ℝ≥0 | K ⊆ dm p.2 p.1} = ⋃ m : ℕ, ⋂ k,
        ({p : RadialCode × ℝ≥0 | z k ∈ radialDomain (decodeAngle p.1.1) p.2} ∩
          {p | ‖diskMapRead (p.1.1, p.2, z k)‖ ≤ 1 - 1/((m:ℝ)+1)}) := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff]
      refine (N21_1Survivor.dom_iff_dense (continuous_decodeAngle p.1.1) hK
        (fun k => hcK (mem_range_self k)) hcd).trans ?_
      refine exists_congr fun m => forall_congr' fun k => and_congr_right fun h => ?_
      have : diskMapRead (p.1.1, p.2, z k) = radialMap (decodeAngle p.1.1) p.2 (z k) := ite_eq_left h
      rw [this]
    rw [this]
    refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k => ?_
    have hp : Measurable fun p : RadialCode × ℝ≥0 => ((p.1.1, p.2, z k) : DiskFlowInput) :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_const)
    exact (measurableSet_diskSurvives.preimage hp).inter
      (measurableSet_le (measurable_diskMapRead.comp hp).norm measurable_const)

variable {q μ : ℝ} {a : CircleWord} {ρ : Measure Radial} {τ : Radial → ℝ≥0} {R : Radial → Rec}

theorem code_record {r : Radial} (h : r ∈ N21_3.Cset) (a : CircleWord) (t : ℝ≥0) :
    (recordCode (r.record a t)).2 = cod t r := encodePast_eq_stopRadialCode h t

/-- A measurable version of the record at the stop. -/
theorem exists_rm (hg : ∀ᵐ r ∂ρ, Gp q μ a r) (hτ : AEMeasurable τ ρ) :
    ∃ R : Radial → Rec, Measurable R ∧ ∀ᵐ r ∂ρ, R r = r.record a (τ r) := by
  refine ⟨fun r => (decodeRadial (encodeRadial r)).record a (hτ.mk τ r), ?_, ?_⟩
  · exact (measurable_record_eval a).comp (measurable_encodeRadial.prodMk hτ.measurable_mk)
  · filter_upwards [hg, hτ.ae_eq_mk] with r h1 h2
    rw [← h2, decodeRadial_encode h1.cset]

theorem exists_surv (hg : ∀ᵐ r ∂ρ, Gp q μ a r) (hR : ∀ᵐ r ∂ρ, R r = r.record a (τ r)) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ E : Set Rec, MeasurableSet E ∧ ∀ᵐ r ∂ρ, R r ∈ E ↔ K ⊆ r.dom (τ r) := by
  refine ⟨{z | K ⊆ dm z.1 (recordCode z).2}, ?_, ?_⟩
  · exact (measurableSet_dm2 hK).preimage (f := fun z : Rec => ((recordCode z).2, z.1))
      ((measurable_snd.comp measurable_recordCode).prodMk measurable_fst)
  · filter_upwards [hg, hR] with r h1 h2
    show K ⊆ dm (R r).1 (recordCode (R r)).2 ↔ _
    rw [h2, code_record h1.cset]
    show K ⊆ dm (τ r) (cod (τ r) r) ↔ _
    rw [dm_cod h1.cset h1.life]

variable {P Q : Measure DiskPair}

theorem ae_pair (hP : P.map Prod.fst = ρ) {p : Radial → Prop} (h : ∀ᵐ r ∂ρ, p r) : ∀ᵐ x ∂P, p x.1 := by
  rw [← hP] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem ae_path [IsFiniteMeasure P] (hP : P.map Prod.fst = ρ) {p : Radial → Prop} (h : ∀ᵐ x ∂P, p x.1) :
    ∀ᵐ r ∂ρ, p r := by
  have : Nonempty DiskField := ⟨0⟩
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  rw [← hP]
  exact ae_fst h

theorem sigma_rm (hP : P.map Prod.fst = ρ) (hR : ∀ᵐ r ∂ρ, R r = r.record a (τ r)) :
    readSigma P (fun x : DiskPair => x.1.record a (τ x.1)) = readSigma P fun x => R x.1 :=
  readSigma_congr ((ae_pair hP hR).mono fun _ h => h.symm)

theorem map_rm (hP : P.map Prod.fst = ρ) (hRm : Measurable R) : P.map (fun x => R x.1) = ρ.map R := by
  rw [← hP, Measure.map_map hRm measurable_fst]; rfl

/-- The conditional character as a function of the record. -/
theorem exists_charFn [IsProbabilityMeasure P] (hP : P.map Prod.fst = ρ) (hRm : Measurable R)
    (φ : DiskTest) : ∃ g : Rec → ℂ, Measurable g ∧ Integrable g (ρ.map R) ∧
      (∀ᵐ x ∂P, P[fun y : DiskPair => cis (y.2 φ) | readSigma P fun x => R x.1] x = g (R x.1)) ∧
      ∀ C, MeasurableSet C → ∫ x in (fun x : DiskPair => R x.1) ⁻¹' C, cis (x.2 φ) ∂P =
        ∫ z in C, g z ∂ρ.map R := by
  have hRm' : Measurable fun x : DiskPair => R x.1 := hRm.comp measurable_fst
  have hi : Integrable (fun y : DiskPair => cis (y.2 φ)) P := integrable_test measurable_snd φ
  have hle := N21_3.readSigma_le P fun x : DiskPair => R x.1
  obtain ⟨g, hg, hgP⟩ := known_factor (P := P) (F := fun x : DiskPair => R x.1)
    (M := P[fun y : DiskPair => cis (y.2 φ) | readSigma P fun x => R x.1]) fun B hB =>
      (mem_readSigma.1 (stronglyMeasurable_condExp.measurable hB)).2
  have hgi : Integrable g (ρ.map R) := by
    rw [← map_rm hP hRm]
    exact (integrable_map_measure hg.aestronglyMeasurable hRm'.aemeasurable).2
      (integrable_condExp.congr hgP)
  refine ⟨g, hg, hgi, hgP, fun C hC => ?_⟩
  have hE : MeasurableSet[readSigma P fun x : DiskPair => R x.1] ((fun x : DiskPair => R x.1) ⁻¹' C) :=
    mem_readSigma.2 ⟨hRm' hC, C, hC, ae_of_all _ fun x => Iff.rfl⟩
  rw [← setIntegral_condExp hle hi hE, ← map_rm hP hRm,
    setIntegral_map hC hg.aestronglyMeasurable hRm'.aemeasurable]
  exact setIntegral_congr_ae (hRm' hC) (hgP.mono fun x hx _ => hx)

/-- The conditional characters of `P` at the stop are given by `Ψ` while the test survives. -/
def CharAt (P : Measure DiskPair) (a : CircleWord) (τ : Radial → ℝ≥0) (φ : DiskTest) (Ψ : Radial → ℂ) : Prop :=
  ∀ᵐ x ∂P, tsupport φ ⊆ x.1.dom (τ x.1) →
    condExp (readSigma P fun x : DiskPair => x.1.record a (τ x.1)) P (fun y => cis (y.2 φ)) x = Ψ x.1

theorem char_int [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P.map Prod.fst = ρ)
    (hQ : Q.map Prod.fst = ρ) (hRm : Measurable R) (hR : ∀ᵐ r ∂ρ, R r = r.record a (τ r)) {φ : DiskTest}
    {Ψ : Radial → ℂ} (h1 : CharAt P a τ φ Ψ) (h2 : CharAt Q a τ φ Ψ) {C : Set Rec} (hC : MeasurableSet C)
    (hs : ∀ᵐ r ∂ρ, R r ∈ C → tsupport φ ⊆ r.dom (τ r)) :
    ∫ x in (fun x : DiskPair => R x.1) ⁻¹' C, cis (x.2 φ) ∂P =
      ∫ x in (fun x : DiskPair => R x.1) ⁻¹' C, cis (x.2 φ) ∂Q := by
  obtain ⟨g, hg, -, hg1, hg2⟩ := exists_charFn hP hRm φ
  obtain ⟨g', hg', -, hg1', hg2'⟩ := exists_charFn hQ hRm φ
  have k1 : ∀ᵐ r ∂ρ, R r ∈ C → g (R r) = Ψ r := by
    refine ae_path hP (p := fun r => R r ∈ C → g (R r) = Ψ r) ?_
    unfold CharAt at h1
    rw [sigma_rm hP hR] at h1
    filter_upwards [h1, hg1, ae_pair hP hs] with x e1 e2 e3 hx
    rw [← e2]; exact e1 (e3 hx)
  have k2 : ∀ᵐ r ∂ρ, R r ∈ C → g' (R r) = Ψ r := by
    refine ae_path hQ (p := fun r => R r ∈ C → g' (R r) = Ψ r) ?_
    unfold CharAt at h2
    rw [sigma_rm hQ hR] at h2
    filter_upwards [h2, hg1', ae_pair hQ hs] with x e1 e2 e3 hx
    rw [← e2]; exact e1 (e3 hx)
  rw [hg2 C hC, hg2' C hC]
  refine setIntegral_congr_ae hC ?_
  have hm : MeasurableSet {z | z ∈ C → g z = g' z} := by
    have : {z | z ∈ C → g z = g' z} = Cᶜ ∪ {z | g z = g' z} := by ext z; simp [imp_iff_not_or]
    rw [this]
    exact hC.compl.union (measurableSet_eq_fun hg hg')
  refine (ae_map_iff hRm.aemeasurable hm).2 ?_
  filter_upwards [k1, k2] with r e1 e2 hr
  rw [e1 hr, e2 hr]

theorem char_transfer [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P.map Prod.fst = ρ)
    (hQ : Q.map Prod.fst = ρ) (hg : ∀ᵐ r ∂ρ, Gp q μ a r) (hRm : Measurable R)
    (hR : ∀ᵐ r ∂ρ, R r = r.record a (τ r)) {φ : DiskTest} {Ψ : Radial → ℂ} (h2 : CharAt Q a τ φ Ψ)
    (h : ∀ C, MeasurableSet C → (∀ᵐ r ∂ρ, R r ∈ C → tsupport φ ⊆ r.dom (τ r)) →
      ∫ x in (fun x : DiskPair => R x.1) ⁻¹' C, cis (x.2 φ) ∂P =
        ∫ x in (fun x : DiskPair => R x.1) ⁻¹' C, cis (x.2 φ) ∂Q) : CharAt P a τ φ Ψ := by
  obtain ⟨g, hgm, hgi, hg1, hg2⟩ := exists_charFn hP hRm φ
  obtain ⟨g', hgm', hgi', hg1', hg2'⟩ := exists_charFn hQ hRm φ
  obtain ⟨E, hE, hEs⟩ := exists_surv hg hR (show IsCompact (tsupport φ) from φ.hasCompactSupport)
  have k2 : ∀ᵐ r ∂ρ, R r ∈ E → g' (R r) = Ψ r := by
    refine ae_path hQ (p := fun r => R r ∈ E → g' (R r) = Ψ r) ?_
    unfold CharAt at h2
    rw [sigma_rm hQ hR] at h2
    filter_upwards [h2, hg1', ae_pair hQ hEs] with x e1 e2 e3 hx
    rw [← e2]; exact e1 (e3.1 hx)
  have k3 : g =ᵐ[(ρ.map R).restrict E] g' := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hgi.restrict hgi'.restrict fun C hC _ => ?_
    rw [Measure.restrict_restrict hC, ← hg2 _ (hC.inter hE), ← hg2' _ (hC.inter hE)]
    exact h _ (hC.inter hE) (hEs.mono fun r hr hx => hr.1 hx.2)
  have k4 : ∀ᵐ r ∂ρ, R r ∈ E → g (R r) = g' (R r) :=
    ae_of_ae_map hRm.aemeasurable ((ae_restrict_iff' hE).1 k3)
  unfold CharAt
  rw [sigma_rm hP hR]
  filter_upwards [hg1, ae_pair hP k2, ae_pair hP k4, ae_pair hP hEs] with x e1 e2 e3 e4 hx
  rw [e1, e3 (e4.2 hx), e2 (e4.2 hx)]

end IGBlueprint.Lib.N24_2Fin
