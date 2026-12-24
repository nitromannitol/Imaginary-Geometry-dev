import IGBlueprint.Lib.N79_1FedPsdMea
import IGBlueprint.Lib.N79_1FedRepFld

/-!
# `PathSide` of node 79.1: the common space

`exists_coupling`: two laws with a common reading in one space. `coupled`: the reference and the half-plane field with the data of the edge, equal in the
half disc. No common law beyond this is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N79_1FedPsd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd pd_pc)

attribute [local instance] N22_1Fin.fldStd

/-- **Two laws with a common reading.** -/
theorem exists_coupling {Ω Ω' Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω'] [MeasurableSpace Z]
    [StandardBorelSpace Z] {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Ω'} [IsFiniteMeasure ν] {F : Ω → Z} {R : Ω' → Z} (hF : Measurable F)
    (hR : Measurable R) (h : μ.map F ≪ ν.map R) :
    ∃ P : Measure (Ω × Ω'), IsFiniteMeasure P ∧ P.map Prod.fst = μ ∧ P.map Prod.snd ≪ ν ∧ ∀ᵐ ω ∂P, R ω.2 = F ω.1 := by
  set κ := condDistrib id R ν with hκ
  have j : ν.map R ⊗ₘ κ = ν.map fun ω => (R ω, id ω) := compProd_map_condDistrib hR.aemeasurable aemeasurable_id
  have hE : MeasurableSet {q : Z × Ω' | R q.2 = q.1} := measurableSet_eq_fun (hR.comp measurable_snd) measurable_fst
  have h1 : ∀ᵐ z ∂ν.map R, ∀ᵐ ω ∂κ z, R ω = z := by
    refine Measure.ae_ae_of_ae_compProd (p := fun q : Z × Ω' => R q.2 = q.1) ?_
    rw [j]
    exact (ae_map_iff (hR.prodMk measurable_id).aemeasurable hE).2 (.of_forall fun ω => rfl)
  refine ⟨μ ⊗ₘ κ.comap F hF, inferInstance, Measure.fst_compProd _ _, ?_, ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have h2 : ∀ᵐ z ∂ν.map R, κ z A = 0 := by
      have h3 : (ν.map R ⊗ₘ κ) (univ ×ˢ A) = 0 := by
        rw [j, Measure.map_apply (hR.prodMk measurable_id) (MeasurableSet.univ.prod hA)]
        exact measure_mono_null (fun ω hω => hω.2) h0
      rw [Measure.compProd_apply_prod .univ hA, Measure.restrict_univ] at h3
      exact (lintegral_eq_zero_iff (κ.measurable_coe hA)).1 h3
    have h4 := ae_of_ae_map hF.aemeasurable (h.ae_le h2)
    rw [Measure.map_apply measurable_snd hA, ← univ_prod, Measure.compProd_apply_prod .univ hA, Measure.restrict_univ]
    refine (lintegral_eq_zero_iff ((κ.comap F hF).measurable_coe hA)).2 (h4.mono fun ω hω => ?_)
    simpa [Kernel.comap_apply] using hω
  · refine (Measure.ae_compProd_iff (measurableSet_eq_fun (hR.comp measurable_snd) (hF.comp measurable_fst))).2 ?_
    filter_upwards [ae_of_ae_map hF.aemeasurable (h.ae_le h1)] with ω hω
    rwa [Kernel.comap_apply]

variable {p : PairParameters} {I : AnnularCut} {L : CircleWord → Measure DiskPair}

/-- The radial paths of the kernel are continuous. -/
theorem cset_ae (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWord p I), y.1 ∈ N21_3.Cset := by
  have ha := ref_ordered p I hp hI hs ht
  refine ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_
  rw [(hL.2 _ ha).1.1]; exact RepDisk.ae_cont hp.1.1 ha

/-- **The common space.** -/
theorem coupled (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    {c ε : ℚ} (h0 : 0 < ε) (hε : 2 * (ε : ℝ) < min π I.modulus) : ∃ P : Measure (Cod × HField), IsFiniteMeasure P ∧ Coupled p I L c ε P := by
  obtain ⟨h1, h2⟩ := kernel_snd hp hI hs ht hL
  have h0' : (0 : ℝ) < ε := by exact_mod_cast h0
  have := HalfDiscLine.prob_steps (N79_1PosSta.edgeSteps_spec p I (c : ℝ) ε).1
  have s1 : StandardBorelSpace (Fld (halfDisc (c : ℝ) ε)) := LQGMetric.standardBorelSpace_distOn _
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hm := readHalf_meas (p := p) (c := c) hI ht hε
  have hF : Measurable fun z : Cod => readHalf p I c ε (pd z).2 := hm.comp (measurable_snd.comp measurable_pd)
  have e : ((L (refWord p I)).map pc).map (fun z : Cod => readHalf p I c ε (pd z).2) = (refLaw p I).map (readHalf p I c ε) := by
    rw [Measure.map_map hF measurable_pc, ← h2, Measure.map_map hm measurable_snd]
    rfl
  obtain ⟨P, hP, a, b, d⟩ := exists_coupling hF (N79Transfer.measurable_restrict (N79_1FedCon.disc_le c ε))
    (e ▸ (half_equiv (c := (c : ℝ)) hp hI hs ht h0' hε).1)
  exact ⟨P, hP, a, b, d⟩

/-- An almost sure property of the codes is one of the pairs. -/
theorem of_code (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    {c ε : ℚ} {P : Measure (Cod × HField)} [IsFiniteMeasure P] (hP : Coupled p I L c ε P) {Q : DiskPair → Prop} (h : ∀ᵐ ω ∂P, Q (pd ω.1)) : ∀ᵐ y ∂L (refWord p I), Q y := by
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 := N79_1Image.ae_map_of_standard (P := fun z : Cod => Q (pd z)) measurable_fst.aemeasurable h
  rw [hP.fst] at h1
  filter_upwards [cset_ae hp hI hs ht hL, ae_of_ae_map measurable_pc.aemeasurable h1] with y h2 h3
  rwa [pd_pc h2] at h3

end IGBlueprint.Lib.N79_1FedPsd
