import IGBlueprint.Lib.N27_5ProperFamily
import IGBlueprint.Lib.N27_5RecruitmentContradiction
import IGBlueprint.Lib.N27_5ReceiverTest
import IGBlueprint.Lib.N27_5ConfinedExit
import IGBlueprint.Lib.N27_5StopRead

/-! The ordinary free-opening recruitment test has positive area
probability on every countable fresh receiver test. This is the
ShortHelpers contradiction on the actual independent ordinary family.
The compact kernels are the prescribed conditional kernels of the
original maximal proper law, with their exact centered field read. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5OrdinaryRecruitment
open N27_5ProperFamily N27_5FamilyKernel N27_5RecruitmentRead N27_5ReceiverRead
open N27_5ReceiverTest N27_5ConfinedExit N27_5StopRead N27_5ExitList
open N27_5RecruitmentTransfer N27_5RecruitmentContradiction N27_5CoverEvent
open N27_5MarkedLogLaw N27_5SampleLiveLog N20_0

/-- A fixed compact exit pair is eligible when its whole outer closed
buffer, moved to the physical seed, lies in the desired region. -/
def eligibleSeed (D : Window) (i : PairIndex) : Set ℂ :=
  {z | (fun w : ℂ=>w+z) '' closure (points (outer i))⊆points D}

theorem isOpen_eligibleSeed (D : Window) (i : PairIndex) : IsOpen (eligibleSeed D i) := by
  apply Metric.isOpen_iff.2
  intro z hz
  let K := (fun w : ℂ=>w+z) '' closure (points (outer i))
  have hK : IsCompact K := (compact_rational_closure i.1.2).image (continuous_id.add continuous_const)
  obtain ⟨ε,hε,hSub⟩ := hK.exists_cthickening_subset_open D.isOpen hz
  refine ⟨ε,hε,fun w hw=>?_⟩
  rintro _ ⟨v,hv,rfl⟩
  apply hSub
  have hmem : v+z∈K := ⟨v,hv,rfl⟩
  apply mem_cthickening_of_dist_le _ _ _ _ hmem
  simpa [dist_eq_norm,add_sub_add_left_eq_sub] using (mem_ball.1 hw).le

def eligible (D : Window) (idx : ℕ→PairIndex) (F : Type*) (i : ℕ) : Set (F×ℂ) :=
  Prod.snd ⁻¹' eligibleSeed D (idx i)

theorem measurable_eligible {F : Type*} [MeasurableSpace F] (D : Window) (idx : ℕ→PairIndex) (i : ℕ) :
    MeasurableSet (eligible D idx F i) :=
  measurable_snd (isOpen_eligibleSeed D (idx i)).measurableSet

/-- The exact conclusion of the common retained compact-kernel
comparison, expressed in the physical field of one fixed background.
The full marked law of a helper is the actual physicalPair, and the
observed geometric exit read is centered at its fixed seed. -/
def CompactKernelAgreement {b : Background} (D : Window) (p : Seed) (θ : ℝ)
    (idx : ℕ→PairIndex) (K : ∀ i,Kernel (Fld (outer (idx i))) Curve)
    (read : ∀ i,Fld b.U×ℂ→Fld (outer (idx i))) : Prop :=
  ∀ z∈points b.U,∀ R : Kernel (Fld b.U) Ray,∀ _ : IsMarkovKernel R,
    b.law ⊗ₘ R=physicalPair b p z θ →
    ∀ᵐ H∂b.law,∀ i,z∈eligibleSeed D (idx i) →
      (R H).map (stopRead (around b.U z) (inner (idx i)))=K i (read i (H,z))

/-- Positivity for an ordinary actual receiver, on a fixed measurable
compact test. All hypotheses about its stopped coordinates concern
the exact 22.1 marginals and the full marked witness. The sole kernel
interface is the common retained compact exit law. -/
theorem ae_positive_recruitment {b : Background} {k : ℝ} (hk : flowing k)
    (hU : b.U≠⊤) (hFit : b.fits (.flow k 0 0))
    (hShort : ShortHelpers k) (D : Window) (hDU : D≤b.U)
    {ν : Measure ℂ} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    (idx : ℕ→PairIndex) (hIdx : Function.Surjective idx)
    (K : ∀ i,Kernel (Fld (outer (idx i))) Curve) [∀ i,IsMarkovKernel (K i)]
    (read : ∀ i,Fld b.U×ℂ→Fld (outer (idx i))) (hRead : ∀ i,Measurable (read i))
    (z₀ : ℂ) (hz₀ : z₀∈points b.U) (θ : ℝ)
    (hPD : ∀ z∈points b.U,properData (around b.U z)
      (fun w=>b.m (w+z)+θ*(Seed.flow k 0 0).σ))
    (hMarked : ∀ z∈points b.U,∀ n,
      ∀ᵐ y∂exitJoint (.flow k 0 0) (fun w=>b.m (w+z)+θ*(Seed.flow k 0 0).σ)
        (exhauster (around b.U z) n) (around b.U z),
      PrefixLogGood y.1 (y.1.exitTime (exhauster (around b.U z) n)))
    (hKernel : CompactKernelAgreement (b:=b) D (.flow k 0 0) θ idx K read)
    (n : ℕ) (r₀ r u s t v v₀ : ℝ)
    (h₀ : r₀<r) (hru : r<u) (hus : u≤s) (hst : s<t) (htv : t≤v) (h₁ : v<v₀) :
    ∀ᵐ y∂physicalPair b (.flow k 0 0) z₀ θ,
      readyTest (around b.U z₀) D z₀ n r₀ r v v₀ y.2 →
      0<recruitment ν K read (eligible D idx (Fld b.U)) (y.1,pieceRead z₀ s t (y.2 n)) := by
  let p := Seed.flow k 0 0
  let μ := b.law
  let J₀ := physicalPair b p z₀ θ
  have hp : p.good := by
    refine ⟨hk.1,?_⟩
    simp only [p,Seed.flow,mul_zero,zero_div,add_zero]
    linarith [hk.2]
  obtain hB|hB := hFit.1
  · have hm := N22_1.continuousOn_of_harmonic hB.2.2.1
    have hμ : μ=gffLaw b.U b.m := by simp [μ,Background.law,hU]
    letI : IsProbabilityMeasure μ := hμ.symm ▸
      N25_2.isProbabilityMeasure_gffLaw hB.1.2 (hm.locallyIntegrableOn b.U.isOpen.measurableSet)
    letI : IsProbabilityMeasure J₀ := (physicalPair_spec hU hB.1.2 hm hp z₀ θ (hPD z₀ hz₀)).1
    let el := eligible D idx (Fld b.U)
    have hel : ∀ i,MeasurableSet (el i) := measurable_eligible D idx
    let Q (y : Fld b.U×Ray) := pieceRead z₀ s t (y.2 n)
    have hQ : Measurable Q := (measurable_pieceRead z₀ s t).comp ((measurable_pi_apply n).comp measurable_snd)
    let f (i : ℕ) (x : (Fld b.U×Ray)×ℂ) :=
      seedProbability K read el i ((x.1.1,Q x.1),x.2)
    have hf (i : ℕ) : Measurable (f i) :=
      (measurable_seedProbability K read hRead el hel i).comp
        ((measurable_fst.fst.prodMk (hQ.comp measurable_fst)).prodMk measurable_snd)
    let F := {y : Fld b.U×Ray | readyTest (around b.U z₀) D z₀ n r₀ r v v₀ y.2 ∧
      recruitment ν K read el (y.1,Q y)=0}
    have hF : MeasurableSet F :=
      (measurable_snd (measurableSet_readyTest (around b.U z₀) D z₀ n r₀ r v v₀)).inter
        (measurableSet_eq_fun ((measurable_recruitment ν K read hRead el hel).comp
          (measurable_fst.prodMk hQ)) measurable_const)
    have hZero : ∀ᵐ y∂J₀.restrict F,∀ i,∀ᵐ z∂ν,f i (y,z)=0 :=
      (ae_restrict_iff' hF).2 (ae_of_all _ fun y hy=>
        ae_zero_probability_of_zero_recruitment K read hRead el hel (y.1,Q y) hy.2)
    obtain ⟨a,ha,hA⟩ := exists_dense_zero_list ⟨z₀,hz₀⟩ F hF f hf hZero
    let z (i : ℕ) := Nat.casesOn i z₀ a
    have hz (i : ℕ) : z i∈points b.U := by
      cases i with
      | zero=>exact hz₀
      | succ i=>exact ha.1 (mem_range_self i)
    have hDense : denseList b.U (fun i=>z (i+1)) := ha
    obtain ⟨R,hR,hFamily,hJoint⟩ := exists_ordinary_family hk hU hFit z (fun _=>θ) hz
      (fun i=>hPD (z i) (hz i))
    letI : ∀ i,IsMarkovKernel (R i) := hR
    let P := μ ⊗ₘ productKernel R
    have hJ : μ ⊗ₘ R 0=J₀ := hJoint 0
    let E (i m : ℕ) := {x : (Fld b.U×Ray)×Ray | z i∈eligibleSeed D (idx m) ∧
      Covers (translated (z i,stopRead (around b.U (z i)) (inner (idx m)) x.2),Q x.1)}
    have hE (i m : ℕ) : MeasurableSet (E i m) := by
      by_cases hEl : z i∈eligibleSeed D (idx m)
      · simp only [E,hEl,true_and]
        exact ((measurable_translated.comp (measurable_const.prodMk
          ((measurable_stopRead _ _).comp measurable_snd))).prodMk (hQ.comp measurable_fst)) measurableSet_covers
      · simp [E,hEl]
    have hNone (i : ℕ) (hi : i≠0) (m : ℕ) :
        ∀ᵐ y∂(μ ⊗ₘ R 0).restrict F,R i y.1 {x | (y,x)∈E i m}=0 := by
      rw [hJ]
      have hLocal := hKernel (z i) (hz i) (R i) (hR i) (hJoint i)
      have hField : J₀.map Prod.fst=μ := by rw [←hJ,Measure.fst_compProd]
      have hLocal' := ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable
        (hField.symm ▸ hLocal)) (s:=F)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      filter_upwards [hA,hLocal'] with y hy hc
      by_cases hEl : z (j+1)∈eligibleSeed D (idx m)
      · have hp0 := hy j m
        change seedProbability K read el m ((y.1,Q y),a j)=0 at hp0
        simp only [seedProbability,el,eligible,z,Nat.casesOn_succ,mem_preimage,hEl,if_true] at hp0
        have hEq := hc m hEl
        have hMeas : MeasurableSet {c | Covers (translated (z (j+1),c),Q y)} :=
          ((measurable_translated.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const) measurableSet_covers
        have hMap := congrArg (fun M : Measure Curve=>M {c | Covers (translated (z (j+1),c),Q y)}) hEq
        rw [Measure.map_apply (measurable_stopRead _ _) hMeas] at hMap
        simpa [E,hEl,z] using hMap.trans hp0
      · simp [E,hEl]
    have hPrefix (i : ℕ) :
        ∀ᵐ ω∂P,(Ray.consistent (exhauster (around b.U (z i))) (ω.2 i) ∧
          (∀ n,PrefixLogGood (ω.2 i n) (Ray.endTime (around b.U (z i)) (ω.2 i) n))) ∧
          ∀ n,ω.2 i n∈planeCont := by
      let W := around b.U (z i)
      let m := fun w=>b.m (w+z i)+θ*p.σ
      have hMax := maximal_field_continuous hp (hPD (z i) (hz i))
      have hs := hFamily.2.2.2.2.1 i
      have hR := ae_proper_sample_prefixes hU hs hMax.1 (hMarked (z i) (hz i))
      obtain ⟨-, -, hh⟩ := hs
      simp only [hU,if_false] at hh
      have hc := hMax.2.2
      rw [←hh.2] at hc
      exact hR.and (ae_of_ae_map hh.1 hc)
    have hEx (i : ℕ) : Exhausts (around b.U (z i)) (exhauster (around b.U (z i))) :=
      Classical.epsilon_spec (n22_1 p _ _ hp (hPD (z i) (hz i))).2.1
    have hShort' := hShort b P z θ Prod.fst Prod.snd hFamily hDense
    have hCover : ∀ᵐ ω∂P,(ω.1,ω.2 0)∈F→∃ i≠0,∃ m,((ω.1,ω.2 0),ω.2 i)∈E i m := by
      filter_upwards [ae_all_iff.2 hPrefix,hShort'] with ω hPr hSh hFail
      let A := Passage.ray b.U z₀ (ω.2 0) k θ
      obtain ⟨hFresh,hRoom⟩ := readyTest_spec (hEx 0) (hPr 0).1.1 (hPr 0).1.2 (hPr 0).2
        p θ 0 h₀ (hru.trans (hus.trans_lt (hst.trans_le htv))) h₁ hFail.1
      have hrD : A.pos r∈points D := hRoom (mem_image_of_mem _ ⟨le_rfl,(hru.trans (hus.trans_lt (hst.trans_le htv))).le⟩)
      obtain ⟨i,hi,hConf⟩ := hSh r u v hru (hus.trans_lt (hst.trans_le htv)) hFresh (points D) (D.isOpen.mem_nhds hrD)
      obtain ⟨m,hV,hElig,hCov⟩ := exists_covering_exit_of_confinedHelper hDU hU
        (hEx i) (hPr i).1.1 (hPr i).1.2 p θ 0 hru hus hst htv hFresh hConf subset_rfl hRoom
      obtain ⟨l,hl⟩ := hIdx m
      refine ⟨i,hi,l,?_⟩
      change z i∈eligibleSeed D (idx l) ∧
        Covers (translated (z i,stopRead (around b.U (z i)) (inner (idx l)) (ω.2 i)),Q (ω.1,ω.2 0))
      rw [hl,translated_eq,stopRead_eq (hEx i) (hPr i).1.1 (hPr i).1.2 (hPr i).2 hV]
      have hTime := hFail.1.1
      rw [planeContinuous,if_pos ((hPr 0).2 n)] at hTime
      rw [show Q (ω.1,ω.2 0)=A.piece s t from pieceRead_eq_live (hEx 0)
        (hPr 0).1.1 (hPr 0).1.2 (hPr 0).2 p θ 0 hst.le (htv.trans (h₁.le.trans hTime))]
      exact ⟨hElig,hCov⟩
    have hNull := failure_null_of_helpers μ R F hF E hE hNone hCover
    rw [hJ] at hNull
    rw [ae_iff]
    convert hNull using 1
    ext y
    simp [F,not_imp,not_lt,nonpos_iff_eq_zero]
  · exact False.elim (hU hB.1)

end IGBlueprint.Lib.N27_5OrdinaryRecruitment

#print axioms IGBlueprint.Lib.N27_5OrdinaryRecruitment.isOpen_eligibleSeed
#print axioms IGBlueprint.Lib.N27_5OrdinaryRecruitment.ae_positive_recruitment
