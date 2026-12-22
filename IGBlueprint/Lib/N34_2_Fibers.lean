import IGBlueprint.Lib.N34_2_FixedCut
import IGBlueprint.Lib.N34_2_KernelPaths
import IGBlueprint.Lib.N34_2_FiberTools
import IGBlueprint.Lib.N34_2_MeanRead
import IGBlueprint.Lib.N24_2_FrameDense
import IGBlueprint.Lib.N24_2_StopProjection
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N26_1GeometricRead

/-!
Card 18 of node 34.2: the projection test and the scalar law of almost every fiber of the chart
kernel, at all rational times after the visit.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.Lib.N34_2

open LQGMetric
open IGBlueprint IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N24_2 (osc remEval splitPhase projOn)
open IGBlueprint.Lib.N25_5BankDenseMoment (SupportIdx supportK supportSeq supportTest
  exists_supportIdx)
open InteractingSLE.Sec2.Assembly (PCode enc)

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

theorem regular_zero_apply (ψ : DiskTest) : regular dWin (0 : ℂ → ℝ) ψ = 0 := by
  have h : ∃ h : Fld dWin, ∀ φ : Test dWin, h φ = ∫ z, (0 : ℂ → ℝ) z * φ z :=
    ⟨0, fun φ => by simp⟩
  have h2 := Classical.epsilon_spec h ψ
  unfold regular
  rw [h2]
  simp

theorem coefficients_zero {n : ℕ} (v : Fin n → DiskTest) (h : DiskField) (i : Fin n) :
    coefficients v (0 : ℂ → ℝ) h i = h (dirTest (v i)) := by
  unfold coefficients
  rw [sub_apply, regular_zero_apply, sub_zero]

theorem remainder_zero_apply {n : ℕ} (v : Fin n → DiskTest) (h : DiskField) (ψ : DiskTest) :
    remainder v (0 : ℂ → ℝ) h ψ = remEval v ψ h := by
  unfold remainder remEval
  simp only [coefficients_zero]
  rw [sub_apply, sum_apply]
  simp [smul_eq_mul]

theorem measurable_remainder_zero {n : ℕ} (v : Fin n → DiskTest) :
    Measurable (remainder v (0 : ℂ → ℝ)) := by
  have h : Measurable[_, DistOn.measurableSpace dWin] (remainder v (0 : ℂ → ℝ)) := by
    refine measurable_comap_iff.2 (measurable_pi_iff.2 fun ψ => ?_)
    have e : (fun h : DiskField => remainder v (0 : ℂ → ℝ) h ψ) = remEval v ψ :=
      funext fun h => remainder_zero_apply v h ψ
    change Measurable (fun h : DiskField => remainder v (0 : ℂ → ℝ) h ψ)
    rw [e]
    exact IGBlueprint.Lib.N24_2.measurable_remEval v ψ
  exact h

theorem comap_remainder_le {n : ℕ} (v : Fin n → DiskTest) :
    MeasurableSpace.comap (remainder v (0 : ℂ → ℝ) ∘ (Prod.snd : DiskPair → DiskField))
        inferInstance ≤
      ⨆ ψ : DiskTest, MeasurableSpace.comap (fun x : DiskPair => remEval v ψ x.2)
        inferInstance := by
  change MeasurableSpace.comap (remainder v (0 : ℂ → ℝ) ∘ (Prod.snd : DiskPair → DiskField))
    (MeasurableSpace.comap (fun (h : DiskField) (φ : DiskTest) => h φ) MeasurableSpace.pi) ≤ _
  rw [MeasurableSpace.comap_comp]
  unfold MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun ψ => le_iSup_of_le ψ (le_of_eq ?_)
  rw [MeasurableSpace.comap_comp]
  congr 1
  funext x
  exact remainder_zero_apply v x.2 ψ

theorem remEval_lin {n : ℕ} (v : Fin n → DiskTest) (s : Finset DiskTest) (c : DiskTest → ℝ) :
    ∃ j : DiskTest, ∀ h : DiskField, remEval v j h = ∑ i ∈ s, c i * remEval v i h := by
  refine ⟨∑ i ∈ s, c i • i, fun h => ?_⟩
  unfold remEval
  simp only [map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A vanishing family of integrals over a generating system extends to all events, and then over
a countable union of pieces. -/
theorem zero_of_pi_union {α β ι : Type*} [MeasurableSpace α] [mβ : MeasurableSpace β]
    [Countable ι] {ν : Measure α} {F : α → β} (hF : Measurable F) {g : α → ℂ}
    (hg : Integrable g ν) {C : Set (Set β)} (hgen : mβ = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (huniv : univ ∈ C) {S : ι → Set β} (hS : ∀ i, MeasurableSet (S i))
    {I : Set ι} (h : ∀ i ∈ I, ∀ T ∈ C, ∫ x in F ⁻¹' (T ∩ S i), g x ∂ν = 0)
    {T : Set β} (hT : MeasurableSet T) (hsub : T ⊆ ⋃ i ∈ I, S i) :
    ∫ x in F ⁻¹' T, g x ∂ν = 0 := by
  have h1 : ∀ i ∈ I, ∀ U : Set β, MeasurableSet U → ∫ x in F ⁻¹' (U ∩ S i), g x ∂ν = 0 := by
    intro i hi U hU
    have htot : ∫ x in F ⁻¹' S i, g x ∂ν = 0 := by
      have := h i hi univ huniv
      rwa [univ_inter] at this
    refine MeasurableSpace.induction_on_inter
      (C := fun U _ => ∫ x in F ⁻¹' (U ∩ S i), g x ∂ν = 0) hgen hpi (by simp)
      (fun U hU => h i hi U hU) (fun U hU hU0 => ?_) (fun f hd hm hf => ?_) U hU
    · have e : F ⁻¹' (Uᶜ ∩ S i) = F ⁻¹' S i \ F ⁻¹' (U ∩ S i) := by
        ext x
        simp only [mem_preimage, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
        tauto
      rw [e, setIntegral_sdiff (hF (hU.inter (hS i))) hg.integrableOn
        (preimage_mono inter_subset_right), htot, hU0, sub_zero]
    · rw [iUnion_inter, preimage_iUnion, integral_iUnion (fun n => hF ((hm n).inter (hS i)))
        (fun a b hab => ((hd hab).mono inter_subset_left inter_subset_left).preimage F)
        hg.integrableOn]
      simp only [hf, tsum_zero]
  rcases I.eq_empty_or_nonempty with hI | hI
  · have : T = ∅ := subset_empty_iff.1 (by simpa [hI] using hsub)
    simp [this]
  obtain ⟨e, he⟩ := (to_countable I).exists_eq_range hI
  set D : ℕ → Set β := disjointed fun n => T ∩ S (e n) with hD
  have hTD : T = ⋃ n, D n := by
    rw [hD, iUnion_disjointed]
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun _ => inter_subset_left)
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hsub hx)
    rw [he] at hi
    obtain ⟨n, rfl⟩ := hi
    exact mem_iUnion.2 ⟨n, hx, hxi⟩
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed fun n => hT.inter (hS _)
  have hD0 : ∀ n, ∫ x in F ⁻¹' D n, g x ∂ν = 0 := by
    intro n
    have e1 : D n ∩ S (e n) = D n :=
      inter_eq_left.2 ((disjointed_subset _ n).trans inter_subset_right)
    rw [← e1]
    exact h1 (e n) (he ▸ mem_range_self n) (D n) (hDm n)
  rw [hTD, preimage_iUnion, integral_iUnion (fun n => hF (hDm n))
    (fun a b hab => (disjoint_disjointed _ hab).preimage F) hg.integrableOn]
  simp only [hD0, tsum_zero]

/-- A countable system of sets, closed under intersection, which generates. -/
def piSys (β : Type*) [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
    (s : Finset ℕ) : Set β :=
  ⋂ n ∈ s, MeasurableSpace.natGeneratingSequence β n

theorem piSys_spec (β : Type*) [mβ : MeasurableSpace β] [MeasurableSpace.CountablyGenerated β] :
    (∀ s, MeasurableSet (piSys β s)) ∧ mβ = MeasurableSpace.generateFrom (range (piSys β)) ∧
      IsPiSystem (range (piSys β)) ∧ univ ∈ range (piSys β) := by
  have hm : ∀ s, MeasurableSet (piSys β s) := fun s =>
    s.measurableSet_biInter fun n _ => MeasurableSpace.measurableSet_natGeneratingSequence n
  refine ⟨hm, le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_), ?_, ⟨∅, by simp [piSys]⟩⟩
  · conv_lhs => rw [← MeasurableSpace.generateFrom_natGeneratingSequence β]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨{n}, by simp [piSys]⟩
  · rintro _ ⟨s, rfl⟩
    exact hm s
  · rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ -
    refine ⟨s ∪ s', ?_⟩
    ext x
    simp only [piSys, mem_iInter, mem_inter_iff, Finset.mem_union]
    exact ⟨fun h => ⟨fun n hn => h n (.inl hn), fun n hn => h n (.inr hn)⟩,
      fun h n hn => hn.elim (h.1 n) (h.2 n)⟩

/-- Equality of integrals over products with the parameter gives equality in almost every
fiber. -/
theorem fiber_ae_eq {Z β : Type*} [MeasurableSpace Z] [MeasurableSpace β] (μ : Measure Z)
    [IsFiniteMeasure μ] (L : Kernel Z β) [IsMarkovKernel L] {f g : β → ℂ} (hf : Measurable f)
    (hg : Measurable g) (hfb : ∀ y, ‖f y‖ ≤ 1) (hgb : ∀ y, ‖g y‖ ≤ 1) (γ : ℂ) {A : Set β}
    (hA : MeasurableSet A)
    (h : ∀ Z' : Set Z, MeasurableSet Z' →
      ∫ q in Z' ×ˢ A, f q.2 ∂(μ ⊗ₘ L) = γ * ∫ q in Z' ×ˢ A, g q.2 ∂(μ ⊗ₘ L)) :
    ∀ᵐ z ∂μ, ∫ y in A, f y ∂L z = γ * ∫ y in A, g y ∂L z := by
  have key : ∀ k : β → ℂ, Measurable k → (∀ y, ‖k y‖ ≤ 1) →
      Integrable (fun z => ∫ y in A, k y ∂L z) μ ∧
      ∀ Z' : Set Z, MeasurableSet Z' →
        ∫ q in Z' ×ˢ A, k q.2 ∂(μ ⊗ₘ L) = ∫ z in Z', ∫ y in A, k y ∂L z ∂μ := by
    intro k hk hkb
    have hm : StronglyMeasurable fun z => ∫ y in A, k y ∂L z := by
      have e : (fun z => ∫ y in A, k y ∂L z) = fun z => ∫ y, A.indicator k y ∂L z :=
        funext fun z => (integral_indicator hA).symm
      rw [e]
      exact (hk.indicator hA).stronglyMeasurable.integral_kernel
    refine ⟨Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_),
      fun Z' hZ' => ?_⟩
    · refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
        (fun y _ => hkb y)).trans ?_
      rw [one_mul]
      exact measureReal_le_one
    · refine Measure.setIntegral_compProd hZ' hA ?_
      exact (Integrable.of_bound (hk.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun q => hkb q.2)).integrableOn
  obtain ⟨hfi, hfe⟩ := key f hf hfb
  obtain ⟨hgi, hge⟩ := key g hg hgb
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ)
    (g := fun z => γ * ∫ y in A, g y ∂L z) (fun _ _ _ => hfi.integrableOn)
    (fun _ _ _ => (hgi.const_mul γ).integrableOn) (fun Z' hZ' _ => ?_)
  rw [← hfe Z' hZ', h Z' hZ', hge Z' hZ', integral_const_mul]

/-- Conditional expectation on a set which is read from an observation. -/
theorem condExp_on_read {α H : Type} [mα : MeasurableSpace α] [MeasurableSpace H]
    {M : Measure α} [IsFiniteMeasure M] {F : α → H} (hF : Measurable F) {f k : α → ℂ} (hf : Integrable f M) (hk : Integrable k M)
    (hkm : Measurable[MeasurableSpace.comap F inferInstance] k) {W : Set H} (hW : MeasurableSet W)
    (h : ∀ T : Set H, MeasurableSet T → T ⊆ W →
      ∫ x in F ⁻¹' T, f x ∂M = ∫ x in F ⁻¹' T, k x ∂M) :
    ∀ᵐ x ∂M, F x ∈ W → condExp (readSigma M F) M f x = k x := by
  have hle : readSigma M F ≤ mα := N30_2ReadIndependence.readSigma_le_ambient F
  have hco : MeasurableSpace.comap F inferInstance ≤ readSigma M F := by
    rintro s ⟨S, hS, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hF hS, F ⁻¹' S, ⟨S, hS, rfl⟩, Eventually.of_forall fun _ => Iff.rfl⟩
  set S := F ⁻¹' W with hS
  have hSG : MeasurableSet[readSigma M F] S := hco _ ⟨W, hW, rfl⟩
  have hS0 : MeasurableSet S := hF hW
  have hkS : StronglyMeasurable[readSigma M F] (S.indicator k) :=
    ((hkm.mono hco le_rfl).indicator hSG).stronglyMeasurable
  have h1 : S.indicator k =ᵐ[M] condExp (readSigma M F) M (S.indicator f) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle (hf.indicator hS0)
      (fun _ _ _ => (hk.indicator hS0).integrableOn) (fun s hs _ => ?_)
      hkS.aestronglyMeasurable
    obtain ⟨t, ht, hst⟩ := N30_2ReadIndependence.known_of_readSigma (P := M) F hs
    obtain ⟨T, hT, rfl⟩ := ht
    have e : s =ᵐ[M] F ⁻¹' T := hst.mono fun x hx => propext hx
    rw [setIntegral_congr_set e, setIntegral_congr_set e, setIntegral_indicator hS0,
      setIntegral_indicator hS0, hS, ← preimage_inter]
    exact (h _ (hT.inter hW) inter_subset_right).symm
  have h2 := condExp_indicator (m := readSigma M F) hf hSG
  filter_upwards [h1, h2] with x h1 h2 hx
  have hxS : x ∈ S := hx
  rw [h2, indicator_of_mem hxS, indicator_of_mem hxS] at h1
  exact h1.symm

set_option maxHeartbeats 2000000 in
/-- The fiber statement at one time. -/
theorem fibers_at (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω)
    (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) (j : ℕ)
    (L : Kernel (ℝ × Y × CircleWord) DiskPair) [IsMarkovKernel L]
    (hL : Given (d.law P j) (d.Z j) (fun x => (d.tail j x,d.chart j x)) L) (t : ℝ≥0) :
    ∀ᵐ z ∂(d.law P j).map (d.Z j),
      ProjectionTest (L z) (readSigma (L z) (fun x : DiskPair => x.1.record z.2.2 (t)))
        (fun x : DiskPair => x.2) 0 (fun x : DiskPair => x.1.dom (t)) ∧
       ∀ φ : DiskTest, ∀ᵐ x ∂(L z), tsupport φ ⊆ (fun x : DiskPair => x.1.dom (t)) x →
         condExp (readSigma (L z) (fun x : DiskPair => x.1.record z.2.2 (t))) (L z)
             (fun y => cis ((fun x : DiskPair => x.2) y φ)) x =
           charGaussian (against ((fun x : DiskPair => x.1.survivorMean z.2.2 p.q p.b
             (p.C+p.P) (t)) x) φ) (greenCov ((fun x : DiskPair => x.1.dom (t)) x) φ φ) := by
  set Q := d.law P j with hQ
  have : IsFiniteMeasure Q := (SurveyProbability hp P d hd).2 j
  set μ := Q.map (d.Z j) with hμ
  haveI : Nonempty DiskField := ⟨0⟩
  haveI : Nonempty DiskPair := ⟨(default, 0)⟩
  have hZ : AEMeasurable (d.Z j) Q := hL.1
  have hpairT : AEMeasurable (fun x => (d.tail j x, d.chart j x)) Q := hL.2.1
  have hch : AEMeasurable (d.chart j) Q := hpairT.snd
  have hFC := FixedCut hp hK hr P d hd ht j t (hch.mk _) hch.measurable_mk hch.ae_eq_mk.symm
  simp only [← hQ] at hFC
  have h10 := KernelPaths hp P d hd ht j L hL
  obtain ⟨κ, hκ, hκL, hmap0⟩ := N1_1.map_pair_eq_compProd hL
  have hmap : Q.map (fun x => (d.Z j x, (d.tail j x, d.chart j x))) = μ ⊗ₘ (L : Kernel _ DiskPair) :=
    hmap0.trans (Measure.compProd_congr hκL)
  have hpair : AEMeasurable (fun x => (d.Z j x, (d.tail j x, d.chart j x))) Q := hZ.prodMk hpairT
  -- continuous paths
  set cont : Set Radial := {r | Continuous r.W ∧ ∀ i, Continuous (r.V i)} with hcont
  have hcontm : MeasurableSet cont := by
    have h : Measurable (fun r : Radial =>
        (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := comap_measurable _
    have h2 := h.snd.snd.snd (measurableSet_singleton true)
    have e : cont = (fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) ⁻¹' {true} := by
      ext r; simp [hcont]
    rw [e]; exact h2
  have hQcont : ∀ᵐ x ∂Q, d.tail j x ∈ cont := by
    filter_upwards [ae_restrict_of_ae (s := d.active j) hd.2.1] with x hx
    have hc1 := hx.1
    set e := d.e x with he
    set s := d.s j x with hs
    set i := d.turn j x with hi
    have hw : Continuous e.w := continuousOn_univ.1 hc1.2.1.1
    have hv : Continuous e.v := continuousOn_univ.1 hc1.2.1.2.1
    have hW : (d.tail j x).W = fun t : ℝ≥0 => e.w (s+t) + i * fullTurn := rfl
    have hV : ∀ m, (d.tail j x).V m =
        fun t : ℝ≥0 => if m = 0 then e.v (s+t) + i * fullTurn else 0 := fun m => rfl
    have hsh : Continuous (fun t : ℝ≥0 => s + (t:ℝ)) := continuous_const.add NNReal.continuous_coe
    refine ⟨?_, fun m => ?_⟩
    · rw [hW]; exact (hw.comp hsh).add continuous_const
    · rw [hV]
      by_cases hm : m = 0
      · simp only [if_pos hm]; exact (hv.comp hsh).add continuous_const
      · simp only [if_neg hm]; exact continuous_const
  have hLcont : ∀ᵐ z ∂μ, ∀ᵐ y ∂L z, y.1 ∈ cont := by
    refine Measure.ae_ae_of_ae_compProd
      (p := fun q : (ℝ × Y × CircleWord) × DiskPair => q.2.1 ∈ cont) ?_
    rw [← hmap, ae_map_iff hpair (show MeasurableSet
      {q : (ℝ × Y × CircleWord) × DiskPair | q.2.1 ∈ cont} from
      (measurable_fst.comp measurable_snd) hcontm)]
    exact hQcont
  have hword : ∀ᵐ z ∂μ, ∃ w v : ℝ, z.2.2 = CircleWord.reciprocal w v p.ρ := by
    filter_upwards [h10] with z hz
    obtain ⟨y, hy⟩ := hz.2.2.exists
    exact ⟨_, _, hy.1⟩
  have hQword : ∀ᵐ x ∂Q, ∃ w v : ℝ, (d.Z j x).2.2 = CircleWord.reciprocal w v p.ρ :=
    ae_of_ae_map hZ hword
  -- the observed past
  set F : DiskPair → RadialCode := fun y => encodePast y.1 t with hF
  have hFm : Measurable F := (measurable_encodePast t).comp measurable_fst
  have hdom : ∀ r : Radial, r ∈ cont →
      radialDomain (decodeAngle (encodePast r t).1) t = r.dom t := by
    intro r hc
    ext z
    exact (diskMapRead_past hc le_rfl z).1
  obtain ⟨hTm, hgen, hpi, huniv⟩ := piSys_spec RadialCode
  set S : SupportIdx dWin → Set RadialCode :=
    fun i => {c | (supportK i : Set ℂ) ⊆ radialDomain (decodeAngle c.1) t} with hS
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    (measurableSet_compact_radialDomain t _ (supportK i).isCompact).preimage measurable_fst
  have hcism : Measurable cis :=
    Complex.continuous_exp.measurable.comp (Complex.measurable_ofReal.mul_const Complex.I)
  have hcis1 : ∀ x : ℝ, ‖cis x‖ ≤ 1 := fun x => (norm_cis_eq x).le
  -- transport of an integral identity from the survey to the fibers
  have transfer : ∀ (f g : DiskPair → ℂ), Measurable f → Measurable g → (∀ y, ‖f y‖ ≤ 1) →
      (∀ y, ‖g y‖ ≤ 1) → ∀ (γ : ℂ) (T : Set RadialCode), MeasurableSet T →
      (∀ Z' : Set (ℝ × Y × CircleWord), MeasurableSet Z' →
        ∫ x in {x | d.Z j x ∈ Z' ∧ encodePast (d.tail j x) t ∈ T},
            f (d.tail j x, d.chart j x) ∂Q =
          γ * ∫ x in {x | d.Z j x ∈ Z' ∧ encodePast (d.tail j x) t ∈ T},
            g (d.tail j x, d.chart j x) ∂Q) →
      ∀ᵐ z ∂μ, ∫ y in F ⁻¹' T, f y ∂L z = γ * ∫ y in F ⁻¹' T, g y ∂L z := by
    intro f g hf hg hfb hgb γ T hT h
    refine fiber_ae_eq μ L hf hg hfb hgb γ (hFm hT) fun Z' hZ' => ?_
    have e : ∀ k : DiskPair → ℂ, Measurable k →
        ∫ q in Z' ×ˢ (F ⁻¹' T), k q.2 ∂(μ ⊗ₘ (L : Kernel _ DiskPair)) =
          ∫ x in {x | d.Z j x ∈ Z' ∧ encodePast (d.tail j x) t ∈ T},
            k (d.tail j x, d.chart j x) ∂Q := by
      intro k hk
      rw [← hmap, setIntegral_map (f := fun q : (ℝ × Y × CircleWord) × DiskPair => k q.2)
        (hZ'.prod (hFm hT)) (hk.comp measurable_snd).aestronglyMeasurable hpair]
      rfl
    rw [e f hf, e g hg]
    exact h Z' hZ'
  -- the survey events are read events
  set R := fun x => (d.Z j x,(d.tail j x).past t) with hR
  have hRm : AEMeasurable R Q :=
    hZ.prodMk ((measurable_past t).comp_aemeasurable (TailRead P d hd j))
  have hEread : ∀ (Z' : Set (ℝ × Y × CircleWord)) (T : Set RadialCode), MeasurableSet Z' →
      MeasurableSet T → ∃ E' : Set Ω, MeasurableSet[readSigma Q R] E' ∧
        E' =ᵐ[Q] {x | d.Z j x ∈ Z' ∧ encodePast (d.tail j x) t ∈ T} := by
    intro Z' T hZ' hT
    set W : Set ((ℝ × Y × CircleWord) × (Angle × (ℕ → Angle) × ℝ≥0∞)) :=
      {w | w.1 ∈ Z' ∧ (enc w.2.1, (fun i => enc (w.2.2.1 i), w.2.2.2)) ∈ T} with hW
    have hWm : MeasurableSet W := by
      refine (measurable_fst hZ').inter ?_
      have h : Measurable (fun a : Angle × (ℕ → Angle) × ℝ≥0∞ =>
          ((enc a.1, (fun i => enc (a.2.1 i), a.2.2)) : RadialCode)) := by
        refine (IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_fst).prodMk
          ((Measurable.of_eval fun i => ?_).prodMk measurable_snd.snd)
        exact IGBlueprint.Lib.OneStrong.measurable_enc.comp
          ((measurable_pi_apply i).comp measurable_snd.fst)
      exact (h.comp measurable_snd) hT
    have hae : hRm.mk R ⁻¹' W =ᵐ[Q] R ⁻¹' W := by
      filter_upwards [hRm.ae_eq_mk] with x hx
      change (hRm.mk R x ∈ W) = (R x ∈ W)
      rw [hx]
    refine ⟨hRm.mk R ⁻¹' W, MeasurableSpace.measurableSet_generateFrom
      ⟨hRm.measurable_mk hWm, R ⁻¹' W, ⟨W, hWm, rfl⟩, ?_⟩, hae⟩
    exact hae.mono fun x hx => iff_of_eq hx
  have hGle : readSigma Q R ≤ (inferInstance : MeasurableSpace Ω) :=
    N30_2ReadIndependence.readSigma_le_ambient R
  -- the projection identity on the survey
  have hproj : ∀ (n : ℕ) (v : Fin n → DiskTest), OrthonormalTests v → ∀ (u : Fin n → ℝ)
      (ψ : DiskTest) (i : SupportIdx dWin) (s : Finset ℕ),
      (∀ k, tsupport (v k : ℂ → ℝ) ⊆ supportK i) →
      ∀ᵐ z ∂μ, ∫ y in F ⁻¹' (piSys RadialCode s ∩ S i), cis (osc v u y.2) * cis (remEval v ψ y.2) ∂L z =
        charGaussian 0 (∑ k, (u k)^2) *
          ∫ y in F ⁻¹' (piSys RadialCode s ∩ S i), cis (remEval v ψ y.2) ∂L z := by
    intro n v hv u ψ i s hvi
    have hom : Measurable fun y : DiskPair => cis (osc v u y.2) :=
      hcism.comp ((IGBlueprint.Lib.N24_2.measurable_osc v u).comp measurable_snd)
    have hrm : Measurable fun y : DiskPair => cis (remEval v ψ y.2) :=
      hcism.comp ((IGBlueprint.Lib.N24_2.measurable_remEval v ψ).comp measurable_snd)
    have homr : Measurable fun y : DiskPair => cis (osc v u y.2) * cis (remEval v ψ y.2) :=
      hom.mul hrm
    refine transfer _ _ homr hrm (fun y => ?_) (fun y => hcis1 _) _ _
      ((hTm s).inter (hSm i)) fun Z' hZ' => ?_
    · rw [norm_mul, norm_cis_eq, norm_cis_eq, mul_one]
    obtain ⟨E', hE'G, hE'⟩ := hEread Z' _ hZ' ((hTm s).inter (hSm i))
    rw [← setIntegral_congr_set hE', ← setIntegral_congr_set hE']
    set X := hch.mk (d.chart j) with hX
    have hXm : Measurable X := hch.measurable_mk
    have hXe : d.chart j =ᵐ[Q] X := hch.ae_eq_mk
    let mΩ : MeasurableSpace Ω := by assumption
    set J := readSigma Q R ⊔ observed (remainder v (0 : ℂ → ℝ) ∘ X) with hJ
    letI : MeasurableSpace Ω := mΩ
    have hRXm : Measurable (remainder v (0 : ℂ → ℝ) ∘ X) := (measurable_remainder_zero v).comp hXm
    have hJle : J ≤ (inferInstance : MeasurableSpace Ω) := sup_le hGle hRXm.comap_le
    have hE'J : MeasurableSet[J] E' := (le_sup_left : readSigma Q R ≤ J) _ hE'G
    set f := fun x => cis (remEval v ψ (X x)) with hfdef
    set g := fun x => cis (∑ k, u k * coefficients v (0 : ℂ → ℝ) (X x) k) with hgdef
    have hg' : ∀ x, g x = cis (osc v u (X x)) := fun x => by
      simp only [hgdef, coefficients_zero]
      rfl
    have hfJ : StronglyMeasurable[J] f := by
      have h1 : Measurable[observed (remainder v (0 : ℂ → ℝ) ∘ X)]
          (fun x => (remainder v (0 : ℂ → ℝ) ∘ X) x ψ) :=
        (measurable_distOn_apply ψ).comp (comap_measurable _)
      have h2 : Measurable[J] (fun x => remEval v ψ (X x)) := by
        have e : (fun x => remEval v ψ (X x)) =
            fun x => (remainder v (0 : ℂ → ℝ) ∘ X) x ψ :=
          funext fun x => (remainder_zero_apply v (X x) ψ).symm
        rw [e]
        exact h1.mono le_sup_right le_rfl
      exact (hcism.comp h2).stronglyMeasurable
    have hgm : Measurable g := by
      have e : g = fun x => cis (osc v u (X x)) := funext hg'
      rw [e]
      exact hcism.comp ((IGBlueprint.Lib.N24_2.measurable_osc v u).comp hXm)
    have hgi : Integrable g Q :=
      Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun x => hcis1 _)
    have hfm : AEStronglyMeasurable f Q := (hfJ.mono hJle).aestronglyMeasurable
    have hfgi : Integrable (fun x => f x * g x) Q := by
      refine Integrable.of_bound (hfm.mul hgi.aestronglyMeasurable) 1 (ae_of_all _ fun x => ?_)
      change ‖f x * g x‖ ≤ 1
      rw [norm_mul, hfdef, hgdef]
      simp only [norm_cis_eq, mul_one, le_refl]
    have hfi : Integrable f Q :=
      Integrable.of_bound hfm 1 (ae_of_all _ fun x => hcis1 _)
    have hpull : condExp J Q (fun x => f x * g x) =ᵐ[Q] fun x => f x * condExp J Q g x :=
      condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hfJ hfgi hgi
    have hce : ∀ᵐ x ∂Q, (∀ k, tsupport (v k : ℂ → ℝ) ⊆ (d.tail j x).dom t) →
        condExp J Q g x = charGaussian 0 (∑ k, (u k)^2) := hFC.1 n v hv u
    have hEdom : ∀ᵐ x ∂Q, x ∈ E' → ∀ k, tsupport (v k : ℂ → ℝ) ⊆ (d.tail j x).dom t := by
      filter_upwards [hE', hQcont] with x hx hc hxE k
      have h : x ∈ {x | d.Z j x ∈ Z' ∧ encodePast (d.tail j x) t ∈ piSys RadialCode s ∩ S i} :=
        (iff_of_eq hx).1 hxE
      have h2 : (supportK i : Set ℂ) ⊆ radialDomain (decodeAngle (encodePast (d.tail j x) t).1) t :=
        h.2.2
      rw [hdom _ hc] at h2
      exact (hvi k).trans h2
    have h1 : ∫ x in E', cis (osc v u (d.chart j x)) * cis (remEval v ψ (d.chart j x)) ∂Q =
        ∫ x in E', f x * g x ∂Q := by
      refine setIntegral_congr_ae (hJle _ hE'J) (hXe.mono fun x hx _ => ?_)
      rw [hfdef, hg' x, hx, mul_comm]
    have h2 : ∫ x in E', cis (remEval v ψ (d.chart j x)) ∂Q = ∫ x in E', f x ∂Q := by
      refine setIntegral_congr_ae (hJle _ hE'J) (hXe.mono fun x hx _ => ?_)
      rw [hfdef, hx]
    change ∫ x in E', cis (osc v u (d.chart j x)) * cis (remEval v ψ (d.chart j x)) ∂Q =
      charGaussian 0 (∑ k, (u k)^2) * ∫ x in E', cis (remEval v ψ (d.chart j x)) ∂Q
    rw [h1, h2, ← setIntegral_condExp hJle hfgi hE'J, ← integral_const_mul]
    refine setIntegral_congr_ae (hJle _ hE'J) ?_
    filter_upwards [hpull, hce, hEdom] with x hx hc hd' hxE
    rw [hx, hc (hd' hxE), mul_comm]
  -- the projection tests of almost every fiber on every countable window
  have hframe : ∀ᵐ z ∂μ, ∀ (i : SupportIdx dWin) (s : Finset ℕ),
      L z (F ⁻¹' (piSys RadialCode s ∩ S i)) ≠ 0 →
      projOn ((L z (F ⁻¹' (piSys RadialCode s ∩ S i)))⁻¹ •
        ((L z).restrict (F ⁻¹' (piSys RadialCode s ∩ S i))).map Prod.snd) (InteractingSLE.Sobolev.ratUnion i.1) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
    set A := F ⁻¹' (piSys RadialCode s ∩ S i) with hA
    have hAm : MeasurableSet A := hFm ((hTm s).inter (hSm i))
    set B : Set (ℝ × Y × CircleWord) := {z | L z A ≠ 0} with hB
    have hBm : MeasurableSet B := (L.measurable_coe hAm) (measurableSet_singleton 0).compl
    refine (ae_restrict_iff' hBm).1 ?_
    refine IGBlueprint.Lib.N24_2.dense_frame (P := μ.restrict B)
      (M := fun z => (L z A)⁻¹ • ((L z).restrict A).map Prod.snd)
      (U := fun _ => (InteractingSLE.Sobolev.ratUnion i.1 : Set ℂ)) ?_ ?_
    · filter_upwards [ae_restrict_mem hBm] with z hz
      refine ⟨⟨?_⟩, (InteractingSLE.Sobolev.ratUnion i.1).isOpen, subset_closure.trans i.2⟩
      rw [Measure.smul_apply, Measure.map_apply measurable_snd .univ, preimage_univ,
        Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hz (measure_ne_top _ _)
    · intro n v hv u ψ
      by_cases hsup : ∀ k, tsupport (v k : ℂ → ℝ) ⊆ (InteractingSLE.Sobolev.ratUnion i.1 : Set ℂ)
      swap
      · exact ae_of_all _ fun z h => absurd h hsup
      refine ae_restrict_of_ae ?_
      filter_upwards [hproj n v hv u ψ i s fun k => (hsup k).trans subset_closure] with z h _
      unfold splitPhase
      have hom : Measurable fun h : DiskField => cis (osc v u h) :=
        hcism.comp (IGBlueprint.Lib.N24_2.measurable_osc v u)
      have hrm : Measurable fun h : DiskField => cis (remEval v ψ h) :=
        hcism.comp (IGBlueprint.Lib.N24_2.measurable_remEval v ψ)
      rw [integral_smul_measure, integral_smul_measure,
        integral_map measurable_snd.aemeasurable
          (f := fun h : DiskField => cis (osc v u h) * cis (remEval v ψ h))
          (hom.mul hrm).aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable (f := fun h : DiskField => cis (remEval v ψ h))
          hrm.aestronglyMeasurable, ← hA] at *
      rw [h, mul_smul_comm]
  -- the scalar identity for the countable tests
  have hsc : ∀ (i : SupportIdx dWin) (n : ℕ) (s : Finset ℕ), ∀ᵐ z ∂μ,
      ∫ y in F ⁻¹' (piSys RadialCode s ∩ S i), cis (y.2 (supportTest i n)) ∂L z =
        ∫ y in F ⁻¹' (piSys RadialCode s ∩ S i),
          charGaussian (meanRead (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t
              (supportTest i n) (F y)) (max (energyRead t (supportTest i n) (F y).1) 0) ∂L z := by
    intro i n s
    set φ : DiskTest := supportTest i n with hφ
    set k : RadialCode → ℂ := fun c => charGaussian
      (meanRead (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t φ c)
      (max (energyRead t φ c.1) 0) with hk
    have hkm : Measurable k := by
      have h1 := measurable_meanRead (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t
        (φ := φ) φ.continuous.measurable
      have h2 : Measurable fun c : RadialCode => max (energyRead t φ c.1) 0 :=
        ((measurable_energyRead t φ).comp measurable_fst).max measurable_const
      rw [hk]
      unfold charGaussian
      exact Complex.measurable_exp.comp
        ((measurable_const.mul (Complex.measurable_ofReal.comp h1)).sub
          ((Complex.measurable_ofReal.comp h2).div_const 2))
    have hkb : ∀ c, ‖k c‖ ≤ 1 := by
      intro c
      rw [hk]
      unfold charGaussian
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.2 ?_
      have : (0:ℝ) ≤ max (energyRead t φ c.1) 0 := le_max_right _ _
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.div_ofNat_re]
      linarith
    have hfm : Measurable fun y : DiskPair => cis (y.2 φ) :=
      hcism.comp ((measurable_distOn_apply φ).comp measurable_snd)
    have key := transfer (fun y => cis (y.2 φ)) (fun y => k (F y)) hfm (hkm.comp hFm)
      (fun y => hcis1 _) (fun y => hkb _) 1 (piSys RadialCode s ∩ S i)
      ((hTm s).inter (hSm i)) fun Z' hZ' => ?_
    · filter_upwards [key] with z hz
      rw [one_mul] at hz
      exact hz
    obtain ⟨E', hE'G, hE'⟩ := hEread Z' _ hZ' ((hTm s).inter (hSm i))
    rw [← setIntegral_congr_set hE', ← setIntegral_congr_set hE', one_mul]
    have hfQ : Integrable (fun x => cis (d.chart j x φ)) Q :=
      Integrable.of_bound (hcism.comp_aemeasurable
        ((measurable_distOn_apply φ).comp_aemeasurable hch)).aestronglyMeasurable 1
        (ae_of_all _ fun x => hcis1 _)
    change ∫ x in E', cis (d.chart j x φ) ∂Q = ∫ x in E', k (encodePast (d.tail j x) t) ∂Q
    rw [← setIntegral_condExp hGle hfQ hE'G]
    refine setIntegral_congr_ae (hGle _ hE'G) ?_
    filter_upwards [hFC.2 φ, hE', hQcont, hQword] with x h1 h2 hc hw hxE
    have h : x ∈ {x | d.Z j x ∈ Z' ∧ encodePast (d.tail j x) t ∈ piSys RadialCode s ∩ S i} :=
      (iff_of_eq h2).1 hxE
    have h3 : (supportK i : Set ℂ) ⊆ radialDomain (decodeAngle (encodePast (d.tail j x) t).1) t :=
      h.2.2
    rw [hdom _ hc] at h3
    have hsupp : tsupport (φ : ℂ → ℝ) ⊆ (d.tail j x).dom t := (tsupport_supportTest i n).trans h3
    rw [h1 hsupp]
    obtain ⟨w, v, hwv⟩ := hw
    have hmean : (d.tail j x).survivorMean (d.Z j x).2.2 p.q p.b (p.C+p.P) t =
        (d.tail j x).survivorMean (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t := by
      funext y
      rw [hwv]
      exact survivorMean_reciprocal _ _ _ _ _ _ _ _ _
    have hsupp' : tsupport (φ : ℂ → ℝ) ⊆
        radialDomain (decodeAngle (encodePast (d.tail j x) t).1) t := by
      rw [hdom _ hc]; exact hsupp
    have hen := energyRead_eq hsupp'
    rw [hdom _ hc] at hen
    have h0 : 0 ≤ greenCov ((d.tail j x).dom t) φ φ := by
      have hb : Bornology.IsBounded ((d.tail j x).dom t) :=
        Metric.isBounded_ball.subset fun _ h => IGBlueprint.Lib.RadSew.radialDomain_subset_D h
      let U : Opens ℂ := ⟨(d.tail j x).dom t,
        IGBlueprint.Lib.RadGen.isOpen_radialDomain (IGBlueprint.Lib.RadSew.contW hc.1 t)⟩
      exact LQGMetric.zeroGFFTestCov_self_nonneg (U := U) (zbAdmissible_of_isBounded hb)
        ⟨φ, φ.contDiff, φ.hasCompactSupport, hsupp⟩
    change _ = k (encodePast (d.tail j x) t)
    rw [hk]
    simp only
    rw [meanRead_past _ _ _ _ hc t hsupp, hen, max_eq_left h0, hmean]
  have hscz : ∀ᵐ z ∂μ, ∀ (i : SupportIdx dWin) (n : ℕ) (s : Finset ℕ),
      ∫ y in F ⁻¹' (piSys RadialCode s ∩ S i), cis (y.2 (supportTest i n)) ∂L z =
        ∫ y in F ⁻¹' (piSys RadialCode s ∩ S i),
          charGaussian (meanRead (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t
              (supportTest i n) (F y)) (max (energyRead t (supportTest i n) (F y).1) 0) ∂L z :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_all_iff.2 fun s => hsc i n s
  filter_upwards [hframe, hscz, hLcont, hword] with z hfr hsz hc hw
  obtain ⟨w, v0, hwv⟩ := hw
  have hread : readSigma (L z) (fun x : DiskPair => x.1.record z.2.2 t) = readSigma (L z) F := by
    refine IGBlueprint.Lib.N26_1.readSigma_eq_of_mutual_factor
      (fun a => ((enc a.2.1.1, (fun i => enc (a.2.1.2.1 i), a.2.1.2.2)) : RadialCode)) ?_
      (Filter.EventuallyEq.rfl) (fun c => (decodeRadial c).record z.2.2 t) ?_ ?_
    · have h : Measurable (fun a : Angle × (ℕ → Angle) × ℝ≥0∞ =>
          ((enc a.1, (fun i => enc (a.2.1 i), a.2.2)) : RadialCode)) := by
        refine (IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_fst).prodMk
          ((Measurable.of_eval fun i => ?_).prodMk measurable_snd.snd)
        exact IGBlueprint.Lib.OneStrong.measurable_enc.comp
          ((measurable_pi_apply i).comp measurable_snd.fst)
      exact h.comp (measurable_fst.comp measurable_snd)
    · rw [hwv]
      exact (IGBlueprint.Lib.N21_2.measurable_radial_record_reciprocal w v0 p.ρ t).comp measurable_decodeRadial
    · filter_upwards [hc] with y hy
      change (decodeRadial (encodePast y.1 t)).record z.2.2 t = y.1.record z.2.2 t
      rw [decodeRadial_encodePast hy, record_past]
  rw [hread]
  have hGz : readSigma (L z) F ≤ (inferInstance : MeasurableSpace DiskPair) :=
    N30_2ReadIndependence.readSigma_le_ambient F
  have hFG : ∀ W : Set RadialCode, MeasurableSet W →
      MeasurableSet[readSigma (L z) F] (F ⁻¹' W) := fun W hW =>
    MeasurableSpace.measurableSet_generateFrom
      ⟨hFm hW, F ⁻¹' W, ⟨W, hW, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩
  have hFdom : ∀ y : DiskPair, y.1 ∈ cont → ∀ i : SupportIdx dWin,
      (F y ∈ S i ↔ (supportK i : Set ℂ) ⊆ y.1.dom t) := by
    intro y hy i
    change (supportK i : Set ℂ) ⊆ radialDomain (decodeAngle (encodePast y.1 t).1) t ↔ _
    rw [hdom _ hy]
  have hopen : ∀ y : DiskPair, y.1 ∈ cont → IsOpen (y.1.dom t) := fun y hy =>
    IGBlueprint.Lib.RadGen.isOpen_radialDomain (IGBlueprint.Lib.RadSew.contW hy.1 t)
  have hsubD : ∀ y : DiskPair, y.1.dom t ⊆ points dWin := fun y => by
    rw [points_diskWin]
    exact fun _ h => IGBlueprint.Lib.RadSew.radialDomain_subset_D h
  constructor
  · intro n v hv u
    set K : Set ℂ := ⋃ k, tsupport (v k : ℂ → ℝ) with hKdef
    have hKc : IsCompact K := isCompact_iUnion fun k => (v k).hasCompactSupport.isCompact
    set I : Set (SupportIdx dWin) := {i | K ⊆ InteractingSLE.Sobolev.ratUnion i.1} with hI
    set W : Set RadialCode := ⋃ i ∈ I, S i with hWdef
    have hW : MeasurableSet W := .biUnion (to_countable I) fun i _ => hSm i
    set γ := charGaussian 0 (∑ k, (u k)^2) with hγ
    have hom : Measurable fun y : DiskPair => cis (osc v u y.2) :=
      hcism.comp ((IGBlueprint.Lib.N24_2.measurable_osc v u).comp measurable_snd)
    have hYi : Integrable (fun y : DiskPair => cis (osc v u y.2)) (L z) :=
      Integrable.of_bound hom.aestronglyMeasurable 1 (ae_of_all _ fun x => hcis1 _)
    set Rm := remainder v (0 : ℂ → ℝ) ∘ (Prod.snd : DiskPair → DiskField) with hRmdef
    have hRmm : Measurable Rm := (measurable_remainder_zero v).comp measurable_snd
    have hint : ∀ B : Set DiskPair, MeasurableSet[readSigma (L z) F] B →
        ∀ T : Set DiskField, MeasurableSet T →
        (∫ x in (B ∩ F ⁻¹' W) ∩ Rm ⁻¹' T, cis (osc v u x.2) ∂L z) =
          γ * ((L z).real ((B ∩ F ⁻¹' W) ∩ Rm ⁻¹' T)) := by
      intro B hB T hT
      obtain ⟨B', hB', hBB⟩ := N30_2ReadIndependence.known_of_readSigma (P := L z) F hB
      obtain ⟨T1, hT1, rfl⟩ := hB'
      have e : ((B ∩ F ⁻¹' W) ∩ Rm ⁻¹' T : Set DiskPair) =ᵐ[L z]
          (Rm ⁻¹' T ∩ F ⁻¹' (T1 ∩ W) : Set DiskPair) := by
        filter_upwards [hBB] with x hx
        change ((x ∈ B ∧ F x ∈ W) ∧ Rm x ∈ T) = (Rm x ∈ T ∧ F x ∈ T1 ∧ F x ∈ W)
        have hx' : x ∈ B ↔ F x ∈ T1 := hx
        rw [hx']
        exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [setIntegral_congr_set e, measureReal_congr e]
      set T0 := T1 ∩ W with hT0
      have hT0m : MeasurableSet T0 := hT1.inter hW
      set g := fun y : DiskPair => cis (osc v u y.2) - γ with hg
      have hgi : Integrable g (L z) := hYi.sub (integrable_const γ)
      set ν := (L z).restrict (F ⁻¹' T0) with hν
      have h0 : ∀ ψ : DiskTest, ∫ x, g x * cis (remEval v ψ x.2) ∂ν = 0 := by
        intro ψ
        have hrm : Measurable fun y : DiskPair => cis (remEval v ψ y.2) :=
          hcism.comp ((IGBlueprint.Lib.N24_2.measurable_remEval v ψ).comp measurable_snd)
        have hri : Integrable (fun y : DiskPair => cis (remEval v ψ y.2)) (L z) :=
          Integrable.of_bound hrm.aestronglyMeasurable 1 (ae_of_all _ fun x => hcis1 _)
        have hpi' : Integrable (fun y : DiskPair => cis (osc v u y.2) * cis (remEval v ψ y.2))
            (L z) :=
          Integrable.of_bound (hom.mul hrm).aestronglyMeasurable 1 (ae_of_all _ fun x => by
            rw [norm_mul, norm_cis_eq, norm_cis_eq, mul_one])
        have hgr : Integrable (fun y => g y * cis (remEval v ψ y.2)) (L z) := by
          refine (hpi'.sub (hri.const_mul γ)).congr (ae_of_all _ fun y => ?_)
          change _ - _ = g y * _
          rw [hg]
          ring
        refine zero_of_pi_union (ν := L z) hFm hgr hgen hpi huniv hSm (I := I) ?_ hT0m
          inter_subset_right
        rintro i hi _ ⟨s, rfl⟩
        set A := F ⁻¹' (piSys RadialCode s ∩ S i) with hA
        have eg : ∫ x in A, g x * cis (remEval v ψ x.2) ∂L z =
            (∫ x in A, cis (osc v u x.2) * cis (remEval v ψ x.2) ∂L z) -
              γ * ∫ x in A, cis (remEval v ψ x.2) ∂L z := by
          rw [← integral_const_mul,
            ← integral_sub hpi'.integrableOn (hri.const_mul γ).integrableOn]
          exact integral_congr_ae (ae_of_all _ fun y => by rw [hg]; ring)
        rw [eg, sub_eq_zero]
        by_cases hm : L z A = 0
        · rw [Measure.restrict_eq_zero.2 hm, integral_zero_measure, integral_zero_measure,
            mul_zero]
        have hsup : ∀ k, tsupport (v k : ℂ → ℝ) ⊆ (InteractingSLE.Sobolev.ratUnion i.1 : Set ℂ) := fun k =>
          (subset_iUnion (fun k => tsupport (v k : ℂ → ℝ)) k).trans hi
        have h := hfr i s hm n v hv hsup u ψ
        unfold splitPhase at h
        have hom' : Measurable fun h : DiskField => cis (osc v u h) :=
          hcism.comp (IGBlueprint.Lib.N24_2.measurable_osc v u)
        have hrm' : Measurable fun h : DiskField => cis (remEval v ψ h) :=
          hcism.comp (IGBlueprint.Lib.N24_2.measurable_remEval v ψ)
        rw [integral_smul_measure, integral_smul_measure,
          integral_map measurable_snd.aemeasurable
            (f := fun h : DiskField => cis (osc v u h) * cis (remEval v ψ h))
            (hom'.mul hrm').aestronglyMeasurable,
          integral_map measurable_snd.aemeasurable
            (f := fun h : DiskField => cis (remEval v ψ h)) hrm'.aestronglyMeasurable,
          ← hA, mul_smul_comm] at h
        have hm0 : ((L z A)⁻¹).toReal ≠ 0 := by
          rw [ENNReal.toReal_inv]
          exact inv_ne_zero (ENNReal.toReal_ne_zero.2 ⟨hm, measure_ne_top _ _⟩)
        exact smul_right_injective ℂ hm0 h
      have hB0 : MeasurableSet[⨆ ψ : DiskTest, MeasurableSpace.comap
          (fun x : DiskPair => remEval v ψ x.2) inferInstance] (Rm ⁻¹' T) :=
        comap_remainder_le v _ ⟨T, hT, rfl⟩
      have h1 := setIntegral_eq_zero_of_cis (ι := DiskTest) ν (fun ψ x => remEval v ψ x.2)
        (fun ψ => (IGBlueprint.Lib.N24_2.measurable_remEval v ψ).comp measurable_snd)
        (fun s c => by
          obtain ⟨j', hj⟩ := remEval_lin v s c
          exact ⟨j', fun x => hj x.2⟩)
        g hgi.restrict h0 (Rm ⁻¹' T) hB0
      rw [hν, Measure.restrict_restrict (hRmm hT), hg, integral_sub hYi.integrableOn
        (integrable_const γ).integrableOn, setIntegral_const, sub_eq_zero] at h1
      rw [h1, Complex.real_smul, mul_comm]
    have key := IGBlueprint.Lib.N24_2.condExp_of_rectangles (J := L z)
      (G := readSigma (L z) F) hGz hRmm hYi (hFG W hW) γ hint
    have hY : (fun x : DiskPair => cis (∑ i, u i * coefficients v (0 : ℂ → ℝ) x.2 i))
        = fun x => cis (osc v u x.2) := funext fun x => by
      simp only [coefficients_zero]
      rfl
    rw [← hY] at key
    show ∀ᵐ x ∂L z, (∀ i, tsupport (v i : ℂ → ℝ) ⊆ x.1.dom t) →
      condExp (readSigma (L z) F ⊔ MeasurableSpace.comap Rm inferInstance) (L z)
        (fun x => cis (∑ i, u i * coefficients v (0 : ℂ → ℝ) x.2 i)) x
        = charGaussian 0 (∑ i, (u i)^2)
    filter_upwards [key, hc] with x h1 hx hsub
    refine h1 ?_
    have hKx : K ⊆ x.1.dom t := iUnion_subset hsub
    obtain ⟨S', hKS, hSd⟩ := N30_2CountableCutoffs.exists_ratNeighborhood hKc (hopen x hx) hKx
    let i : SupportIdx dWin := ⟨S', hSd.trans (hsubD x)⟩
    exact mem_iUnion₂.2 ⟨i, hKS, (hFdom x hx i).2 hSd⟩
  · intro φ
    set I : Set (SupportIdx dWin) := {i | tsupport (φ : ℂ → ℝ) ⊆ supportK i} with hI
    set W : Set RadialCode := ⋃ i ∈ I, S i with hWdef
    have hW : MeasurableSet W := .biUnion (to_countable I) fun i _ => hSm i
    set k : RadialCode → ℂ := fun c => charGaussian
      (meanRead (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t φ c)
      (max (energyRead t φ c.1) 0) with hk
    have hkm : Measurable k := by
      have h1 := measurable_meanRead (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t
        (φ := φ) φ.continuous.measurable
      have h2 : Measurable fun c : RadialCode => max (energyRead t φ c.1) 0 :=
        ((measurable_energyRead t φ).comp measurable_fst).max measurable_const
      rw [hk]
      unfold charGaussian
      exact Complex.measurable_exp.comp
        ((measurable_const.mul (Complex.measurable_ofReal.comp h1)).sub
          ((Complex.measurable_ofReal.comp h2).div_const 2))
    have hkb : ∀ (ψ : DiskTest) (c : RadialCode), ‖charGaussian
        (meanRead (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t ψ c)
        (max (energyRead t ψ c.1) 0)‖ ≤ 1 := by
      intro ψ c
      unfold charGaussian
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.2 ?_
      have : (0:ℝ) ≤ max (energyRead t ψ c.1) 0 := le_max_right _ _
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.div_ofNat_re]
      linarith
    have hfm : ∀ ψ : DiskTest, Measurable fun y : DiskPair => cis (y.2 ψ) := fun ψ =>
      hcism.comp ((measurable_distOn_apply ψ).comp measurable_snd)
    have hfi : Integrable (fun y : DiskPair => cis (y.2 φ)) (L z) :=
      Integrable.of_bound (hfm φ).aestronglyMeasurable 1 (ae_of_all _ fun x => hcis1 _)
    have hki : Integrable (fun y : DiskPair => k (F y)) (L z) :=
      Integrable.of_bound (hkm.comp hFm).aestronglyMeasurable 1 (ae_of_all _ fun x => hkb _ _)
    have hlim : ∀ i ∈ I, ∀ s : Finset ℕ,
        ∫ y in F ⁻¹' (piSys RadialCode s ∩ S i), cis (y.2 φ) ∂L z =
          ∫ y in F ⁻¹' (piSys RadialCode s ∩ S i), k (F y) ∂L z := by
      intro i hi s
      set A := F ⁻¹' (piSys RadialCode s ∩ S i) with hA
      have hAm : MeasurableSet A := hFm ((hTm s).inter (hSm i))
      obtain ⟨m, hunif, hdist⟩ := exists_supportSeq_tendsto i φ hi
      have h1 : Tendsto (fun n => ∫ y in A, cis (y.2 (supportTest i (m n))) ∂L z) atTop
          (𝓝 (∫ y in A, cis (y.2 φ) ∂L z)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => 1)
          (fun n => (hfm _).aestronglyMeasurable) (integrable_const _)
          (fun n => ae_of_all _ fun y => hcis1 _) (ae_of_all _ fun y => ?_)
        have hc1 : Continuous cis :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        exact (hc1.tendsto _).comp (hdist y.2)
      have h2 : Tendsto (fun n => ∫ y in A, charGaussian
            (meanRead (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t
              (supportTest i (m n)) (F y))
            (max (energyRead t (supportTest i (m n)) (F y).1) 0) ∂L z) atTop
          (𝓝 (∫ y in A, k (F y) ∂L z)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
          (integrable_const _) (fun n => ae_of_all _ fun y => hkb _ _) ?_
        · have h1 := measurable_meanRead (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t
            (φ := supportTest i (m n)) (supportTest i (m n)).continuous.measurable
          have h2 : Measurable fun c : RadialCode =>
              max (energyRead t (supportTest i (m n)) c.1) 0 :=
            ((measurable_energyRead t _).comp measurable_fst).max measurable_const
          refine Measurable.aestronglyMeasurable ?_
          unfold charGaussian
          exact Complex.measurable_exp.comp
            (((measurable_const.mul (Complex.measurable_ofReal.comp h1)).sub
              ((Complex.measurable_ofReal.comp h2).div_const 2)).comp hFm)
        filter_upwards [ae_restrict_mem hAm, ae_restrict_of_ae hc] with y hyA hy
        have hKy : (supportK i : Set ℂ) ⊆ y.1.dom t := (hFdom y hy i).1 hyA.2
        have hφy : tsupport (φ : ℂ → ℝ) ⊆ y.1.dom t := hi.trans hKy
        have hψy : ∀ n, tsupport (supportTest i n : ℂ → ℝ) ⊆ y.1.dom t := fun n =>
          (tsupport_supportTest i n).trans hKy
        set a0 := CircleWord.reciprocal 0 0 p.ρ with ha0
        set f0 := y.1.survivorMean a0 p.q p.b (p.C+p.P) t with hf0
        have hcontf : ContinuousOn f0 (y.1.dom t) := fun w hw =>
          ((survivorMean_harmonic y.1 hy.1 a0 p.q p.b (p.C+p.P) t) w hw).1.continuousAt.continuousWithinAt
        have hmean : Tendsto (fun n => against f0 (supportTest i (m n))) atTop
            (𝓝 (against f0 φ)) := by
          obtain ⟨M, hM⟩ := (supportK i).isCompact.exists_bound_of_continuousOn (hcontf.mono hKy)
          obtain ⟨Cφ, hCφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
          have hbound : ∀ᶠ n in atTop, ∀ᵐ w, ‖f0 w * supportTest i (m n) w‖ ≤
              (supportK i : Set ℂ).indicator (fun _ => M * (Cφ + 1)) w := by
            filter_upwards [Metric.tendstoUniformly_iff.1 hunif 1 one_pos] with n hn
            refine ae_of_all _ fun w => ?_
            by_cases hw : w ∈ (supportK i : Set ℂ)
            · rw [indicator_of_mem hw, norm_mul]
              have h1 := hM w hw
              have h2 : ‖supportTest i (m n) w‖ ≤ Cφ + 1 := by
                have h3 := hn w
                rw [dist_eq_norm] at h3
                calc ‖supportTest i (m n) w‖ = ‖φ w - (φ w - supportTest i (m n) w)‖ := by
                      rw [sub_sub_cancel]
                  _ ≤ ‖φ w‖ + ‖φ w - supportTest i (m n) w‖ := norm_sub_le _ _
                  _ ≤ Cφ + 1 := add_le_add (hCφ w) h3.le
              exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
            · have h0 : supportTest i (m n) w = 0 :=
                image_eq_zero_of_notMem_tsupport fun h => hw (tsupport_supportTest i _ h)
              rw [h0, mul_zero, norm_zero, indicator_of_notMem hw]
          unfold against
          refine tendsto_integral_filter_of_dominated_convergence
            ((supportK i : Set ℂ).indicator fun _ => M * (Cφ + 1))
            (Eventually.of_forall fun n => ?_) hbound ?_ ?_
          · have h : Continuous fun w => f0 w * supportTest i (m n) w := by
              refine continuous_of_tsupport fun w hw => ?_
              have hw' : w ∈ y.1.dom t := hψy (m n) (tsupport_mul_subset_right hw)
              exact (hcontf.continuousAt ((hopen y hy).mem_nhds hw')).mul
                (supportTest i (m n)).continuous.continuousAt
            exact h.aestronglyMeasurable
          · exact (integrable_indicator_iff (supportK i).isCompact.measurableSet).2
              (integrableOn_const (supportK i).isCompact.measure_lt_top.ne)
          · exact ae_of_all _ fun w => (hunif.tendsto_at w).const_mul _
        have hcov : Tendsto (fun n => greenCov (y.1.dom t) (supportTest i (m n))
            (supportTest i (m n))) atTop (𝓝 (greenCov (y.1.dom t) φ φ)) := by
          let U : Opens ℂ := ⟨y.1.dom t, hopen y hy⟩
          exact tendsto_greenCov_self (D := U)
            (Metric.isBounded_ball.subset fun _ h => IGBlueprint.Lib.RadSew.radialDomain_subset_D h)
            (supportK i).isCompact hKy (fun n => supportTest i (m n)) φ
            (fun n => (supportTest i (m n)).contDiff) φ.contDiff
            (fun n => tsupport_supportTest i (m n)) hi hunif
        have hrw : ∀ ψ : DiskTest, tsupport (ψ : ℂ → ℝ) ⊆ y.1.dom t →
            charGaussian (meanRead a0 p.q p.b (p.C+p.P) t ψ (F y))
              (max (energyRead t ψ (F y).1) 0) =
            charGaussian (against f0 ψ) (max (greenCov (y.1.dom t) ψ ψ) 0) := by
          intro ψ hψ
          have hψ' : tsupport (ψ : ℂ → ℝ) ⊆
              radialDomain (decodeAngle (encodePast y.1 t).1) t := by
            rw [hdom _ hy]; exact hψ
          have hen := energyRead_eq hψ'
          rw [hdom _ hy] at hen
          change charGaussian (meanRead a0 p.q p.b (p.C+p.P) t ψ (encodePast y.1 t))
            (max (energyRead t ψ (encodePast y.1 t).1) 0) = _
          rw [meanRead_past _ _ _ _ hy t hψ, hen]
        have hc2 : Continuous fun q : ℝ × ℝ => charGaussian q.1 (max q.2 0) := by
          unfold charGaussian
          fun_prop
        have h := (hc2.tendsto (against f0 φ, greenCov (y.1.dom t) φ φ)).comp
          (hmean.prodMk_nhds hcov)
        have e1 : k (F y) = charGaussian (against f0 φ) (max (greenCov (y.1.dom t) φ φ) 0) :=
          hrw φ hφy
        rw [e1]
        exact h.congr fun n => (hrw _ (hψy (m n))).symm
      exact tendsto_nhds_unique h1 (h2.congr fun n => (hsz i (m n) s).symm)
    have hzero : ∀ T : Set RadialCode, MeasurableSet T → T ⊆ W →
        ∫ y in F ⁻¹' T, cis (y.2 φ) ∂L z = ∫ y in F ⁻¹' T, k (F y) ∂L z := by
      intro T hT hTW
      have hgi : Integrable (fun y : DiskPair => cis (y.2 φ) - k (F y)) (L z) := hfi.sub hki
      have h := zero_of_pi_union (ν := L z) hFm hgi hgen hpi huniv hSm (I := I) (fun i hi _ hs => by
        obtain ⟨s, rfl⟩ := hs
        rw [integral_sub hfi.integrableOn hki.integrableOn, hlim i hi s, sub_self]) hT hTW
      rwa [integral_sub hfi.integrableOn hki.integrableOn, sub_eq_zero] at h
    have hce := condExp_on_read (M := L z) hFm hfi hki
      (hkm.comp (comap_measurable F)) hW hzero
    filter_upwards [hce, hc] with x h1 hx hsub
    have hsub' : tsupport (φ : ℂ → ℝ) ⊆ x.1.dom t := hsub
    obtain ⟨i, hi, hid⟩ := exists_supportIdx (U := dWin) φ.hasCompactSupport.isCompact
      (hopen x hx) hsub' (hsubD x)
    have hFW : F x ∈ W := mem_iUnion₂.2 ⟨i, hi, (hFdom x hx i).2 hid⟩
    change condExp (readSigma (L z) F) (L z) (fun y => cis (y.2 φ)) x = _
    rw [h1 hFW]
    have hsupp' : tsupport (φ : ℂ → ℝ) ⊆
        radialDomain (decodeAngle (encodePast x.1 t).1) t := by
      rw [hdom _ hx]; exact hsub'
    have hen := energyRead_eq hsupp'
    rw [hdom _ hx] at hen
    have h0 : 0 ≤ greenCov (x.1.dom t) φ φ := by
      have hb : Bornology.IsBounded (x.1.dom t) :=
        Metric.isBounded_ball.subset fun _ h => IGBlueprint.Lib.RadSew.radialDomain_subset_D h
      let U : Opens ℂ := ⟨x.1.dom t, hopen x hx⟩
      exact LQGMetric.zeroGFFTestCov_self_nonneg (U := U)
        (zbAdmissible_of_isBounded hb) ⟨φ, φ.contDiff, φ.hasCompactSupport, hsub'⟩
    have hmean : x.1.survivorMean z.2.2 p.q p.b (p.C+p.P) t =
        x.1.survivorMean (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t := by
      funext y
      rw [hwv]
      exact survivorMean_reciprocal _ _ _ _ _ _ _ _ _
    change charGaussian (meanRead _ p.q p.b (p.C+p.P) t φ (encodePast x.1 t))
      (max (energyRead t φ (encodePast x.1 t).1) 0) = _
    rw [meanRead_past _ _ _ _ hx t hsub', hen, max_eq_left h0, hmean]

/-- 34.2/18. -/
theorem Fibers (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω)
    (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) (j : ℕ)
    (L : Kernel (ℝ × Y × CircleWord) DiskPair) [IsMarkovKernel L]
    (hL : Given (d.law P j) (d.Z j) (fun x => (d.tail j x,d.chart j x)) L) :
    ∀ᵐ z ∂(d.law P j).map (d.Z j), ∀ m n : ℕ, let t := (m:ℝ≥0)/(n+1)
      ProjectionTest (L z) (readSigma (L z) (fun x : DiskPair => x.1.record z.2.2 (t)))
        (fun x : DiskPair => x.2) 0 (fun x : DiskPair => x.1.dom (t)) ∧
       ∀ φ : DiskTest, ∀ᵐ x ∂(L z), tsupport φ ⊆ (fun x : DiskPair => x.1.dom (t)) x →
         condExp (readSigma (L z) (fun x : DiskPair => x.1.record z.2.2 (t))) (L z)
             (fun y => cis ((fun x : DiskPair => x.2) y φ)) x =
           charGaussian (against ((fun x : DiskPair => x.1.survivorMean z.2.2 p.q p.b
             (p.C+p.P) (t)) x) φ) (greenCov ((fun x : DiskPair => x.1.dom (t)) x) φ φ) :=
  ae_all_iff.2 fun m => ae_all_iff.2 fun n =>
    fibers_at hp hK hr P d hd ht j L hL ((m:ℝ≥0)/(n+1))

end IGBlueprint.Lib.N34_2
