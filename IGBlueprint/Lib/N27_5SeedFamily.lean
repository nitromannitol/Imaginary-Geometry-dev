import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N5_3IndependentKernel

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 InteractingSLE.GFF LQGMetric

/-- Putting a head in front of a sequence. -/
def consSeq {X : Type*} (x : X × (ℕ → X)) : ℕ → X := fun n => Nat.casesOn n x.1 x.2

theorem measurable_consSeq {X : Type*} [MeasurableSpace X] : Measurable (consSeq (X := X)) := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

theorem infinitePi_consSeq {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ((μ 0).prod (Measure.infinitePi fun i => μ (i + 1))).map consSeq = Measure.infinitePi μ := by
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  let t' : ℕ → Set X := fun i => if i ∈ s then t i else univ
  have ht' : ∀ i, MeasurableSet (t' i) := fun i => by
    by_cases h : i ∈ s <;> simp only [t', h, if_true, if_false, ht i, MeasurableSet.univ]
  have hsub : s ⊆ Finset.range (N + 1) :=
    hN.trans (Finset.range_mono (Nat.le_succ N))
  have hset : Set.pi (s : Set ℕ) t = Set.pi (Finset.range (N + 1) : Set ℕ) t' := by
    ext f
    constructor
    · intro h i _
      by_cases hi : i ∈ s
      · simp only [t', if_pos hi]
        exact h i hi
      · simp only [t', if_neg hi, mem_univ]
    · intro h i hi
      have h1 := h i (hsub hi)
      simpa only [t', if_pos (Finset.mem_coe.1 hi)] using h1
  have hprod : ∏ i ∈ s, μ i (t i) = ∏ i ∈ Finset.range (N + 1), μ i (t' i) := by
    rw [← Finset.prod_subset hsub (f := fun i => μ i (t' i))
      (fun i _ hi => by simp only [t', if_neg hi, measure_univ])]
    exact Finset.prod_congr rfl fun i hi => by simp only [t', if_pos hi]
  rw [hset, hprod, Measure.map_apply measurable_consSeq
    (MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ht' i)]
  have e : consSeq ⁻¹' Set.pi (Finset.range (N + 1) : Set ℕ) t' =
      t' 0 ×ˢ Set.pi (Finset.range N : Set ℕ) (fun i => t' (i + 1)) := by
    ext ⟨a, r⟩
    constructor
    · intro h
      refine ⟨h 0 (by simp), fun i hi => h (i + 1) ?_⟩
      simpa using hi
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => exact h1 i (by simpa using hi)
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht' (i + 1)),
    Finset.prod_range_succ', mul_comm]

/-- A conditional law as a composition. -/
theorem map_swap_of_given {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → X} {G : Ω → Y}
    (hF : Measurable F) (hG : Measurable G) (L : Kernel X Y) [IsMarkovKernel L]
    (h : ∀ A B, MeasurableSet A → MeasurableSet B →
      μ {x | F x ∈ A ∧ G x ∈ B} = ∫⁻ ω in F ⁻¹' A, L (F ω) B ∂μ) :
    μ.map (fun x => (F x, G x)) = (μ.map F) ⊗ₘ L := by
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (L.measurable_coe hB) hF]
  exact h A B hA hB

theorem compProd_map_comap {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsFiniteMeasure μ] {T : X → Y} (hT : Measurable T)
    (L : Kernel Y Z) [IsMarkovKernel L] :
    (μ.map T) ⊗ₘ L = (μ ⊗ₘ (L.comap T hT)).map (Prod.map T id) := by
  refine Measure.ext fun s hs => ?_
  have hm : Measurable (Prod.map T (id : Z → Z)) := hT.prodMap measurable_id
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hT]
  rfl

/-- The coordinates of a countable product of probability laws are independent. -/
theorem iIndep_coords {β : Type*} [MeasurableSpace β] (P : ℕ → Measure β)
    (hP : ∀ i, IsProbabilityMeasure (P i)) :
    iIndepFun (fun i (z : ℕ → β) => z i) (Measure.infinitePi P) := by
  haveI := hP
  exact iIndepFun_infinitePi (X := fun _ (x : β) => x) (fun _ => measurable_id)

/-- The receiver's maximal law with independent helper rays read from the same field. -/
theorem exists_seed_family {k : ℝ} (hk : flowing k) {U : Window} (hU : Disk U)
    (h0 : (0 : ℂ) ∈ points U) (z : ℕ → ℂ) (hz0 : z 0 = 0) (hz : ∀ i, z i ∈ points U) :
    ∃ (L : (i : ℕ) → Kernel (Fld (around U (z i))) Ray)
      (P : Measure (MaxPair U × (ℕ → Ray))),
      (∀ i, IsMarkovKernel (L i)) ∧
      (∀ i, Given (maximal (.flow k 0 0) (around U (z i)) (fun _ => 0)) Prod.snd Prod.fst (L i)) ∧
      OrdinaryFamily (Background.proper U (fun _ => 0)) k P z (fun _ => 0)
        (fun ω => ω.1.2) (fun ω => consSeq (ω.1.1, ω.2)) ∧
      (∀ S : Set (MaxPair U), P (Prod.fst ⁻¹' S) = 0 →
        maximal (.flow k 0 0) U (fun _ => 0) S = 0) ∧
      P.map Prod.fst = maximal (.flow k 0 0) U (fun _ => 0) ∧
      (∀ i, HasLawOn P
        (fun ω => ((ω.2 i, moveField (around U (z (i + 1))) (z (i + 1)) 0 ω.1.2) :
          MaxPair (around U (z (i + 1)))))
        (maximal (.flow k 0 0) (around U (z (i + 1))) (fun _ => 0))) ∧
      (∀ i, ∀ S : Set (MaxPair U × Ray), MeasurableSet S →
        (∀ᵐ x ∂maximal (.flow k 0 0) U (fun _ => 0),
          L (i + 1) (moveField (around U (z (i + 1))) (z (i + 1)) 0 x.2) (Prod.mk x ⁻¹' S) = 0) →
        ∀ᵐ ω ∂P, (ω.1, ω.2 i) ∉ S) := by
  have htop : U ≠ ⊤ := (disk_facts hU).1
  set p : Seed := .flow k 0 0 with hpdef
  have hdata : properData U (fun _ => 0) := by
    have h := (helper_frame hk hU h0).2.1
    rwa [around_zero] at h
  have hp : p.good := (helper_frame hk hU h0).1
  set μ0 := maximal p U (fun _ => 0) with hμ0
  haveI : IsProbabilityMeasure (gffLaw U fun _ => 0) :=
    isProbabilityMeasure_gffLaw (disk_facts hU).2.1 locallyIntegrableOn_zero
  have hstep := maximal_exit_law hp hdata
  haveI : IsProbabilityMeasure μ0 := hstep.2.1
  have hc0 : ∀ᵐ x ∂μ0, ∀ i, x.1 i ∈ PrefixRegular :=
    hstep.2.2.1.mono fun x hx i => (hx.2 i).1
  -- helper frames
  have hframe : ∀ i, IsProbabilityMeasure (maximal p (around U (z i)) (fun _ => 0)) :=
    fun i => (helper_frame hk hU (hz i)).2.2.1
  have hL : ∀ i, ∃ L : Kernel (Fld (around U (z i))) Ray, IsMarkovKernel L ∧
      Given (maximal p (around U (z i)) (fun _ => 0)) Prod.snd Prod.fst L := fun i => by
    haveI := hframe i
    have hs := maximal_exit_law hp (helper_frame hk hU (hz i)).2.1
    exact exists_ray_kernel _ (hs.2.2.1.mono fun x hx j => (hx.2 j).1)
  choose L hLm hLg using hL
  haveI := hLm
  obtain ⟨L0, hL0m, hL0g⟩ := exists_ray_kernel μ0 hc0
  haveI := hL0m
  let T : (i : ℕ) → Fld U → Fld (around U (z i)) := fun i => moveField (around U (z i)) (z i) 0
  have hT : ∀ i, Measurable (T i) := fun i =>
    N25_1.measurable_moveField (z i) 0 (fun w hw => points_around_iff.1 hw)
  let κ : ℕ → Kernel (Fld U) Ray := fun i => (L (i + 1)).comap (T (i + 1)) (hT (i + 1))
  haveI : ∀ i, IsMarkovKernel (κ i) := fun i => Kernel.IsMarkovKernel.comap _ _
  let Kr : Kernel (Fld U) (ℕ → Ray) :=
    ⟨fun h => Measure.infinitePi (fun i => κ i h), N5_3.measurable_infinite_kernel κ⟩
  haveI : IsMarkovKernel Kr := ⟨fun h => by
    show IsProbabilityMeasure (Measure.infinitePi (fun i => κ i h))
    infer_instance⟩
  have hsnd : Measurable (Prod.snd : MaxPair U → Fld U) := measurable_snd
  let K1 : Kernel (MaxPair U) (ℕ → Ray) := Kr.comap Prod.snd hsnd
  haveI : IsMarkovKernel K1 := Kernel.IsMarkovKernel.comap _ _
  set P := μ0 ⊗ₘ K1 with hP
  have hPfst : P.map Prod.fst = μ0 := Measure.fst_compProd μ0 K1
  -- the field marginal
  have hfield : μ0.map Prod.snd = gffLaw U fun _ => 0 := by
    have h := (helper_frame hk hU h0).2.2.2
    have key : ∀ W : Window, W = U → ∀ a : ℂ, a = 0 →
        (maximal p W (fun _ => 0)).map Prod.snd = (gffLaw U fun _ => 0).map (moveField W a 0) →
        μ0.map Prod.snd = gffLaw U fun _ => 0 := by
      intro W hW a ha h1
      subst hW ha
      have h2 : (moveField W 0 0 : Fld W → Fld W) = id := funext moveField_zero_window
      rw [h2, Measure.map_id] at h1
      exact h1
    exact key _ (around_zero U) 0 rfl h
  have hPh : P.map (fun ω => ω.1.2) = gffLaw U fun _ => 0 := by
    rw [← hfield, ← hPfst, Measure.map_map hsnd measurable_fst]
    rfl
  -- the receiver
  have hswap0 : μ0.map (fun x => (x.2, x.1)) = (gffLaw U fun _ => 0) ⊗ₘ L0 := by
    rw [← hfield]
    exact map_swap_of_given hsnd measurable_fst L0 hL0g.2.2.2.2
  have hzero : ∀ a : ℂ, a = 0 → HasLawOn P
      (fun ω => ((ω.1.1, moveField (around U a) a 0 ω.1.2) : MaxPair (around U a)))
      (maximal p (around U a) (fun _ => 0)) := by
    intro a ha
    subst ha
    have key : ∀ W : Window, W = U → HasLawOn P
        (fun ω => ((ω.1.1, moveField W 0 0 ω.1.2) : MaxPair W)) (maximal p W (fun _ => 0)) := by
      intro W hW
      subst hW
      have h2 : (fun ω : MaxPair W × (ℕ → Ray) =>
          ((ω.1.1, moveField W 0 0 ω.1.2) : MaxPair W)) = Prod.fst := by
        funext ω
        rw [moveField_zero_window]
      rw [h2]
      exact ⟨measurable_fst.aemeasurable, hPfst⟩
    exact key _ (around_zero U)
  -- the helpers
  have hsucc : ∀ i, HasLawOn P
      (fun ω => ((ω.2 i, T (i + 1) ω.1.2) : MaxPair (around U (z (i + 1)))))
      (maximal p (around U (z (i + 1))) (fun _ => 0)) := by
    intro i
    haveI := hframe (i + 1)
    have hm1 : Measurable fun ω : MaxPair U × (ℕ → Ray) => (T (i + 1) ω.1.2, ω.2 i) :=
      ((hT _).comp (hsnd.comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    have hm2 : Measurable fun ω : MaxPair U × (ℕ → Ray) =>
        ((ω.2 i, T (i + 1) ω.1.2) : MaxPair (around U (z (i + 1)))) :=
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        ((hT _).comp (hsnd.comp measurable_fst))
    refine ⟨hm2.aemeasurable, ?_⟩
    have h1 : (maximal p (around U (z (i + 1))) (fun _ => 0)).map (fun x => (x.2, x.1)) =
        ((maximal p (around U (z (i + 1))) (fun _ => 0)).map Prod.snd) ⊗ₘ L (i + 1) :=
      map_swap_of_given measurable_snd measurable_fst _ (hLg (i + 1)).2.2.2.2
    have h2 : (maximal p (around U (z (i + 1))) (fun _ => 0)).map Prod.snd =
        μ0.map (T (i + 1) ∘ Prod.snd) := by
      rw [← Measure.map_map (hT _) hsnd, hfield]
      exact (helper_frame hk hU (hz (i + 1))).2.2.2
    have h3 : P.map (fun ω => (T (i + 1) ω.1.2, ω.2 i)) =
        (maximal p (around U (z (i + 1))) (fun _ => 0)).map (fun x => (x.2, x.1)) := by
      rw [h1, h2, compProd_map_comap μ0 ((hT (i + 1)).comp hsnd) (L (i + 1))]
      have h4 : (L (i + 1)).comap (T (i + 1) ∘ Prod.snd) ((hT _).comp hsnd) =
          K1.map (fun r => r i) := by
        refine Kernel.ext fun x => ?_
        rw [Kernel.map_apply _ (measurable_pi_apply i)]
        exact (Measure.infinitePi_map_eval (fun j => κ j x.2) i).symm
      rw [h4, Measure.compProd_map (measurable_pi_apply i)]
      exact (Measure.map_map (((hT _).comp hsnd).prodMap measurable_id)
        (measurable_id.prodMap (measurable_pi_apply i))).symm
    have h5 := congrArg (Measure.map Prod.swap) h3
    rw [Measure.map_map measurable_swap hm1,
      Measure.map_map measurable_swap (measurable_snd.prodMk measurable_fst)] at h5
    refine h5.trans ?_
    exact Measure.map_id
  -- independence
  let κ' : ℕ → Kernel (Fld U) Ray := fun i => Nat.casesOn i L0 κ
  haveI hκ' : ∀ i, IsMarkovKernel (κ' i) := fun i => by
    cases i with
    | zero => exact hL0m
    | succ i => exact inferInstanceAs (IsMarkovKernel (κ i))
  let Kp : Kernel (Fld U) (ℕ → Ray) :=
    ⟨fun h => Measure.infinitePi (fun i => κ' i h), @N5_3.measurable_infinite_kernel ℕ (Fld U) (fun _ => Ray) _ (fun _ => inferInstance) κ' hκ'⟩
  have hprob : ∀ (h : Fld U) (i : ℕ), IsProbabilityMeasure (κ' i h) := fun h i =>
    (hκ' i).isProbabilityMeasure h
  have hKp : ∀ h, Kp h = ((L0 h).prod (Kr h)).map consSeq := fun h => by
    haveI := hprob h
    exact (infinitePi_consSeq (fun i => κ' i h)).symm
  have hγ : Measurable fun ω : MaxPair U × (ℕ → Ray) => consSeq (ω.1.1, ω.2) :=
    measurable_consSeq.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hh : Measurable fun ω : MaxPair U × (ℕ → Ray) => ω.1.2 := hsnd.comp measurable_fst
  have hgiven : Given P (fun ω => ω.1.2) (fun ω => consSeq (ω.1.1, ω.2)) Kp := by
    refine ⟨hh.aemeasurable, hγ.aemeasurable, Kp.measurable.aemeasurable,
      ae_of_all _ fun h => ?_, fun A B hA hB => ?_⟩
    · show IsProbabilityMeasure (Kp h)
      rw [hKp h]
      exact (Measure.isProbabilityMeasure_map_iff measurable_consSeq.aemeasurable).2 inferInstance
    have hS : MeasurableSet {ω : MaxPair U × (ℕ → Ray) |
        ω.1.2 ∈ A ∧ consSeq (ω.1.1, ω.2) ∈ B} := (hh hA).inter (hγ hB)
    let F : Fld U × Ray → ℝ≥0∞ := fun y =>
      A.indicator (fun h => Kr h {r | consSeq (y.2, r) ∈ B}) y.1
    have hQ : MeasurableSet {q : (Fld U × Ray) × (ℕ → Ray) | consSeq (q.1.2, q.2) ∈ B} :=
      (measurable_consSeq.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hB
    have hF : Measurable F := by
      have h1 : Measurable fun y : Fld U × Ray => Kr y.1 {r | consSeq (y.2, r) ∈ B} :=
        Kernel.measurable_kernel_prodMk_left (κ := Kr.comap Prod.fst measurable_fst) hQ
      have h2 : F = (Prod.fst ⁻¹' A).indicator fun y => Kr y.1 {r | consSeq (y.2, r) ∈ B} := by
        funext y
        by_cases hy : y.1 ∈ A <;> simp [F, indicator, hy]
      rw [h2]
      exact h1.indicator (measurable_fst hA)
    have hLHS : P {ω | ω.1.2 ∈ A ∧ consSeq (ω.1.1, ω.2) ∈ B} = ∫⁻ x, F (x.2, x.1) ∂μ0 := by
      rw [hP, Measure.compProd_apply hS]
      refine lintegral_congr fun x => ?_
      by_cases hx : x.2 ∈ A
      · simp only [F, indicator_of_mem hx]
        show Kr x.2 _ = Kr x.2 _
        congr 1
        ext r
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      · simp only [F, indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' {ω : MaxPair U × (ℕ → Ray) |
            ω.1.2 ∈ A ∧ consSeq (ω.1.1, ω.2) ∈ B} = ∅ :=
          eq_empty_of_forall_notMem fun r h => hx h.1
        rw [this, measure_empty]
    have hsw : Measurable fun x : MaxPair U => (x.2, x.1) := hsnd.prodMk measurable_fst
    rw [hLHS, ← lintegral_map hF hsw, hswap0, Measure.lintegral_compProd hF]
    have hR : ∫⁻ ω in (fun ω => ω.1.2) ⁻¹' A, Kp ω.1.2 B ∂P =
        ∫⁻ h in A, Kp h B ∂(gffLaw U fun _ => 0) := by
      rw [← hPh, setLIntegral_map hA (Kp.measurable_coe hB) hh]
    rw [hR, ← lintegral_indicator hA]
    refine lintegral_congr fun h => ?_
    by_cases hx : h ∈ A
    · simp only [F, indicator_of_mem hx]
      rw [hKp, Measure.map_apply measurable_consSeq hB,
        Measure.prod_apply (measurable_consSeq hB)]
      rfl
    · simp only [F, indicator_of_notMem hx, lintegral_zero]
  have hindep : IndependentOver P (fun ω => ω.1.2) (fun ω => consSeq (ω.1.1, ω.2)) := by
    refine ⟨Kp, hgiven, ae_of_all _ fun h => ?_⟩
    exact iIndep_coords (fun i => κ' i h) (hprob h)
  refine ⟨L, P, hLm, hLg, ⟨hk, ⟨?_, ?_, ?_, ?_, hindep⟩⟩, ?_, hPfst, hsucc, ?_⟩
  · refine ⟨Or.inl ⟨hdata.1, htop, ?_, rfl⟩, (disk_facts hU).2.2, fun h => absurd h htop⟩
    exact fun x _ => InnerProductSpace.harmonicAt_const 0
  · rw [hP]
    infer_instance
  · refine ⟨hh.aemeasurable, ?_⟩
    refine hPh.trans ?_
    unfold Background.law
    exact (if_neg htop).symm
  · intro i
    refine ⟨hz i, ((measurable_pi_apply i).comp hγ).aemeasurable, ?_⟩
    simp only [Background.proper, htop, ↓reduceIte, zero_mul, add_zero]
    cases i with
    | zero => exact hzero (z 0) hz0
    | succ i => exact hsucc i
  · intro S hS
    set N := toMeasurable P (Prod.fst ⁻¹' S) with hN
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN0 : P N = 0 := by rw [hN, measure_toMeasurable, hS]
    rw [hP, Measure.compProd_apply hNm, lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left hNm)] at hN0
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hN0] with x hx hxS
    have h1 : Prod.mk x ⁻¹' N = univ :=
      eq_univ_of_forall fun r => subset_toMeasurable P _ (show (x, r).1 ∈ S from hxS)
    rw [h1, measure_univ] at hx
    exact one_ne_zero hx
  · intro i S hS h
    have hm : Measurable fun ω : MaxPair U × (ℕ → Ray) => (ω.1, ω.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hm' := hm hS
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    show P ((fun ω => (ω.1, ω.2 i)) ⁻¹' S) = 0
    rw [hP, Measure.compProd_apply hm', lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left hm')]
    filter_upwards [h] with x hx
    have e : K1 x (Prod.mk x ⁻¹' ((fun ω => (ω.1, ω.2 i)) ⁻¹' S)) =
        (Measure.infinitePi (fun j => κ j x.2)).map (fun r => r i) (Prod.mk x ⁻¹' S) := by
      rw [Measure.map_apply (measurable_pi_apply i) (measurable_prodMk_left hS)]
      rfl
    rw [e, Measure.infinitePi_map_eval]
    exact hx

end IGBlueprint.Lib.N27_5
