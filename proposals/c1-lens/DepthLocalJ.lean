import IGBlueprint.Lib.N77_4First
import J78.E5Rules
import J78.E4Obs
import J78.BlockQ2
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N34_4SideLocal
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N6_3FinishMiss
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N77_5RayCode
import IGBlueprint.Lib.N77_5RayMeas
import J78.Inside
import J78.Same
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N21_3Ray
import IGBlueprint.Lib.N78_InsMac
import IGBlueprint.Lib.N78_TrlFinChe
import IGBlueprint.Lib.N78_1FinEvt
import IGBlueprint.Lib.N78_1FinSlw
import IGBlueprint.Lib.N78_Acw
import IGBlueprint.Lib.N78_TrlFinRay

/-! Root of `stub_split` (the geometry under `inner_law_at`, node 78.1). By w1.

Three open pieces, at the cut of depth `n` (time `u - n`):
* `stubOuter_aemeasurable`: the retained segment and the second path from the access on are a measurable datum;
* `stub_lenses` (geometry of lem:singlestub, IG.tex l.34576): the complement of the first path falls into lenses; those
  enclosed by the filled stub carry the chords, the others the outer part;
* `depth_local` (lem:annobserver, l.35486): the trial at depth `n` does not see the enclosed chords.
Proved on them: `single_stub` (lem:singlestub, the independence, from the lenses of `OrderedResampling`) and
`stub_split`. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P J : Measure DirectedPair)




theorem stubOuter_aemeasurable (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    AEMeasurable (stubOuter (u - (n : ℝ))) P :=
  outer_measurable p P hp hP u hu n


/-- Exchanging the coordinates in `J` of two independent iid sequences. -/
theorem swap_iid {β : Type} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] (J : Set ℕ) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)).map
        (fun q => (J.piecewise q.2 q.1, J.piecewise q.1 q.2))
      = (Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ) := by
  set ν := Measure.infinitePi fun _ : ℕ => μ with hν
  have hm : Measurable fun q : (ℕ → β) × (ℕ → β) => (J.piecewise q.2 q.1, J.piecewise q.1 q.2) := by
    have h (a b : (ℕ → β) × (ℕ → β) → ℕ → β) (ha : Measurable a) (hb : Measurable b) :
        Measurable fun q => J.piecewise (a q) (b q) := by
      refine Measurable.of_eval fun i => ?_
      by_cases hi : i ∈ J
      · simp only [Set.piecewise_eq_of_mem _ _ _ hi]
        exact (measurable_pi_apply i).comp ha
      · simp only [Set.piecewise_eq_of_notMem _ _ _ hi]
        exact (measurable_pi_apply i).comp hb
    exact (h _ _ measurable_snd measurable_fst).prodMk (h _ _ measurable_fst measurable_snd)
  let C : Set (Set (ℕ → β)) := squareCylinders fun _ => {s : Set β | MeasurableSet s}
  have hC : MeasurableSpace.generateFrom C = MeasurableSpace.pi := generateFrom_squareCylinders
  have hpi : IsPiSystem C :=
    isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ
  have huniv : univ ∈ C := ⟨∅, fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩
  have hfin : ν.FiniteSpanningSetsIn C :=
    ⟨fun _ => univ, fun _ => huniv, fun _ => measure_lt_top _ _, iUnion_const _⟩
  refine (Measure.prod_eq_generateFrom hC hC hpi hpi hfin hfin fun a ha b hb => ?_).symm
  obtain ⟨s, t, ht, rfl⟩ := ha
  obtain ⟨s', t', ht', rfl⟩ := hb
  have ht1 : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ i)
  have ht2 : ∀ i, MeasurableSet (t' i) := fun i => ht' i (mem_univ i)
  set F := s ∪ s' with hF
  set T : ℕ → Set β := fun i => if i ∈ s then t i else univ with hT
  set T' : ℕ → Set β := fun i => if i ∈ s' then t' i else univ with hT'
  have hTm (i : ℕ) : MeasurableSet (T i) := by
    simp only [hT]; split
    exacts [ht1 i, MeasurableSet.univ]
  have hTm' (i : ℕ) : MeasurableSet (T' i) := by
    simp only [hT']; split
    exacts [ht2 i, MeasurableSet.univ]
  have box (s₀ : Finset ℕ) (t₀ : ℕ → Set β) (h₀ : s₀ ⊆ F) :
      (s₀ : Set ℕ).pi t₀ = (F : Set ℕ).pi fun i => if i ∈ s₀ then t₀ i else univ := by
    ext w
    simp only [Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h i _
      split
      · exact h i ‹_›
      · trivial
    · intro h i hi
      simpa [hi] using h i (h₀ hi)
  have e1 : (s : Set ℕ).pi t = (F : Set ℕ).pi T := box s t Finset.subset_union_left
  have e2 : (s' : Set ℕ).pi t' = (F : Set ℕ).pi T' := box s' t' Finset.subset_union_right
  have pre : (fun q : (ℕ → β) × (ℕ → β) => (J.piecewise q.2 q.1, J.piecewise q.1 q.2)) ⁻¹'
        ((F : Set ℕ).pi T ×ˢ (F : Set ℕ).pi T')
      = (F : Set ℕ).pi (fun i => if i ∈ J then T' i else T i)
        ×ˢ (F : Set ℕ).pi (fun i => if i ∈ J then T i else T' i) := by
    ext q
    simp only [mem_preimage, Set.mem_prod, Set.mem_pi, ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ J <;> simp [Set.piecewise, hi, and_comm]
  have val (W : ℕ → Set β) (hW : ∀ i, MeasurableSet (W i)) : ν ((F : Set ℕ).pi W) = ∏ i ∈ F, μ (W i) :=
    Measure.infinitePi_pi _ fun i _ => hW i
  have hA (i : ℕ) : MeasurableSet (if i ∈ J then T' i else T i) := by
    split
    exacts [hTm' i, hTm i]
  have hB (i : ℕ) : MeasurableSet (if i ∈ J then T i else T' i) := by
    split
    exacts [hTm i, hTm' i]
  rw [e1, e2, Measure.map_apply hm ((MeasurableSet.pi F.countable_toSet fun i _ => hTm i).prod
      (MeasurableSet.pi F.countable_toSet fun i _ => hTm' i)), pre, Measure.prod_prod, val _ hA, val _ hB,
    val _ hTm, val _ hTm', ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J <;> simp [hi, mul_comm]

/-- **lem:singlestub, the independence**: given the first path, the second one has, given also the stub and its outer
part, a law which depends on these two only. From `stub_lenses` and the lenses of `OrderedResampling`. -/
theorem single_stub (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ)
    (φ : DirectedPair → Curve × Curve) (hφ : Measurable φ) (hae : stubOuter (u - (n : ℝ)) =ᵐ[P] φ) :
    ∃ K : Kernel (Curve × Curve) Curve, IsMarkovKernel K ∧
      ∀ (E : Set (Curve × Curve × Curve)) (F : Set Curve), MeasurableSet E → MeasurableSet F →
        P {x | (x.1, φ x) ∈ E ∧ x.2 ∈ F} = ∫⁻ x in (fun x => (x.1, φ x)) ⁻¹' E, K (φ x) F ∂P := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨h, hh, geom⟩ := stub_lenses p P hp hP u hu n
  obtain ⟨K₀, hK₀, hK₀c⟩ := hP.2.2.1
  set P₁ := P.map Prod.fst with hP₁
  have : IsProbabilityMeasure P₁ := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hK₀m : AEMeasurable K₀ P₁ := hK₀.2.2.1
  set good : Set (Measure Curve) := {m | m univ = 1} with hgood
  have hgm : MeasurableSet good := (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  set k : Curve → Measure Curve := fun A => if hK₀m.mk K₀ A ∈ good then hK₀m.mk K₀ A else Measure.dirac default with hk
  have hkm : Measurable k :=
    Measurable.ite (hK₀m.measurable_mk hgm) hK₀m.measurable_mk measurable_const
  let κ : Kernel Curve Curve := ⟨k, hkm⟩
  have : IsMarkovKernel κ := ⟨fun A => by
    show IsProbabilityMeasure (k A)
    simp only [hk]
    split
    · exact ⟨‹_›⟩
    · infer_instance⟩
  have hkK : ∀ᵐ A ∂P₁, κ A = K₀ A := by
    filter_upwards [hK₀m.ae_eq_mk, hK₀.2.2.2.1] with A h1 h2
    show k A = K₀ A
    have h3 : hK₀m.mk K₀ A ∈ good := by
      rw [← h1]; exact h2.measure_univ
    simp only [hk, if_pos h3, h1]
  have hG : Given P Prod.fst Prod.snd (fun A => κ A) := by
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, κ.measurable.aemeasurable,
      Eventually.of_forall fun A => (inferInstance : IsProbabilityMeasure (κ A)), fun A B hA hB => ?_⟩
    rw [hK₀.2.2.2.2 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hkK] with x hx
    rw [hx]
  have hcomp : P = P₁ ⊗ₘ κ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB]
    have e := hG.2.2.2.2 A B hA hB
    rw [hP₁, setLIntegral_map hA (κ.measurable_coe hB) measurable_fst]
    exact e
  have hae' : ∀ᵐ A ∂P₁, ∀ᵐ B ∂κ A, stubOuter (u - (n : ℝ)) (A, B) = φ (A, B) :=
    Measure.ae_ae_of_ae_compProd (μ := P₁) (κ := κ) (hcomp ▸ hae)
  have hpc : ∀ᵐ A ∂P₁, pairComponents p A (κ A) := by
    filter_upwards [hK₀c, hkK] with A h1 h2
    rw [h2]; exact h1
  have hgeo := geom κ inferInstance hG
  -- the chordal law is a probability
  set χ := chordal p.q p.word with hχ
  have : IsProbabilityMeasure χ := by
    obtain ⟨A, h1, h2⟩ := (hpc.and hgeo).exists
    obtain ⟨lens, J₁, J₂, g, hL, _, _, ⟨m, hm⟩, _⟩ := h2 h1
    have hl := h1.2.1 (lens m) (hL m hm)
    rw [hχ, ← hl.2]
    exact (Measure.isProbabilityMeasure_map_iff hl.1).2 inferInstance
  set ν := Measure.infinitePi fun _ : ℕ => χ with hν
  let K : Kernel (Curve × Curve) Curve := (Kernel.id ×ₖ Kernel.const (Curve × Curve) ν).map h
  have hKm : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hh
  have hKv (y : Curve × Curve) (F : Set Curve) (hF : MeasurableSet F) : K y F = ν {z | h (y, z) ∈ F} := by
    show ((Kernel.id ×ₖ Kernel.const (Curve × Curve) ν).map h) y F = _
    rw [Kernel.map_apply' _ hh _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left (hh hF)]
    rfl
  refine ⟨K, hKm, fun E F hE hF => ?_⟩
  have hFm : Measurable fun x : DirectedPair => (x.1, φ x) := measurable_fst.prodMk hφ
  set S := (fun x : DirectedPair => (x.1, φ x)) ⁻¹' E with hS
  have hSm : MeasurableSet S := hFm hE
  have hKφ : Measurable fun x : DirectedPair => K (φ x) F := (K.measurable_coe hF).comp hφ
  have per : ∀ᵐ A ∂P₁, κ A (Prod.mk A ⁻¹' (S ∩ Prod.snd ⁻¹' F))
      = ∫⁻ B, S.indicator (fun x => K (φ x) F) (A, B) ∂κ A := by
    filter_upwards [hpc, hgeo, hae'] with A h1 h2 h3
    obtain ⟨lens, J₁, J₂, g, hL, hinj, hdis, _, hg, hB⟩ := h2 h1
    set M := κ A with hM
    have : IsProbabilityMeasure M := by rw [hM]; infer_instance
    have hlaw (m : ℕ) (hm : m ∈ J₁ ∪ J₂) : HasLawOn M (lensPart A (lens m)) χ := h1.2.1 (lens m) (hL m hm)
    have hR (m : ℕ) : ∃ R : Curve → Curve, Measurable R ∧ (m ∈ J₁ ∪ J₂ → lensPart A (lens m) =ᵐ[M] R) := by
      by_cases hm : m ∈ J₁ ∪ J₂
      · exact ⟨_, (hlaw m hm).1.measurable_mk, fun _ => (hlaw m hm).1.ae_eq_mk⟩
      · exact ⟨fun _ => default, measurable_const, fun h => absurd h hm⟩
    choose R hRm hRe using hR
    set W : Curve × (ℕ → Curve) → ℕ → Curve := fun q m => if m ∈ J₁ ∪ J₂ then R m q.1 else q.2 m with hW
    have hWm : Measurable W := by
      refine Measurable.of_eval fun m => ?_
      by_cases hm : m ∈ J₁ ∪ J₂
      · simp only [hW, if_pos hm]
        exact (hRm m).comp measurable_fst
      · simp only [hW, if_neg hm]
        exact (measurable_pi_apply m).comp measurable_snd
    have hWlaw : (M.prod ν).map W = ν := by
      refine Measure.eq_infinitePi _ fun s t ht => ?_
      set s₁ := s.filter fun m => m ∈ J₁ ∪ J₂ with hs₁
      set s₂ := s.filter fun m => m ∉ J₁ ∪ J₂ with hs₂
      have pre : W ⁻¹' ((s : Set ℕ).pi t)
          = (⋂ m ∈ s₁, R m ⁻¹' t m) ×ˢ (s₂ : Set ℕ).pi t := by
        ext q
        simp only [mem_preimage, Set.mem_prod, mem_iInter, Set.mem_pi, Finset.mem_coe]
        constructor
        · intro h
          refine ⟨fun m hm => ?_, fun m hm => ?_⟩
          · rw [hs₁, Finset.mem_filter] at hm
            have := h m hm.1
            simpa only [hW, if_pos hm.2] using this
          · rw [hs₂, Finset.mem_filter] at hm
            have := h m hm.1
            simpa only [hW, if_neg hm.2] using this
        · rintro ⟨ha, hb⟩ m hm
          by_cases hmem : m ∈ J₁ ∪ J₂
          · simpa only [hW, if_pos hmem] using ha m (by rw [hs₁]; exact Finset.mem_filter.2 ⟨hm, hmem⟩)
          · simpa only [hW, if_neg hmem] using hb m (by rw [hs₂]; exact Finset.mem_filter.2 ⟨hm, hmem⟩)
      have mem₁ (i : Fin s₁.card) : (s₁.equivFin.symm i).1 ∈ J₁ ∪ J₂ :=
        (Finset.mem_filter.1 (s₁.equivFin.symm i).2).2
      have hind : iIndepFun (fun i : Fin s₁.card => R (s₁.equivFin.symm i).1) M := by
        have h0 := h1.2.2.1 s₁.card (fun i => lens (s₁.equivFin.symm i).1) (fun i => hL _ (mem₁ i))
          (fun i j hij => s₁.equivFin.symm.injective (Subtype.ext (hinj (mem₁ i) (mem₁ j) hij)))
        exact h0.congr fun i => hRe _ (mem₁ i)
      have left : M (⋂ m ∈ s₁, R m ⁻¹' t m) = ∏ m ∈ s₁, χ (t m) := by
        have e : (⋂ m ∈ s₁, R m ⁻¹' t m)
            = ⋂ i ∈ (Finset.univ : Finset (Fin s₁.card)), R (s₁.equivFin.symm i).1 ⁻¹' t (s₁.equivFin.symm i).1 := by
          ext B
          simp only [mem_iInter, Finset.mem_univ, forall_const]
          constructor
          · intro hx i
            exact hx _ (s₁.equivFin.symm i).2
          · intro hx m hm
            have := hx (s₁.equivFin ⟨m, hm⟩)
            rwa [Equiv.symm_apply_apply] at this
        have val (i : Fin s₁.card) : M (R (s₁.equivFin.symm i).1 ⁻¹' t (s₁.equivFin.symm i).1)
            = χ (t (s₁.equivFin.symm i).1) := by
          rw [← (hlaw _ (mem₁ i)).2, Measure.map_congr (hRe _ (mem₁ i)), Measure.map_apply (hRm _) (ht _)]
        rw [e, hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun i => t (s₁.equivFin.symm i).1)
          (fun i _ => ht _)]
        simp only [val]
        rw [← Finset.prod_coe_sort s₁]
        exact Equiv.prod_comp s₁.equivFin.symm fun m => χ (t m.1)
      rw [Measure.map_apply hWm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), pre, Measure.prod_prod, left,
        hν, Measure.infinitePi_pi _ fun i _ => ht i]
      exact Finset.prod_filter_mul_prod_filter_not s (fun m => m ∈ J₁ ∪ J₂) fun m => χ (t m)
    set ρ := (M.prod ν).prod ν with hρ
    set V : (ℕ → Curve) → ℕ → Curve := fun w => J₂.piecewise w fun _ => default with hV
    have hVm : Measurable V := by
      refine Measurable.of_eval fun m => ?_
      by_cases hm : m ∈ J₂
      · simp only [hV, Set.piecewise_eq_of_mem _ _ _ hm]
        exact measurable_pi_apply m
      · simp only [hV, Set.piecewise_eq_of_notMem _ _ _ hm]
        exact measurable_const
    set Vr : (Curve × (ℕ → Curve)) × (ℕ → Curve) → ℕ → Curve := fun r => V (W r.1) with hVr
    set Zr : (Curve × (ℕ → Curve)) × (ℕ → Curve) → ℕ → Curve := fun r => J₁.piecewise (W r.1) r.2 with hZr
    have hjoint : ρ.map (fun r => (Vr r, Zr r)) = (ν.map V).prod ν := by
      have h0 : ρ.map (Prod.map W id) = ν.prod ν := by
        rw [hρ, ← Measure.map_prod_map _ _ hWm measurable_id, hWlaw, Measure.map_id]
      have hsw : Measurable fun q : (ℕ → Curve) × (ℕ → Curve) => (J₁.piecewise q.2 q.1, J₁.piecewise q.1 q.2) := by
        refine (Measurable.of_eval fun m => ?_).prodMk (Measurable.of_eval fun m => ?_)
        all_goals
          by_cases hm : m ∈ J₁
          · simp only [Set.piecewise_eq_of_mem _ _ _ hm]
            fun_prop
          · simp only [Set.piecewise_eq_of_notMem _ _ _ hm]
            fun_prop
      have e : (fun r => (Vr r, Zr r))
          = Prod.map V id ∘ (fun q => (J₁.piecewise q.2 q.1, J₁.piecewise q.1 q.2)) ∘ Prod.map W id := by
        funext r
        refine Prod.ext ?_ rfl
        show V (W r.1) = V (J₁.piecewise r.2 (W r.1))
        funext m
        by_cases hm : m ∈ J₂
        · have h1m : m ∉ J₁ := fun h => Set.disjoint_left.1 hdis h hm
          simp only [hV, Set.piecewise_eq_of_mem _ _ _ hm, Set.piecewise_eq_of_notMem _ _ _ h1m]
        · simp only [hV, Set.piecewise_eq_of_notMem _ _ _ hm]
      have hsw' := swap_iid χ J₁
      rw [← hν] at hsw'
      rw [e, ← Measure.map_map (hVm.prodMap measurable_id) (hsw.comp (hWm.prodMap measurable_id)),
        ← Measure.map_map hsw (hWm.prodMap measurable_id), h0, hsw',
        ← Measure.map_prod_map _ _ hVm measurable_id, Measure.map_id]
    have hVrm : Measurable Vr := hVm.comp (hWm.comp measurable_fst)
    have hZrm : Measurable Zr := by
      refine Measurable.of_eval fun m => ?_
      by_cases hm : m ∈ J₁
      · simp only [hZr, Set.piecewise_eq_of_mem _ _ _ hm]
        exact (measurable_pi_apply m).comp (hWm.comp measurable_fst)
      · simp only [hZr, Set.piecewise_eq_of_notMem _ _ _ hm]
        exact (measurable_pi_apply m).comp measurable_snd
    have hfst : MeasurePreserving (fun r : (Curve × (ℕ → Curve)) × (ℕ → Curve) => r.1.1) ρ M :=
      (measurePreserving_fst (μ := M) (ν := ν)).comp (measurePreserving_fst (μ := M.prod ν) (ν := ν))
    set st := orderedPrefix A (u - (n : ℝ)) with hst
    have hall : ∀ᵐ r ∂ρ, φ (A, r.1.1) = (st, g (Vr r)) ∧ r.1.1 = h ((st, g (Vr r)), Zr r) := by
      have hM' : ∀ᵐ B ∂M, (∀ m, m ∈ J₁ ∪ J₂ → lensPart A (lens m) B = R m B) ∧
          stubOuter (u - (n : ℝ)) (A, B) = φ (A, B) ∧
          ((stubOuter (u - (n : ℝ)) (A, B)).2
              = g (J₂.piecewise (fun m => lensPart A (lens m) B) fun _ => default) ∧
            ∀ ζ : ℕ → Curve, (∀ m ∈ J₁, ζ m = lensPart A (lens m) B) →
              B = h (stubOuter (u - (n : ℝ)) (A, B), ζ)) := by
        refine (ae_all_iff.2 fun m => ?_).and (h3.and hB)
        by_cases hm : m ∈ J₁ ∪ J₂
        · exact (hRe m hm).mono fun _ hx _ => hx
        · exact Eventually.of_forall fun _ h => absurd h hm
      filter_upwards [hfst.quasiMeasurePreserving.ae hM'] with r hr
      obtain ⟨hp', hφe, ho, hz⟩ := hr
      have hVe : J₂.piecewise (fun m => lensPart A (lens m) r.1.1) (fun _ => default) = Vr r := by
        funext m
        by_cases hm : m ∈ J₂
        · have hm' : m ∈ J₁ ∪ J₂ := Or.inr hm
          simp only [hVr, hV, hW, Set.piecewise_eq_of_mem _ _ _ hm, if_pos hm']
          exact hp' m hm'
        · simp only [hVr, hV, Set.piecewise_eq_of_notMem _ _ _ hm]
      have hy : stubOuter (u - (n : ℝ)) (A, r.1.1) = (st, g (Vr r)) := by
        refine Prod.ext rfl ?_
        show (stubOuter (u - (n : ℝ)) (A, r.1.1)).2 = g (Vr r)
        rw [ho, hVe]
      refine ⟨hφe.symm.trans hy, ?_⟩
      have := hz (Zr r) fun m hm => by
        have hm' : m ∈ J₁ ∪ J₂ := Or.inl hm
        simp only [hZr, hW, Set.piecewise_eq_of_mem _ _ _ hm, if_pos hm']
        exact (hp' m hm').symm
      rwa [hy] at this
    set E' : Set (ℕ → Curve) := {v | (A, (st, g v)) ∈ E} with hE'
    have hyv : Measurable fun v : ℕ → Curve => (st, g v) := measurable_const.prodMk hg
    have hE'm : MeasurableSet E' := (measurable_const.prodMk hyv) hE
    set T : Set ((ℕ → Curve) × (ℕ → Curve)) := {q | q.1 ∈ E' ∧ h ((st, g q.1), q.2) ∈ F} with hT
    have hTm : MeasurableSet T :=
      (measurable_fst hE'm).inter ((hh.comp ((hyv.comp measurable_fst).prodMk measurable_snd)) hF)
    set f : (ℕ → Curve) → ℝ≥0∞ := E'.indicator fun v => K (st, g v) F with hf
    have hfm : Measurable f := ((K.measurable_coe hF).comp hyv).indicator hE'm
    have hsec : Prod.mk A ⁻¹' (S ∩ Prod.snd ⁻¹' F) = {B | (A, φ (A, B)) ∈ E ∧ B ∈ F} := rfl
    have hsecm : MeasurableSet {B | (A, φ (A, B)) ∈ E ∧ B ∈ F} :=
      (measurable_prodMk_left (x := A) (hSm.inter (measurable_snd hF)) : _)
    have left : M {B | (A, φ (A, B)) ∈ E ∧ B ∈ F} = (ν.map V).prod ν T := by
      rw [← hjoint, Measure.map_apply (hVrm.prodMk hZrm) hTm, ← hfst.measure_preimage hsecm.nullMeasurableSet]
      refine measure_congr ?_
      filter_upwards [hall] with r hr
      refine propext ?_
      show ((A, φ (A, r.1.1)) ∈ E ∧ r.1.1 ∈ F) ↔ ((A, (st, g (Vr r))) ∈ E ∧ h ((st, g (Vr r)), Zr r) ∈ F)
      rw [hr.1, ← hr.2]
    have mid : (ν.map V).prod ν T = ∫⁻ v, f v ∂ν.map V := by
      rw [Measure.prod_apply hTm]
      refine lintegral_congr fun v => ?_
      by_cases hv : v ∈ E'
      · rw [hf, Set.indicator_of_mem hv, hKv _ _ hF]
        congr 1
        ext z
        exact and_iff_right hv
      · rw [hf, Set.indicator_of_notMem hv]
        have : Prod.mk v ⁻¹' T = ∅ := by
          ext z
          exact ⟨fun h => hv h.1, fun h => h.elim⟩
        rw [this, measure_empty]
    have hVmap : ν.map V = ρ.map Vr := by
      have := congrArg (fun m => m.map Prod.fst) hjoint
      rw [Measure.map_map measurable_fst (hVrm.prodMk hZrm), Measure.map_fst_prod, measure_univ, one_smul] at this
      exact this.symm
    have hind : Measurable fun B => S.indicator (fun x => K (φ x) F) (A, B) :=
      (hKφ.indicator hSm).comp measurable_prodMk_left
    rw [hsec, left, mid, hVmap, lintegral_map hfm hVrm, ← hfst.lintegral_comp hind]
    refine lintegral_congr_ae ?_
    filter_upwards [hall] with r hr
    show f (Vr r) = S.indicator (fun x => K (φ x) F) (A, r.1.1)
    have hmem : (A, r.1.1) ∈ S ↔ Vr r ∈ E' := by
      show (A, φ (A, r.1.1)) ∈ E ↔ (A, (st, g (Vr r))) ∈ E
      rw [hr.1]
    by_cases hv : Vr r ∈ E'
    · rw [hf, Set.indicator_of_mem hv, Set.indicator_of_mem (hmem.2 hv), hr.1]
    · rw [hf, Set.indicator_of_notMem hv, Set.indicator_of_notMem fun h => hv (hmem.1 h)]
  have e1 : {x : DirectedPair | (x.1, φ x) ∈ E ∧ x.2 ∈ F} = S ∩ Prod.snd ⁻¹' F := rfl
  have hA : P (S ∩ Prod.snd ⁻¹' F) = (P₁ ⊗ₘ κ) (S ∩ Prod.snd ⁻¹' F) := by rw [← hcomp]
  have hB : ∫⁻ x in S, K (φ x) F ∂P = ∫⁻ x, S.indicator (fun x => K (φ x) F) x ∂(P₁ ⊗ₘ κ) := by
    rw [← hcomp, lintegral_indicator hSm]
  rw [e1, hA, hB, Measure.compProd_apply (hSm.inter (measurable_snd hF)),
    Measure.lintegral_compProd (hKφ.indicator hSm)]
  exact lintegral_congr_ae per

/-! ### From `HeldDet` (mine): a measurable reader, and the cut in a standard Borel space -/

/-! ### A measurable reader -/


/-! ### The cut in a standard Borel space -/










/-! ### `depth_local`: one trial at one depth, read on the outer part

Success at depth `n`, the cut and the first crossing are a function `outCode` of the sample and the two auxiliary rays.
Three facts of geometry (`lens_seen`, `trial_seen`, `access_piece`) say that this function does not see the second path
inside the filled stub; `aux_good` says that the rays can be coded in a standard Borel space. The rest is proved:
`depth_local` from these and from `single_stub`. -/

open IGBlueprint.Lib.N22_1Fin (Good)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR measurable_decR measurable_encR decR_encR)

/-- Success at the depth `n` exactly. -/
def Win (e : Exp) (δ : Decor) (u D : ℝ) (n : ℕ) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  Base e x γ ∧ DeepCut u D (obs e δ x γ) x n ∧ cutLevel u D (obs e δ x γ) = n

/-- The cut at time `s`. -/
def theCut (e : Exp) (δ : Decor) (s : ℝ) (x : DirectedPair) (γ : Ray × Ray) : AnnularCut :=
  cut (obs e δ x γ) x s

/-- The crossing of that cut. -/
def theCross (e : Exp) (δ : Decor) (s : ℝ) (x : DirectedPair) (γ : Ray × Ray) : DirectedPair :=
  Classical.epsilon (crossProp (theCut e δ s x γ) x)

/-- The law of the two auxiliary rays. -/
def auxPair (p : PairParameters) (e : Exp) (x : DirectedPair) : Measure (Ray × Ray) :=
  (auxLaw p e x false).prod (auxLaw p e x true)

/-! #### Named fact 1: the rays are continuous -/

namespace RayW

open IGBlueprint.Lib

/-! Copied from `Lib/N43_3FinVerB` (that file cannot be imported beside `W78`). -/








theorem flow_good_all {p : PairParameters} (hp : p.good) (L R c : ℝ) {u : ℂ} (huH : u ∈ H) :
    ∀ᵐ γ ∂(maximal (Seed.flow p.q 0 0) (around hWin u) (fun w => lensMean L R (w+u) + c)).map Prod.fst,
      ∀ n, γ n ∈ IGBlueprint.Lib.N22_1Fin.Good := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have h22 : N25_6Fin.Frozen22_1 := @IGBlueprint.Lib.N22_1Fin.n22_1_of
  have hp0 : (Seed.flow p.q 0 0).good := N25_6Fin.good_flow hk
  set b := steps (L+c) (R+c) with hbdef
  have hb : b.valid := steps_valid _ _
  have hmean : ∀ w ∈ points (around hWin u), (fun w => lensMean L R (w+u) + c) w = b.mean (w+u) := by
    intro w hw
    rw [steps_mean _ _ (N25_6Fin.mem_around_hWin.1 hw)]
    unfold lensMean
    ring
  rw [maximal_congr (p := Seed.flow p.q 0 0) hmean]
  have hV : properData (around hWin u) (fun w => b.mean (w+u)) := N25_6Fin.proper_steps hb huH
  have E : N25_1Fin.ExitLaws (Seed.flow p.q 0 0) (around hWin u) (fun w => b.mean (w+u)) :=
    N25_1Fin.exitLaws_of h22 hp0 hV
  have hG := N28_2Fin.ae_good_maximal E
  have hGm : MeasurableSet {γ : Ray | ∀ n, γ n ∈ IGBlueprint.Lib.N22_1Fin.Good} := by
    rw [show {γ : Ray | ∀ n, γ n ∈ IGBlueprint.Lib.N22_1Fin.Good} = ⋂ n, {γ : Ray | γ n ∈ IGBlueprint.Lib.N22_1Fin.Good} by ext; simp]
    exact MeasurableSet.iInter fun n => (measurable_pi_apply n) IGBlueprint.Lib.N22_1Fin.measurableSet_good
  exact (ae_map_iff measurable_fst.aemeasurable hGm).2 hG

end RayW

theorem aux_good (hp : p.good) (e : Exp) (x : DirectedPair) (j : Bool) :
    ∀ᵐ γ ∂auxLaw p e x j, ∀ n, γ n ∈ Good := by
  unfold auxLaw
  split_ifs with h
  · obtain ⟨hex, -⟩ := h
    have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hex
    obtain ⟨-, ⟨u, huH, -, hu⟩, -⟩ := hl
    have hcs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
      Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) ⟨u, huH, hu⟩
    exact RayW.flow_good_all hp _ _ _ hcs.1
  · have hGm : MeasurableSet {γ : Ray | ∀ n, γ n ∈ Good} := by
      rw [show {γ : Ray | ∀ n, γ n ∈ Good} = ⋂ n, {γ : Ray | γ n ∈ Good} by ext; simp]
      exact MeasurableSet.iInter fun n => (measurable_pi_apply n) IGBlueprint.Lib.N22_1Fin.measurableSet_good
    refine (ae_dirac_iff hGm).2 fun n => ?_
    exact ⟨continuous_const, continuous_const, continuous_const⟩

/-! #### The three named facts of geometry -/


/-- The first hit of the point where a proper curve first meets `z` is the first hit of `z`. -/
theorem firstTime_run_firstTime (c : Curve) (hc : c ∈ properCurves) (z : Sph) :
    c.firstTime {z} ∈ unitInterval ∧ c.firstTime {c.run (c.firstTime {z})} = c.firstTime {z} := by
  by_cases hz : z ∈ c.trace
  · obtain ⟨h1, h2⟩ := IGBlueprint.Lib.N17_2Step.firstTime_spec hz
    exact ⟨h1, by rw [h2]⟩
  · have h1 : c.firstTime {z} = 1 := by
      have h0 : {t | t ∈ unitInterval ∧ c.run t ∈ ({z} : Set Sph)} = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht => hz ⟨t, ht.1, ?_⟩
        exact ht.2
      unfold Curve.firstTime
      rw [h0]
      simp
    have h2 : {t | t ∈ unitInterval ∧ c.run t ∈ ({c.run 1} : Set Sph)} = {1} := by
      have hf : c.run 1 = pole := hc.2.1
      ext t
      constructor
      · rintro ⟨ht, h⟩
        rw [mem_singleton_iff, hf] at h
        rcases ht.2.lt_or_eq with h3 | h3
        · rcases ht.1.lt_or_eq with h4 | h4
          · exact (disjoint_left.1 hc.2.2 (show c.run t ∈ c.openTrace from ⟨t, ⟨h4, h3⟩, rfl⟩)
              (by rw [h]; exact Or.inr rfl)).elim
          · have h5 : c.run 0 = pt 0 := hc.1
            rw [← h4, h5] at h
            exact absurd h (OnePoint.coe_ne_infty _)
        · exact h3
      · rintro rfl
        exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
    refine ⟨by rw [h1]; exact ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [h1]
    unfold Curve.firstTime
    rw [h2]
    simp

/-- After the access `O` the second path is the part after its first hit of the mark, which is where the first crossing
piece starts. From `mark_access`. -/
theorem access_piece (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ (o : OuterObservation) (I : AnnularCut) (B : DirectedPair),
      stubHull (orderedPrefix x.1 (u - (n : ℝ))) ⊆ o.region → cutProp o x (u - (n : ℝ)) I → crossProp I x B →
      (stubOuter (u - (n : ℝ)) x).2 = x.2.after (x.2.through {(B.2.map (I.logPoint ∘ value)).start}) := by
  filter_upwards [mark_access p P hp hP u hu n, hP.2.1] with x hm hx o I B hsub hcut hcr
  have hc : x.2 ∈ properCurves := hx.2
  have hne : x.2.start ≠ x.2.finish := by
    rw [hc.1, hc.2.1]
    exact OnePoint.coe_ne_infty _
  set z : Sph := I.logPoint (I.force * Complex.I) with hz
  have h1 : B.2.map (I.logPoint ∘ value)
      = x.2.part (x.2.firstTime {z}) (x.2.firstTime (frontier I.outer.region)) := hcr.2.2.2.2.1.1
  have h2 : (B.2.map (I.logPoint ∘ value)).start = x.2.run (x.2.firstTime {z}) := by
    rw [h1]; exact IGBlueprint.Lib.N31_6.start_part _ _ _
  obtain ⟨h3, h4⟩ := firstTime_run_firstTime x.2 hc z
  have h5 := IGBlueprint.Lib.StrongMarkov.after_part (IGBlueprint.Lib.N1_1.Lc_pos_of_ne hne) h3
  rw [h2]
  unfold Curve.through
  rw [h4, h5, hm o I hsub hcut]
  rfl

/-! #### The seed is on the line -/

theorem seed_off_region (M : OuterObservation) (z : Sph)
    (hz : z ∈ M.paths.1.trace ∨ z ∈ M.paths.2.trace) : z ∉ M.region := by
  intro h
  exact (connectedComponentIn_subset _ _ h) hz

theorem seed_on_line (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool)
    (h1 : (aux e x γ j).start = pt (e.seed j)) (h2 : (aux e x γ j).finish ∈ (pr x j).trace) :
    pt (e.seed j) ∈ (line e x γ j).trace := by
  have h3 : (aux e x γ j).finish = ((pr x j).part (arrive e x γ j) 1).start := by
    rw [IGBlueprint.Lib.N31_6.start_part]
    exact (IGBlueprint.Lib.N17_2Step.firstTime_spec h2).2.symm
  rw [line, ← h1, ← IGBlueprint.Lib.N31_6.start_join h3]
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-! #### Measure theory -/

theorem ae_le_of_setLIntegral {α : Type} [MeasurableSpace α] (P : Measure α) [IsFiniteMeasure P]
    (f h : α → ℝ≥0∞) (hh : Measurable h) (h1 : ∀ x, h x ≤ 1)
    (e : ∀ B, MeasurableSet B → ∫⁻ x in B, f x ∂P = ∫⁻ x in B, h x ∂P) : ∀ᵐ x ∂P, h x ≤ f x := by
  obtain ⟨g, hg, hgf, hgi⟩ := exists_measurable_le_lintegral_eq P f
  have hfin : ∫⁻ x, h x ∂P ≠ ∞ :=
    ((lintegral_mono h1).trans_lt (by simp [measure_lt_top])).ne
  have hle : g ≤ᵐ[P] h := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hg fun B hB _ => ?_
    rw [← e B hB]
    exact lintegral_mono hgf
  have hint : ∫⁻ x, h x ∂P ≤ ∫⁻ x, g x ∂P := by
    have := e univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [← this, hgi]
  have hg1 : ∫⁻ x, g x ∂P ≠ ∞ := (lt_of_le_of_lt (lintegral_mono_ae hle) hfin.lt_top).ne
  have := ae_eq_of_ae_le_of_lintegral_le hle hg1 hh.aemeasurable hint
  filter_upwards [this] with x hx
  rw [← hx]
  exact hgf x

/-- A function whose integrals are those of a kernel on one event is that kernel on the event. -/
theorem ae_eq_of_setLIntegral_prob {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    [IsFiniteMeasure P] (ν : α → Measure β) (hν : ∀ x, IsProbabilityMeasure (ν x)) (m : Kernel α β)
    [IsMarkovKernel m] (C : Set β) (hC : MeasurableSet C)
    (e : ∀ C, MeasurableSet C → ∀ B, MeasurableSet B → ∫⁻ x in B, ν x C ∂P = ∫⁻ x in B, m x C ∂P) :
    ∀ᵐ x ∂P, ν x C = m x C := by
  have one (C : Set β) (hC : MeasurableSet C) : ∀ᵐ x ∂P, m x C ≤ ν x C :=
    ae_le_of_setLIntegral P _ _ (m.measurable_coe hC) (fun x => prob_le_one) (e C hC)
  filter_upwards [one C hC, one Cᶜ hC.compl] with x h1 h2
  have := hν x
  refine le_antisymm ?_ h1
  rw [prob_compl_eq_one_sub hC, prob_compl_eq_one_sub hC] at h2
  have h3 := tsub_le_tsub_left h2 (1 : ℝ≥0∞)
  rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at h3

/-- A function of probability laws with the integrals of a Markov kernel is that kernel almost everywhere. -/
theorem ae_measure_eq_of_setLIntegral {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (P : Measure α) [IsFiniteMeasure P] (ν : α → Measure β) (hν : ∀ x, IsProbabilityMeasure (ν x))
    (m : Kernel α β) [IsMarkovKernel m]
    (e : ∀ C, MeasurableSet C → ∀ B, MeasurableSet B → ∫⁻ x in B, ν x C ∂P = ∫⁻ x in B, m x C ∂P) :
    ∀ᵐ x ∂P, ν x = m x := by
  set ι := embeddingReal β with hι
  have hιe : MeasurableEmbedding ι := measurableEmbedding_embeddingReal β
  set C : Set (Set ℝ) := ⋃ a : ℚ, {Iic (a : ℝ)} with hC
  have hCc : C.Countable := countable_iUnion fun _ => countable_singleton _
  have hCm : ∀ s ∈ C, MeasurableSet s := by
    intro s hs
    obtain ⟨a, ha⟩ := mem_iUnion.1 hs
    rw [mem_singleton_iff.1 ha]
    exact measurableSet_Iic
  have h : ∀ᵐ x ∂P, ∀ s ∈ C, ν x (ι ⁻¹' s) = m x (ι ⁻¹' s) :=
    (ae_ball_iff hCc).2 fun s hs =>
      ae_eq_of_setLIntegral_prob P ν hν m _ (hιe.measurable (hCm s hs)) e
  filter_upwards [h] with x hx
  have := hν x
  have h1 : IsProbabilityMeasure ((ν x).map ι) :=
    (Measure.isProbabilityMeasure_map_iff hιe.measurable.aemeasurable).2 inferInstance
  have h2 : (ν x).map ι = (m x).map ι := by
    refine ext_of_generate_finite C Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat
      (fun s hs => ?_) ?_
    · rw [Measure.map_apply hιe.measurable (hCm s hs), Measure.map_apply hιe.measurable (hCm s hs)]
      exact hx s hs
    · rw [Measure.map_apply hιe.measurable MeasurableSet.univ, Measure.map_apply hιe.measurable MeasurableSet.univ,
        preimage_univ, measure_univ, measure_univ]
  refine Measure.ext fun s hs => ?_
  have h3 := congrArg (fun μ => μ (ι '' s)) h2
  simp only [hιe.map_apply, hιe.injective.preimage_image] at h3
  exact h3

/-- What holds `P`-a.s. holds also when the second path is drawn again with the same outer part. -/
theorem ae_redraw (P : Measure DirectedPair) [IsProbabilityMeasure P] (φ : DirectedPair → Curve × Curve)
    (hφ : Measurable φ) (K : Kernel (Curve × Curve) Curve) [IsMarkovKernel K]
    (hK : Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2)) (Q : DirectedPair → Prop)
    (hQ : ∀ᵐ x ∂P, Q x) : ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), Q (x.1, B) := by
  have hf : Measurable fun x : DirectedPair => (x.1, φ x) := measurable_fst.prodMk hφ
  set ν₁ := P.map (fun x => (x.1, φ x)) with hν₁
  have : IsProbabilityMeasure ν₁ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  set κ : Kernel (Curve × Curve × Curve) Curve := K.comap Prod.snd measurable_snd with hκ
  have hpair : Measurable fun x : DirectedPair => ((x.1, φ x), x.2) := hf.prodMk measurable_snd
  have hcomp : P.map (fun x => ((x.1, φ x), x.2)) = ν₁ ⊗ₘ κ := by
    have : IsProbabilityMeasure (P.map (fun x => ((x.1, φ x), x.2))) :=
      (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {E F} hE hF => ?_
    rw [Measure.compProd_apply_prod hE hF, Measure.map_apply hpair (hE.prod hF), hν₁,
      setLIntegral_map hE (κ.measurable_coe hF) hf]
    exact hK.2.2.2.2 E F hE hF
  have hback : (P.map (fun x => ((x.1, φ x), x.2))).map (fun z => (z.1.1, z.2)) = P := by
    rw [Measure.map_map (measurable_fst.fst.prodMk measurable_snd) hpair]
    exact Measure.map_id
  have h1 : ∀ᵐ z ∂ν₁ ⊗ₘ κ, Q (z.1.1, z.2) := by
    rw [← hcomp]
    rw [← hback] at hQ
    exact ae_of_ae_map (measurable_fst.fst.prodMk measurable_snd).aemeasurable hQ
  have h2 := Measure.ae_ae_of_ae_compProd (μ := ν₁) (κ := κ) h1
  exact ae_of_ae_map hf.aemeasurable h2

/-! #### The redraw keeps the outer part -/

theorem redraw_same_outer (P : Measure DirectedPair) [IsProbabilityMeasure P] (φ : DirectedPair → Curve × Curve)
    (hφ : Measurable φ) (K : Kernel (Curve × Curve) Curve) [IsMarkovKernel K]
    (hK : Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2)) :
    ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), φ (x.1, B) = φ x := by
  have hf : Measurable fun x : DirectedPair => (x.1, φ x) := measurable_fst.prodMk hφ
  set ν₁ := P.map (fun x => (x.1, φ x)) with hν₁
  have : IsProbabilityMeasure ν₁ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  set κ : Kernel (Curve × Curve × Curve) Curve := K.comap Prod.snd measurable_snd with hκ
  have hpair : Measurable fun x : DirectedPair => ((x.1, φ x), x.2) := hf.prodMk measurable_snd
  have hcomp : P.map (fun x => ((x.1, φ x), x.2)) = ν₁ ⊗ₘ κ := by
    have : IsProbabilityMeasure (P.map (fun x => ((x.1, φ x), x.2))) :=
      (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {E F} hE hF => ?_
    rw [Measure.compProd_apply_prod hE hF, Measure.map_apply hpair (hE.prod hF), hν₁,
      setLIntegral_map hE (κ.measurable_coe hF) hf]
    exact hK.2.2.2.2 E F hE hF
  have hm : MeasurableSet {z : (Curve × Curve × Curve) × Curve | φ (z.1.1, z.2) = z.1.2} :=
    measurableSet_eq_fun (hφ.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_fst.snd
  have h1 : ∀ᵐ z ∂ν₁ ⊗ₘ κ, φ (z.1.1, z.2) = z.1.2 := by
    rw [← hcomp]
    exact (ae_map_iff hpair.aemeasurable hm).2 (Eventually.of_forall fun x => rfl)
  have h2 := Measure.ae_ae_of_ae_compProd (μ := ν₁) (κ := κ) h1
  exact ae_of_ae_map hf.aemeasurable h2

/-! #### The observation and the cut after the redraw -/

/-- Stated in tasks/78.1/PiecesOpening.lean: the two lifts are ordered. -/
theorem ordered_ae (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, orderedLifts (liftA x) (liftB x) x :=
  orderedAe p P hp hP

/-- The second path stays in the filled stub up to the access time. Topology of the two adjacent lifts. -/
theorem access_inside (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ)  :
    ∀ᵐ x ∂P, ∀ k ≤ n, ∀ t ∈ Icc (0 : ℝ) (accessTime (u - (k : ℝ)) x),
      x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (k : ℝ))) := by
  filter_upwards [geometry_ae p P hp hP u hu, ordered_ae p P hp hP u hu] with x hg ho k _ t ht
  exact W78.Inside.inside x (liftA x) (liftB x) _ hg.2.1 ho t ht


/-- The second path does not pass through the tip of a stub: the tip is a single point of the first path and a
point of the slit word, which the conditional law of the second path misses. -/
theorem access_tip_free_of_geometry (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ)  
    (hg : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1)) :
    ∀ᵐ x ∂P, ∀ k ≤ n, (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace := by
  have one : ∀ k : ℕ, ∀ᵐ x ∂P, (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace := by
    intro k
    set s : ℝ := u - (k : ℝ) with hs
    have hm : Measurable fun A : Curve => (IGBlueprint.pt (IGBlueprint.Lib.N77_5RayMeas.tipMap s A) : Sph) :=
      haveI : BorelSpace Sph := ⟨rfl⟩
      OnePoint.continuous_coe.measurable.comp (IGBlueprint.Lib.N77_5RayMeas.measurable_tipMap s)
    have h₁ : ∀ᵐ x ∂P, (orderedPrefix x.1 s).finish =
        IGBlueprint.pt (IGBlueprint.Lib.N77_5RayMeas.tipMap s x.1) := by
      filter_upwards [hg] with x hx
      rw [IGBlueprint.Lib.N77_5RayMeas.tipMap_eq hx.1 hx.2.1 s]
      exact IGBlueprint.Lib.N27_1.PrefixState.finish_prefixTo hx.2.1.2.1 s
    have hfree : ∀ᵐ x ∂P, singleTip x.1 s →
        (IGBlueprint.pt (IGBlueprint.Lib.N77_5RayMeas.tipMap s x.1) : Sph) ∉ x.2.trace := by
      refine IGBlueprint.Lib.N77_5Tips.tip_notMem p hp P hP hm.aemeasurable (fun A => singleTip A s) ?_
      filter_upwards [hg, h₁] with x hx e hsingle
      obtain ⟨z, hz, hfin, htimes⟩ := IGBlueprint.Lib.N77_5Tips.tip_data hx.1.1 hx.2.1 hsingle
      have hmem : (coordinateRay x.1).capTime x.1 s ∈ x.1.times (IGBlueprint.pt z) := by rw [htimes]; rfl
      exact ⟨z, hz, e.symm.trans hfin, ⟨_, hmem.1, hmem.2⟩, IGBlueprint.Lib.N77_5Tips.once_of_times htimes⟩
    have hsingle : ∀ᵐ x ∂P, singleTip x.1 s := by
      filter_upwards [hu] with x hx
      have h := (hx (-(k : ℚ))).1
      have e : u + ((-(k : ℚ) : ℚ) : ℝ) = s := by rw [hs]; push_cast; ring
      rwa [e] at h
    filter_upwards [hfree, h₁, hsingle] with x a b c
    exact b.symm ▸ a c
  filter_upwards [ae_all_iff.2 one] with x hx k _ using hx k

theorem access_tip_free (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ)   :
    ∀ᵐ x ∂P, ∀ k ≤ n, (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace :=
  access_tip_free_of_geometry p P hp hP u hu n (geometry_ae p P hp hP u hu)

theorem access_geom (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ k ≤ n,
      (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (k : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (k : ℝ)))) ∧
      x.2.firstTime {x.2.run (accessTime (u - (k : ℝ)) x)} = accessTime (u - (k : ℝ)) x ∧
      (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace := by
  filter_upwards [access_inside p P hp hP u hu n, access_once p P hp hP u hu n,
    access_tip_free p P hp hP u hu n] with x h1 h2 h3 k hk
  exact ⟨h1 k hk, h2 k hk, h3 k hk⟩

/-- What is read at the access times, from fact 4a and the stub geometry of the first path. -/
theorem access_facts (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ k ≤ n,
      (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (k : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (k : ℝ)))) ∧
      accessTime (u - (k : ℝ)) x < 1 ∧
      x.2.firstTime {x.2.run (accessTime (u - (k : ℝ)) x)} = accessTime (u - (k : ℝ)) x ∧
      (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace ∧
      (orderedPrefix x.1 (u - (n : ℝ))).trace ⊆ (orderedPrefix x.1 (u - (k : ℝ))).trace := by
  filter_upwards [geometry_ae p P hp hP u hu, hP.2.1, access_geom p P hp hP u hu n] with x h1 h2 h3 k hk
  have hgen : (coordinateRay x.1).generated := h1.2.1.2.1
  have htr (s : ℝ) : (orderedPrefix x.1 s).trace = pt '' (coordinateRay x.1).trace s :=
    IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hgen s
  have hle : u - (n : ℝ) ≤ u - (k : ℝ) := sub_le_sub_left (Nat.cast_le.2 hk) u
  refine ⟨(h3 k hk).1, ?_, (h3 k hk).2.1, (h3 k hk).2.2, ?_⟩
  swap
  · rw [htr, htr]
    exact image_mono (IGBlueprint.Lib.N21_3.trace_mono _ hle)
  set A := orderedPrefix x.1 (u - (k : ℝ)) with hA
  have hpole : pole ∈ A.traceᶜ := by
    rw [mem_compl_iff, hA, htr]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hclosed : IsClosed A.trace :=
    (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run A)).isClosed
  have : LocallyConnectedSpace Sph := IGBlueprint.Lib.SphereTopology.locallyConnectedSpace_sph
  set U := connectedComponentIn A.traceᶜ pole with hU
  have hUo : IsOpen U := hclosed.isOpen_compl.connectedComponentIn
  have hpU : pole ∈ U := mem_connectedComponentIn hpole
  have h1U : x.2.run 1 ∈ U := by
    have : x.2.run 1 = pole := h2.2.2.1
    rw [this]; exact hpU
  have hev : x.2.run ⁻¹' U ∈ 𝓝 (1 : ℝ) :=
    (hUo.preimage (IGBlueprint.Lib.N17_2Window.continuous_run x.2)).mem_nhds h1U
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hbound : accessTime (u - (k : ℝ)) x ≤ max 0 (1 - ε) := by
    refine Real.sSup_le ?_ (le_max_left _ _)
    rintro t ⟨ht, hin⟩
    refine le_max_of_le_right (le_of_not_gt fun hlt => ?_)
    have htU : x.2.run t ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [ht.2]⟩)
    exact interior_subset hin htU
  exact hbound.trans_lt (max_lt one_pos (by linarith))

/-- A tail after a later time, read on the tail after an earlier one through its clock. -/
theorem tail_clock (c : Curve) (a b s0 : ℝ) (φ : ℝ → ℝ)
    (hφ : IGBlueprint.Lib.N62_7Fin.Clocked (fun s => c.run (a + (1 - a) * s)) φ)
    (hs0 : s0 ∈ Icc (0 : ℝ) 1) (hs0b : (1 - a) * s0 = b - a) :
    c.part b 1 = (c.part a 1).part (φ s0) 1 := by
  set G : ℝ → Sph := fun s => c.run (a + (1 - a) * s) with hG
  set T : Curve := c.part a 1 with hT
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
  have hTc : Continuous T.run := IGBlueprint.Lib.N17_2Window.continuous_run T
  change Curve.ofFun (fun r => c.run (b + (1 - b) * r)) =
    Curve.ofFun (fun r => T.run (φ s0 + (1 - φ s0) * r))
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, s0 + (1 - s0) * r ∈ Icc (0 : ℝ) 1 ∧ s0 ≤ s0 + (1 - s0) * r := by
    intro r hr
    have h1 : 0 ≤ (1 - s0) * r := mul_nonneg (by linarith [hs0.2]) hr.1
    have h2 : (1 - s0) * r ≤ 1 - s0 := mul_le_of_le_one_right (by linarith [hs0.2]) hr.2
    exact ⟨⟨by linarith [hs0.1], by linarith⟩, by linarith⟩
  have harg : ∀ r : ℝ, G (s0 + (1 - s0) * r) = c.run (b + (1 - b) * r) := fun r => by
    show c.run (a + (1 - a) * (s0 + (1 - s0) * r)) = _
    congr 1
    linear_combination (1 - r) * hs0b
  rcases (hφ.maps hs0).2.eq_or_lt with h1 | h1
  · refine IGBlueprint.Lib.N62_7Fin.ofFun_congr (hTc.comp (by fun_prop)).continuousOn fun r hr => ?_
    have h2 : φ (s0 + (1 - s0) * r) = 1 := le_antisymm (hφ.maps (hm r hr).1).2
      (h1.symm.le.trans (hφ.mono hs0 (hm r hr).1 (hm r hr).2))
    rw [← harg r, ← hrun _ (hm r hr).1, h2, h1]
    simp
  have hD : 0 < 1 - φ s0 := by linarith
  have hmulc : ContinuousOn (fun r => φ (s0 + (1 - s0) * r)) (Icc 0 1) :=
    hφ.toClk.cont.comp (by fun_prop) fun r hr => (hm r hr).1
  refine IGBlueprint.Lib.N62_7Fin.ofFun_reparam (g := fun r => T.run (φ s0 + (1 - φ s0) * r))
    (φ := fun r => (φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0))
    (hTc.comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ fun r hr => ?_
  · intro r hr r' hr' hrr
    refine div_le_div_of_nonneg_right (sub_le_sub_right (hφ.mono (hm r hr).1 (hm r' hr').1 ?_) _) hD.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrr (by linarith [hs0.2]))
  · intro r hr
    refine ⟨div_nonneg (sub_nonneg.2 (hφ.mono hs0 (hm r hr).1 (hm r hr).2)) hD.le, (div_le_one hD).2 ?_⟩
    exact sub_le_sub_right (hφ.maps (hm r hr).1).2 _
  · intro v hv
    have hv' : φ s0 + (1 - φ s0) * v ∈ Icc (φ (s0 + (1 - s0) * 0)) (φ (s0 + (1 - s0) * 1)) := by
      rw [mul_zero, add_zero, mul_one, add_sub_cancel, hφ.toClk.one]
      have h2 : (1 - φ s0) * v ≤ 1 - φ s0 := mul_le_of_le_one_right hD.le hv.2
      exact ⟨le_add_of_nonneg_right (mul_nonneg hD.le hv.1), by linarith⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hmulc hv'
    refine ⟨r, hr, ?_⟩
    show (φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0) = v
    rw [show φ (s0 + (1 - s0) * r) = φ s0 + (1 - φ s0) * v from e, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hD.ne']
  · show T.run (φ s0 + (1 - φ s0) * ((φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0))) =
      c.run (b + (1 - b) * r)
    rw [mul_div_cancel₀ _ hD.ne', add_sub_cancel, hrun _ (hm r hr).1, harg]

/-- The tail after the first hit of a point which is not met before `a` is read on the tail after `a`. -/
theorem first_tail (c : Curve) (F : Sph) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (ha1 : a < 1)
    (hbefore : ∀ t ∈ Icc (0 : ℝ) a, c.run t ≠ F) :
    c.part (c.firstTime {F}) 1 = (c.part a 1).part ((c.part a 1).firstTime {F}) 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (c.part a 1).run t = F → a ≤ c.firstTime {F}) := by
  have hbdd (d : Curve) : BddBelow (insert (1 : ℝ) {t | t ∈ unitInterval ∧ d.run t ∈ ({F} : Set Sph)}) :=
    ⟨0, by
      rintro t (rfl | ⟨ht, -⟩)
      exacts [zero_le_one, ht.1]⟩
  set b := c.firstTime {F} with hb
  have hb1 : b ≤ 1 := csInf_le (hbdd c) (mem_insert _ _)
  have hab : a ≤ b := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro t (rfl | ⟨ht, hF⟩)
    · exact ha.2
    exact le_of_not_gt fun hlt => hbefore t ⟨ht.1, hlt.le⟩ hF
  refine ⟨?_, fun _ _ _ => hab⟩
  have hbm : b ∈ insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ ({F} : Set Sph)} := by
    have hcl : IsClosed (insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ ({F} : Set Sph)}) := by
      rw [insert_eq]
      exact isClosed_singleton.union
        (isClosed_Icc.inter (isClosed_singleton.preimage (IGBlueprint.Lib.N17_2Window.continuous_run c)))
    exact hcl.csInf_mem (insert_nonempty _ _) (hbdd c)
  set G : ℝ → Sph := fun s => c.run (a + (1 - a) * s) with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  set T : Curve := c.part a 1 with hT
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
  have hd : 0 < 1 - a := by linarith
  set s0 := (b - a) / (1 - a) with hs0d
  have hs0 : s0 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hs0b : (1 - a) * s0 = b - a := by rw [hs0d]; field_simp
  have hτ : T.firstTime {F} = φ s0 := by
    refine le_antisymm ?_ (le_csInf (insert_nonempty _ _) ?_)
    · rcases hbm with h1 | ⟨-, hF⟩
      · have : s0 = 1 := by rw [hs0d, h1, div_self hd.ne']
        rw [this, hφ.toClk.one]
        exact csInf_le (hbdd T) (mem_insert _ _)
      · refine csInf_le (hbdd T) (mem_insert_of_mem _ ⟨hφ.maps hs0, ?_⟩)
        rw [hrun s0 hs0]
        show c.run (a + (1 - a) * s0) ∈ ({F} : Set Sph)
        rw [hs0b, add_sub_cancel]
        exact hF
    · rintro t (rfl | ⟨ht, hF⟩)
      · exact (hφ.maps hs0).2
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [hrun u hu] at hF
      have hm : a + (1 - a) * u ∈ unitInterval := ⟨by nlinarith [hu.1, ha.1], by nlinarith [hu.2]⟩
      have h1 : b ≤ a + (1 - a) * u := csInf_le (hbdd c) (mem_insert_of_mem _ ⟨hm, hF⟩)
      have h2 : s0 ≤ u := le_of_mul_le_mul_left (by rw [hs0b]; linarith) hd
      exact hφ.mono hs0 hu h2
  rw [hτ]
  exact tail_clock c a b s0 φ hφ hs0 hs0b

/-- The trace of a tail. -/
theorem trace_tail (c : Curve) (a : ℝ) :
    (c.part a 1).trace = (fun s => c.run (a + (1 - a) * s)) '' unitInterval :=
  IGBlueprint.Lib.N30_2Trace.trace_ofFun
    ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn

/-- A curve is its run up to `a` and its tail after `a`. -/
theorem trace_split (c : Curve) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha1 : a < 1) {z : Sph} (hz : z ∈ c.trace) :
    z ∈ c.run '' Icc 0 a ∨ z ∈ (c.part a 1).trace := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases le_total t a with h | h
  · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
  have hd : 0 < 1 - a := by linarith
  refine Or.inr ?_
  rw [trace_tail]
  refine ⟨(t - a) / (1 - a), ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩, ?_⟩
  show c.run (a + (1 - a) * ((t - a) / (1 - a))) = c.run t
  rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem tail_subset (c : Curve) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : (c.part a 1).trace ⊆ c.trace := by
  rw [trace_tail]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, ⟨by nlinarith [hs.1, ha.1, ha.2], by nlinarith [hs.2, ha.2]⟩, rfl⟩

/-- **Named fact 3d** (the rays): the second auxiliary does not end in the filled stub. -/
theorem arrival_out (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (D : ℝ) (n : ℕ) (e : Exp) :
    ∀ᵐ x ∂P, (∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) →
      ∀ᵐ γ ∂auxPair p e x, Base e x γ → DeepCut u D (obs e δ x γ) x n →
        (aux e x γ true).finish ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ))) := by
  refine ae_of_all _ fun x _ => ae_of_all _ fun γ hb hd hin => ?_
  have hreg := hd.1 hin
  have hline : (aux e x γ true).finish ∈ (line e x γ true).trace := by
    obtain ⟨-, -, -, -, -, -, hj⟩ := hb
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, harc, -, hIn, -⟩ := hj.1 true
    obtain ⟨τ, hτ, h⟩ := harc
    exact ⟨τ, Ioo_subset_Icc_self (hIn (Ioo_subset_Icc_self hτ)), h⟩
  exact connectedComponentIn_subset _ _ hreg (Or.inr hline)

/-- **Named fact 3c** (geometry): the clauses of a successful observation which read the redrawn second path: its lifts
are ordered, line 2 is the same, the auxiliaries meet it as before, it stays in the region up to the arrival, and the
receiver arc is met as before. -/
theorem second_carries (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (D : ℝ) (n : ℕ) (e : Exp) :
    ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, y.1 = x.1 →
      stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x →
      (∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) →
      (∀ j l, lensProp e x j l ↔ lensProp e y j l) →
      ∀ᵐ γ ∂auxPair p e x, Base e x γ → DeepCut u D (obs e δ x γ) x n →
        orderedLifts (liftA y) (liftB y) y ∧ line e y γ true = line e x γ true ∧
        (aux e x γ true).finish ∈ y.2.trace ∧
        (∀ j, Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) y.2.trace) ∧
        y.2.run '' Ico 0 (arrive e y γ true) ⊆
          connectedComponentIn (((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ) (pt 0) ∧
        (∀ τ ∈ unitInterval, y.2.run τ ∈ (line e x γ true).run '' e.arc true → ∀ i : Bool,
          (y.2.part τ 1).trace ∩ (aux e x γ i).trace ⊆ {(aux e x γ i).finish}) := by
  refine ⟨{x | x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ orderedLifts (liftA x) (liftB x) x ∧
      (∀ k ≤ n,
        (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (k : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (k : ℝ)))) ∧
        accessTime (u - (k : ℝ)) x < 1 ∧
        x.2.firstTime {x.2.run (accessTime (u - (k : ℝ)) x)} = accessTime (u - (k : ℝ)) x ∧
        (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace ∧
        (orderedPrefix x.1 (u - (n : ℝ))).trace ⊆ (orderedPrefix x.1 (u - (k : ℝ))).trace) ∧
      ((∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) →
        ∀ᵐ γ ∂auxPair p e x, Base e x γ → DeepCut u D (obs e δ x γ) x n →
          (aux e x γ true).finish ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ))))}, ?_, ?_⟩
  · filter_upwards [geometry_ae p P hp hP u hu, ordered_ae p P hp hP u hu, access_facts p P hp hP u hu n,
      arrival_out p P hp hP u hu δ D n e] with x h1 h2 h3 h4
    exact ⟨h1.1, h1.2.1, h2, h3, h4⟩
  rintro x ⟨-, gx, -, fx, rx⟩ y ⟨-, -, oy, fy, -⟩ h1 hst hseed hlens
  filter_upwards [rx hseed] with γ hout hb hd
  have hF := hout hb hd
  have hlp (j : Bool) : lensProp e y j = lensProp e x j := funext fun l => propext (hlens j l).symm
  have hlo (j : Bool) : lensOf e y j = lensOf e x j := by unfold lensOf; rw [hlp]
  have hcs (j : Bool) : chartSeed e y j = chartSeed e x j := by unfold chartSeed; rw [hlo]
  have haux (j : Bool) : aux e y γ j = aux e x γ j := by
    unfold aux auxPath
    rw [hcs, hlo]
  set A := orderedPrefix x.1 (u - (n : ℝ)) with hA
  set K := stubHull A with hK
  set a := accessTime (u - (n : ℝ)) x with haD
  set a' := accessTime (u - (n : ℝ)) y with haD'
  have hax : ∀ t ∈ Icc (0 : ℝ) a, x.2.run t ∈ K := (fx n le_rfl).1
  have hay : ∀ t ∈ Icc (0 : ℝ) a', y.2.run t ∈ K := by
    have h := (fy n le_rfl).1
    rw [h1] at h
    exact h
  have ha1 : a < 1 := (fx n le_rfl).2.1
  have ha1' : a' < 1 := (fy n le_rfl).2.1
  have hmem (s : ℝ) (z : DirectedPair) : accessTime s z ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sSup_nonneg fun t ht => ht.1.1, Real.sSup_le (fun t ht => ht.1.2) zero_le_one⟩
  have ha : a ∈ Icc (0 : ℝ) 1 := hmem _ _
  have ha' : a' ∈ Icc (0 : ℝ) 1 := hmem _ _
  set T := x.2.part a 1 with hT
  have hTy : y.2.part a' 1 = T := congrArg Prod.snd hst
  -- the prefix lies on the first path
  have hgen : (coordinateRay x.1).generated := gx.2.1
  have hsub : A.trace ⊆ x.1.trace := by
    obtain ⟨-, -, -, hmono, -⟩ := gx
    set e1 := coordinateRay x.1 with he1
    have hpos : 0 < e1.capTime x.1 (u - (n : ℝ)) := by
      refine lt_of_le_of_lt ?_ (hmono (show u - (n : ℝ) - 1 < u - (n : ℝ) by linarith))
      exact Real.sInf_nonneg fun t ht => ht.1.1
    have hne : {t | t ∈ unitInterval ∧ x.1.part 0 t = e1.prefixTo (u - (n : ℝ))}.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      unfold PlaneRay.capTime at hpos
      rw [he, Real.sInf_empty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨t, ht, he⟩ := hne
    have he' : A = x.1.part 0 t := he.symm
    rw [he']
    have : (x.1.part 0 t).trace = (fun s => x.1.run (0 + (t - 0) * s)) '' unitInterval :=
      IGBlueprint.Lib.N30_2Trace.trace_ofFun
        ((IGBlueprint.Lib.N17_2Window.continuous_run x.1).comp (by fun_prop)).continuousOn
    rw [this]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [zero_add, sub_zero]
    exact unitInterval.mul_mem ht hs
  obtain ⟨b1, b2, -, -, -, -, b7⟩ := hb
  set U := connectedComponentIn (((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ) (pt 0) with hU
  have hKU : K ⊆ U := hd.1
  -- the auxiliaries stay outside the filled stub
  have hauxout (j : Bool) : Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) K := by
    obtain ⟨-, -, -, hsimple, hstart, -, -, -, c9, -⟩ := b7.1 j
    set c := aux e x γ j with hc
    obtain ⟨σ, hσ, hinj, hdis⟩ := hsimple
    have honly : ∀ t ∈ unitInterval, c.run t = c.finish → t = 1 := by
      intro t ht he
      have h1m : (1 : ℝ) ∈ Icc σ 1 := ⟨hσ.2.le, le_rfl⟩
      rcases lt_or_ge t σ with h | h
      · exact (disjoint_left.1 hdis ⟨t, ⟨ht.1, h⟩, rfl⟩ ⟨1, h1m, he.symm⟩).elim
      · exact hinj ⟨h, ht.2⟩ h1m he
    have hin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∈ c.trace \ {c.finish} := fun t ht =>
      ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, fun he => ht.2.ne (honly t ⟨ht.1, ht.2.le⟩ he)⟩
    have hcon : IsPreconnected (c.run '' Ico 0 1) :=
      isPreconnected_Ico.image _ (IGBlueprint.Lib.N17_2Window.continuous_run c).continuousOn
    have hsubc : c.run '' Ico 0 1 ⊆ A.traceᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hz
      exact disjoint_left.1 c9 (hin t ht) (Or.inl (hsub hz))
    have h0 : c.run 0 = pt (e.seed j) := hstart
    have hseedU : pt (e.seed j) ∈ connectedComponentIn A.traceᶜ pole := by
      have := hseed j
      rwa [hK, stubHull, notMem_compl_iff] at this
    have hinU : c.run '' Ico 0 1 ⊆ connectedComponentIn A.traceᶜ pole := by
      rw [connectedComponentIn_eq hseedU]
      exact hcon.subset_connectedComponentIn ⟨0, ⟨le_rfl, one_pos⟩, h0⟩ hsubc
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨t, ht, rfl⟩, hne⟩ hzK
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun he => hne (by rw [he]; rfl)
    exact hzK (hinU ⟨t, ⟨ht.1, ht1⟩, rfl⟩)
  have hdisj (j : Bool) : Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) y.2.trace := by
    obtain ⟨-, -, -, -, -, -, -, -, c9, -⟩ := b7.1 j
    refine disjoint_left.2 fun z hz hzy => ?_
    rcases trace_split y.2 ha' ha1' hzy with ⟨t, ht, rfl⟩ | h
    · exact disjoint_left.1 (hauxout j) hz (hay t ht)
    rw [hTy] at h
    exact disjoint_left.1 c9 hz (Or.inr (tail_subset x.2 ha h))
  set F := (aux e x γ true).finish with hFd
  obtain ⟨-, -, -, -, -, -, -, c8, -, -, -, c12, -⟩ := b7.1 true
  have hFT : F ∈ T.trace := by
    rcases trace_split x.2 ha ha1 (show F ∈ x.2.trace from c8) with ⟨t, ht, he⟩ | h
    · exact (hF (he ▸ hax t ht)).elim
    exact h
  have hFy : F ∈ y.2.trace := tail_subset y.2 ha' (by rw [hTy]; exact hFT)
  have hbx : ∀ t ∈ Icc (0 : ℝ) a, x.2.run t ≠ F := fun t ht he => hF (he ▸ hax t ht)
  have hby : ∀ t ∈ Icc (0 : ℝ) a', y.2.run t ≠ F := fun t ht he => hF (he ▸ hay t ht)
  have ftx := (first_tail x.2 F a ha ha1 hbx).1
  have fty := (first_tail y.2 F a' ha' ha1' hby).1
  have hline : line e y γ true = line e x γ true := by
    unfold line arrive
    rw [haux]
    show (aux e x γ true).join (y.2.part (y.2.firstTime {F}) 1) =
      (aux e x γ true).join (x.2.part (x.2.firstTime {F}) 1)
    rw [fty, ftx, hTy]
  refine ⟨oy, hline, hFy, hdisj, ?_, ?_⟩
  swap
  · intro τ hτ _ i z hz
    by_contra hne
    have hzy : z ∈ y.2.trace := tail_subset y.2 hτ hz.1
    exact disjoint_left.1 (hdisj i) ⟨hz.2, hne⟩ hzy
  -- the redrawn path stays in the region up to its arrival
  have har : arrive e y γ true = y.2.firstTime {F} := by
    unfold arrive
    rw [haux]
    rfl
  rw [har]
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t a' with h | h
  · exact hKU (hay t ⟨ht.1, h⟩)
  have hbdd (d : Curve) : BddBelow (insert (1 : ℝ) {t | t ∈ unitInterval ∧ d.run t ∈ ({F} : Set Sph)}) :=
    ⟨0, by
      rintro t (rfl | ⟨ht, -⟩)
      exacts [zero_le_one, ht.1]⟩
  have hb1 : y.2.firstTime {F} ≤ 1 := csInf_le (hbdd _) (mem_insert _ _)
  have ht1 : t < 1 := ht.2.trans_le hb1
  have hne : y.2.run t ≠ F := fun he =>
    (not_le.2 ht.2) (csInf_le (hbdd _) (mem_insert_of_mem _ ⟨⟨ht.1, ht1.le⟩, he⟩))
  have hd' : 0 < 1 - a' := by linarith
  -- the point on the common tail, before its first hit of the end of the auxiliary
  have hyT : ∃ v ∈ Icc (0 : ℝ) (T.firstTime {F}), T.run v = y.2.run t := by
    set G : ℝ → Sph := fun s => y.2.run (a' + (1 - a') * s) with hG
    have hGc : ContinuousOn G (Icc 0 1) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run y.2).comp (by fun_prop)).continuousOn
    obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
    have hTG : T = Curve.ofFun G := by rw [← hTy]; rfl
    have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
    set s := (t - a') / (1 - a') with hsd
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd'.le, (div_le_one hd').2 (by linarith)⟩
    have hGs : G s = y.2.run t := by
      show y.2.run (a' + (1 - a') * ((t - a') / (1 - a'))) = y.2.run t
      rw [mul_div_cancel₀ _ hd'.ne', add_sub_cancel]
    refine ⟨φ s, ⟨(hφ.maps hs).1, le_csInf (insert_nonempty _ _) ?_⟩, by rw [hrun s hs, hGs]⟩
    rintro v (rfl | ⟨hv, hvF⟩)
    · exact (hφ.maps hs).2
    obtain ⟨w, hw, rfl⟩ := hφ.surj hv
    rw [hrun w hw] at hvF
    have hmw : a' + (1 - a') * w ∈ unitInterval := ⟨by nlinarith [hw.1, ha'.1], by nlinarith [hw.2]⟩
    have h2 : y.2.firstTime {F} ≤ a' + (1 - a') * w := csInf_le (hbdd _) (mem_insert_of_mem _ ⟨hmw, hvF⟩)
    have h3 : s ≤ w := by
      rw [hsd, div_le_iff₀ hd']
      linarith [ht.2]
    exact hφ.mono hs hw h3
  obtain ⟨v, hv, hvt⟩ := hyT
  have hvne : v ≠ T.firstTime {F} := by
    intro he
    have hmemF : T.firstTime {F} ∈ insert (1 : ℝ) {t | t ∈ unitInterval ∧ T.run t ∈ ({F} : Set Sph)} := by
      have hcl : IsClosed (insert (1 : ℝ) {t | t ∈ unitInterval ∧ T.run t ∈ ({F} : Set Sph)}) := by
        rw [insert_eq]
        exact isClosed_singleton.union
          (isClosed_Icc.inter (isClosed_singleton.preimage (IGBlueprint.Lib.N17_2Window.continuous_run T)))
      exact hcl.csInf_mem (insert_nonempty _ _) (hbdd T)
    apply hne
    rw [← hvt, he]
    rcases hmemF with h1F | ⟨-, hTF⟩
    · rw [h1F]
      obtain ⟨w, hw, hwF⟩ := hFT
      have hle : T.firstTime {F} ≤ w := csInf_le (hbdd T) (mem_insert_of_mem _ ⟨hw, hwF⟩)
      rw [h1F] at hle
      rw [le_antisymm hle hw.2]
      exact hwF
    · exact hTF
  have hvlt : v < T.firstTime {F} := lt_of_le_of_ne hv.2 hvne
  -- the same point on the old path, before the old arrival
  set G : ℝ → Sph := fun s => x.2.run (a + (1 - a) * s) with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run x.2).comp (by fun_prop)).continuousOn
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (ψ u) = G u := fun u hu => by rw [hTG]; exact hψ.run u hu
  have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hvlt.le.trans (csInf_le (hbdd T) (mem_insert _ _))⟩
  obtain ⟨w, hw, hwv⟩ := hψ.surj hv1
  have hd1 : 0 < 1 - a := by linarith
  have hmw : a + (1 - a) * w ∈ unitInterval := ⟨by nlinarith [hw.1, ha.1], by nlinarith [hw.2]⟩
  have hbm : x.2.firstTime {F} ∈ {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)} := by
    have hcl : IsClosed {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)} :=
      isClosed_Icc.inter (isClosed_singleton.preimage (IGBlueprint.Lib.N17_2Window.continuous_run x.2))
    obtain ⟨q, hq, hqF⟩ := show F ∈ x.2.trace from c8
    have hne : {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)}.Nonempty := ⟨q, hq, hqF⟩
    have hbb : BddBelow {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)} := ⟨0, fun t ht => ht.1.1⟩
    have h := hcl.csInf_mem hne hbb
    have he : x.2.firstTime {F} = sInf {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)} := by
      refine le_antisymm (le_csInf hne fun t ht => csInf_le (hbdd _) (mem_insert_of_mem _ ht))
        (le_csInf (insert_nonempty _ _) ?_)
      rintro t (rfl | ht)
      exacts [h.1.2, csInf_le hbb ht]
    rw [he]
    exact h
  have hlt : a + (1 - a) * w < x.2.firstTime {F} := by
    refine lt_of_not_ge fun hge => ?_
    obtain ⟨q, hq, hqF⟩ := hFT
    have hab : a ≤ x.2.firstTime {F} := (first_tail x.2 F a ha ha1 hbx).2 q hq hqF
    set b := x.2.firstTime {F} with hbd
    set s0 := (b - a) / (1 - a) with hs0d
    have hs0 : s0 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd1.le, (div_le_one hd1).2 (by linarith [hbm.1.2])⟩
    have hs0b : (1 - a) * s0 = b - a := by rw [hs0d]; field_simp
    have h2 : s0 ≤ w := le_of_mul_le_mul_left (by rw [hs0b]; linarith) hd1
    have h3 : T.run (ψ s0) = F := by
      rw [hrun s0 hs0]
      show x.2.run (a + (1 - a) * s0) = F
      rw [hs0b, add_sub_cancel]
      exact hbm.2
    have h4 : T.firstTime {F} ≤ ψ s0 :=
      csInf_le (hbdd T) (mem_insert_of_mem _ ⟨hψ.maps hs0, h3⟩)
    have h5 := hψ.mono hs0 hw h2
    rw [hwv] at h5
    exact absurd (h4.trans h5) (not_le.2 hvlt)
  have : x.2.run (a + (1 - a) * w) = y.2.run t := by
    rw [← hvt, ← hwv, hrun w hw]
  rw [← this]
  exact c12 ⟨_, ⟨hmw.1, hlt⟩, rfl⟩

/-- A successful observation is carried over, from fact 3c. -/
theorem base_carries (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (D : ℝ) (n : ℕ) (e : Exp) :
    ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, y.1 = x.1 →
      stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x →
      (∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) →
      (∀ j l, lensProp e x j l ↔ lensProp e y j l) →
      ∀ᵐ γ ∂auxPair p e x, Base e x γ → DeepCut u D (obs e δ x γ) x n →
        Base e y γ ∧ ∀ j, line e y γ j = line e x γ j := by
  obtain ⟨G, hG, H⟩ := second_carries p P hp hP u hu δ D n e
  refine ⟨{x | x ∈ G ∧ x.2 ∈ properCurves}, ?_, ?_⟩
  · filter_upwards [hG, hP.2.1] with x h1 h2
    exact ⟨h1, h2.2⟩
  rintro x ⟨gx, -⟩ y ⟨gy, cy⟩ h1 hst hseed hlens
  filter_upwards [H x gx y gy h1 hst hseed hlens] with γ Hγ hb hd
  obtain ⟨ho, hline, hfin, hdis, hrun, harc⟩ := Hγ hb hd
  have hlp (j : Bool) : lensProp e y j = lensProp e x j := funext fun l => propext (hlens j l).symm
  have hlo (j : Bool) : lensOf e y j = lensOf e x j := by unfold lensOf; rw [hlp]
  have hcs (j : Bool) : chartSeed e y j = chartSeed e x j := by unfold chartSeed; rw [hlo]
  have haux (j : Bool) : aux e y γ j = aux e x γ j := by
    unfold aux auxPath
    rw [hcs, hlo]
  have hland (j : Bool) (γ' : Ray) (z : ℝ) : landsAt e y j γ' z ↔ landsAt e x j γ' z := by
    unfold landsAt
    rw [hcs]
  have hpr : pr y false = pr x false := h1
  have har : arrive e y γ false = arrive e x γ false := by
    unfold arrive
    rw [hpr, haux]
  have hlines (j : Bool) : line e y γ j = line e x γ j := by
    cases j
    · unfold line
      rw [haux, hpr, har]
    · exact hline
  refine ⟨?_, hlines⟩
  obtain ⟨b1, -, -, b4, b5, b6, b7, bg⟩ := hb
  refine ⟨by rw [h1]; exact b1, cy, ho, b4, by rw [haux, haux]; exact b5, b6, fun j => ?_,
    fun j z hz => by simp only [hcs]; exact bg j z ((hland j _ z).1 hz)⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩ := b7 j
  have d8 : (aux e x γ j).finish ∈ (pr y j).trace := by
    cases j
    · rw [hpr]; exact c8
    · exact hfin
  have d9 : Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) (y.1.trace ∪ y.2.trace) := by
    rw [h1]
    exact disjoint_union_right.2 ⟨(disjoint_union_right.1 c9).1, hdis j⟩
  have d12 : (pr y j).run '' Ico 0 (arrive e y γ j) ⊆
      connectedComponentIn (((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ) (pt 0) := by
    cases j
    · rw [hpr, har]; exact c12
    · exact hrun
  have d14 : ∀ τ ∈ unitInterval, (pr y j).run τ ∈ (line e x γ j).run '' e.arc j → ∀ i : Bool,
      ((pr y j).part τ 1).trace ∩ (aux e x γ i).trace ⊆ {(aux e x γ i).finish} := by
    cases j
    · rw [hpr]; exact c14
    · exact harc
  simp only [hlp, hlo, haux, hland, hlines]
  exact ⟨c1, c2, c3, c4, c5, c6, c7, d8, d9, c10, c11, d12, c13, d14, c15, c16, c17, c18⟩

/-- The tail after the last time in a larger set can be read on the tail after the last time in a smaller one. -/
theorem tail_last (c : Curve) (W V : Set Sph) (hVW : V ⊆ W) (a : ℝ)
    (ha : a = sSup {t | t ∈ unitInterval ∧ c.run t ∈ V}) (ha1 : a < 1) :
    c.part (sSup {t | t ∈ unitInterval ∧ c.run t ∈ W}) 1 =
      (c.part a 1).part (sSup {t | t ∈ unitInterval ∧ (c.part a 1).run t ∈ W}) 1 := by
  set A := {t | t ∈ unitInterval ∧ c.run t ∈ W} with hA
  have hAb : BddAbove A := ⟨1, fun t ht => ht.1.2⟩
  set b := sSup A with hb
  have ha0 : 0 ≤ a := ha ▸ Real.sSup_nonneg fun t ht => ht.1.1
  have hb1 : b ≤ 1 := Real.sSup_le (fun t ht => ht.1.2) zero_le_one
  have hab : a ≤ b := by
    rw [ha]
    refine Real.sSup_le (fun t ht => le_csSup hAb ⟨ht.1, hVW ht.2⟩) ?_
    exact Real.sSup_nonneg fun t ht => ht.1.1
  have hd : 0 < 1 - a := by linarith
  set G : ℝ → Sph := fun s => c.run (a + (1 - a) * s) with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  set T : Curve := c.part a 1 with hT
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
  have hTc : Continuous T.run := IGBlueprint.Lib.N17_2Window.continuous_run T
  set s0 := (b - a) / (1 - a) with hs0d
  have hs0 : s0 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hs0b : (1 - a) * s0 = b - a := by rw [hs0d]; field_simp
  set S := {u | u ∈ Icc (0 : ℝ) 1 ∧ G u ∈ W} with hS
  have hSb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + (1 - a) * u ∈ unitInterval := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hSs : sSup S = s0 := by
    have hup : ∀ u ∈ S, u ≤ s0 := by
      intro u hu
      have h1 : a + (1 - a) * u ≤ b := le_csSup hAb ⟨hmem u hu.1, hu.2⟩
      exact le_of_mul_le_mul_left (by rw [hs0b]; linarith) hd
    have h0 : 0 ≤ sSup S := Real.sSup_nonneg fun t ht => ht.1.1
    refine le_antisymm (Real.sSup_le hup hs0.1) (le_of_not_gt fun hlt => ?_)
    have h1 : a + (1 - a) * sSup S < b := by
      have := mul_lt_mul_of_pos_left hlt hd
      rw [hs0b] at this
      linarith
    have h2 : a ≤ a + (1 - a) * sSup S := le_add_of_nonneg_right (mul_nonneg hd.le h0)
    have hne : A.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [hb, he, Real.sSup_empty] at h1
      linarith
    obtain ⟨t, ht, htlt⟩ := exists_lt_of_lt_csSup hne h1
    have htb : t ≤ b := le_csSup hAb ht
    have htS : (t - a) / (1 - a) ∈ S := by
      refine ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
      show c.run (a + (1 - a) * ((t - a) / (1 - a))) ∈ W
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      exact ht.2
    have h3 : (t - a) / (1 - a) ≤ sSup S := le_csSup hSb htS
    rw [div_le_iff₀ hd] at h3
    linarith
  have himg : {t | t ∈ unitInterval ∧ T.run t ∈ W} = φ '' S := by
    ext t
    constructor
    · rintro ⟨ht, hw⟩
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [hrun u hu] at hw
      exact ⟨u, ⟨hu, hw⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hw⟩, rfl⟩
      exact ⟨hφ.maps hu, by rw [hrun u hu]; exact hw⟩
  have hβ : sSup {t | t ∈ unitInterval ∧ T.run t ∈ W} = φ s0 := by
    rw [himg, ← hSs]
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he, image_empty, Real.sSup_empty, hφ.toClk.zero]
    have hm : sSup S ∈ Icc (0 : ℝ) 1 := by rw [hSs]; exact hs0
    refine le_antisymm (Real.sSup_le ?_ (hφ.maps hm).1) ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact hφ.mono hu.1 hm (le_csSup hSb hu)
    have hcl : φ (sSup S) ∈ closure (φ '' S) :=
      ((hφ.toClk.cont _ hm).mono fun u hu => hu.1).mem_closure_image (csSup_mem_closure hne hSb)
    have hbi : BddAbove (φ '' S) := ⟨1, by
      rintro _ ⟨u, hu, rfl⟩
      exact (hφ.maps hu.1).2⟩
    exact closure_minimal (fun v hv => le_csSup hbi hv) isClosed_Iic hcl
  rw [hβ]
  change Curve.ofFun (fun r => c.run (b + (1 - b) * r)) =
    Curve.ofFun (fun r => T.run (φ s0 + (1 - φ s0) * r))
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, s0 + (1 - s0) * r ∈ Icc (0 : ℝ) 1 ∧ s0 ≤ s0 + (1 - s0) * r := by
    intro r hr
    have h1 : 0 ≤ (1 - s0) * r := mul_nonneg (by linarith [hs0.2]) hr.1
    have h2 : (1 - s0) * r ≤ 1 - s0 := mul_le_of_le_one_right (by linarith [hs0.2]) hr.2
    exact ⟨⟨by linarith [hs0.1], by linarith⟩, by linarith⟩
  have harg : ∀ r : ℝ, G (s0 + (1 - s0) * r) = c.run (b + (1 - b) * r) := fun r => by
    show c.run (a + (1 - a) * (s0 + (1 - s0) * r)) = _
    congr 1
    linear_combination (1 - r) * hs0b
  rcases (hφ.maps hs0).2.eq_or_lt with h1 | h1
  · refine IGBlueprint.Lib.N62_7Fin.ofFun_congr (hTc.comp (by fun_prop)).continuousOn fun r hr => ?_
    have h2 : φ (s0 + (1 - s0) * r) = 1 := le_antisymm (hφ.maps (hm r hr).1).2
      (h1.symm.le.trans (hφ.mono hs0 (hm r hr).1 (hm r hr).2))
    rw [← harg r, ← hrun _ (hm r hr).1, h2, h1]
    simp
  have hD : 0 < 1 - φ s0 := by linarith
  have hmulc : ContinuousOn (fun r => φ (s0 + (1 - s0) * r)) (Icc 0 1) :=
    hφ.toClk.cont.comp (by fun_prop) fun r hr => (hm r hr).1
  refine IGBlueprint.Lib.N62_7Fin.ofFun_reparam (g := fun r => T.run (φ s0 + (1 - φ s0) * r))
    (φ := fun r => (φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0))
    (hTc.comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ fun r hr => ?_
  · intro r hr r' hr' hrr
    refine div_le_div_of_nonneg_right (sub_le_sub_right (hφ.mono (hm r hr).1 (hm r' hr').1 ?_) _) hD.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrr (by linarith [hs0.2]))
  · intro r hr
    refine ⟨div_nonneg (sub_nonneg.2 (hφ.mono hs0 (hm r hr).1 (hm r hr).2)) hD.le, (div_le_one hD).2 ?_⟩
    exact sub_le_sub_right (hφ.maps (hm r hr).1).2 _
  · intro v hv
    have hv' : φ s0 + (1 - φ s0) * v ∈ Icc (φ (s0 + (1 - s0) * 0)) (φ (s0 + (1 - s0) * 1)) := by
      rw [mul_zero, add_zero, mul_one, add_sub_cancel, hφ.toClk.one]
      have h2 : (1 - φ s0) * v ≤ 1 - φ s0 := mul_le_of_le_one_right hD.le hv.2
      exact ⟨le_add_of_nonneg_right (mul_nonneg hD.le hv.1), by linarith⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hmulc hv'
    refine ⟨r, hr, ?_⟩
    show (φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0) = v
    rw [show φ (s0 + (1 - s0) * r) = φ s0 + (1 - φ s0) * v from e, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hD.ne']
  · show T.run (φ s0 + (1 - φ s0) * ((φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0))) =
      c.run (b + (1 - b) * r)
    rw [mul_div_cancel₀ _ hD.ne', add_sub_cancel, hrun _ (hm r hr).1, harg]

/-- **Named fact 6** (geometry): the second path after the access time at depth `n` determines it after the access time at
every smaller depth. -/
theorem deeper_tail (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, y.1 = x.1 →
      stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x → ∀ k ≤ n,
        stubOuter (u - (k : ℝ)) y = stubOuter (u - (k : ℝ)) x := by
  refine ⟨{x | ∀ k ≤ n,
      (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (k : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (k : ℝ)))) ∧
      accessTime (u - (k : ℝ)) x < 1 ∧
      x.2.firstTime {x.2.run (accessTime (u - (k : ℝ)) x)} = accessTime (u - (k : ℝ)) x ∧
      (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace ∧
      (orderedPrefix x.1 (u - (n : ℝ))).trace ⊆ (orderedPrefix x.1 (u - (k : ℝ))).trace},
    access_facts p P hp hP u hu n, ?_⟩
  intro x hx y hy h1 hst k hk
  have h2 : y.2.part (accessTime (u - (n : ℝ)) y) 1 = x.2.part (accessTime (u - (n : ℝ)) x) 1 :=
    congrArg Prod.snd hst
  have hV : interior (stubHull (orderedPrefix x.1 (u - (n : ℝ)))) ⊆
      interior (stubHull (orderedPrefix x.1 (u - (k : ℝ)))) :=
    interior_mono (compl_subset_compl.2 (connectedComponentIn_mono pole
      (compl_subset_compl.2 (hx k hk).2.2.2.2)))
  have han : accessTime (u - (n : ℝ)) y =
      sSup {t | t ∈ unitInterval ∧ y.2.run t ∈ interior (stubHull (orderedPrefix x.1 (u - (n : ℝ))))} := by
    rw [← h1]; rfl
  have hky : accessTime (u - (k : ℝ)) y =
      sSup {t | t ∈ unitInterval ∧ y.2.run t ∈ interior (stubHull (orderedPrefix x.1 (u - (k : ℝ))))} := by
    rw [← h1]; rfl
  have ty := tail_last y.2 _ _ hV _ han (hy n le_rfl).2.1
  have tx := tail_last x.2 _ _ hV (accessTime (u - (n : ℝ)) x) rfl (hx n le_rfl).2.1
  refine Prod.ext (show orderedPrefix y.1 _ = orderedPrefix x.1 _ by rw [h1]) ?_
  show y.2.part (accessTime (u - (k : ℝ)) y) 1 = x.2.part (accessTime (u - (k : ℝ)) x) 1
  rw [hky, ty, h2]
  exact tx.symm

/-- Up to the first hit of a closed set, the piece after `a` is the tail after `a` up to its first hit of the set. -/
theorem through_tail (c : Curve) (F : Set Sph) (hF : IsClosed F) (a : ℝ) (ha : 0 ≤ a) (h : a ≤ c.firstTime F) :
    c.part a (c.firstTime F) = (c.part a 1).through F := by
  set q := c.firstTime F with hq
  have hbdd (d : Curve) : BddBelow (insert (1 : ℝ) {t | t ∈ unitInterval ∧ d.run t ∈ F}) :=
    ⟨0, by
      rintro t (rfl | ⟨ht, -⟩)
      exacts [zero_le_one, ht.1]⟩
  have hq1 : q ≤ 1 := csInf_le (hbdd c) (mem_insert _ _)
  have hqm : q ∈ insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ F} := by
    have hcl : IsClosed (insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ F}) := by
      rw [insert_eq]
      exact isClosed_singleton.union
        (isClosed_Icc.inter (hF.preimage (IGBlueprint.Lib.N17_2Window.continuous_run c)))
    exact hcl.csInf_mem (insert_nonempty _ _) (hbdd c)
  set G : ℝ → Sph := fun s => c.run (a + (1 - a) * s) with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  set T : Curve := c.part a 1 with hT
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
  set τ := T.firstTime F with hτ
  change Curve.ofFun (fun s => c.run (a + (q - a) * s)) = Curve.ofFun (fun s => T.run (0 + (τ - 0) * s))
  have hTc : Continuous T.run := IGBlueprint.Lib.N17_2Window.continuous_run T
  rcases (h.trans hq1).eq_or_lt with ha1 | ha1
  · have hqa : q = 1 := le_antisymm hq1 (ha1 ▸ h)
    have hconst : ∀ t ∈ Icc (0 : ℝ) 1, T.run t = c.run 1 := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [hrun u hu]
      simp [hG, ha1]
    have hτm : τ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le (hbdd T) (mem_insert _ _)⟩
      rintro t (rfl | ⟨ht, -⟩)
      exacts [zero_le_one, ht.1]
    refine IGBlueprint.Lib.N62_7Fin.ofFun_congr (hTc.comp (by fun_prop)).continuousOn fun r hr => ?_
    have hm : 0 + (τ - 0) * r ∈ Icc (0 : ℝ) 1 := by
      rw [zero_add, sub_zero]
      exact unitInterval.mul_mem hτm hr
    rw [hconst _ hm, hqa, ha1]
    simp
  have hd : 0 < 1 - a := by linarith
  set s0 := (q - a) / (1 - a) with hs0d
  have hs0 : s0 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hs0q : (1 - a) * s0 = q - a := by rw [hs0d]; field_simp
  have hτφ : τ = φ s0 := by
    refine le_antisymm ?_ (le_csInf (insert_nonempty _ _) ?_)
    · rcases hqm with h1 | ⟨-, hF'⟩
      · have : s0 = 1 := by rw [hs0d, h1, div_self hd.ne']
        rw [this, hφ.toClk.one]
        exact csInf_le (hbdd T) (mem_insert _ _)
      · refine csInf_le (hbdd T) (mem_insert_of_mem _ ⟨hφ.maps hs0, ?_⟩)
        rw [hrun s0 hs0]
        show c.run (a + (1 - a) * s0) ∈ F
        rw [hs0q, add_sub_cancel]
        exact hF'
    · rintro t (rfl | ⟨ht, hF'⟩)
      · exact (hφ.maps hs0).2
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [hrun u hu] at hF'
      have hm : a + (1 - a) * u ∈ unitInterval :=
        ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have h1 : q ≤ a + (1 - a) * u := csInf_le (hbdd c) (mem_insert_of_mem _ ⟨hm, hF'⟩)
      have h2 : s0 ≤ u := le_of_mul_le_mul_left (by rw [hs0q]; linarith) hd
      exact hφ.mono hs0 hu h2
  have hsm : ∀ r ∈ Icc (0 : ℝ) 1, s0 * r ∈ Icc (0 : ℝ) 1 := fun r hr => unitInterval.mul_mem hs0 hr
  have hsle : ∀ r ∈ Icc (0 : ℝ) 1, s0 * r ≤ s0 := fun r hr => mul_le_of_le_one_right hs0.1 hr.2
  have harg : ∀ r : ℝ, G (s0 * r) = c.run (a + (q - a) * r) := fun r => by
    show c.run (a + (1 - a) * (s0 * r)) = _
    rw [← mul_assoc, hs0q]
  have hτ0 : 0 ≤ τ := by rw [hτφ]; exact (hφ.maps hs0).1
  rcases hτ0.eq_or_lt with h0 | h0
  · refine IGBlueprint.Lib.N62_7Fin.ofFun_congr (hTc.comp (by fun_prop)).continuousOn fun r hr => ?_
    have h1 : φ (s0 * r) = 0 := by
      refine le_antisymm ?_ (hφ.maps (hsm r hr)).1
      have := hφ.mono (hsm r hr) hs0 (hsle r hr)
      rwa [← hτφ, ← h0] at this
    rw [← harg r, ← hrun _ (hsm r hr), h1, ← h0]
    simp
  have hmulc : ContinuousOn (fun r => φ (s0 * r)) (Icc 0 1) :=
    hφ.toClk.cont.comp (by fun_prop) hsm
  refine IGBlueprint.Lib.N62_7Fin.ofFun_reparam (g := fun s => T.run (0 + (τ - 0) * s))
    (φ := fun r => φ (s0 * r) / τ) (hTc.comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ fun r hr => ?_
  · intro r hr r' hr' hrr
    exact div_le_div_of_nonneg_right
      (hφ.mono (hsm r hr) (hsm r' hr') (mul_le_mul_of_nonneg_left hrr hs0.1)) h0.le
  · intro r hr
    refine ⟨div_nonneg (hφ.maps (hsm r hr)).1 h0.le, (div_le_one h0).2 ?_⟩
    rw [hτφ]
    exact hφ.mono (hsm r hr) hs0 (hsle r hr)
  · intro v hv
    have hv' : τ * v ∈ Icc (φ (s0 * 0)) (φ (s0 * 1)) := by
      rw [mul_zero, mul_one, hφ.toClk.zero, ← hτφ]
      exact ⟨mul_nonneg h0.le hv.1, mul_le_of_le_one_right h0.le hv.2⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hmulc hv'
    refine ⟨r, hr, ?_⟩
    show φ (s0 * r) / τ = v
    rw [show φ (s0 * r) = τ * v from e, mul_div_cancel_left₀ _ h0.ne']
  · show T.run (0 + (τ - 0) * (φ (s0 * r) / τ)) = c.run (a + (q - a) * r)
    rw [zero_add, sub_zero, mul_div_cancel₀ _ h0.ne', hrun _ (hsm r hr), harg]

theorem cross_carry (s : ℝ) (x y : DirectedPair) (o : OuterObservation) (I : AnnularCut) (B : DirectedPair)
    (h1 : y.1 = x.1) (ht : stubOuter s y = stubOuter s x) (hsub : stubHull (orderedPrefix x.1 s) ⊆ o.region)
    (houter : I.outer = o) (cx : x.2 ∈ properCurves) (cy : y.2 ∈ properCurves)
    (inx : ∀ t ∈ Icc (0 : ℝ) (accessTime s x), x.2.run t ∈ stubHull (orderedPrefix x.1 s))
    (iny : ∀ t ∈ Icc (0 : ℝ) (accessTime s y), y.2.run t ∈ stubHull (orderedPrefix x.1 s))
    (lx : accessTime s x < 1) (fy : y.2.firstTime {y.2.run (accessTime s y)} = accessTime s y)
    (mx : x.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime s x) (h : crossProp I x B) :
    crossProp I y B := by
  have nn (z : DirectedPair) : 0 ≤ accessTime s z := Real.sSup_nonneg fun t ht => ht.1.1
  have le1 (z : DirectedPair) : accessTime s z ≤ 1 := Real.sSup_le (fun t ht => ht.1.2) zero_le_one
  have T : y.2.part (accessTime s y) 1 = x.2.part (accessTime s x) 1 := congrArg Prod.snd ht
  have ab : x.2.run (accessTime s x) = y.2.run (accessTime s y) := by
    have := congrArg Curve.start T
    rw [IGBlueprint.Lib.N31_6.start_part, IGBlueprint.Lib.N31_6.start_part] at this
    exact this.symm
  have hM : x.2.run (accessTime s x) = I.logPoint (I.force * Complex.I) := by
    by_cases h0 : I.logPoint (I.force * Complex.I) ∈ x.2.trace
    · rw [← mx]
      exact (IGBlueprint.Lib.N17_2Step.firstTime_spec h0).2
    · exfalso
      have h2 : {t | t ∈ unitInterval ∧ x.2.run t ∈ ({I.logPoint (I.force * Complex.I)} : Set Sph)} = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht => h0 ⟨t, ht.1, ?_⟩
        exact ht.2
      have h3 : x.2.firstTime {I.logPoint (I.force * Complex.I)} = 1 := by
        unfold Curve.firstTime
        rw [h2]
        simp
      rw [h3] at mx
      exact lx.ne' mx
  have my : y.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime s y := by
    rw [← hM, ab]; exact fy
  have hopen : IsOpen o.region := by
    have hc (c : Curve) : IsClosed c.trace :=
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)).isClosed
    exact ((hc _).union (hc _)).isOpen_compl.connectedComponentIn
  have far (z : DirectedPair)
      (inz : ∀ t ∈ Icc (0 : ℝ) (accessTime s z), z.2.run t ∈ stubHull (orderedPrefix x.1 s)) :
      accessTime s z ≤ z.2.firstTime (frontier o.region) := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro t (rfl | ⟨ht, hF⟩)
    · exact le1 z
    · by_contra hlt
      have hm := hsub (inz t ⟨ht.1, (not_le.1 hlt).le⟩)
      rw [hopen.frontier_eq] at hF
      exact hF.2 hm
  have piece : y.2.part (accessTime s y) (y.2.firstTime (frontier o.region))
      = x.2.part (accessTime s x) (x.2.firstTime (frontier o.region)) := by
    rw [through_tail y.2 _ isClosed_frontier _ (nn y) (far y iny),
      through_tail x.2 _ isClosed_frontier _ (nn x) (far x inx), T]
  have after (z : DirectedPair) (cz : z.2 ∈ properCurves)
      (hf : z.2.firstTime {z.2.run (accessTime s z)} = accessTime s z) :
      z.2.after (z.2.through {z.2.run (accessTime s z)}) = z.2.part (accessTime s z) 1 := by
    have hne : z.2.start ≠ z.2.finish := by
      rw [cz.1, cz.2.1]
      exact OnePoint.coe_ne_infty _
    unfold Curve.through
    rw [hf, IGBlueprint.Lib.StrongMarkov.after_part (IGBlueprint.Lib.N1_1.Lc_pos_of_ne hne) ⟨nn z, le1 z⟩]
  have fx : x.2.firstTime {x.2.run (accessTime s x)} = accessTime s x := by rw [hM]; exact mx
  obtain ⟨c1, c2, c3, c4, c5, c7, c8⟩ := h
  have c5' : B.2.map (I.logPoint ∘ value)
      = x.2.part (x.2.firstTime {I.logPoint (I.force * Complex.I)}) (x.2.firstTime (frontier I.outer.region)) := c5.1
  have hst : (B.2.map (I.logPoint ∘ value)).start = x.2.run (accessTime s x) := by
    rw [c5', IGBlueprint.Lib.N31_6.start_part, mx]
  refine ⟨c1, c2, c3, by rw [h1]; exact c4, ⟨?_, c5.2⟩, by rw [h1]; exact c7, c8.trans ?_⟩
  · show B.2.map (I.logPoint ∘ value)
      = y.2.part (y.2.firstTime {I.logPoint (I.force * Complex.I)}) (y.2.firstTime (frontier I.outer.region))
    rw [c5', mx, my, houter, piece]
  · show x.2.after (x.2.through {(B.2.map (I.logPoint ∘ value)).start})
      = y.2.after (y.2.through {(B.2.map (I.logPoint ∘ value)).start})
    rw [hst, after x cx fx]
    rw [ab, after y cy fy, T]

/-- The cuts, the crossings and the tips are carried over, from facts 4 to 7. -/
theorem cut_carries (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, y.1 = x.1 →
      stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x → ∀ k ≤ n,
        ((orderedPrefix x.1 (u - (k : ℝ))).finish ∈ x.2.trace ↔
          (orderedPrefix x.1 (u - (k : ℝ))).finish ∈ y.2.trace) ∧
        ∀ o : OuterObservation, stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region → ∀ I : AnnularCut,
          (cutProp o x (u - (k : ℝ)) I ↔ cutProp o y (u - (k : ℝ)) I) ∧
          (cutProp o x (u - (k : ℝ)) I → ∀ B, crossProp I x B ↔ crossProp I y B) := by
  obtain ⟨G, hG, H⟩ := deeper_tail p P hp hP u hu n
  have hm : ∀ᵐ x ∂P, ∀ k : ℕ, ∀ (o : OuterObservation) (I : AnnularCut),
      stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region → cutProp o x (u - (k : ℝ)) I →
      x.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime (u - (k : ℝ)) x :=
    ae_all_iff.2 fun k => mark_access p P hp hP u hu k
  refine ⟨{x | x ∈ G ∧ x.2 ∈ properCurves ∧
    (∀ k : ℕ, ∀ (o : OuterObservation) (I : AnnularCut),
      stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region → cutProp o x (u - (k : ℝ)) I →
      x.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime (u - (k : ℝ)) x) ∧
    ∀ k ≤ n,
      (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (k : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (k : ℝ)))) ∧
      accessTime (u - (k : ℝ)) x < 1 ∧
      x.2.firstTime {x.2.run (accessTime (u - (k : ℝ)) x)} = accessTime (u - (k : ℝ)) x ∧
      (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace}, ?_, ?_⟩
  · filter_upwards [hG, hP.2.1, hm, access_facts p P hp hP u hu n] with x h1 h2 h3 h4
    exact ⟨h1, h2.2, h3, fun k hk => ⟨(h4 k hk).1, (h4 k hk).2.1, (h4 k hk).2.2.1, (h4 k hk).2.2.2.1⟩⟩
  rintro x ⟨gx, cx, mx, fx⟩ y ⟨gy, cy, my, fy⟩ h1 hst k hk
  have tails := H x gx y gy h1 hst k hk
  refine ⟨iff_of_false (fx k hk).2.2.2 (by rw [← h1]; exact (fy k hk).2.2.2), fun o hsub I => ?_⟩
  have hsub' : stubHull (orderedPrefix y.1 (u - (k : ℝ))) ⊆ o.region := by rw [h1]; exact hsub
  have fwd (hc : cutProp o x (u - (k : ℝ)) I) (B : DirectedPair) (hB : crossProp I x B) : crossProp I y B :=
    cross_carry (u - (k : ℝ)) x y o I B h1 tails hsub hc.1 cx cy (fx k hk).1 (by rw [← h1]; exact (fy k hk).1)
      (fx k hk).2.1 (fy k hk).2.2.1 (mx k o I hsub hc) hB
  have bwd (hc : cutProp o y (u - (k : ℝ)) I) (B : DirectedPair) (hB : crossProp I y B) : crossProp I x B :=
    cross_carry (u - (k : ℝ)) y x o I B h1.symm tails.symm hsub' hc.1 cy cx (fy k hk).1
      (by rw [h1]; exact (fx k hk).1) (fy k hk).2.1 (fx k hk).2.2.1 (my k o I hsub' hc) hB
  have xy (hc : cutProp o x (u - (k : ℝ)) I) : cutProp o y (u - (k : ℝ)) I := by
    have hc0 := hc
    obtain ⟨c1, c2, c3, c4, c5, c6, B, hB⟩ := hc
    exact ⟨c1, by rw [h1]; exact c2, c3, c4, c5, c6, B, fwd hc0 B hB⟩
  have yx (hc : cutProp o y (u - (k : ℝ)) I) : cutProp o x (u - (k : ℝ)) I := by
    have hc0 := hc
    obtain ⟨c1, c2, c3, c4, c5, c6, B, hB⟩ := hc
    exact ⟨c1, by rw [← h1]; exact c2, c3, c4, c5, c6, B, bwd hc0 B hB⟩
  exact ⟨⟨xy, yx⟩, fun hc B => ⟨fwd hc B, bwd (xy hc) B⟩⟩

/-- A passage moved by `k` sheets and then by `i` sheets. -/
lemma lens_translate_translate (a : Passage) (k i : ℤ) :
    (a.translate k).translate i = a.translate (k + i) := by
  have : IGBlueprint.deck i ∘ (IGBlueprint.deck k ∘ a.pos) = IGBlueprint.deck (k + i) ∘ a.pos := by
    funext t; simp only [Function.comp_apply, IGBlueprint.deck]; push_cast; ring
  unfold Passage.translate
  simp only [this]

/-- The ordering of the lifts does not see a deck turn of both. -/
lemma lens_ordered_deck {a b : Passage} {A : DirectedPair} (h : orderedLifts a b A) (k : ℤ) :
    orderedLifts (a.translate k) (b.translate k) A := by
  refine ⟨IGBlueprint.Lib.N77_4First.StubStrip.lifts_translate h.1 k,
    IGBlueprint.Lib.N77_4First.StubStrip.lifts_translate h.2.1 k, fun i => ?_⟩
  have := h.2.2 (k + i)
  simpa only [lens_translate_translate, add_assoc] using this

/-- **The geometry under `lens_seen`** (lem:singlestub), for one pair of second paths. Two ordered pairs with the same
first path and the same outer part have the same lenses at every seed outside the filled stub. -/
theorem lens_same (s : ℝ) (e : Exp) (x y : DirectedPair) (hx : x.1 ∈ properCurves ∧ stubGeometry x.1)
    (ox : orderedLifts (liftA x) (liftB x) x) (oy : orderedLifts (liftA y) (liftB y) y)
    (ix : ∀ t ∈ Icc (0 : ℝ) (accessTime s x), x.2.run t ∈ stubHull (orderedPrefix x.1 s))
    (iy : ∀ t ∈ Icc (0 : ℝ) (accessTime s y), y.2.run t ∈ stubHull (orderedPrefix y.1 s))
    (lx : accessTime s x < 1) (ly : accessTime s y < 1)
    (fx : x.2.firstTime {x.2.run (accessTime s x)} = accessTime s x)
    (fy : y.2.firstTime {y.2.run (accessTime s y)} = accessTime s y)
    (tx : (orderedPrefix x.1 s).finish ∉ x.2.trace) (ty : (orderedPrefix y.1 s).finish ∉ y.2.trace)
    (h1 : y.1 = x.1) (st : stubOuter s y = stubOuter s x) (j : Bool)
    (hseed : pt (e.seed j) ∉ stubHull (orderedPrefix x.1 s)) (l : Lens) (hl : lensProp e x j l) :
    lensProp e y j l := by
  obtain ⟨⟨k, hl1⟩, hl2, hl3⟩ := hl
  have hA : liftA y = liftA x := by unfold liftA; rw [h1]
  have ox' : orderedLifts (liftA x) (liftB x) (x.1, x.2) := ox
  have oy' : orderedLifts (liftA x) (liftB y) (x.1, y.2) := by
    rw [← hA, ← h1]; exact oy
  have h0 : ∀ z : DirectedPair, 0 ≤ accessTime s z := fun _ => Real.sSup_nonneg fun t ht => ht.1.1
  have hsd : e.seed j ≠ 0 := fun h =>
    hseed (h ▸ W78.Same.zero_mem_hull hx.2 ox.1 s)
  have hz : pt (Complex.exp (e.logSeed j)) ∉ stubHull (orderedPrefix x.1 s) := by
    have : Complex.exp (e.logSeed j) = e.seed j := by
      have e1 : (((e.2.2.2.1 j : ℝ) : ℂ) * ((fullTurn : ℝ) : ℂ) * Complex.I) =
          (e.2.2.2.1 j : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp [fullTurn]; ring
      unfold Exp.logSeed
      rw [Complex.exp_add, Complex.exp_log hsd, e1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this]; exact hseed
  have key := W78.Same.same x.1 x.2 y.2 ((liftA x).translate k) ((liftB x).translate k)
    ((liftB y).translate k) s hx.2 (lens_ordered_deck ox' k) (lens_ordered_deck oy' k) _ _
    ⟨h0 x, lx⟩ ⟨h0 y, ly⟩ ix (h1 ▸ iy) (congrArg Prod.snd st).symm (e.logSeed j) hz l hl3
  refine ⟨⟨k, ?_⟩, hl2, hl3⟩
  rw [hA]
  split_ifs at hl1 ⊢
  · exact key.1 hl1
  · rw [← lens_translate_translate] at hl1 ⊢
    exact key.2 hl1

/-- **Named fact 2** (geometry): the lens of a seed which is outside the filled stub does not change when the second path
is drawn again with the same outer part. -/
theorem lens_seen (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ)
    (φ : DirectedPair → Curve × Curve) (hφ : Measurable φ) (hae : stubOuter (u - (n : ℝ)) =ᵐ[P] φ)
    (K : Kernel (Curve × Curve) Curve) [IsMarkovKernel K]
    (hK : Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2)) (e : Exp) :
    ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), ∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ))) →
      ∀ l, lensProp e x j l ↔ lensProp e (x.1, B) j l := by
  have : IsProbabilityMeasure P := hP.1
  have hQ : ∀ᵐ x ∂P, (orderedLifts (liftA x) (liftB x) x ∧
      (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (n : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) ∧
      accessTime (u - (n : ℝ)) x < 1 ∧
      x.2.firstTime {x.2.run (accessTime (u - (n : ℝ)) x)} = accessTime (u - (n : ℝ)) x ∧
      (orderedPrefix x.1 (u - (n : ℝ))).finish ∉ x.2.trace) ∧ stubOuter (u - (n : ℝ)) x = φ x := by
    have hae' : ∀ᵐ y ∂P, stubOuter (u - (n : ℝ)) y = φ y := hae
    filter_upwards [ordered_ae p P hp hP u hu, access_facts p P hp hP u hu n, hae'] with x h1 h2 h3
    have h := h2 n le_rfl
    exact ⟨⟨h1, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h3⟩
  filter_upwards [geometry_ae p P hp hP u hu, hQ, ae_redraw P φ hφ K hK _ hQ,
    redraw_same_outer P φ hφ K hK] with x g q R1 R2
  filter_upwards [R1, R2] with B r1 r2 j hseed l
  set y : DirectedPair := (x.1, B) with hy
  obtain ⟨⟨ox, ix, lx, fx, tx⟩, ex⟩ := q
  obtain ⟨⟨oy, iy, ly, fy, ty⟩, ey⟩ := r1
  have st : stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x := by rw [ey, r2, ex]
  exact ⟨lens_same (u - (n : ℝ)) e x y ⟨g.1, g.2.1⟩ ox oy ix iy lx ly fx fy tx ty rfl st j hseed l,
    lens_same (u - (n : ℝ)) e y x ⟨g.1, g.2.1⟩ oy ox iy ix ly lx fy fx ty tx rfl st.symm j hseed l⟩

/-- **lem:annobserver**, "no successful observation enters an enclosed disk of K": success at depth `n`, the cut and the
crossing do not change when the second path is drawn again with the same outer part. From `lens_seen`, `base_carries`
and `cut_carries`. -/
theorem trial_seen (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (D : ℝ) (n : ℕ)
    (φ : DirectedPair → Curve × Curve) (hφ : Measurable φ) (hae : stubOuter (u - (n : ℝ)) =ᵐ[P] φ)
    (K : Kernel (Curve × Curve) Curve) [IsMarkovKernel K]
    (hK : Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2)) (e : Exp) :
    ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), ∀ᵐ γ ∂auxPair p e x,
      (Win e δ u D n x γ ↔ Win e δ u D n (x.1, B) γ) ∧
      (Win e δ u D n x γ →
        theCut e δ (u - (n : ℝ)) x γ = theCut e δ (u - (n : ℝ)) (x.1, B) γ ∧
        theCross e δ (u - (n : ℝ)) x γ = theCross e δ (u - (n : ℝ)) (x.1, B) γ) := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨G1, hG1, H1⟩ := base_carries p P hp hP u hu δ D n e
  obtain ⟨G2, hG2, H2⟩ := cut_carries p P hp hP u hu n
  have hstub : ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), stubOuter (u - (n : ℝ)) (x.1, B) = stubOuter (u - (n : ℝ)) x := by
    have hae' : ∀ᵐ y ∂P, stubOuter (u - (n : ℝ)) y = φ y := hae
    filter_upwards [hae', ae_redraw P φ hφ K hK _ hae', redraw_same_outer P φ hφ K hK] with x h0 R1 R2
    filter_upwards [R1, R2] with B r1 r2
    rw [r1, r2, h0]
  filter_upwards [hG1, hG2, ae_redraw P φ hφ K hK _ hG1, ae_redraw P φ hφ K hK _ hG2, hstub,
    lens_seen p P hp hP u hu n φ hφ hae K hK e] with x g1 g2 r1 r2 st hl
  filter_upwards [r1, r2, st, hl] with B r1 r2 st hl
  set y : DirectedPair := (x.1, B) with hy
  by_cases hseed : ∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))
  swap
  · push Not at hseed
    obtain ⟨j, hj⟩ := hseed
    have no (z : DirectedPair) (hz : z.1 = x.1) (γ : Ray × Ray) : ¬ Win e δ u D n z γ := by
      rintro ⟨hb, hd, -⟩
      have hstart : (aux e z γ j).start = pt (e.seed j) := (hb.2.2.2.2.2.2.1 j).2.2.2.2.1
      have hreg : pt (e.seed j) ∈ (obs e δ z γ).region := by
        refine hd.1 ?_
        rw [hz]
        exact hj
      refine seed_off_region (obs e δ z γ) (pt (e.seed j)) ?_ hreg
      have hfin : (aux e z γ j).finish ∈ (pr z j).trace := (hb.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1
      have hline := seed_on_line e z γ j hstart hfin
      cases j
      · exact Or.inl hline
      · exact Or.inr hline
    exact Eventually.of_forall fun γ =>
      ⟨iff_of_false (no x rfl γ) (no y rfl γ), fun h => absurd h (no x rfl γ)⟩
  have hlens : ∀ j l, lensProp e x j l ↔ lensProp e y j l := fun j l => hl j (hseed j) l
  have hlaw (j : Bool) : auxLaw p e x j = auxLaw p e y j := by
    have hlp : lensProp e x j = lensProp e y j := funext fun l => propext (hlens j l)
    have hlo : lensOf e x j = lensOf e y j := by unfold lensOf; rw [hlp]
    have hcs : chartSeed e x j = chartSeed e y j := by unfold chartSeed; rw [hlo]
    have hfl : flowRayLaw p e x j = flowRayLaw p e y j := by unfold flowRayLaw; rw [hcs]
    unfold auxLaw
    rw [hfl, hlp]
  have hpair : auxPair p e y = auxPair p e x := by unfold auxPair; rw [hlaw false, hlaw true]
  have fwd := H1 x g1 y r1 rfl st hseed hlens
  have bwd := H1 y r1 x g1 rfl st.symm hseed (fun j l => (hlens j l).symm)
  rw [hpair] at bwd
  have cutEq (o : OuterObservation) (k : ℕ) (hk : k ≤ n)
      (hsub : stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region) :
      cut o y (u - (k : ℝ)) = cut o x (u - (k : ℝ)) := by
    have h : cutProp o y (u - (k : ℝ)) = cutProp o x (u - (k : ℝ)) :=
      funext fun I => propext (((H2 x g2 y r2 rfl st k hk).2 o hsub I).1).symm
    unfold cut
    rw [h]
  have deep (o : OuterObservation) (k : ℕ) (hk : k ≤ n) : DeepCut u D o x k ↔ DeepCut u D o y k := by
    unfold DeepCut CutGood
    refine and_congr_right fun hsub => ?_
    have h := H2 x g2 y r2 rfl st k hk
    rw [cutEq o k hk hsub]
    exact and_congr_left' (and_congr_right' (and_congr (not_congr h.1)
      (and_congr_left' (exists_congr fun I => (h.2 o hsub I).1))))
  filter_upwards [fwd, bwd] with γ f b
  have obsEq (z w : DirectedPair) (h : ∀ j, line e z γ j = line e w γ j) : obs e δ z γ = obs e δ w γ := by
    simp only [obs, h]
  have xy : Win e δ u D n x γ → Win e δ u D n y γ := by
    rintro ⟨hb, hd, hlev⟩
    obtain ⟨hb', hlines⟩ := f hb hd
    refine ⟨hb', ?_, ?_⟩
    · rw [obsEq y x hlines]; exact (deep _ n le_rfl).1 hd
    · rw [obsEq y x hlines]; exact hlev
  have yx : Win e δ u D n y γ → Win e δ u D n x γ := by
    rintro ⟨hb, hd, hlev⟩
    obtain ⟨hb', hlines⟩ := b hb hd
    refine ⟨hb', ?_, ?_⟩
    · rw [obsEq x y hlines]; exact (deep _ n le_rfl).2 hd
    · rw [obsEq x y hlines]; exact hlev
  refine ⟨⟨xy, yx⟩, fun hW => ?_⟩
  obtain ⟨hb, hd, -⟩ := hW
  obtain ⟨-, hlines⟩ := f hb hd
  have hc : theCut e δ (u - (n : ℝ)) y γ = theCut e δ (u - (n : ℝ)) x γ := by
    unfold theCut
    rw [obsEq y x hlines]
    exact cutEq _ n le_rfl hd.1
  have hI : cutProp (obs e δ x γ) x (u - (n : ℝ)) (theCut e δ (u - (n : ℝ)) x γ) :=
    Classical.epsilon_spec hd.2.1.2.2.1
  have hcr : crossProp (theCut e δ (u - (n : ℝ)) x γ) x = crossProp (theCut e δ (u - (n : ℝ)) x γ) y :=
    funext fun B => propext (((H2 x g2 y r2 rfl st n le_rfl).2 _ hd.1 _).2 hI B)
  refine ⟨hc.symm, ?_⟩
  unfold theCross
  rw [hc, hcr]

/-! #### The proof -/

/-- **Locality at one depth** (lem:annobserver), from the four named facts and `single_stub`. -/
theorem depth_local_of_good (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδm : ∀ e, Measurable (δ e)) (hδf : Measurable δ.field) (hg : GoodOn p P δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ (β : Kernel (Curve × Curve × Curve) (AnnularCut × Curve × Curve)) (ψ : AnnularCut × Curve → Curve × Curve),
      Measurable ψ ∧
      (∀ (A : Set DirectedPair) (C : Set (AnnularCut × Curve × Curve)), MeasurableSet A → MeasurableSet C →
        S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = u - (n : ℝ)) ∧
            ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
          = ∫⁻ x in A, β (x.1, stubOuter (u - (n : ℝ)) x) C ∂P) ∧
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → (S.trial δ u D ω).data.time = u - (n : ℝ) →
        stubOuter (u - (n : ℝ)) (S.X ω) = ψ ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.2) := by
  classical
  have : IsProbabilityMeasure P := hP.1
  have : Nonempty Curve := ⟨Curve.const (pt 0)⟩
  set s : ℝ := u - (n : ℝ) with hs
  -- the outer part and the law of the second path given it
  have hm := stubOuter_aemeasurable p P hp hP u hu n
  set φ := hm.mk _ with hφd
  have hφ : Measurable φ := hm.measurable_mk
  have hae : stubOuter s =ᵐ[P] φ := hm.ae_eq_mk
  obtain ⟨K, hKm, hci⟩ := single_stub p P hp hP u hu n φ hφ hae
  have hG : Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2) := by
    refine ⟨(measurable_fst.prodMk hφ).aemeasurable, measurable_snd.aemeasurable,
      (K.measurable.comp measurable_snd).aemeasurable,
      Eventually.of_forall fun z => (inferInstance : IsProbabilityMeasure (K z.2)), fun E F hE hF => ?_⟩
    exact hci E F hE hF
  -- the sample, the rays and the trial as measurable maps
  set X : S.Ω → DirectedPair := S.hX.mk S.X with hXd
  have hXm : Measurable X := S.hX.measurable_mk
  have hXae : S.X =ᵐ[S.μ] X := S.hX.ae_eq_mk
  set Γ : S.Ω → Ray × Ray := S.hΓ.mk S.Γ with hΓd
  have hΓm : Measurable Γ := S.hΓ.measurable_mk
  have hΓae : S.Γ =ᵐ[S.μ] Γ := S.hΓ.ae_eq_mk
  have hT := trial_measurable p P J hp hP u hu hJ e S δ hδm hδf D
  set T : S.Ω → OuterTrial := hT.mk (S.trial δ u D) with hTd
  have hTm : Measurable T := hT.measurable_mk
  have htup : Measurable fun T : OuterTrial =>
      (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
  have hdata : Measurable fun x : OuterTrial => x.data := htup.snd.fst
  have hcross : Measurable fun x : OuterTrial => x.crossing := htup.snd.snd.snd.fst
  have htest : Measurable fun x : OuterTrial => x.test := htup.snd.snd.snd.snd.snd.snd
  have htime : Measurable fun I : AnnularCut => I.time := by
    have h : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) :=
      comap_measurable _
    exact h.snd.snd.fst
  have hXlaw : S.μ.map X = P := by rw [← Measure.map_congr hXae, S.law, hJ]
  -- codes
  set enc : Ray × Ray → RayStd × RayStd := fun γ => (encR γ.1, encR γ.2) with henc
  set dec : RayStd × RayStd → Ray × Ray := fun c => (decR c.1, decR c.2) with hdec
  have hencm : Measurable enc := (measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd)
  set Good2 : Ray × Ray → Prop := fun γ => (∀ n, γ.1 n ∈ Good) ∧ ∀ n, γ.2 n ∈ Good with hGood2
  have hde : ∀ γ, Good2 γ → dec (enc γ) = γ := fun γ hγ =>
    Prod.ext (decR_encR hγ.1) (decR_encR hγ.2)
  set F : DirectedPair → Ray × Ray → Bool × CutCode × DirectedPair := fun x γ =>
    if Win e δ u D n x γ then (true, encodeCut (theCut e δ s x γ), theCross e δ s x γ)
    else (false, default, default) with hF
  set k : S.Ω → Bool × CutCode × DirectedPair := fun ω =>
    if (T ω).test = true ∧ (T ω).data.time = s then (true, encodeCut (T ω).data, (T ω).crossing)
    else (false, default, default) with hk
  have hflagm : MeasurableSet {ω | (T ω).test = true ∧ (T ω).data.time = s} :=
    ((htest.comp hTm) (measurableSet_singleton true)).inter
      ((htime.comp (hdata.comp hTm)) (measurableSet_singleton s))
  have hkm : Measurable k :=
    Measurable.ite hflagm (measurable_const.prodMk ((measurable_encodeCut.comp (hdata.comp hTm)).prodMk
      (hcross.comp hTm))) measurable_const
  have hflag : ∀ ω, (k ω).1 = true ↔ (T ω).test = true ∧ (T ω).data.time = s := by
    intro ω
    simp only [hk]
    split_ifs with h <;> simp [h]
  -- the rays are good
  have haux : ∀ x j, IsProbabilityMeasure (auxLaw p e x j) := by
    intro x j
    unfold auxLaw
    split_ifs with h
    · exact h.2
    · infer_instance
  have hauxP : ∀ x, IsProbabilityMeasure (auxPair p e x) := by
    intro x
    have := haux x false
    have := haux x true
    unfold auxPair
    infer_instance
  have hgoodx : ∀ x, ∀ᵐ γ ∂auxPair p e x, Good2 γ := by
    intro x
    have := haux x false
    have := haux x true
    exact (Measure.quasiMeasurePreserving_fst.ae (aux_good p hp e x false)).and
      (Measure.quasiMeasurePreserving_snd.ae (aux_good p hp e x true))
  -- the law of the sample given the paths
  set κ : Kernel DirectedPair S.Ω := condDistrib id X S.μ with hκ
  have hκc : P ⊗ₘ κ = S.μ.map (fun ω => (X ω, ω)) := by
    rw [← hXlaw, hκ]
    exact compProd_map_condDistrib hXm.aemeasurable aemeasurable_id
  have hΓt : Measurable fun ω => enc (Γ ω) := hencm.comp hΓm
  set m : Kernel DirectedPair (RayStd × RayStd) := κ.map (fun ω => enc (Γ ω)) with hmd
  have : IsMarkovKernel m := Kernel.IsMarkovKernel.map _ hΓt
  have hmv (x : DirectedPair) (C : Set (RayStd × RayStd)) (hC : MeasurableSet C) :
      m x C = κ x ((fun ω => enc (Γ ω)) ⁻¹' C) := by rw [hmd, Kernel.map_apply' _ hΓt _ hC]
  have hjoin (B : Set DirectedPair) (E : Set S.Ω) (hB : MeasurableSet B) (hE : MeasurableSet E) :
      ∫⁻ x in B, κ x E ∂P = S.μ {ω | X ω ∈ B ∧ ω ∈ E} := by
    rw [← Measure.compProd_apply_prod hB hE, hκc,
      Measure.map_apply (show Measurable fun ω => (X ω, ω) from hXm.prodMk measurable_id)
        (hB.prod hE)]
    rfl
  have hmaux : ∀ᵐ x ∂P, (auxPair p e x).map enc = m x := by
    have hprob (x : DirectedPair) : IsProbabilityMeasure ((auxPair p e x).map enc) := by
      have := hauxP x
      exact (Measure.isProbabilityMeasure_map_iff hencm.aemeasurable).2 inferInstance
    refine ae_measure_eq_of_setLIntegral P _ hprob m fun C hC B hB => ?_
    simp only [Measure.map_apply hencm hC]
    have h1 := (S.auxiliaries B (enc ⁻¹' C) hB (hencm hC)).trans
      (congrArg (fun μ : Measure DirectedPair => ∫⁻ x in B, (auxPair p e x) (enc ⁻¹' C) ∂μ) hJ)
    change _ = ∫⁻ x in B, (auxPair p e x) (enc ⁻¹' C) ∂P at h1
    rw [← h1]
    have h2 : ∫⁻ x in B, m x C ∂P = ∫⁻ x in B, κ x ((fun ω => enc (Γ ω)) ⁻¹' C) ∂P :=
      lintegral_congr fun x => hmv x C hC
    rw [h2, hjoin B _ hB (hΓt hC)]
    refine measure_congr ?_
    filter_upwards [hXae, hΓae] with ω h1 h2
    show (S.X ω ∈ B ∧ S.Γ ω ∈ enc ⁻¹' C) = (X ω ∈ B ∧ enc (Γ ω) ∈ C)
    rw [h1, h2]
    rfl
  -- on the good samples `k` is the function `F` of the paths and the rays
  have hgoodμ : ∀ᵐ ω ∂S.μ, Good2 (Γ ω) := by
    have hg : ∀ n, MeasurableSet {γ : Ray | γ n ∈ Good} := fun n =>
      (measurable_pi_apply n) IGBlueprint.Lib.N22_1Fin.measurableSet_good
    have hGm : MeasurableSet {γ : Ray | ∀ n, γ n ∈ Good} := by
      rw [show {γ : Ray | ∀ n, γ n ∈ Good} = ⋂ n, {γ : Ray | γ n ∈ Good} by ext; simp]
      exact MeasurableSet.iInter hg
    have hG2 : MeasurableSet {γ : Ray × Ray | Good2 γ} := (measurable_fst hGm).inter (measurable_snd hGm)
    have h1 := S.auxiliaries univ {γ : Ray × Ray | Good2 γ}ᶜ MeasurableSet.univ hG2.compl
    have h2 : ∫⁻ x in univ, ((auxLaw p e x false).prod (auxLaw p e x true)) {γ : Ray × Ray | Good2 γ}ᶜ ∂J = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ae_iff.1 (hgoodx x))
    rw [h2] at h1
    have h3 : ∀ᵐ ω ∂S.μ, Good2 (S.Γ ω) := by
      refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h1)
      exact ⟨mem_univ _, hω⟩
    filter_upwards [h3, hΓae] with ω h3 h4
    rwa [← h4]
  have hkF : ∀ᵐ ω ∂S.μ, k ω = F (X ω) (Γ ω) := by
    filter_upwards [hXae, hΓae, hT.ae_eq_mk] with ω h1 h2 h3
    have htr : T ω = trialMap e δ u D (X ω) (Γ ω) (S.U ω) := by
      rw [← h1, ← h2]
      exact h3.symm
    set L : ℕ := cutLevel u D (obs e δ (X ω) (Γ ω)) with hL
    have hsp : Succeeds e δ u D (X ω) (Γ ω) →
        (T ω).data = theCut e δ (u - (L : ℝ)) (X ω) (Γ ω) ∧
        (T ω).crossing = theCross e δ (u - (L : ℝ)) (X ω) (Γ ω) ∧
        (T ω).data.time = u - (L : ℝ) := by
      intro hS
      have e1 : T ω = goodTrial e δ (cut (obs e δ (X ω) (Γ ω)) (X ω) (u - (L : ℝ))) (X ω) (Γ ω) (S.U ω) := by
        rw [htr, trialMap, dif_pos hS]
      have hc := hS.2.2.1.2.2.1
      have hc' := Classical.epsilon_spec hc
      refine ⟨by rw [e1]; rfl, by rw [e1]; rfl, ?_⟩
      rw [e1]
      exact hc'.2.2.1
    have htest' : (T ω).test = true ↔ Succeeds e δ u D (X ω) (Γ ω) := by
      rw [htr]; exact trial_test δ u D (X ω) (Γ ω) (S.U ω)
    have hiff : ((T ω).test = true ∧ (T ω).data.time = s) ↔ Win e δ u D n (X ω) (Γ ω) := by
      constructor
      · rintro ⟨ht, htm⟩
        have hS := htest'.1 ht
        have h3 := (hsp hS).2.2
        have hn : L = n := by
          rw [htm, hs] at h3
          exact_mod_cast (show (L : ℝ) = n by linarith)
        exact ⟨hS.1, hn ▸ hS.2, hn⟩
      · rintro ⟨hb, hd, hlev⟩
        have hS : Succeeds e δ u D (X ω) (Γ ω) := ⟨hb, by rw [← hL, show L = n from hlev]; exact hd⟩
        refine ⟨htest'.2 hS, ?_⟩
        rw [(hsp hS).2.2, show L = n from hlev]
    simp only [hk, hF]
    by_cases hW : Win e δ u D n (X ω) (Γ ω)
    · have ht := hiff.2 hW
      rw [if_pos ht, if_pos hW]
      have hS := htest'.1 ht.1
      have hn : L = n := hW.2.2
      obtain ⟨d1, d2, -⟩ := hsp hS
      rw [hn] at d1 d2
      rw [d1, d2]
    · rw [if_neg (fun h => hW (hiff.1 h)), if_neg hW]
  set N : Set S.Ω := {ω | Good2 (Γ ω) ∧ k ω = F (X ω) (Γ ω)} with hN
  have hNae : ∀ᵐ ω ∂S.μ, ω ∈ N := hgoodμ.and hkF
  obtain ⟨h, hhm, hhk, hhq⟩ := reader S.μ (fun ω => (X ω, enc (Γ ω))) k (hXm.prodMk hΓt) hkm id measurable_id
    Function.injective_id N hNae (by
      intro ω hω ω' hω' hff
      have h1 : X ω = X ω' := congrArg Prod.fst hff
      have h2 : enc (Γ ω) = enc (Γ ω') := congrArg Prod.snd hff
      have h3 : Γ ω = Γ ω' := by rw [← hde _ hω.1, ← hde _ hω'.1, h2]
      rw [hω.2, hω'.2, h1, h3])
  have hhF : ∀ᵐ z ∂S.μ.map (fun ω => (X ω, enc (Γ ω))), h z = F z.1 (dec z.2) :=
    hhq (fun z y => y = F z.1 (dec z.2)) fun ω hω => by
      show k ω = F (X ω) (dec (enc (Γ ω)))
      rw [hde _ hω.1]
      exact hω.2
  have hlawm : S.μ.map (fun ω => (X ω, enc (Γ ω))) = P ⊗ₘ m := by
    have : IsFiniteMeasure (S.μ.map (fun ω => (X ω, enc (Γ ω)))) := inferInstance
    refine Measure.ext_prod fun {B C} hB hC => ?_
    rw [Measure.compProd_apply_prod hB hC, Measure.map_apply (hXm.prodMk hΓt) (hB.prod hC),
      lintegral_congr fun x => hmv x C hC, hjoin B _ hB (hΓt hC)]
    rfl
  have G1 : ∀ᵐ x ∂P, ∀ᵐ c ∂m x, h (x, c) = F x (dec c) := by
    rw [hlawm] at hhF
    exact Measure.ae_ae_of_ae_compProd (μ := P) (κ := m) hhF
  have G2 : ∀ᵐ x ∂P, ∀ᵐ ω ∂κ x, k ω = h (x, enc (Γ ω)) := by
    have hset : MeasurableSet {z : DirectedPair × S.Ω | X z.2 = z.1 ∧ k z.2 = h (z.1, enc (Γ z.2))} :=
      (measurableSet_eq_fun (hXm.comp measurable_snd) measurable_fst).inter
        (measurableSet_eq_fun (hkm.comp measurable_snd)
          (hhm.comp (measurable_fst.prodMk (hΓt.comp measurable_snd))))
    have h1 : ∀ᵐ z ∂P ⊗ₘ κ, X z.2 = z.1 ∧ k z.2 = h (z.1, enc (Γ z.2)) := by
      rw [hκc]
      refine (ae_map_iff (hXm.prodMk measurable_id).aemeasurable hset).2 ?_
      filter_upwards [hhk] with ω hω
      exact ⟨rfl, hω.symm⟩
    filter_upwards [Measure.ae_ae_of_ae_compProd (μ := P) (κ := κ) h1] with x hx
    exact hx.mono fun _ h => h.2
  -- the kernel of the success at depth `n`
  have hflagk : MeasurableSet {ω | (k ω).1 = true} := hkm.fst (measurableSet_singleton true)
  set out : S.Ω → AnnularCut × Curve × Curve := fun ω => ((T ω).data, (T ω).crossing.1, (T ω).crossing.2) with hout
  have houtm : Measurable out := (hdata.comp hTm).prodMk ((hcross.comp hTm).fst.prodMk (hcross.comp hTm).snd)
  set g : Kernel DirectedPair (AnnularCut × Curve × Curve) := (κ.restrict hflagk).map out with hgd
  have hgv (x : DirectedPair) (C : Set (AnnularCut × Curve × Curve)) (hC : MeasurableSet C) :
      g x C = κ x (out ⁻¹' C ∩ {ω | (k ω).1 = true}) := by
    rw [hgd, Kernel.map_apply' _ houtm _ hC, Kernel.restrict_apply' _ _ _ (houtm hC)]
  -- the code determines the cut data and the crossing
  have hcomap : (inferInstance : MeasurableSpace (AnnularCut × Curve × Curve)) ≤
      MeasurableSpace.comap (fun c : AnnularCut × Curve × Curve => (encodeCut c.1, c.2)) inferInstance := by
    have h0 : (inferInstance : MeasurableSpace AnnularCut) ≤ MeasurableSpace.comap encodeCut inferInstance := by
      letI mc : MeasurableSpace AnnularCut := MeasurableSpace.comap encodeCut inferInstance
      have he : @Measurable AnnularCut CutCode mc _ encodeCut := comap_measurable _
      have hjumps : @Measurable AnnularCut Marks mc _ fun I => I.outer.jumps := by
        have hM : ∀ {Z : Type} [MeasurableSpace Z] (f : Z → Marks),
            Measurable (fun z (i : ℕ) => (f z)[i]?) → Measurable f := by
          intro Z _ f hf
          exact measurable_comap_iff.2 hf
        refine @hM AnnularCut mc _ (measurable_pi_iff.2 fun i => ?_)
        have hc : @Measurable AnnularCut ((ℝ × ℝ) × Bool) mc _ fun I => markCode I.outer.jumps i :=
          (measurable_pi_apply i).comp he.fst.snd.snd.fst
        have hd : Measurable fun c : (ℝ × ℝ) × Bool => if c.2 = true then some c.1 else none := by
          refine Measurable.ite (measurable_snd (measurableSet_singleton true)) ?_ measurable_const
          refine measurable_generateFrom fun t ht => ?_
          rcases ht with ht | ⟨A, hA, rfl⟩
          · rw [mem_singleton_iff.1 ht]
            have : (fun c : (ℝ × ℝ) × Bool => some c.1) ⁻¹' {none} = ∅ := by
              ext c; simp
            rw [this]; exact MeasurableSet.empty
          · have : (fun c : (ℝ × ℝ) × Bool => some c.1) ⁻¹' (some '' A) = Prod.fst ⁻¹' A := by
              ext c; simp
            rw [this]; exact measurable_fst hA
        have : (fun I : AnnularCut => I.outer.jumps[i]?)
            = (fun c : (ℝ × ℝ) × Bool => if c.2 = true then some c.1 else none) ∘
              fun I => markCode I.outer.jumps i := by
          have key : ∀ o : Option (ℝ × ℝ), o = if o.isSome = true then some (o.getD (0,0)) else none :=
            fun o => by cases o <;> simp
          funext I
          exact key _
        rw [this]
        exact hd.comp hc
      have houter : @Measurable AnnularCut OuterObservation mc _ fun I => I.outer := by
        refine measurable_comap_iff.2 ?_
        exact he.fst.fst.prodMk (he.fst.snd.fst.prodMk (hjumps.prodMk (he.fst.snd.snd.snd.fst.prodMk
          (he.fst.snd.snd.snd.snd.fst.prodMk he.fst.snd.snd.snd.snd.snd))))
      have hall : @Measurable AnnularCut _ mc _ fun I : AnnularCut =>
          (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) := houter.prodMk he.snd
      have hle := measurable_iff_comap_le.1 hall
      exact hle
    refine (sup_le ?_ ?_)
    · refine le_trans (MeasurableSpace.comap_mono h0) ?_
      rw [MeasurableSpace.comap_comp]
      have : (encodeCut ∘ Prod.fst : AnnularCut × Curve × Curve → CutCode)
          = Prod.fst ∘ fun c : AnnularCut × Curve × Curve => (encodeCut c.1, c.2) := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    · have : (Prod.snd : AnnularCut × Curve × Curve → Curve × Curve)
          = Prod.snd ∘ fun c : AnnularCut × Curve × Curve => (encodeCut c.1, c.2) := rfl
      conv_lhs => rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hcode (C : Set (AnnularCut × Curve × Curve)) (hC : MeasurableSet C) :
      ∃ C' : Set (CutCode × DirectedPair), MeasurableSet C' ∧
        out ⁻¹' C ∩ {ω | (k ω).1 = true} = k ⁻¹' ({true} ×ˢ C') := by
    obtain ⟨C', hC', hCC⟩ := hcomap C hC
    refine ⟨C', hC', ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Set.mem_prod, mem_singleton_iff]
    rw [and_comm]
    refine and_congr_right fun hf => ?_
    have hk' : (k ω).2 = (encodeCut (T ω).data, (T ω).crossing) := by
      simp only [hk]
      rw [if_pos ((hflag ω).1 hf)]
    rw [hk', ← hCC]
    rfl
  -- the kernel does not see the second path inside the stub
  have hgx : ∀ᵐ x ∂P, ∀ C' : Set (CutCode × DirectedPair), MeasurableSet C' →
      κ x (k ⁻¹' ({true} ×ˢ C')) = m x {c | h (x, c) ∈ ({true} : Set Bool) ×ˢ C'} := by
    filter_upwards [G2] with x hx C' hC'
    have hs' : MeasurableSet {c | h (x, c) ∈ ({true} : Set Bool) ×ˢ C'} :=
      (hhm.comp measurable_prodMk_left) ((measurableSet_singleton true).prod hC')
    rw [hmv x _ hs']
    refine measure_congr ?_
    filter_upwards [hx] with ω hω
    show (k ω ∈ ({true} : Set Bool) ×ˢ C') = (h (x, enc (Γ ω)) ∈ ({true} : Set Bool) ×ˢ C')
    rw [hω]
  have hsame : ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), ∀ C, MeasurableSet C → g (x.1, B) C = g x C := by
    have R1 := ae_redraw P φ hφ K hG _ hgx
    have R2 := ae_redraw P φ hφ K hG _ hmaux
    have R3 := ae_redraw P φ hφ K hG _ G1
    filter_upwards [hgx, hmaux, G1, R1, R2, R3, lens_seen p P hp hP u hu n φ hφ hae K hG e,
      trial_seen p P hp hP u hu δ D n φ hφ hae K hG e] with x x1 x2 x3 y1 y2 y3 hl ht
    filter_upwards [y1, y2, y3, hl, ht] with B y1 y2 y3 hl ht C hC
    obtain ⟨C', hC', hCk⟩ := hcode C hC
    rw [hgv _ _ hC, hgv _ _ hC, hCk, y1 C' hC', x1 C' hC']
    set E : Set (Bool × CutCode × DirectedPair) := {true} ×ˢ C' with hE
    set x' : DirectedPair := (x.1, B) with hx'
    by_cases hseed : ∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 s)
    · have hlaw (j : Bool) : auxLaw p e x j = auxLaw p e x' j := by
        have hlp : lensProp e x j = lensProp e x' j := funext fun l => propext (hl j (hseed j) l)
        have hlo : lensOf e x j = lensOf e x' j := by unfold lensOf; rw [hlp]
        have hcs : chartSeed e x j = chartSeed e x' j := by unfold chartSeed; rw [hlo]
        have hfl : flowRayLaw p e x j = flowRayLaw p e x' j := by unfold flowRayLaw; rw [hcs]
        unfold auxLaw
        rw [hfl, hlp]
      have hpair : auxPair p e x' = auxPair p e x := by unfold auxPair; rw [hlaw false, hlaw true]
      have hmm : m x' = m x := by rw [← x2, ← y2, hpair]
      have hhE : MeasurableSet {c | h (x, c) = h (x', c)} :=
        measurableSet_eq_fun (hhm.comp measurable_prodMk_left) (hhm.comp measurable_prodMk_left)
      have heq : ∀ᵐ c ∂m x, h (x, c) = h (x', c) := by
        rw [← x2]
        refine (ae_map_iff hencm.aemeasurable hhE).2 ?_
        have a1 : ∀ᵐ γ ∂auxPair p e x, h (x, enc γ) = F x (dec (enc γ)) := by
          rw [← x2] at x3
          exact ae_of_ae_map hencm.aemeasurable x3
        have a2 : ∀ᵐ γ ∂auxPair p e x, h (x', enc γ) = F x' (dec (enc γ)) := by
          rw [hmm, ← x2] at y3
          exact ae_of_ae_map hencm.aemeasurable y3
        filter_upwards [a1, a2, ht, hgoodx x] with γ a1 a2 ht hγ
        rw [a1, a2, hde γ hγ]
        simp only [hF]
        by_cases hW : Win e δ u D n x γ
        · rw [if_pos hW, if_pos (ht.1.1 hW)]
          obtain ⟨c1, c2⟩ := ht.2 hW
          rw [← hs] at c1 c2
          rw [c1, c2]
        · rw [if_neg hW, if_neg (fun h => hW (ht.1.2 h))]
      rw [hmm]
      refine measure_congr ?_
      filter_upwards [heq] with c hc
      show (h (x', c) ∈ E) = (h (x, c) ∈ E)
      rw [hc]
    · push Not at hseed
      obtain ⟨j, hj⟩ := hseed
      have no (y : DirectedPair) (hy : y.1 = x.1) (γ : Ray × Ray) : ¬ Win e δ u D n y γ := by
        rintro ⟨hb, hd, -⟩
        have hstart : (aux e y γ j).start = pt (e.seed j) := (hb.2.2.2.2.2.2.1 j).2.2.2.2.1
        have hreg : pt (e.seed j) ∈ (obs e δ y γ).region := by
          refine hd.1 ?_
          rw [hy]
          exact hj
        refine seed_off_region (obs e δ y γ) (pt (e.seed j)) ?_ hreg
        have hfin : (aux e y γ j).finish ∈ (pr y j).trace := (hb.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1
        have hl := seed_on_line e y γ j hstart hfin
        cases j
        · exact Or.inl hl
        · exact Or.inr hl
      have zero (y : DirectedPair) (hy : y.1 = x.1) (hsm : ∀ᵐ c ∂m y, h (y, c) = F y (dec c)) :
          m y {c | h (y, c) ∈ E} = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hsm] with c hc
        show h (y, c) ∉ E
        rw [hc]
        simp only [hF, if_neg (no y hy (dec c)), hE, Set.mem_prod, mem_singleton_iff, Bool.false_eq_true,
          false_and, not_false_eq_true]
      rw [zero x' rfl y3, zero x rfl x3]
  set β : Kernel (Curve × Curve × Curve) (AnnularCut × Curve × Curve) :=
    g ∘ₖ (Kernel.deterministic Prod.fst measurable_fst ×ₖ K.comap Prod.snd measurable_snd) with hβ
  have hβv (y : Curve × Curve × Curve) (C : Set (AnnularCut × Curve × Curve)) (hC : MeasurableSet C) :
      β y C = ∫⁻ B, g (y.1, B) C ∂K y.2 := by
    rw [hβ, Kernel.comp_apply' _ _ _ hC, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply,
      Measure.dirac_prod, lintegral_map (g.measurable_coe hC) measurable_prodMk_left]
  -- the outer part from the cut and the second crossing
  have hacc : ∀ᵐ ω ∂S.μ, stubOuter s (X ω) = φ (X ω) ∧
      ∀ (o : OuterObservation) (I : AnnularCut) (B : DirectedPair),
        stubHull (orderedPrefix (X ω).1 s) ⊆ o.region → cutProp o (X ω) s I → crossProp I (X ω) B →
        (stubOuter s (X ω)).2 = (X ω).2.after ((X ω).2.through {(B.2.map (I.logPoint ∘ value)).start}) := by
    have h1 := hae.and (access_piece p P hp hP u hu n)
    rw [← hXlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  set ν : Measure S.Ω := S.μ.restrict {ω | (T ω).test = true ∧ (T ω).data.time = s} with hν
  set N2 : Set S.Ω := {ω | stubOuter s (X ω) = φ (X ω) ∧ ∃ I : AnnularCut, ∃ B : DirectedPair,
    I = (T ω).data ∧ B = (T ω).crossing ∧ (stubOuter s (X ω)).1 = I.stub ∧
    (stubOuter s (X ω)).2 = (B.2.map (I.logPoint ∘ value)).join
      (I.outer.paths.2.between (B.2.map (I.logPoint ∘ value)).finish pole)} with hN2
  have hN2ae : ∀ᵐ ω ∂ν, ω ∈ N2 := by
    rw [hν, ae_restrict_iff' hflagm]
    filter_upwards [hacc, hkF] with ω h1 h2 hfl
    have hW : Win e δ u D n (X ω) (Γ ω) := by
      by_contra hW
      have hf1 := (hflag ω).2 hfl
      rw [h2] at hf1
      simp only [hF, if_neg hW, Bool.false_eq_true] at hf1
    have hc := Classical.epsilon_spec hW.2.1.2.1.2.2.1
    have hcr := Classical.epsilon_spec hc.2.2.2.2.2.2
    have hk2 : (true, encodeCut (T ω).data, (T ω).crossing)
        = (true, encodeCut (theCut e δ s (X ω) (Γ ω)), theCross e δ s (X ω) (Γ ω)) := by
      have := h2
      simp only [hk, hF, if_pos hfl, if_pos hW] at this
      exact this
    have hI : (T ω).data = theCut e δ s (X ω) (Γ ω) :=
      encodeCut_injective (congrArg (fun z : Bool × CutCode × DirectedPair => z.2.1) hk2)
    have hB : (T ω).crossing = theCross e δ s (X ω) (Γ ω) :=
      congrArg (fun z : Bool × CutCode × DirectedPair => z.2.2) hk2
    refine ⟨h1.1, _, _, hI.symm, hB.symm, hc.2.1.symm, ?_⟩
    refine (h1.2 _ _ _ hW.2.1.1 hc hcr).trans ?_
    have h4 := hcr.2.2.2.2.2.2
    have h5 : (theCut e δ s (X ω) (Γ ω)).outer = obs e δ (X ω) (Γ ω) := hc.1
    exact h4.symm
  obtain ⟨ψ₀, hψm, hψk, -⟩ := reader ν (fun ω => (encodeCut (T ω).data, (T ω).crossing.2)) (fun ω => φ (X ω))
    ((measurable_encodeCut.comp (hdata.comp hTm)).prodMk (hcross.comp hTm).snd) (hφ.comp hXm) id measurable_id
    Function.injective_id N2 hN2ae (by
      rintro ω ⟨h0, I, B, hI, hB, h1, h2⟩ ω' ⟨h0', I', B', hI', hB', h1', h2'⟩ hff
      have e1 : I = I' := by
        rw [hI, hI']
        exact encodeCut_injective (congrArg Prod.fst hff)
      have e2 : B.2 = B'.2 := by
        rw [hB, hB']
        exact (Prod.ext_iff.1 hff).2
      rw [← h0, ← h0']
      refine Prod.ext (by rw [h1, h1', e1]) ?_
      rw [h2, h2', e1, e2])
  set ψ : AnnularCut × Curve → Curve × Curve := fun z => ψ₀ (encodeCut z.1, z.2) with hψ
  have hψmm : Measurable ψ := by
    have h1 : Measurable fun I : AnnularCut => encodeCut I := measurable_encodeCut
    exact hψm.comp ((h1.comp measurable_fst).prodMk measurable_snd)
  refine ⟨β, ψ, hψmm, fun A C hA hC => ?_, ?_⟩
  · obtain ⟨C', hC', hCk⟩ := hcode C hC
    have hSk : MeasurableSet (k ⁻¹' ({true} ×ˢ C')) := hkm ((measurableSet_singleton true).prod hC')
    have h1 : S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = s) ∧
          ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
        = S.μ {ω | X ω ∈ A ∧ ω ∈ k ⁻¹' ({true} ×ˢ C')} := by
      refine measure_congr ?_
      filter_upwards [hXae, hT.ae_eq_mk] with ω h1 h2
      change S.trial δ u D ω = T ω at h2
      refine propext ?_
      show (((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = s) ∧
          ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A)
        ↔ (X ω ∈ A ∧ ω ∈ k ⁻¹' ({true} ×ˢ C'))
      rw [h1, h2, ← hCk, ← hflag]
      show ((k ω).1 = true ∧ out ω ∈ C ∧ X ω ∈ A) ↔ (X ω ∈ A ∧ out ω ∈ C ∧ (k ω).1 = true)
      tauto
    rw [h1, ← hjoin A _ hA hSk]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hsame, hae] with x hx hx'
    rw [hx', hβv _ _ hC]
    have h2 : ∀ᵐ B ∂K (φ x), g (x.1, B) C = g x C := hx.mono fun B hB => hB C hC
    rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one, hgv _ _ hC, hCk]
  · have h1 : ∀ᵐ ω ∂S.μ, (T ω).test = true ∧ (T ω).data.time = s → ψ₀ (encodeCut (T ω).data, (T ω).crossing.2)
        = φ (X ω) := by
      rw [hν, ae_restrict_iff' hflagm] at hψk
      exact hψk
    filter_upwards [h1, hacc, hXae, hT.ae_eq_mk] with ω h1 h2 h3 h4 ht htm
    change S.trial δ u D ω = T ω at h4
    rw [h4] at ht htm ⊢
    rw [h3, h2.1]
    exact (h1 ⟨ht, htm⟩).symm

/-- `depth_local_of_good` with `Observed`, as E5 calls it. -/
theorem depth_local (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ (β : Kernel (Curve × Curve × Curve) (AnnularCut × Curve × Curve)) (ψ : AnnularCut × Curve → Curve × Curve),
      Measurable ψ ∧
      (∀ (A : Set DirectedPair) (C : Set (AnnularCut × Curve × Curve)), MeasurableSet A → MeasurableSet C →
        S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = u - (n : ℝ)) ∧
            ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
          = ∫⁻ x in A, β (x.1, stubOuter (u - (n : ℝ)) x) C ∂P) ∧
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → (S.trial δ u D ω).data.time = u - (n : ℝ) →
        stubOuter (u - (n : ℝ)) (S.X ω) = ψ ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.2) :=
  depth_local_of_good p P J hp hP u hu hJ δ hδ.measurable hδ.field_measurable hδ.good e S D n

/-- **lem:singlestub and the locality of the trial at one depth** (IG.tex l.34576, l.35486). `φ x` is what of the pair is
seen from outside the filled stub `K` at time `u - n`: the retained segment and the second path from its access `O` on.
* The second path, given the first one and `φ`, has a law which depends on `φ` only: its chords inside `K` are
  independent with a law given by the retained segment (lem:singlestub, from the lenses of `OrderedResampling`).
* Success at depth `n` together with the cut and the two crossings does not see those chords (lem:annobserver: no
  successful observation enters an enclosed disk of `K`; a deeper failure sees the second path only after `O`).
* On success at depth `n`, `φ` is read from the cut and the second crossing (crossing, then the recorded tail). -/
theorem stub_split_of_good (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδm : ∀ e, Measurable (δ e)) (hδf : Measurable δ.field) (hg : GoodOn p P δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (φ : DirectedPair → Y) (ψ : AnnularCut × Curve → Y) (K : Kernel Y Curve)
      (β : Kernel (Curve × Y) (AnnularCut × Curve × Curve)),
      Measurable φ ∧ Measurable ψ ∧ IsMarkovKernel K ∧
      Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2) ∧
      (∀ (A : Set DirectedPair) (C : Set (AnnularCut × Curve × Curve)), MeasurableSet A → MeasurableSet C →
        S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = u - (n : ℝ)) ∧
            ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
          = ∫⁻ x in A, β (x.1, φ x) C ∂P) ∧
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → (S.trial δ u D ω).data.time = u - (n : ℝ) →
        φ (S.X ω) = ψ ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.2) := by
  have hm := stubOuter_aemeasurable p P hp hP u hu n
  set φ := hm.mk _ with hφd
  have hφ : Measurable φ := hm.measurable_mk
  have hae : stubOuter (u - (n : ℝ)) =ᵐ[P] φ := hm.ae_eq_mk
  obtain ⟨K, hK, hci⟩ := single_stub p P hp hP u hu n φ hφ hae
  obtain ⟨β, ψ, hψ, hloc, hext⟩ := depth_local_of_good p P J hp hP u hu hJ δ hδm hδf hg e S D n
  refine ⟨Curve × Curve, inferInstance, φ, ψ, K, β, hφ, hψ, hK, ?_, ?_, ?_⟩
  · refine ⟨(measurable_fst.prodMk hφ).aemeasurable, measurable_snd.aemeasurable,
      (K.measurable.comp measurable_snd).aemeasurable,
      Eventually.of_forall fun z => (inferInstance : IsProbabilityMeasure (K z.2)), fun E F hE hF => ?_⟩
    exact hci E F hE hF
  · intro A C hA hC
    refine (hloc A C hA hC).trans (lintegral_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [hae] with x hx
    rw [hx]
  · have hJP : ∀ᵐ x ∂S.μ.map S.X, stubOuter (u - (n : ℝ)) x = φ x := by
      rw [S.law, hJ]; exact hae
    filter_upwards [hext, ae_of_ae_map S.hX hJP] with ω h1 h2 ht htime
    rw [← h2]; exact h1 ht htime

/-- `stub_split_of_good` with `Observed`, as E5 calls it. -/
theorem stub_split (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (φ : DirectedPair → Y) (ψ : AnnularCut × Curve → Y) (K : Kernel Y Curve)
      (β : Kernel (Curve × Y) (AnnularCut × Curve × Curve)),
      Measurable φ ∧ Measurable ψ ∧ IsMarkovKernel K ∧
      Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2) ∧
      (∀ (A : Set DirectedPair) (C : Set (AnnularCut × Curve × Curve)), MeasurableSet A → MeasurableSet C →
        S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = u - (n : ℝ)) ∧
            ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
          = ∫⁻ x in A, β (x.1, φ x) C ∂P) ∧
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → (S.trial δ u D ω).data.time = u - (n : ℝ) →
        φ (S.X ω) = ψ ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.2) :=
  stub_split_of_good p P J hp hP u hu hJ δ hδ.measurable hδ.field_measurable hδ.good e S D n

#print axioms access_tip_free_of_geometry

end IGBlueprint.E3

#print axioms IGBlueprint.E3.depth_local
#print axioms IGBlueprint.E3.swap_iid
#print axioms IGBlueprint.E3.single_stub
#print axioms IGBlueprint.E3.stub_split
#print axioms IGBlueprint.E3.access_piece
#print axioms IGBlueprint.E3.trial_seen
#print axioms IGBlueprint.E3.cut_carries
#print axioms IGBlueprint.E3.through_tail
#print axioms IGBlueprint.E3.base_carries
#print axioms IGBlueprint.E3.tail_last
#print axioms IGBlueprint.E3.deeper_tail
#print axioms IGBlueprint.E3.cut_carries
#print axioms IGBlueprint.E3.access_facts
#print axioms IGBlueprint.E3.second_carries
#print axioms IGBlueprint.E3.first_tail
#print axioms IGBlueprint.E3.depth_local_of_good
#print axioms IGBlueprint.E3.stub_split_of_good
#print axioms IGBlueprint.E3.arrival_out

#print axioms IGBlueprint.E3.stubOuter_aemeasurable
#print axioms IGBlueprint.E3.ordered_ae
#print axioms IGBlueprint.E3.lens_same
