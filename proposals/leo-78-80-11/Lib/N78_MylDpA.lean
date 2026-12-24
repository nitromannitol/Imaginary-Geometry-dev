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
import IGBlueprint.Lib.N78_MylInB
import IGBlueprint.Lib.N78_MxlTrn

/-!
# Node 78.1: the trial does not see the enclosed chords, part 1

Taken over from the other group: `proposals/w1-decorlaw-root/DepthLocalJ.lean` (team/w1, commit 2a13ed71, by w1), text and names unchanged.
-/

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

end IGBlueprint.E3
