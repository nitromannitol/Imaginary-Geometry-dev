import IGBlueprint.Lib.N76_4BridgeLaw
import Mathlib.Probability.Distributions.Poisson.Basic

/-! Node 76.4, random point measures with independent Poisson counts: the counts on disjoint sets
fix the law, disjoint parts of the space carry independent measures, and the beads of a quantum
wedge are such a measure. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_4Poisson

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The law of a Poisson count of mean `r`, in `ℝ≥0∞`. -/
def countLaw (r : ℝ≥0∞) : Measure ℝ≥0∞ :=
  (poissonMeasure r.toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)

instance (r : ℝ≥0∞) : IsProbabilityMeasure (countLaw r) := by
  unfold countLaw
  infer_instance

/-- On disjoint sets of finite intensity the values of the random measure `μ` are independent
Poisson variables. -/
def PoissonCounts (P : Measure Ω) (μ : Ω → Measure α) (ν : Measure α) : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → Set α), (∀ i, MeasurableSet (A i)) →
    Pairwise (fun i k => Disjoint (A i) (A k)) → (∀ i, ν (A i) < ⊤) →
    P.map (fun ω i => μ ω (A i)) = Measure.pi (fun i => countLaw (ν (A i)))

theorem measurable_eval {μ : Ω → Measure α} (hμ : Measurable μ) {ι : Type} (A : ι → Set α)
    (hA : ∀ i, MeasurableSet (A i)) : Measurable fun ω i => μ ω (A i) :=
  measurable_pi_iff.2 fun i => (Measure.measurable_coe (hA i)).comp hμ

theorem measurable_restrict {S : Set α} (hS : MeasurableSet S) :
    Measurable fun m : Measure α => m.restrict S := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.restrict_apply hs]
  exact Measure.measurable_coe (hs.inter hS)

theorem PoissonCounts.map {P : Measure Ω} {μ : Ω → Measure α} {ν : Measure α}
    (h : PoissonCounts P μ ν) {φ : α → β} (hφ : Measurable φ) :
    PoissonCounts P (fun ω => (μ ω).map φ) (ν.map φ) := by
  intro ι _ A hA hd hfin
  have h1 := h ι (fun i => φ ⁻¹' A i) (fun i => (hA i).preimage hφ)
    (fun i k hik => (hd hik).preimage φ)
    (fun i => by rw [← Measure.map_apply hφ (hA i)]; exact hfin i)
  simp only [Measure.map_apply hφ (hA _)]
  exact h1

theorem PoissonCounts.restrict {P : Measure Ω} {μ : Ω → Measure α} {ν : Measure α}
    (h : PoissonCounts P μ ν) {S : Set α} (hS : MeasurableSet S) :
    PoissonCounts P (fun ω => (μ ω).restrict S) (ν.restrict S) := by
  intro ι _ A hA hd hfin
  simp only [Measure.restrict_apply (hA _)] at hfin ⊢
  exact h ι (fun i => A i ∩ S) (fun i => (hA i).inter hS)
    (fun i k hik => (hd hik).mono inter_subset_left inter_subset_left) hfin

/-- The counts fix the law of the random measure. -/
theorem law_unique {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {μ : Ω → Measure α} {μ' : Ω' → Measure α} (hμ : Measurable μ)
    (hμ' : Measurable μ') {ν : Measure α} [SigmaFinite ν] (h : PoissonCounts P μ ν)
    (h' : PoissonCounts P' μ' ν) : P.map μ = P'.map μ' := by
  have key := IGBlueprint.Lib.N76_4.measure_law_ext (R := P.map μ) (R' := P'.map μ')
    (X := id) measurable_id ?_
  · simpa using key
  intro I
  set s : I → Set α := fun i => i.1.1 with hsdef
  have hs : ∀ i, MeasurableSet (s i) := fun i => i.1.2
  change (P.map μ).map (fun m i => m (s i)) = (P'.map μ').map (fun m i => m (s i))
  set V : ℕ → Measure α → (I → ℝ≥0∞) := fun k m i => m (s i ∩ spanningSets ν k) with hV
  have hVm : ∀ k, Measurable (V k) := fun k =>
    measurable_eval measurable_id _ fun i => (hs i).inter (measurableSet_spanningSets ν k)
  have hfin : ∀ k, (P.map μ).map (V k) = (P'.map μ').map (V k) := by
    intro k
    set A : (I → Bool) → Set α := fun w =>
      spanningSets ν k ∩ ⋂ i, (if w i then s i else (s i)ᶜ) with hAdef
    have hA : ∀ w, MeasurableSet (A w) := fun w =>
      (measurableSet_spanningSets ν k).inter (MeasurableSet.iInter fun i => by
        split
        exacts [hs i, (hs i).compl])
    have hd : Pairwise (fun a b => Disjoint (A a) (A b)) := by
      intro a b hab
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
      refine Set.disjoint_left.2 fun x hx hy => hi ?_
      have h1 := mem_iInter.1 hx.2 i
      have h2 := mem_iInter.1 hy.2 i
      cases ha : a i <;> cases hb : b i <;> simp_all
    have hAfin : ∀ w, ν (A w) < ⊤ := fun w =>
      (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top ν k)
    set L : ((I → Bool) → ℝ≥0∞) → (I → ℝ≥0∞) := fun v i =>
      ∑ w ∈ Finset.univ.filter (fun w : I → Bool => w i = true), v w with hL
    have hLm : Measurable L := measurable_pi_iff.2 fun i =>
      Finset.measurable_sum _ fun w _ => measurable_pi_apply w
    have hVL : V k = L ∘ fun m w => m (A w) := by
      funext m i
      simp only [hV, hL, Function.comp_apply]
      rw [← measure_biUnion_finset (fun a _ b _ hab => hd hab) (fun w _ => hA w)]
      congr 1
      ext x
      simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      constructor
      · rintro ⟨hx, hxk⟩
        refine ⟨fun j => decide (x ∈ s j), decide_eq_true hx, hxk, mem_iInter.2 fun j => ?_⟩
        by_cases hj : x ∈ s j <;> simp [hj]
      · rintro ⟨w, hw, hxk, hx⟩
        have := mem_iInter.1 hx i
        rw [if_pos hw] at this
        exact ⟨this, hxk⟩
    have hAm : Measurable fun m : Measure α => fun w => m (A w) := measurable_eval measurable_id _ hA
    have e : ∀ (Q : Measure (Measure α)), Q.map (V k) = (Q.map fun m w => m (A w)).map L := by
      intro Q
      rw [hVL, Measure.map_map hLm hAm]
    rw [e, e, Measure.map_map hAm hμ, Measure.map_map hAm hμ']
    exact congrArg (fun Q => Q.map L)
      ((h _ A hA hd hAfin).trans (h' _ A hA hd hAfin).symm)
  have hptw : ∀ m : Measure α, Tendsto (fun k => V k m) atTop (𝓝 fun i => m (s i)) := by
    intro m
    refine tendsto_pi_nhds.2 fun i => ?_
    have hm : Monotone fun k => s i ∩ spanningSets ν k := fun a b hab =>
      inter_subset_inter_right _ (monotone_spanningSets ν hab)
    have h1 := tendsto_measure_iUnion_atTop (μ := m) hm
    rwa [← inter_iUnion, iUnion_spanningSets, inter_univ] at h1
  have hVinf : Measurable fun m : Measure α => fun i => m (s i) := measurable_eval measurable_id _ hs
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hint : ∀ (Q : Measure (Measure α)) [IsFiniteMeasure Q],
      Tendsto (fun k => ∫ v, g v ∂Q.map (V k)) atTop
        (𝓝 (∫ v, g v ∂Q.map (fun m i => m (s i)))) := by
    intro Q _
    have e : ∀ W : Measure α → (I → ℝ≥0∞), Measurable W →
        ∫ v, g v ∂Q.map W = ∫ m, g (W m) ∂Q := fun W hW =>
      integral_map hW.aemeasurable g.continuous.aestronglyMeasurable
    rw [e _ hVinf]
    simp only [e _ (hVm _)]
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun k => (g.continuous.measurable.comp (hVm _)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun m => g.norm_coe_le_norm _)
      (ae_of_all _ fun m => (g.continuous.tendsto _).comp (hptw m))
  refine tendsto_nhds_unique (hint (P.map μ)) ?_
  simp only [hfin]
  exact hint (P'.map μ')

theorem pi_conv {ι : Type} [Fintype ι] (f g : ι → Measure ℝ≥0∞)
    [∀ i, IsProbabilityMeasure (f i)] [∀ i, IsProbabilityMeasure (g i)] :
    (Measure.pi f) ∗ (Measure.pi g) = Measure.pi (fun i => f i ∗ g i) := by
  have e := (measurePreserving_arrowProdEquivProdArrow ℝ≥0∞ ℝ≥0∞ ι f g).map_eq
  unfold Measure.conv
  rw [← e, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  exact Measure.pi_map_pi (μ := fun i => (f i).prod (g i))
    (f := fun _ (p : ℝ≥0∞ × ℝ≥0∞) => p.1 + p.2) (fun i => by fun_prop)

/-- The parts of the random measure on two disjoint sets are independent. -/
theorem split {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Measure α} (hμ : Measurable μ)
    {ν : Measure α} [SigmaFinite ν] (h : PoissonCounts P μ ν) {S T : Set α}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T) :
    P.map (fun ω => ((μ ω).restrict S, (μ ω).restrict T)) =
      (P.map fun ω => (μ ω).restrict S).prod (P.map fun ω => (μ ω).restrict T) := by
  have hμS : Measurable fun ω => (μ ω).restrict S := (measurable_restrict hS).comp hμ
  have hμT : Measurable fun ω => (μ ω).restrict T := (measurable_restrict hT).comp hμ
  set M : Ω × Ω → Measure α := fun ω => (μ ω.1).restrict S + (μ ω.2).restrict T with hMdef
  have hMm : Measurable M := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [hMdef, Measure.add_apply]
    exact ((Measure.measurable_coe hs).comp (hμS.comp measurable_fst)).add
      ((Measure.measurable_coe hs).comp (hμT.comp measurable_snd))
  have hM : PoissonCounts (P.prod P) M (ν.restrict (S ∪ T)) := by
    intro ι _ A hA hpd hfin
    have e : ∀ i, ν.restrict (S ∪ T) (A i) = ν.restrict S (A i) + ν.restrict T (A i) := by
      intro i
      rw [Measure.restrict_union hd hT, Measure.add_apply]
    have hfS : ∀ i, ν.restrict S (A i) < ⊤ := fun i =>
      (ENNReal.add_lt_top.1 (e i ▸ hfin i)).1
    have hfT : ∀ i, ν.restrict T (A i) < ⊤ := fun i =>
      (ENNReal.add_lt_top.1 (e i ▸ hfin i)).2
    have hX := (h.restrict hS) ι A hA hpd hfS
    have hY := (h.restrict hT) ι A hA hpd hfT
    set X : Ω → (ι → ℝ≥0∞) := fun ω i => (μ ω).restrict S (A i) with hXdef
    set Y : Ω → (ι → ℝ≥0∞) := fun ω i => (μ ω).restrict T (A i) with hYdef
    have hXm : Measurable X := measurable_eval hμS A hA
    have hYm : Measurable Y := measurable_eval hμT A hA
    have e2 : (fun ω i => M ω (A i)) =
        (fun p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) => p.1 + p.2) ∘ Prod.map X Y := by
      funext ω i
      simp [hMdef, hXdef, hYdef]
    rw [e2, ← Measure.map_map (by fun_prop) (hXm.prodMap hYm),
      ← Measure.map_prod_map P P hXm hYm, hX, hY]
    change (Measure.pi fun i => countLaw (ν.restrict S (A i))) ∗
      (Measure.pi fun i => countLaw (ν.restrict T (A i))) = _
    rw [pi_conv]
    congr 1
    funext i
    rw [e i]
    unfold countLaw
    rw [map_cast_poissonMeasure_conv, ENNReal.toNNReal_add (hfS i).ne (hfT i).ne]
  have h1 : (P.prod P).map M = P.map (fun ω => (μ ω).restrict (S ∪ T)) :=
    law_unique hMm ((measurable_restrict (hS.union hT)).comp hμ) hM (h.restrict (hS.union hT))
  set R : Measure α → Measure α × Measure α := fun m => (m.restrict S, m.restrict T) with hR
  have hRm : Measurable R := (measurable_restrict hS).prodMk (measurable_restrict hT)
  have h2 := congrArg (fun Q => Q.map R) h1
  rw [Measure.map_map hRm hMm,
    Measure.map_map hRm (show Measurable fun ω => (μ ω).restrict (S ∪ T) from
      (measurable_restrict (hS.union hT)).comp hμ)] at h2
  have e1 : R ∘ M = Prod.map (fun ω => (μ ω).restrict S) (fun ω => (μ ω).restrict T) := by
    funext ω
    refine Prod.ext ?_ ?_
    · simp only [hR, hMdef, Function.comp_apply, Prod.map_fst]
      rw [Measure.restrict_add, Measure.restrict_restrict hS, inter_self,
        Measure.restrict_restrict hS, hd.inter_eq, Measure.restrict_empty, add_zero]
    · simp only [hR, hMdef, Function.comp_apply, Prod.map_snd]
      rw [Measure.restrict_add, Measure.restrict_restrict hT, Measure.restrict_restrict hT,
        inter_self, hd.symm.inter_eq, Measure.restrict_empty, zero_add]
  have e3 : (R ∘ fun ω => (μ ω).restrict (S ∪ T)) =
      fun ω => ((μ ω).restrict S, (μ ω).restrict T) := by
    funext ω
    simp only [hR, Function.comp_apply]
    rw [Measure.restrict_restrict hS, Measure.restrict_restrict hT,
      inter_eq_self_of_subset_left subset_union_left,
      inter_eq_self_of_subset_left subset_union_right]
  rw [e1, e3, ← Measure.map_prod_map P P hμS hμT] at h2
  exact h2.symm

/-- The beads of a sequence as a point measure in time and field. -/
def beadMeasure (D : BeadSequence) : Measure (ℝ × Fld quantumStrip) :=
  Measure.sum fun n => Measure.dirac ((D n).1, (D n).2.field)

theorem beadMeasure_apply (D : BeadSequence) {s : Set (ℝ × Fld quantumStrip)}
    (hs : MeasurableSet s) :
    beadMeasure D s = ∑' n, s.indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞)
      ((D n).1, (D n).2.field) := by
  rw [beadMeasure, Measure.sum_apply _ hs]
  exact tsum_congr fun n => Measure.dirac_apply' _ hs

theorem measurable_beadMeasure : Measurable beadMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [beadMeasure_apply _ hs]
  exact Measurable.tsum fun n =>
    (measurable_one.indicator hs).comp (IGBlueprint.Lib.N76_4.measurable_beadPoint n)

/-- The configuration before `t` is the bead measure on that time window. -/
theorem configuration_eq (t : ℝ) (D : BeadSequence) :
    bridgeConfiguration t D = (beadMeasure D).restrict (Ioo 0 t ×ˢ univ) := by
  refine Measure.ext fun s hs => ?_
  rw [IGBlueprint.Lib.N76_4.configuration_apply t D hs, Measure.restrict_apply hs,
    beadMeasure_apply D (hs.inter (measurableSet_Ioo.prod MeasurableSet.univ))]
  refine tsum_congr fun n => ?_
  by_cases h : (D n).1 ∈ Ioo 0 t
  · rw [if_pos h]
    by_cases hm : ((D n).1, (D n).2.field) ∈ s
    · rw [indicator_of_mem hm, indicator_of_mem (show ((D n).1, (D n).2.field) ∈ s ∩ Ioo 0 t ×ˢ univ from
        ⟨hm, h, mem_univ _⟩)]
    · rw [indicator_of_notMem hm, indicator_of_notMem fun h' => hm h'.1]
  · rw [if_neg h, indicator_of_notMem fun h' => h h'.2.1]

/-- The beads of a quantum wedge have independent Poisson counts, with intensity time times the
disk law. -/
theorem poisson_of_wedge (γ W : ℝ) (P : Measure BeadSequence) (hP : quantumWedge γ W P) :
    ∃ N : Measure (Fld quantumStrip), diskHeightLaw γ W N ∧
      PoissonCounts P beadMeasure ((volume.restrict (Ioi 0)).prod N) := by
  obtain ⟨hprob, N, hN, -, hpois⟩ := hP
  refine ⟨N, hN, ?_⟩
  intro ι _ A hA hd hfin
  set ν := (volume.restrict (Ioi (0 : ℝ))).prod N with hν
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he
  have h1 := hpois (Fintype.card ι) (fun k => A (e k)) (fun k => hA _)
    (fun i k hik => hd (e.injective.ne hik)) (fun k => hfin _)
  obtain ⟨hfinite, hindep, hlaw⟩ := h1
  set C : Fin (Fintype.card ι) → BeadSequence → ℕ := fun k D =>
    ({n | ((D n).1, (D n).2.field) ∈ A (e k)}).encard.toNat with hC
  have hcount : ∀ᵐ D ∂P, ∀ k, beadMeasure D (A (e k)) = (C k D : ℝ≥0∞) := by
    filter_upwards [hfinite] with D hD k
    have hDk := hD k
    rw [beadMeasure_apply D (hA _)]
    have h2 : (∑' n, (A (e k)).indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞)
        ((D n).1, (D n).2.field)) =
        Measure.count {n | ((D n).1, (D n).2.field) ∈ A (e k)} := by
      rw [← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_count]
      rfl
    rw [h2, Measure.count_apply_finite _ hDk, hC]
    simp only
    rw [← Set.ncard_def, Set.ncard_eq_toFinset_card _ hDk]
  have hCm : ∀ k, AEMeasurable (C k) P := fun k => (hlaw k).1
  have hcast : ∀ k, AEMeasurable (fun D => (C k D : ℝ≥0∞)) P := fun k =>
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp_aemeasurable (hCm k)
  have hind : iIndepFun (fun k D => (C k D : ℝ≥0∞)) P :=
    hindep.comp (fun _ => (Nat.cast : ℕ → ℝ≥0∞)) fun _ => measurable_of_countable _
  have hmap : P.map (fun D k => (C k D : ℝ≥0∞)) =
      Measure.pi fun k => countLaw (ν (A (e k))) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hcast).1 hind]
    congr 1
    funext k
    have h3 : (fun D => (C k D : ℝ≥0∞)) = (Nat.cast : ℕ → ℝ≥0∞) ∘ C k := rfl
    rw [h3, ← AEMeasurable.map_map_of_aemeasurable
      (measurable_of_countable _).aemeasurable (hCm k)]
    unfold countLaw
    rw [(hlaw k).2]
  have hpres := (measurePreserving_piCongrLeft (α := fun _ : ι => ℝ≥0∞)
    (fun i => countLaw (ν (A i))) e).map_eq
  rw [← hpres, ← hmap]
  have hae : (fun D i => beadMeasure D (A i)) =ᵐ[P]
      (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ≥0∞) e) ∘ fun D k => (C k D : ℝ≥0∞) := by
    filter_upwards [hcount] with D hD
    funext i
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [hD k]
    simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply]
  rw [Measure.map_congr hae, AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.measurable _).aemeasurable (aemeasurable_pi_iff.2 hcast)]

end IGBlueprint.Lib.N76_4Poisson
