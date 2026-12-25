import IGBlueprint.Lib.PrintedP16Statements
import IGBlueprint.Lib.PrintedP16CurveStop
import IGBlueprint.Lib.PrintedP16CurveEnd
import IGBlueprint.Lib.N25_7Fin

/-!
# Theorem 1.6 in the whole plane: the same boundary conditions far away

Given the curve up to `τ`, on the event that `τ` is finite, the conditional law of the field far
from the origin is close in total variation to its law. At the times `min τ m` this is node 25.7;
below `m` the information of the curve up to `τ` is that of the curve up to `min τ m`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_7Fin

open LQGMetric N22_1Fin N21_3 N21_3Fin

/-- Node 25.7 for every coupling with the prescribed Markov property and the law of the ray. -/
theorem n25_7_of_prescription (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJ : PlanePrescription p J) (hJf : J.map Prod.fst = p.rayLaw) (τ : PlaneRay → ℝ)
    (hs : RecordStop p.rayLaw PlaneRay.past τ) :
    Conditional J (fun x => x.1.record p.ρ (τ x.1)) Prod.snd
      (fun _ μ => Tendsto (fun R : ℝ =>
        tv (μ.map (fun h => h.part (remote R)))
          ((wpField p.r).map (fun h => h.part (remote R)))) atTop (𝓝 0)) := by
  have hP : IsProbabilityMeasure J := hJ.1
  have hr : 0 < p.r := r_pos hp
  have hτ : RecordStop (J.map Prod.fst) PlaneRay.past τ := by rw [hJf]; exact hs
  obtain ⟨M, n, hd⟩ := exists_stopData hJ hτ
  have hF : AEMeasurable (hist (p := p) τ) J := aem_hist hp hJ hτ
  obtain ⟨g, hg, hMg⟩ := factor_fld (G := M) fun φ => mean_aesm hd.green φ
  let N : PlanePair p → ℤ := fun x => nIdx p.r fun k => dif Prod.snd M (nearTest k) x
  let R : PlanePair p → PlaneField := fun x => dsh (x.2.rep, M x, -(p.r * (N x : ℝ)))
  have hN : AEMeasurable (fun x => ((N x : ℤ) : ℝ)) J :=
    (measurable_from_top.comp (measurable_nIdx p.r)).comp_aemeasurable
      (AEMeasurable.of_eval fun k =>
        aemeasurable_dif hr measurable_snd.aemeasurable hd.green (nearTest k))
  have hR : AEMeasurable R J := measurable_dsh.comp_aemeasurable
    (((N21_2.measurable_rep hr).comp measurable_snd).aemeasurable.prodMk
      (hd.green.1.prodMk (hN.const_mul p.r).neg))
  have hpit := ae_pit hp hJ τ
  have hCG : ∀ φ : TestC, CG J (readSigma J (hist τ)) (fun x => R x φ)
      fun x => greenCov (x.1.outside (τ x.1)) φ φ := fun φ => by
    have h := cg_index (F := hist τ) hr measurable_snd.aemeasurable hd.green hpit φ
    refine h.congr (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
    show _ = R x φ
    rw [show R x φ = _ from dsh_apply _ φ]
    show (x.2.rep φ - M x φ) - p.r * (N x : ℝ) * mass φ = _
    ring
  have hchar := cond_char hF hR hpit hCG
  -- the field is read from the record and from `R`
  have hΦ := measurable_comb p.r hg
  have hG : ∀ᵐ x ∂J, x.2 = comb p.r g (hist τ x, R x) := by
    filter_upwards [hMg] with x hx
    have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
    show x.2 = reduceField p.r (R x + g (hist τ x))
    rw [← hx]
    conv_lhs => rw [← N21_2Fin.reduce_rep hr x.2]
    refine N21_2Fin.reduce_eq_iff.2 ⟨-(N x), N21_2Fin.fld_ext fun φ => ?_⟩
    show R x φ + M x φ = _
    rw [N21_2Fin.shift_apply, show R x φ = _ from dsh_apply _ φ]
    show (x.2.rep φ - M x φ) + -(p.r * (N x : ℝ)) * mass φ + M x φ = _
    push_cast
    ring
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨hgiv, hKm⟩ := given_push (P := J) hF hR hΦ hG
  refine ⟨_, hgiv, ?_⟩
  have hW : IsProbabilityMeasure (wpField p.r) := (isWPField_wpField hr).1
  obtain ⟨T, hT, hTail⟩ := exists_tail_set hr (wpField p.r)
  have hfin : ∀ z, IsFiniteMeasure ((condDistrib R (hist τ) J z).map fun k => comb p.r g (z, k)) :=
    fun z => inferInstance
  have key : ∀ᵐ z ∂J.map (hist (p := p) τ),
      ((condDistrib R (hist τ) J z).map fun k => comb p.r g (z, k)) ∈ T := by
    refine (ae_map_iff hF (hKm hT)).2 ?_
    filter_upwards [hchar, hd.rep, hMg, hJ.2.2.1] with x h1 h2 h3 h4
    refine (hTail _ (hfin _)).2 ?_
    have hgen : x.1.generated := fun T => (h4.2 T).1
    have hK : IsClosed (x.1.trace (τ x.1)) := (isCompact_trace_of_admissible h4 _).isClosed
    have h5 := h2.2
    rw [h3] at h5
    exact tail_tendsto (κ := condDistrib R (hist τ) J (hist τ x)) (m := g (hist τ x))
      (N21_2Fin.rd hgen (τ x.1)) hK hr h1 h5
  exact key.mono fun z hz => (hTail _ (hfin z)).1 hz

end IGBlueprint.Lib.N25_7Fin

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N25_7Fin (n25_7_of_prescription exists_algebra remote_ne tv_le_of_algebra)

/-- A variation between two probabilities or zero measures is at most one. -/
theorem tv_le_one {X : Type} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : tv μ ν ≤ 1 :=
  IGBlueprint.Lib.N25_2.tv_le fun A _ => by
    have a : (μ A).toReal ≤ 1 := measureReal_le_one
    have b : (ν A).toReal ≤ 1 := measureReal_le_one
    have c : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
    have d : 0 ≤ (ν A).toReal := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> linarith

/-- The variation between the parts outside a disc is a measurable function of a kernel. -/
theorem measurable_tv_part {Ω : Type} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r) (R : ℝ)
    (κ : Kernel Ω (WPField r)) (W : Measure (WPField r)) [IsMarkovKernel κ] [IsFiniteMeasure W] :
    Measurable fun x => tv ((κ x).map fun h => h.part (remote R))
      (W.map fun h => h.part (remote R)) := by
  obtain ⟨C, hCc, hCa, hCg⟩ := exists_algebra hr (remote_ne R)
  have hpm : Measurable fun h : WPField r => h.part (remote R) :=
    IGBlueprint.Lib.N25_7Fin.measurable_part hr _
  have hCm : ∀ A ∈ C, MeasurableSet A := fun A hA => by
    have := measurableSet_generateFrom hA
    rwa [← hCg] at this
  have : Countable C := hCc.to_subtype
  have e : (fun x => tv ((κ x).map fun h => h.part (remote R))
        (W.map fun h => h.part (remote R))) =
      fun x => ⨆ A : C, |(((κ x).map fun h => h.part (remote R)) (A : Set _)).toReal -
        ((W.map fun h => h.part (remote R)) (A : Set _)).toReal| := by
    funext x
    have hb : BddAbove (range fun A : C =>
        |(((κ x).map fun h => h.part (remote R)) (A : Set _)).toReal -
          ((W.map fun h => h.part (remote R)) (A : Set _)).toReal|) :=
      ⟨_, forall_mem_range.2 fun A => IGBlueprint.Lib.N25_2.le_tv (hCm _ A.2)⟩
    refine le_antisymm (tv_le_of_algebra hCa hCg fun A hA => le_ciSup hb ⟨A, hA⟩) ?_
    exact Real.iSup_le (fun A => IGBlueprint.Lib.N25_2.le_tv (hCm _ A.2))
      IGBlueprint.Lib.N25_2.tv_nonneg
  rw [e]
  refine Measurable.iSup fun A => ?_
  have h1 : Measurable fun x => ((κ x).map fun h => h.part (remote R)) (A : Set _) := by
    simp only [Measure.map_apply hpm (hCm _ A.2)]
    exact κ.measurable_coe (hpm (hCm _ A.2))
  exact (h1.ennreal_toReal.sub_const _).abs

/-- A set squeezed between `A` and `A ∪ E` has almost the measure of `A`. -/
theorem abs_real_sub_le {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {A B E : Set α} (h1 : A ≤ᵐ[μ] B) (h2 : B ≤ᵐ[μ] (A ∪ E : Set α)) :
    |μ.real B - μ.real A| ≤ μ.real E := by
  have a : μ.real A ≤ μ.real B :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h1)
  have b : μ.real B ≤ μ.real (A ∪ E) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h2)
  have c := measureReal_union_le (μ := μ) A E
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The field outside the disc is read from its part in the exterior window. -/
theorem outerSigma_le_part (p : Seed) (hr : 0 < p.r) (R : ℝ) :
    outerSigma p R ≤
      MeasurableSpace.comap (fun x : PlanePair p => x.2.part (remote R)) inferInstance := by
  refine iSup_le fun φ => ?_
  obtain ⟨φ, hres, hsupp⟩ := φ
  have hin : tsupport (φ : ℂ → ℝ) ⊆ points (remote R) := by
    rw [IGBlueprint.Lib.N25_7Fin.points_remote]
    intro z hz
    have h := hsupp hz
    rwa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at h
  have : Fact (points (remote R)).Nonempty := ⟨remote_ne R⟩
  let φ' : Test (remote R) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hin⟩
  have hres' : resonant p.r φ' := hres
  have e : (fun x : PlanePair p => x.2.character φ) =
      (fun q : ModField (remote R) p.r => q.character φ') ∘
        fun x : PlanePair p => x.2.part (remote R) := by
    funext x
    change x.2.character φ = (reduceField p.r (restrictField (remote R) x.2.rep)).character φ'
    rw [IGBlueprint.Lib.N21_2Fin.character_reduce hr hres',
      IGBlueprint.Lib.N21_2Fin.restrict_eval le_top x.2.rep φ' φ rfl]
    rfl
  change MeasurableSpace.comap (fun x : PlanePair p => x.2.character φ) inferInstance ≤ _
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (IGBlueprint.Lib.N21_2Fin.measurable_character hr hres').comap_le

/-- Few of the finite values of a function are not below a large natural number. -/
theorem exists_nat_small {α : Type} [MeasurableSpace α] (J : Measure α) [IsFiniteMeasure J]
    (g : α → EReal) (hg : Measurable g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, J.real ({x | g x ≠ ⊤} \ {x | g x < ((m : ℝ) : EReal)}) ≤ δ := by
  set T : Set α := {x | g x ≠ ⊤} with hTdef
  set S : ℕ → Set α := fun m => {x | g x < ((m : ℝ) : EReal)} with hSdef
  have hT : MeasurableSet T := (hg (measurableSet_singleton ⊤)).compl
  have hS : ∀ m, MeasurableSet (S m) := fun m => measurableSet_lt hg measurable_const
  change ∃ m, J.real (T \ S m) ≤ δ
  have h := tendsto_measure_iInter_atTop (μ := J) (s := fun m => T \ S m)
    (fun m => (hT.diff (hS m)).nullMeasurableSet)
    (fun a b hab x hx => ⟨hx.1, fun h => hx.2 (lt_of_lt_of_le h
      (EReal.coe_le_coe_iff.2 (by exact_mod_cast hab)))⟩)
    ⟨0, measure_ne_top _ _⟩
  have e : (⋂ m, T \ S m) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rw [mem_iInter] at hx
    have key : ∀ y : EReal, y ≠ ⊤ → ∃ m : ℕ, y < ((m : ℝ) : EReal) := fun y => by
      induction y using EReal.rec with
      | bot => exact fun _ => ⟨0, EReal.bot_lt_coe _⟩
      | coe a =>
        intro _
        obtain ⟨m, hm⟩ := exists_nat_gt a
        exact ⟨m, EReal.coe_lt_coe_iff.2 hm⟩
      | top => exact fun h => (h rfl).elim
    obtain ⟨m, hm⟩ := key _ (hx 0).1
    exact (hx m).2 hm
  rw [e, measure_empty] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  exact (h'.eventually_le_const (by rw [ENNReal.toReal_zero]; exact hδ)).exists

/-- The events whose part in `S` is in `m₀`. -/
private def below {α : Type} (m₀ : MeasurableSpace α) (S : Set α) (hS : MeasurableSet[m₀] S) :
    MeasurableSpace α where
  MeasurableSet' t := MeasurableSet[m₀] (S ∩ t)
  measurableSet_empty := by
    rw [inter_empty]; exact @MeasurableSet.empty _ m₀
  measurableSet_compl t ht := by
    have e : S ∩ tᶜ = S ∩ (S ∩ t)ᶜ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff]
      tauto
    rw [e]
    exact hS.inter ht.compl
  measurableSet_iUnion f hf := by
    rw [inter_iUnion]
    exact MeasurableSet.iUnion hf

/-- Where the time is below `m`, an event of the record at `min τ n` is one of the record at
`min τ m`. -/
theorem record_below (p : Seed) (J : Measure (PlanePair p)) (τ : PlaneRay → EReal)
    (S : Set (PlanePair p)) (hS0 : MeasurableSet S) (m n : ℕ) (hn : m ≤ n)
    (hSτ : ∀ᵐ x ∂J, (x ∈ S ↔ τ x.1 < ((m : ℝ) : EReal))) (hbJ : ∀ᵐ x ∂J, τ x.1 ≠ ⊥)
    (t : Set (PlanePair p))
    (ht : MeasurableSet[readSigma J (fun x => x.1.record p.ρ (stopAt τ n x.1))] t) :
    MeasurableSet[readSigma J (fun x => x.1.record p.ρ (stopAt τ m x.1))] (S ∩ t) := by
  have hstopm : ∀ x : PlanePair p, τ x.1 < ((m : ℝ) : EReal) →
      stopAt τ n x.1 = stopAt τ m x.1 := fun x hx => by
    have hmn : ((m : ℝ) : EReal) ≤ ((n : ℝ) : EReal) := by exact_mod_cast hn
    unfold stopAt
    rw [min_eq_left (hx.le.trans hmn), min_eq_left hx.le]
  have h := IGBlueprint.Lib.N42_1Fin.mem_readSigma.1 ht
  obtain ⟨ht0, U, hUobs, hU⟩ := h
  obtain ⟨B, hB, hBU⟩ := hUobs
  have hW' : MeasurableSet {w : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord | w.1 < (m : ℝ)} :=
    measurableSet_lt measurable_fst measurable_const
  refine IGBlueprint.Lib.N42_1Fin.mem_readSigma.2 ⟨hS0.inter ht0,
    (fun x : PlanePair p => x.1.record p.ρ (stopAt τ m x.1)) ⁻¹'
      ({w | w.1 < (m : ℝ)} ∩ B), ⟨_, hW'.inter hB, rfl⟩, ?_⟩
  filter_upwards [hU, hSτ, hbJ] with x h1 h2 h3
  have hS1 : x ∈ S ↔ stopAt τ m x.1 < (m : ℝ) := by
    rw [h2, ← EReal.coe_lt_coe_iff, coe_stopAt h3, min_lt_iff, lt_self_iff_false, or_false]
  have key : x ∈ S → (x ∈ t ↔ x.1.record p.ρ (stopAt τ m x.1) ∈ B) := fun hx => by
    rw [h1, ← hBU, mem_preimage, hstopm x (h2.1 hx)]
  exact ⟨fun hx => ⟨hS1.1 hx.1, (key hx.1).1 hx.2⟩,
    fun hx => ⟨hS1.2 hx.1, (key (hS1.2 hx.1)).2 hx.2⟩⟩

/-- Where the time is below `m`, the information of the curve up to `τ` is that of the curve up
to `min τ m`. -/
theorem curveSigma_below (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJf : J.map Prod.fst = p.rayLaw) (τ : PlaneRay → EReal) (hτ : AEMeasurable τ p.rayLaw)
    (hbot : ∀ᵐ e ∂p.rayLaw, τ e ≠ ⊥) (m : ℕ) :
    ∀ E, MeasurableSet[curveSigma p J τ] E →
      MeasurableSet[readSigma J (fun x => x.1.record p.ρ (stopAt τ m x.1))]
        ({x : PlanePair p | hτ.mk τ x.1 < ((m : ℝ) : EReal)} ∩ E) := by
  intro E hE
  have hbJ : ∀ᵐ x ∂J, τ x.1 ≠ ⊥ := by
    have h := hbot
    rw [← hJf] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hτJ : ∀ᵐ x ∂J, τ x.1 = hτ.mk τ x.1 := by
    have h : ∀ᵐ e ∂J.map Prod.fst, τ e = hτ.mk τ e := by
      rw [hJf]; exact hτ.ae_eq_mk
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hS0 : MeasurableSet {x : PlanePair p | hτ.mk τ x.1 < ((m : ℝ) : EReal)} :=
    measurableSet_lt (hτ.measurable_mk.comp measurable_fst) measurable_const
  have hSτ : ∀ᵐ x ∂J, (x ∈ {x : PlanePair p | hτ.mk τ x.1 < ((m : ℝ) : EReal)} ↔
      τ x.1 < ((m : ℝ) : EReal)) :=
    hτJ.mono fun x hx => by
      change hτ.mk τ x.1 < _ ↔ _
      rw [← hx]
  have hSm : MeasurableSet[readSigma J (fun x => x.1.record p.ρ (stopAt τ m x.1))]
      {x : PlanePair p | hτ.mk τ x.1 < ((m : ℝ) : EReal)} := by
    refine IGBlueprint.Lib.N42_1Fin.mem_readSigma.2 ⟨hS0,
      (fun x : PlanePair p => x.1.record p.ρ (stopAt τ m x.1)) ⁻¹' {w | w.1 < (m : ℝ)},
      ⟨_, measurableSet_lt measurable_fst measurable_const, rfl⟩, ?_⟩
    filter_upwards [hSτ, hbJ] with x h1 h2
    refine h1.trans ?_
    change _ ↔ stopAt τ m x.1 < (m : ℝ)
    rw [← EReal.coe_lt_coe_iff, coe_stopAt h2, min_lt_iff, lt_self_iff_false, or_false]
  have hle : curveSigma p J τ ≤ below _ _ hSm := by
    unfold curveSigma
    refine iSup_le fun n => ?_
    rw [readSigma_curve_record p hp J hJf (aemeasurable_stopAt hτ n)]
    intro t ht
    rcases le_total n m with hn | hn
    · exact hSm.inter (readSigma_stop_mono p hp J hJf hτ hbot hn _ ht)
    · exact record_below p J τ _ hS0 m n hn hSτ hbJ t ht
  exact hle E hE

end IGBlueprint.PrintedIV
