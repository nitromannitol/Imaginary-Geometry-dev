import IGBlueprint.QScratch.MeansRoot
import IGBlueprint.QScratch.HeldRoot
import IGBlueprint.QScratch.MeansMeas
import IGBlueprint.Lib.N11_1RepConvWord
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.QScratch.PinchLeaf
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N77_4DeformGap
import IGBlueprint.QScratch.LowestBad
import IGBlueprint.QScratch.StripVersion
import IGBlueprint.QScratch.MoveLaw
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N15_3Up
import InteractingSLE.Spec.Exist.Param12LimitGiry
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-! Root of `means_flow` (w3), over the words of HeldMean.

The held mean at a point is read in the chamber which covers it (`heldValue`); the mean off both paths is the held
mean of the first path plus, in its chambers, `flowMean - mean` of the piece of the second (`pairValue false`).
Proved here: `held_isHeldMean` from the single-valuedness, and `means_flow` from the named lemmas. Open:
* `heldValue_unique`: one value at each point (chambers have disjoint images; the word fixes its mean).
* `means_data`: Borel sets of good data with jointly measurable versions of the two means (`means_sets` is proved
  from it, with the measurability of MeansMeas).
* `cutPoint_measurable`: `Lib.N78_1CutMeas.cut_measurable`, proved, not importable beside the scratch statement files.
* `held_takesRight`: the outer boundary values.
* `held_harmonic`, `pair_harmonic`: field data (admissibility is proved, MeansAdm).
* `pair_symm`: both descriptions of the mean off both paths agree (values of `flowMean` on both sides: group L).
* `corr_cell`, `corr_off`: the correction in a cell of `Canon`, and none outside the cells.
* `held_integrable`, `pair_integrable`: local integrability. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint.Lib.N78_1MeansMeas

variable (p : PairParameters) (P : Measure DirectedPair)

/-! ### The words -/

def ChamberWord (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (v : Word) : Prop :=
  (Disjoint (closure D.U) I.oneEdge ∧ v = I.word p second A D) ∨
    ((closure D.U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A D v ∧ TightWord v)

/-- `y` is the value of the held mean at `x`, read in a chamber, or, under the second path, in a pocket. -/
def HeldValueAt (I : AnnularCut) (A : Curve) (second : Bool) (x : ℂ) (y : ℝ) : Prop :=
  (∃ D ∈ I.disks A second, ∃ v : Word, ChamberWord p I A second D v ∧
    ∃ τ : ℂ → ℝ, HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ ∧
      ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
        y = v.mean p.q ζ + chi p.q * τ ζ - (if second then p.d else 0) + AnnularCut.γ p * I.edgeExt w) ∨
  (second = false ∧ ∃ right : Bool, ∃ D : Chamber, Pocket I A right D ∧
    ∃ τ : ℂ → ℝ, PocketTurn I D τ ∧
      ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
        y = (pocketWord p right).mean p.q ζ + chi p.q * τ ζ - pocketShift p right +
          AnnularCut.γ p * I.edgeExt w)

def heldValue (I : AnnularCut) (A : Curve) (second : Bool) (x : ℂ) : ℝ :=
  Classical.epsilon (HeldValueAt p I A second x)

/-- The strip crossing `A` of the full path `F`, the `j`-th of the pair. -/
def HeldCross (I : AnnularCut) (j : Bool) (F A : Curve) : Prop := HeldPath I A (!j) ∧ logCrossing I j F A

def heldCross (I : AnnularCut) (j : Bool) (F : Curve) : Curve := Classical.epsilon (HeldCross I j F)

/-- The heights of the outer edge on the closure of a chamber. -/
def edgeHeights (I : AnnularCut) (D : Chamber) : Set ℝ :=
  {y | pt ((I.modulus : ℂ) + y * Complex.I) ∈ closure D.U}

/-- The chamber with a canonical leave: in the terminal chamber the middle of the outer edge on its closure
(records with another leave are chambers too, and the chart depends on the leave). -/
def canonLeave (I : AnnularCut) (D : Chamber) : Chamber :=
  if Disjoint (closure D.U) I.oneEdge then D
  else ⟨D.U, D.enter,
    pt ((I.modulus : ℂ) + ((sInf (edgeHeights I D) + sSup (edgeHeights I D)) / 2 : ℝ) * Complex.I)⟩

/-- `flowMean - mean` of the piece of the moving path `B` in the chamber of `A` which covers `x` and which `B`
enters; 0 where there is none (the piece of a path which stays away from a chamber says nothing). -/
def cellCorr (I : AnnularCut) (A : Curve) (second : Bool) (B : Curve) (x : ℂ) : ℝ :=
  if h : ∃ D ∈ I.disks A second, x ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty then
    let D := canonLeave I h.choose
    let v := Classical.epsilon (ChamberWord p I A second D)
    flowMean p.q v (cellPiece I D B) (cellCoord I D x) - v.mean p.q (cellCoord I D x)
  else 0

/-- The mean off both paths, described from the path `j`. -/
def pairValue (I : AnnularCut) (j : Bool) (X : DirectedPair) (x : ℂ) : ℝ :=
  heldValue p I (pr X j) (!j) x + cellCorr p I (pr X j) (!j) (pr X (!j)) x

def meanHeld (G : Bool → Set Held) (j : Bool) (z : Held) : ℂ → ℝ :=
  if z ∈ G j then heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) else 0

def meanPair (GP : Set (AnnularCut × DirectedPair)) (w : AnnularCut × DirectedPair) : ℂ → ℝ :=
  if w ∈ GP then pairValue p w.1 false w.2 else 0

/-! ### The open lemmas -/

/-- The canonical record is a chamber: the edge heights of the terminal chamber are the segment between the
finishes of the two lifts (of length `fullTurn`), so their middle is on its closure. -/
theorem canonLeave_mem (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
    (D : Chamber) (hD : D ∈ I.disks A second) : canonLeave I D ∈ I.disks A second := by
  sorry

theorem heldValue_unique (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (x : ℂ) (y y' : ℝ) (h : HeldValueAt p I A second x y)
    (h' : HeldValueAt p I A second x y') : y = y' := by
  sorry

/-- The point of the cut at a point of the strip is measurable in both (`Lib.N78_1CutMeas.cut_measurable`). -/
theorem cutPoint_measurable : ∃ Pt : AnnularCut × ℂ → Sph, Measurable Pt ∧
    ∀ I : AnnularCut, I.marked → ∀ t ∈ I.openStrip, Pt (I, t) = I.logPoint t := by
  sorry

/-- The chamber clauses fix the law of the moving path. So there are countably many success laws, and `means_dom`
has its dominating measure for the pairs. -/
theorem flowPart_unique (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (ν ν' : Measure Curve) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : FlowPart I p A second ν) (h' : FlowPart I p A second ν') : ν = ν' := by
  sorry

/-- The moving crossing passes through a fixed point of the strip only where the held crossing and its shift
meet, and it misses a fixed point off the closed region. -/
theorem flowPart_misses (hp : p.good) (I : AnnularCut) (hI : I.marked) (second : Bool) (A : Curve)
    (hA : HeldPath I A second) (ν : Measure Curve) [IsProbabilityMeasure ν] (h : FlowPart I p A second ν) :
    (∀ ζ ∈ I.openStrip, ∀ᵐ B ∂ν, pt ζ ∈ B.trace → pt ζ ∈ A.trace ∧
      pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace) ∧
    (∀ x ∉ closure I.region, x ∉ I.fill → ∀ᵐ B ∂ν, x ∉ inRegion I B) := by
  sorry

/-- The moving crossing passes through a fixed point of the bank, other than its start, only where the held
crossing and its shift meet, or, under the second path between the driver and a turn above it, where one of the two
passes. (Without the second case this is false: `flowPart_misses_bank_fails`. Proved by group L in
`Lib.N78_MhsBnk`, not yet on main.) -/
theorem flowPart_misses_bank' (hp : p.good) (I : AnnularCut) (hI : I.marked) (second : Bool) (A : Curve)
    (hA : HeldPath I A second) (ν : Measure Curve) [IsProbabilityMeasure ν] (h : FlowPart I p A second ν) :
    ∀ ζ : ℂ, ζ.re = 0 → pt ζ ≠ I.start second → ∀ᵐ B ∂ν, pt ζ ∈ B.trace →
      (pt ζ ∈ A.trace ∧ pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace) ∨
      (second = true ∧ ζ.im ∈ Ioo I.driver (I.driver + fullTurn) ∧
        (pt ζ ∈ A.trace ∨ pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace)) := by
  sorry

theorem pair_harmonic (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) :
    Harmonic (pairDomain (I, X)) (pairValue p I false X) := by
  sorry

theorem pair_harmonic_second (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) :
    Harmonic (pairDomain (I, X)) (pairValue p I true X) := by
  sorry

/-- At `w`: if the flow law exists, the kernel gives it. -/
def FlowAt (second : Bool) (K : Kernel (AnnularCut × Curve) Curve) (w : AnnularCut × Curve) : Prop :=
  w.1.marked → HeldPath w.1 w.2 second →
    (∃ ν : Measure Curve, IsProbabilityMeasure ν ∧ FlowPart w.1 p w.2 second ν) → FlowPart w.1 p w.2 second (K w)

/-- Countably many success laws dominate all of them: the law of the sample is fixed by `J = P` and the experiment,
and the modulus enters the trial only through the cut level. -/
theorem success_dom (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ R : ℕ → Measure OuterTrial,
      (∀ n, R n = 0 ∨ ∃ (J : Measure DirectedPair), J = P ∧ ∃ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ ∧ R n = onSuccess (S.R δ u D)) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → onSuccess (S.R δ u D) ≪ Measure.sum R := by
  sorry

/-- A crossing read in the region has the image of its points as trace. -/
theorem trace_map_logPoint (J : AnnularCut) (hJ : J.marked) (c : Curve) (h1 : pole ∉ c.trace)
    (h2 : c.trace ⊆ closure J.strip) : (c.map (J.logPoint ∘ value)).trace = inRegion J c := by
  have hoe : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set t : ℝ → ℂ := fun s => value (c.run s) with ht
  have hmem : ∀ s ∈ unitInterval, c.run s ∈ c.trace := fun s hs => mem_image_of_mem _ hs
  have hpt : ∀ s ∈ unitInterval, pt (t s) = c.run s := fun s hs => by
    have h : c.run s ≠ pole := fun h => h1 (h ▸ hmem s hs)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
    change pt (value (c.run s)) = c.run s
    rw [← hz]
    rfl
  have hcl : ∀ s ∈ unitInterval, t s ∈ closure J.openStrip := by
    have e : pt ⁻¹' closure J.strip = closure J.openStrip := by
      rw [hoe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
      change closure (pt ⁻¹' (pt '' J.openStrip)) = _
      rw [preimage_image_eq _ hoe.injective]
    intro s hs
    rw [← e]
    change pt (t s) ∈ closure J.strip
    rw [hpt s hs]
    exact h2 (hmem s hs)
  have htc : ContinuousOn t unitInterval := by
    rw [hoe.isInducing.continuousOn_iff]
    refine (IGBlueprint.Lib.N1_2.continuousOn_run c).congr fun s hs => ?_
    exact hpt s hs
  have hFc : ContinuousOn (fun s => J.logPoint (t s)) unitInterval :=
    (continuousOn_logPoint J hJ).comp htc hcl
  have e1 : (c.map (J.logPoint ∘ value)).trace = (fun s => J.logPoint (t s)) '' unitInterval :=
    IGBlueprint.Lib.N30_2Trace.trace_ofFun hFc
  rw [e1]
  change _ = (fun s => J.logPoint (value s)) '' (c.run '' unitInterval)
  rw [image_image]

theorem part_trace_le (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    (c.part a b).trace ⊆ c.trace := by
  have hmaps : MapsTo (fun s : ℝ => a + (b - a) * s) unitInterval unitInterval := by
    intro s hs
    constructor
    · nlinarith [ha.1, hb.1, hs.1, hs.2, mul_nonneg ha.1 (sub_nonneg.2 hs.2), mul_nonneg hb.1 hs.1]
    · nlinarith [ha.2, hb.2, hs.1, hs.2, mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.2 hs.2),
        mul_le_mul_of_nonneg_right hb.2 hs.1]
  have hc : ContinuousOn (fun s => c.run (a + (b - a) * s)) unitInterval :=
    (IGBlueprint.Lib.N1_2.continuousOn_run c).comp (by fun_prop) hmaps
  have e : (c.part a b).trace = (fun s => c.run (a + (b - a) * s)) '' unitInterval :=
    IGBlueprint.Lib.N30_2Trace.trace_ofFun hc
  rw [e]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, hmaps hs, rfl⟩

theorem run_firstTime_point (c : Curve) (y : Sph) (h : y ∈ c.trace) : c.run (c.firstTime {y}) = y := by
  set T : Set ℝ := {t ∈ unitInterval | c.run t ∈ ({y} : Set Sph)} with hT
  have hne : T.Nonempty := by
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨t, ht, rfl⟩
  have hcl : IsClosed T :=
    (IGBlueprint.Lib.N1_2.continuousOn_run c).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have hm := hcl.csInf_mem hne hbdd
  have e : c.firstTime {y} = sInf T := by
    unfold Curve.firstTime
    rw [← hT, csInf_insert hbdd hne]
    exact min_eq_right hm.1.2
  rw [e]
  exact hm.2

/-- After the crossing the full path only runs on its outer line, outside the region. -/
theorem trace_inter_of_after (F A P : Curve) (R : Set Sph)
    (hap : F.after (F.through {A.start}) = A.join (P.between A.finish pole)) (hfin : A.finish ∈ P.trace)
    (hR : Disjoint R P.trace) (hb : (F.through {A.start}).trace ∩ R ⊆ A.trace) : F.trace ∩ R = A.trace ∩ R := by
  have hft : ∀ (c : Curve) (y : Set Sph), c.firstTime y ∈ unitInterval := fun c y =>
    IGBlueprint.Lib.N15_3G1Cut.firstTime_mem c y
  have hB : (P.between A.finish pole).start = A.finish := by
    unfold Curve.between
    rw [IGBlueprint.Lib.N1_1J.part_start, run_firstTime_point P _ hfin]
  have hBsub : (P.between A.finish pole).trace ⊆ P.trace := part_trace_le P (hft _ _) (hft _ _)
  have hj : (A.join (P.between A.finish pole)).trace = A.trace ∪ (P.between A.finish pole).trace :=
    IGBlueprint.Lib.N42_1JoinGeometry.trace_join hB.symm
  have hF : F.trace = (F.through {A.start}).trace ∪ (F.after (F.through {A.start})).trace := by
    have hex : ∃ c : Curve, ∃ t ∈ unitInterval, F.part 0 t = F.through {A.start} ∧ F.part t 1 = c :=
      ⟨_, F.firstTime {A.start}, hft _ _, rfl, rfl⟩
    obtain ⟨t, ht, h1, h2⟩ : ∃ t ∈ unitInterval, F.part 0 t = F.through {A.start} ∧
        F.part t 1 = F.after (F.through {A.start}) := Classical.epsilon_spec hex
    rw [← h1] at h2 ⊢
    rw [← h2, IGBlueprint.Lib.N15_1.trace_part F le_rfl ht.1 ht.2,
      IGBlueprint.Lib.N15_1.trace_part F ht.1 ht.2 le_rfl, ← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
    rfl
  rw [hF, hap, hj]
  ext y
  constructor
  · rintro ⟨h | h | h, hy⟩
    · exact ⟨hb ⟨h, hy⟩, hy⟩
    · exact ⟨h, hy⟩
    · exact absurd (hBsub h) (disjoint_left.1 hR hy)
  · rintro ⟨h, hy⟩
    exact ⟨Or.inr (Or.inl h), hy⟩

/-- The crossings of a success do not pass through `∞`. -/
theorem trial_pole (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ)
    (h : Succeeds e δ u D x γ) : pole ∉ (trialMap e δ u D x γ v).crossing.1.trace ∧
      pole ∉ (trialMap e δ u D x γ v).crossing.2.trace := by
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos h]
  have hdeep : DeepCut u D (obs e δ x γ) x k := h.2
  obtain ⟨-, ⟨-, -, hex, -, -⟩, -⟩ := hdeep
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨-, -, -, -, -, -, hB₀⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  have hB : crossProp I x (Classical.epsilon (crossProp I x)) := Classical.epsilon_spec hB₀
  rw [hT]
  exact ⟨hB.2.1, hB.2.2.1⟩

/-- Every level has a time of the curve where the initial piece of the ray ends (as in `N77_5RayMeas`, which is
not imported here). -/
theorem prefix_nonemptyQ {A : Curve} (h : stubGeometry A) (s : ℝ) :
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s}.Nonempty := by
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have hpos : 0 < (coordinateRay A).capTime A s := (h0 (s - 1)).trans_lt (hm (by linarith))
  rcases Set.eq_empty_or_nonempty
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s} with he | hne
  · rw [PlaneRay.capTime, he, Real.sInf_empty] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact hne

/-- With a single tip, the path up to its first visit of the tip is the stub. -/
theorem through_tip {A : Curve} (h : stubGeometry A) {s : ℝ} (hs : singleTip A s) :
    A.through {(orderedPrefix A s).finish} = orderedPrefix A s := by
  have hg : (coordinateRay A).generated := h.2.1
  obtain ⟨t, ht⟩ := prefix_nonemptyQ h s
  have hfin : (orderedPrefix A s).finish = pt ((coordinateRay A).η s) :=
    IGBlueprint.Lib.N27_1.PrefixState.finish_prefixTo hg s
  have hrun : A.run t = (orderedPrefix A s).finish := by
    rw [← IGBlueprint.Lib.N1_1J.part_finish A 0 t, ht.2]
    rfl
  have hone : ∀ v ∈ unitInterval, A.run v = (orderedPrefix A s).finish → v = (coordinateRay A).capTime A s := by
    intro v hv he
    have h1 : v ∈ A.times (pt ((coordinateRay A).η s)) := ⟨hv, he.trans hfin⟩
    have h2 : A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s} := hs
    rw [h2] at h1
    exact h1
  have hmem : (orderedPrefix A s).finish ∈ A.trace := ⟨t, ht.1, hrun⟩
  have hf : A.firstTime {(orderedPrefix A s).finish} ∈ unitInterval := by
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le ⟨0, ?_⟩ (mem_insert _ _)⟩
    · rintro v (rfl | hv)
      exacts [zero_le_one, hv.1.1]
    · rintro v (rfl | hv)
      exacts [zero_le_one, hv.1.1]
  have h3 : A.firstTime {(orderedPrefix A s).finish} = t :=
    (hone _ hf (run_firstTime_point _ _ hmem)).trans (hone t ht.1 hrun).symm
  change A.part 0 (A.firstTime {(orderedPrefix A s).finish}) = orderedPrefix A s
  rw [h3]
  exact ht.2

/-- A path read up to a visit of its start is that point. -/
theorem through_start (c : Curve) : (c.through {c.run 0}).trace ⊆ {c.run 0} := by
  have h0 : c.firstTime {c.run 0} = 0 := by
    refine IsLeast.csInf_eq ⟨mem_insert_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
    rintro v (rfl | hv)
    exacts [zero_le_one, hv.1.1]
  have hc : ContinuousOn (fun s : ℝ => c.run (0 + (0 - 0) * s)) unitInterval := by
    simp only [sub_zero, zero_mul, add_zero]
    exact continuousOn_const
  have e : (c.part 0 0).trace = (fun s : ℝ => c.run (0 + (0 - 0) * s)) '' unitInterval :=
    IGBlueprint.Lib.N30_2Trace.trace_ofFun hc
  change (c.part 0 (c.firstTime {c.run 0})).trace ⊆ _
  rw [h0, e]
  rintro _ ⟨s, -, rfl⟩
  simp

/-- A path read through the logarithmic chart is read continuously. -/
theorem continuousOn_map_logPoint (J : AnnularCut) (hJ : J.marked) (c : Curve) (h1 : pole ∉ c.trace)
    (h2 : c.trace ⊆ closure J.strip) : ContinuousOn (fun s => (J.logPoint ∘ value) (c.run s)) unitInterval := by
  have hoe : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set t : ℝ → ℂ := fun s => value (c.run s) with ht
  have hmem : ∀ s ∈ unitInterval, c.run s ∈ c.trace := fun s hs => mem_image_of_mem _ hs
  have hpt : ∀ s ∈ unitInterval, pt (t s) = c.run s := fun s hs => by
    have h : c.run s ≠ pole := fun h => h1 (h ▸ hmem s hs)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
    change pt (value (c.run s)) = c.run s
    rw [← hz]
    rfl
  have hcl : ∀ s ∈ unitInterval, t s ∈ closure J.openStrip := by
    have e : pt ⁻¹' closure J.strip = closure J.openStrip := by
      rw [hoe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
      change closure (pt ⁻¹' (pt '' J.openStrip)) = _
      rw [preimage_image_eq _ hoe.injective]
    intro s hs
    rw [← e]
    change pt (t s) ∈ closure J.strip
    rw [hpt s hs]
    exact h2 (hmem s hs)
  have htc : ContinuousOn t unitInterval := by
    rw [hoe.isInducing.continuousOn_iff]
    refine (IGBlueprint.Lib.N1_2.continuousOn_run c).congr fun s hs => ?_
    exact hpt s hs
  have hFc : ContinuousOn (fun s => J.logPoint (t s)) unitInterval :=
    (continuousOn_logPoint J hJ).comp htc hcl
  exact hFc

/-- The start of a path read through the logarithmic chart. -/
theorem start_map_logPoint (J : AnnularCut) (hJ : J.marked) (c : Curve) (h1 : pole ∉ c.trace)
    (h2 : c.trace ⊆ closure J.strip) : (c.map (J.logPoint ∘ value)).start = J.logPoint (value c.start) :=
  IGBlueprint.Lib.N4_3Rep.start_ofFun (continuousOn_map_logPoint J hJ c h1 h2)

/-- The end of a path read through the logarithmic chart. -/
theorem finish_map_logPoint (J : AnnularCut) (hJ : J.marked) (c : Curve) (h1 : pole ∉ c.trace)
    (h2 : c.trace ⊆ closure J.strip) : (c.map (J.logPoint ∘ value)).finish = J.logPoint (value c.finish) := by
  change (Curve.ofRaw _).finish = _
  rw [IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
  exact IGBlueprint.Lib.N1_2.ofFun_spec (continuousOn_map_logPoint J hJ c h1 h2) 1

/-- A self-touching stub (force point off the base): up to its first visit of the force point the second path does not
enter the region (`pinch_confines`). The crossing on the right is only spare. -/
theorem held_pinch (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      x.data.logPoint (x.data.force * Complex.I) ≠ pt 0 →
        (x.full.2.through {x.data.logPoint (x.data.force * Complex.I)}).trace ∩ x.data.region ⊆
          (x.crossing.2.map (x.data.logPoint ∘ value)).trace := by
  have hgeo : ∀ᵐ ω ∂S.μ, stubGeometry (S.X ω).1 := by
    refine ae_of_ae_map (p := fun x : DirectedPair => stubGeometry x.1) S.hX ?_
    rw [S.law, hJ]
    exact (geometry_ae p P hp hP u hu).mono fun x hx => hx.2.1
  filter_upwards [goodOn_of_trueData p P hp hP δ ht J hJ e S, hgeo] with ω hG hsg htst
  dsimp only
  intro hq0
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (hG hS.1).1 hS).1
  obtain ⟨-, -, hsep, hstub, -⟩ := hsucc
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : S.trial δ u D ω = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ (S.U ω) := by
    change trialMap e δ u D x γ (S.U ω) = _
    unfold trialMap; rw [dif_pos hS]
  obtain ⟨-, ⟨hs, -, hex, -⟩, -⟩ := (hS.2 : DeepCut u D (obs e δ x γ) x k)
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨-, hIs, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  have hfull : (S.trial δ u D ω).full = x := by rw [hT]; rfl
  have hdata : (S.trial δ u D ω).data = I := by rw [hT]; rfl
  rw [hdata] at hq0 hsep hstub
  rw [hfull, hdata]
  have hg : (coordinateRay x.1).generated := hsg.2.1
  have htip := through_tip hsg hs
  rw [← hIs] at htip
  set q := I.logPoint (I.force * Complex.I) with hq
  obtain ⟨m₁, m₂, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩, hne⟩ := hstub
  have hsep' : I.force - I.driver ∈ Ioo 0 fullTurn := hsep
  have hdf : I.driver ≤ I.force := by linarith [hsep'.1]
  have hfd : I.force ≤ I.driver + fullTurn := by linarith [hsep'.2]
  obtain ⟨hm1, e1⟩ := h1 I.force ⟨hdf, le_rfl⟩
  obtain ⟨hm2, e2⟩ := h2 I.force ⟨le_rfl, hfd⟩
  have hne' : m₁ I.force ≠ m₂ I.force := by
    rcases hne with h | ⟨h0, -⟩
    · exact h
    refine fun _ => hq0 ?_
    have hst : I.stub.start = pt 0 := by
      rw [hIs]
      exact IGBlueprint.Lib.N27_1.PrefixState.start_prefixTo hg _
    calc q = I.stub.run (m₁ I.force) := e1
      _ = I.stub.run 0 := by rw [h0]
      _ = pt 0 := hst
  have hF : x.1.firstTime {I.stub.finish} ∈ Icc (0 : ℝ) 1 := by
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le ⟨0, ?_⟩ (mem_insert _ _)⟩
    · rintro v (rfl | hv)
      exacts [zero_le_one, hv.1.1]
    · rintro v (rfl | hv)
      exacts [zero_le_one, hv.1.1]
  have key := pinch_confines x (liftA x) (liftB x) hS.1.2.2.1 I.stub _ hF htip.symm q hq0 _ _ hm1 hm2 hne' e1.symm
    e2.symm
  intro y hy
  have h3 : y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h
    exact hy.2.2 h
  exact ((eq_empty_iff_forall_notMem.1 key) y ⟨hy.1, h3⟩).elim

/-- Before the crossing the full path does not enter the region (for the first path this is the stub, for the second
the crossing starts at the base of the stub). -/
theorem held_through (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      let A := (pr x.crossing j).map (x.data.logPoint ∘ value)
      ((pr x.full j).through {A.start}).trace ∩ x.data.region ⊆ A.trace := by
  have hgeo : ∀ᵐ ω ∂S.μ, stubGeometry (S.X ω).1 := by
    refine ae_of_ae_map (p := fun x : DirectedPair => stubGeometry x.1) S.hX ?_
    rw [S.law, hJ]
    exact (geometry_ae p P hp hP u hu).mono fun x hx => hx.2.1
  filter_upwards [goodOn_of_trueData p P hp hP δ ht J hJ e S, hgeo, held_pinch p P hp hP u hu δ hm ht J hJ e S D]
    with ω hG hsg hpin htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (hG hS.1).1 hS).1
  have hpin := hpin htst
  have hpole := trial_pole e δ u D _ _ (S.U ω) hS
  obtain ⟨-, -, -, -, -, -, hcr, hl1, hl2, -, -⟩ := hsucc
  have hc : pole ∉ (S.trial δ u D ω).crossing.2.trace ∧
      (S.trial δ u D ω).crossing.2.trace ⊆ closure (S.trial δ u D ω).data.strip :=
    ⟨hpole.2, (hcr.1.1 true).2.2.2.1⟩
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : S.trial δ u D ω = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ (S.U ω) := by
    change trialMap e δ u D x γ (S.U ω) = _
    unfold trialMap; rw [dif_pos hS]
  obtain ⟨-, ⟨hs, -, hex, -⟩, -⟩ := (hS.2 : DeepCut u D (obs e δ x γ) x k)
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨-, hIs, -, hmk, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  have hfull : (S.trial δ u D ω).full = x := by rw [hT]; rfl
  have hdata : (S.trial δ u D ω).data = I := by rw [hT]; rfl
  have hg : (coordinateRay x.1).generated := hsg.2.1
  have hfill : I.stub.trace ⊆ I.fill := fun y hy h => connectedComponentIn_subset _ _ h hy
  have htip := through_tip hsg hs
  rw [← hIs] at htip
  have hmem : I.stub.finish ∈ x.1.trace := by
    have h1 : (x.1.through {I.stub.finish}).trace ⊆ x.1.trace := by
      refine part_trace_le x.1 ⟨le_rfl, zero_le_one⟩ ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le ⟨0, ?_⟩ (mem_insert _ _)⟩
      · rintro v (rfl | hv)
        exacts [zero_le_one, hv.1.1]
      · rintro v (rfl | hv)
        exacts [zero_le_one, hv.1.1]
    rw [htip] at h1
    exact h1 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  cases j
  · have h1 := hl1.1
    change (S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value) =
      (S.trial δ u D ω).full.1.part
        ((S.trial δ u D ω).full.1.firstTime {(S.trial δ u D ω).data.stub.finish})
        ((S.trial δ u D ω).full.1.firstTime (frontier (S.trial δ u D ω).data.outer.region)) at h1
    change (((S.trial δ u D ω).full.1.through
        {((S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value)).start}).trace ∩
      (S.trial δ u D ω).data.region ⊆ _)
    have hst : ((S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value)).start =
        I.stub.finish := by
      rw [h1, IGBlueprint.Lib.N1_1J.part_start, hfull, hdata]
      exact run_firstTime_point _ _ hmem
    rw [hst, hfull, hdata, htip]
    exact fun y hy => (hy.2.2 (hfill hy.1)).elim
  · have h1 := hl2.1
    change (S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value) =
      (S.trial δ u D ω).full.2.part
        ((S.trial δ u D ω).full.2.firstTime {(S.trial δ u D ω).data.logPoint
          ((S.trial δ u D ω).data.force * Complex.I)})
        ((S.trial δ u D ω).full.2.firstTime (frontier (S.trial δ u D ω).data.outer.region)) at h1
    change (((S.trial δ u D ω).full.2.through
        {((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).start}).trace ∩
      (S.trial δ u D ω).data.region ⊆
        ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).trace)
    have hx0 : x.2.run 0 = pt 0 := hS.1.2.1.1
    by_cases h0 : (S.trial δ u D ω).data.logPoint ((S.trial δ u D ω).data.force * Complex.I) = pt 0
    · have hst : ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).start = x.2.run 0 := by
        rw [h1, IGBlueprint.Lib.N1_1J.part_start, h0, hfull, ← hx0]
        exact run_firstTime_point _ _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      rw [hst, hfull, hdata]
      intro y hy
      have h2 : y = pt 0 := (through_start x.2 hy.1).trans hx0
      have h3 : pt 0 ∈ I.stub.trace := by
        have h4 : I.stub.start = pt 0 := by
          rw [hIs]
          exact IGBlueprint.Lib.N27_1.PrefixState.start_prefixTo hg _
        exact h4 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      exact (hy.2.2 (hfill (h2 ▸ h3))).elim
    · have hst : ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).start =
          (S.trial δ u D ω).data.logPoint ((S.trial δ u D ω).data.force * Complex.I) := by
        rw [start_map_logPoint _ (hdata ▸ hmk) _ hc.1 hc.2, hl2.2]
        rfl
      rw [hst]
      exact hpin h0

/-- Either path leaves the region at the end of its auxiliary. -/
theorem exit_eq_aux {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
    (hM : (obs e δ x γ).good) (j : Bool) :
    (pr x j).run ((pr x j).firstTime (frontier (obs e δ x γ).region)) = (aux e x γ j).finish := by
  obtain ⟨hp1, hp2, -, -, -, -, hj⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, htr, -, -, -, hU, -⟩ := hj j
  have h0 : (pr x j).run 0 = pt 0 := by
    cases j
    exacts [hp1.1, hp2.1]
  set a := aux e x γ j with ha
  set z := a.finish with hz
  set τ := (pr x j).firstTime {z} with hτ
  have harr : arrive e x γ j = τ := rfl
  rw [harr] at hU
  have hline : line e x γ j = a.join ((pr x j).part τ 1) := rfl
  set U : Set Sph := (obs e δ x γ).region with hUdef
  have hU' : (pr x j).run '' Ico 0 τ ⊆ U := hU
  have hcont := IGBlueprint.Lib.N17_2Window.continuous_run (pr x j)
  have hS : IsClosed {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)} :=
    isClosed_Icc.inter (isClosed_singleton.preimage hcont)
  have hSne : {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)}.Nonempty := by
    obtain ⟨t, ht, h⟩ := htr
    exact ⟨t, ht, h⟩
  have hbdd : BddBelow {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)} :=
    ⟨0, fun t ht => ht.1.1⟩
  have hτS : τ ∈ {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)} := by
    have h := hS.csInf_mem hSne hbdd
    have : τ = sInf {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)} := by
      refine (csInf_insert hbdd hSne).trans ?_
      exact inf_eq_right.2 h.1.2
    rwa [this]
  have hrτ : (pr x j).run τ = z := hτS.2
  have hpaths : z ∈ (line e x γ j).trace := by
    rw [hline, IGBlueprint.Lib.N42_1JoinGeometry.trace_join]
    · exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · rw [IGBlueprint.Lib.N1_1J.part_start, hrτ]
  have hzU : z ∉ U := fun h => by
    refine connectedComponentIn_subset _ _ h ?_
    cases j
    exacts [Or.inl hpaths, Or.inr hpaths]
  have h0U : pt 0 ∈ U := by
    have hu := hM.2.2.2.1.1
    have h0 : pt 0 ∈ disc := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    have := hu.2.2.1.mapsTo h0
    rwa [hM.2.2.1] at this
  have hUo : IsOpen U := by
    have : LocallyConnectedSpace Sph := inferInstance
    have hc : IsClosed ((obs e δ x γ).paths.1.trace ∪ (obs e δ x γ).paths.2.trace) :=
      ((isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)).union
        (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _))).isClosed
    exact hc.isOpen_compl.connectedComponentIn
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτS.1.1 fun h => hzU ?_
    rw [← hrτ, ← h, h0]
    exact h0U
  have hcl : z ∈ closure U := by
    rw [← hrτ]
    have hm : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτ0.ne]
      exact ⟨hτ0.le, le_rfl⟩
    exact closure_mono hU' (image_closure_subset_closure_image hcont ⟨τ, hm, rfl⟩)
  have hzf : z ∈ frontier U := by
    rw [hUo.frontier_eq]
    exact ⟨hcl, hzU⟩
  have hF : (pr x j).firstTime (frontier U) = τ := by
    refine IsLeast.csInf_eq ⟨Or.inr ⟨hτS.1, hrτ ▸ hzf⟩, ?_⟩
    rintro t (rfl | ⟨ht, hf⟩)
    · exact hτS.1.2
    · by_contra hlt
      rw [hUo.frontier_eq] at hf
      exact hf.2 (hU' ⟨t, ⟨ht.1, not_le.1 hlt⟩, rfl⟩)
  rw [hF, hrτ]

/-- The two auxiliaries end at different points: the first ends on its receiver arc, off the second line. -/
theorem aux_finish_ne {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) :
    (aux e x γ false).finish ≠ (aux e x γ true).finish := by
  obtain ⟨-, -, -, -, -, -, hj⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, harc0, -, -, hdis, -⟩ := hj false
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, harc1, -, hsub, -⟩ := hj true
  intro h
  refine disjoint_left.1 hdis harc0 ?_
  rw [h]
  obtain ⟨τ, hτa, hτ⟩ := harc1
  exact ⟨τ, Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hτa)), hτ⟩

/-- Either path leaves the region of the observation where it joins its observed line. -/
theorem line_exit {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
    (hM : (obs e δ x γ).good) (j : Bool) :
    (pr x j).run ((pr x j).firstTime (frontier (obs e δ x γ).region)) ∈ (line e x γ j).trace := by
  obtain ⟨-, -, -, -, -, -, hj⟩ := id hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, harc, -, hsub, -⟩ := hj j
  rw [exit_eq_aux hB hM j]
  obtain ⟨τ, hτa, hτ⟩ := harc
  exact ⟨τ, Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hτa)), hτ⟩

/-- The second path leaves the region of the observation on its own outer line (for the first path this is a clause of
the good cut). -/
theorem held_exit_snd (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      x.full.2.run (x.full.2.firstTime (frontier x.data.outer.region)) ∈ x.data.outer.paths.2.trace := by
  filter_upwards [goodOn_of_trueData p P hp hP δ ht J hJ e S] with ω hG htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have h := line_exit hS.1 (hG hS.1).1 true
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : S.trial δ u D ω = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ (S.U ω) := by
    change trialMap e δ u D x γ (S.U ω) = _
    unfold trialMap; rw [dif_pos hS]
  obtain ⟨-, ⟨-, -, hex, -⟩, -⟩ := (hS.2 : DeepCut u D (obs e δ x γ) x k)
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨hIo, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  change (S.trial δ u D ω).full.2.run ((S.trial δ u D ω).full.2.firstTime
    (frontier (S.trial δ u D ω).data.outer.region)) ∈ (S.trial δ u D ω).data.outer.paths.2.trace
  rw [hT]
  change x.2.run (x.2.firstTime (frontier I.outer.region)) ∈ I.outer.paths.2.trace
  rw [hIo]
  exact h

/-- The crossing of the first path of a success ends on the first outer line. -/
theorem trial_exit_fst (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ)
    (h : Succeeds e δ u D x γ)
    (hl : logCrossing (trialMap e δ u D x γ v).data false (trialMap e δ u D x γ v).full.1
      (trialMap e δ u D x γ v).crossing.1) :
    ((trialMap e δ u D x γ v).crossing.1.map ((trialMap e δ u D x γ v).data.logPoint ∘ value)).finish ∈
      (trialMap e δ u D x γ v).data.outer.paths.1.trace := by
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos h]
  have hdeep : DeepCut u D (obs e δ x γ) x k := h.2
  obtain ⟨-, ⟨-, -, hex, hon, -⟩, -⟩ := hdeep
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨hIo, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  rw [hT] at hl ⊢
  change _ ∈ I.outer.paths.1.trace
  change ((goodTrial e δ I x γ v).crossing.1.map (I.logPoint ∘ value)).finish ∈ _
  have h1 := hl.1
  change (goodTrial e δ I x γ v).crossing.1.map (I.logPoint ∘ value) =
    x.1.part (x.1.firstTime {I.stub.finish}) (x.1.firstTime (frontier I.outer.region)) at h1
  rw [h1, IGBlueprint.Lib.N1_1J.part_finish, hIo]
  exact hon

/-- Before the crossing the full path does not enter the region, and the crossing ends on its outer line. -/
theorem held_before (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      let A := (pr x.crossing j).map (x.data.logPoint ∘ value)
      A.finish ∈ (pr x.data.outer.paths j).trace ∧
        ((pr x.full j).through {A.start}).trace ∩ x.data.region ⊆ A.trace := by
  filter_upwards [goodOn_of_trueData p P hp hP δ ht J hJ e S,
    held_through p P hp hP u hu δ hm ht J hJ e S D j, held_exit_snd p P hp hP u hu δ hm ht J hJ e S D]
    with ω hG hth hex htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (hG hS.1).1 hS).1
  have hex := hex htst
  refine ⟨?_, hth htst⟩
  obtain ⟨-, -, -, -, -, -, -, hl1, hl2, -, -⟩ := hsucc
  cases j
  · exact trial_exit_fst e δ u D _ _ (S.U ω) hS hl1
  · change _ ∈ (S.trial δ u D ω).data.outer.paths.2.trace
    have h1 := hl2.1
    change (S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value) =
      (S.trial δ u D ω).full.2.part
        ((S.trial δ u D ω).full.2.firstTime {(S.trial δ u D ω).data.logPoint
          ((S.trial δ u D ω).data.force * Complex.I)})
        ((S.trial δ u D ω).full.2.firstTime (frontier (S.trial δ u D ω).data.outer.region)) at h1
    change ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish ∈ _
    rw [h1, IGBlueprint.Lib.N1_1J.part_finish]
    exact hex

/-- In the region the full path of a success is its crossing. -/
theorem held_trace (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      (pr (S.trial δ u D ω).full j).trace ∩ (S.trial δ u D ω).data.region =
        inRegion (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) ∩ (S.trial δ u D ω).data.region := by
  filter_upwards [goodOn_of_trueData p P hp hP δ ht J hJ e S,
    held_before p P hp hP u hu δ hm ht J hJ e S D j] with ω hG hb htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (hG hS.1).1 hS).1
  have hpole : pole ∉ (S.trial δ u D ω).crossing.1.trace ∧ pole ∉ (S.trial δ u D ω).crossing.2.trace :=
    trial_pole e δ u D _ _ (S.U ω) hS
  have hb := hb htst
  set x := S.trial δ u D ω with hx
  obtain ⟨hobs, hmk, -, -, -, -, hcr, -, -, -, happ⟩ := hsucc
  obtain ⟨hb1, hb2⟩ := hb
  have hc : pole ∉ (pr x.crossing j).trace ∧ (pr x.crossing j).trace ⊆ closure x.data.strip := by
    cases j
    · exact ⟨hpole.1, (hcr.1.1 false).2.2.2.1⟩
    · exact ⟨hpole.2, (hcr.1.1 true).2.2.2.1⟩
  have hap : (pr x.full j).after ((pr x.full j).through
        {((pr x.crossing j).map (x.data.logPoint ∘ value)).start}) =
      ((pr x.crossing j).map (x.data.logPoint ∘ value)).join ((pr x.data.outer.paths j).between
        ((pr x.crossing j).map (x.data.logPoint ∘ value)).finish pole) := by
    rw [← hobs]
    cases j
    · exact happ.1.symm
    · exact happ.2.symm
  have hR : Disjoint x.data.region (pr x.data.outer.paths j).trace := by
    refine disjoint_left.2 fun y hy h => ?_
    have h' := connectedComponentIn_subset _ _ (show y ∈ x.data.outer.region from hy.1)
    cases j
    · exact h' (Or.inl h)
    · exact h' (Or.inr h)
  rw [trace_inter_of_after _ _ _ _ hap hb1 hR hb2, trace_map_logPoint _ hmk _ hc.1 hc.2]

/-- Off the lifts of the held crossing the held mean is bounded near each point `w` of the closed strip (the prime
end): the chambers and pockets there have a straight boundary (bank or outer edge) or none, their charts continue by
reflection, and `edgeExt` is bounded. -/
theorem held_bounded (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (w : ℂ) (hw : w.re ∈ Icc 0 I.modulus) (hoff : ∀ n : ℤ, pt (deck n w) ∉ A.trace) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[I.openStrip] w, |heldValue p I A second (value (I.logPoint z))| ≤ C := by
  sorry

/-- The held mean is a measurable function: it is continuous on the images of the chambers and pockets, and
constant outside the image of the strip. -/
theorem held_measurable (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) : Measurable (heldValue p I A second) ∧
      ∃ c : ℝ, ∀ x ∉ (fun z => value (I.logPoint z)) '' I.openStrip, heldValue p I A second x = c := by
  sorry

/-- The held means read from the two crossings of a success differ by a locally integrable function (their
difference is the difference of the two chamber corrections). -/
theorem held_diff (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (fun x =>
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) := by
  sorry

/-- The two crossings of a success end at different points: the receivers lie on different observed lines. -/
theorem held_ends (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      x.data.logPoint (value x.crossing.1.finish) ≠ x.data.logPoint (value x.crossing.2.finish) := by
  filter_upwards [goodOn_of_trueData p P hp hP δ ht J hJ e S] with ω hG htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (hG hS.1).1 hS).1
  have hpole := trial_pole e δ u D _ _ (S.U ω) hS
  have h0 := exit_eq_aux hS.1 (hG hS.1).1 false
  have h1 := exit_eq_aux hS.1 (hG hS.1).1 true
  have hne := aux_finish_ne hS.1
  rw [← h0, ← h1] at hne
  obtain ⟨-, hmk, -, -, -, -, hcr, hl1, hl2, -, -⟩ := hsucc
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : S.trial δ u D ω = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ (S.U ω) := by
    change trialMap e δ u D x γ (S.U ω) = _
    unfold trialMap; rw [dif_pos hS]
  obtain ⟨-, ⟨-, -, hex, -⟩, -⟩ := (hS.2 : DeepCut u D (obs e δ x γ) x k)
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨hIo, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  have hfull : (S.trial δ u D ω).full = x := by rw [hT]; rfl
  have hdata : (S.trial δ u D ω).data = I := by rw [hT]; rfl
  have e1 := congrArg Curve.finish hl1.1
  have e2 := congrArg Curve.finish hl2.1
  rw [IGBlueprint.Lib.N1_1J.part_finish] at e1 e2
  have m1 := finish_map_logPoint _ hmk (S.trial δ u D ω).crossing.1 hpole.1 (hcr.1.1 false).2.2.2.1
  have m2 := finish_map_logPoint _ hmk (S.trial δ u D ω).crossing.2 hpole.2 (hcr.1.1 true).2.2.2.1
  change (S.trial δ u D ω).data.logPoint (value (S.trial δ u D ω).crossing.1.finish) ≠
    (S.trial δ u D ω).data.logPoint (value (S.trial δ u D ω).crossing.2.finish)
  rw [← m1, ← m2]
  change (((S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish ≠
    ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish)
  change ((S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish =
    (S.trial δ u D ω).full.1.run ((S.trial δ u D ω).full.1.firstTime
      (frontier (S.trial δ u D ω).data.outer.region)) at e1
  change ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish =
    (S.trial δ u D ω).full.2.run ((S.trial δ u D ω).full.2.firstTime
      (frontier (S.trial δ u D ω).data.outer.region)) at e2
  rw [e1, e2, hfull, hdata, hIo]
  exact hne

set_option synthInstance.maxSize 1000 in
/-- The cuts form a standard Borel space (as in `N80_4MapAnalytic`, which cannot be imported here). -/
theorem cut_standardQ : StandardBorelSpace AnnularCut := by
  have ho : StandardBorelSpace OuterObservation :=
    IGBlueprint.Lib.N79_1Std.standard_of_observed
      (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
      (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)
  exact IGBlueprint.Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem held_standard : StandardBorelSpace Held := by
  have hc := cut_standardQ
  have ho : StandardBorelSpace OuterObservation :=
    IGBlueprint.Lib.N79_1Std.standard_of_observed
      (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
      (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)
  exact inferInstanceAs (StandardBorelSpace (OuterObservation × AnnularCut × Curve))

/-- The crossing of a success is the one read from the held path (uniqueness of the lift). -/
theorem seen_success (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (seenOf j), z.1.marked ∧ HeldPath z.1 z.2.2 (!j) ∧
      heldCross z.1 j z.2.1 = z.2.2 := by
  sorry

/-! ### Local integrability of the held means of a success (ig-max, step 4)

A point of the closed strip next to which one held mean is not integrable is a point next to which the other one is
not either (`held_diff`), so it lies on lifts of both crossings. The lowest such point is a measurable function of
either crossing alone. Given that crossing the other one is a flow line, and it passes through a fixed point only where
two adjacent lifts of the given one do. So from a lift of the point on one crossing one gets the next lift on it, for
ever: the crossing would not be bounded. -/

/-- The part of the plane next to the point `w` of the closed strip. -/
def nearImage (I : AnnularCut) (w : ℂ) (ε : ℝ) : Set ℂ :=
  (fun z => value (I.logPoint z)) '' (I.openStrip ∩ Metric.ball w ε)

/-- The points of the closed strip next to which `H` is not integrable. -/
def badStrip (I : AnnularCut) (H : ℂ → ℝ) : Set ℂ :=
  {w | w.re ∈ Icc 0 I.modulus ∧ I.logPoint w ≠ pole ∧ ∀ ε > 0, ¬ IntegrableOn H (nearImage I w ε)}

theorem logPoint_deck (J : AnnularCut) (n : ℤ) (w : ℂ) : J.logPoint (deck n w) = J.logPoint w := by
  have : Complex.exp (deck n w - (J.modulus : ℂ)) = Complex.exp (w - (J.modulus : ℂ)) := by
    rw [show deck n w - (J.modulus : ℂ) = (w - J.modulus) + (n : ℂ) * (2 * π * Complex.I) by
      rw [deck, fullTurn]; push_cast; ring]
    exact Complex.exp_periodic.int_mul n _
  unfold AnnularCut.logPoint
  rw [this]

theorem logPoint_mem_region (J : AnnularCut) (hJ : J.marked) {w : ℂ} (hw : w ∈ J.openStrip) :
    J.logPoint w ∈ J.region := by
  obtain ⟨⟨-, -, hbij, -, -⟩, -⟩ := hJ.2.2.2.2.1
  refine hbij.mapsTo ⟨_, ?_, rfl⟩
  change Real.exp (-J.modulus) < ‖Complex.exp (w - (J.modulus : ℂ))‖ ∧ ‖Complex.exp (w - (J.modulus : ℂ))‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  exact ⟨Real.exp_lt_exp.2 (by linarith [hw.1]), Real.exp_lt_one_iff.2 (by linarith [hw.2])⟩

theorem pole_notMem_outer (J : AnnularCut) (hJ : J.marked) : pole ∉ J.outer.region := by
  intro h
  obtain ⟨γ, hγ, h1, -⟩ := exists_outer_point J.outer hJ.1
  have h1' : pole ∈ γ.trace := h1 ▸ finish_mem_trace γ
  have : pole ∈ (J.outer.paths.1.trace ∪ J.outer.paths.2.trace)ᶜ := connectedComponentIn_subset _ _ h
  rcases hγ with rfl | rfl
  · exact this (Or.inl h1')
  · exact this (Or.inr h1')

theorem mem_closure_openStrip (J : AnnularCut) (h0 : 0 < J.modulus) {w : ℂ} (hw : w.re ∈ Icc 0 J.modulus) :
    w ∈ closure J.openStrip := by
  have e : closure J.openStrip = Complex.re ⁻¹' Icc 0 J.modulus := by
    rw [← closure_Ioo h0.ne, Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re]
    rfl
  rw [e]
  exact hw

/-- The chart goes to infinity only on the outer edge: the base is mapped into the hull. -/
theorem logPoint_ne_pole_of (J : AnnularCut) (hJ : J.marked) (hst : J.stub.trace ⊆ J.fill) {w : ℂ}
    (hw : w.re ∈ Ico 0 J.modulus) : J.logPoint w ≠ pole := by
  have hmod : 0 < J.modulus := hJ.2.2.2.1
  rcases hw.1.lt_or_eq with h | h
  · exact fun e => pole_notMem_outer J hJ (e ▸ (logPoint_mem_region J hJ ⟨h, hw.2⟩).1)
  set L : Set ℂ := range fun y : ℝ => (y : ℂ) * Complex.I with hL
  have hLs : L ⊆ closure J.openStrip := by
    rintro _ ⟨y, rfl⟩
    exact mem_closure_openStrip J hmod (by simp [hmod.le])
  have hC : IsPreconnected (J.logPoint '' L) :=
    (isPreconnected_range (by fun_prop)).image _ ((continuousOn_logPoint J hJ).mono hLs)
  have hsub : J.logPoint '' L ⊆ J.fill ∪ J.outer.regionᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases ho : J.logPoint z ∈ J.outer.region
    · refine Or.inl (by_contra fun hf => ?_)
      have h1 := mem_openStrip_of_logPoint J hJ (hLs hz) ⟨ho, hf⟩
      obtain ⟨y, rfl⟩ := hz
      exact absurd h1.1 (by simp)
    · exact Or.inr ho
  have hfill : J.logPoint '' L ⊆ J.fill := by
    intro c hc
    by_contra hcf
    have hco : c ∈ J.outer.regionᶜ := (hsub hc).resolve_left hcf
    have h1 : J.stub.finish ∈ J.logPoint '' L :=
      ⟨(J.driver : ℂ) * Complex.I, ⟨J.driver, rfl⟩, hJ.2.2.2.2.2.1⟩
    have h2 : J.stub.finish ∈ J.fill := hst ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hopen : IsOpen J.outer.region := by
      have : LocallyConnectedSpace Sph := inferInstance
      have hc : IsClosed (J.outer.paths.1.trace ∪ J.outer.paths.2.trace) :=
        ((isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)).union
          (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _))).isClosed
      exact hc.isOpen_compl.connectedComponentIn
    obtain ⟨d, -, hd1, hd2⟩ := isPreconnected_closed_iff.1 hC _ _ hJ.2.2.1.isClosed hopen.isClosed_compl hsub
      ⟨_, h1, h2⟩ ⟨c, hc, hco⟩
    exact hd2 (hJ.2.1 hd1)
  have hwL : w ∈ L := ⟨w.im, Complex.ext (by simp [← h]) (by simp)⟩
  exact fun e => pole_notMem_outer J hJ (hJ.2.1 (e ▸ hfill ⟨w, hwL, rfl⟩))

theorem nearImage_mono (J : AnnularCut) (w : ℂ) {ε ε' : ℝ} (h : ε ≤ ε') : nearImage J w ε ⊆ nearImage J w ε' :=
  image_mono (inter_subset_inter_right _ (Metric.ball_subset_ball h))

theorem nearImage_deck (J : AnnularCut) (n : ℤ) (w : ℂ) (ε : ℝ) : nearImage J (deck n w) ε = nearImage J w ε := by
  have key : ∀ (n : ℤ) (w : ℂ), nearImage J (deck n w) ε ⊆ nearImage J w ε := by
    rintro n w _ ⟨z, ⟨hz, hzb⟩, rfl⟩
    refine ⟨deck (-n) z, ⟨?_, ?_⟩, by simp only [logPoint_deck]⟩
    · simpa [AnnularCut.openStrip, deck] using hz
    · have e : deck (-n) z - w = z - deck n w := by rw [deck, deck]; push_cast; ring
      rw [Metric.mem_ball, dist_eq_norm] at hzb ⊢
      rwa [e]
  refine (key n w).antisymm ?_
  have e : deck (-n) (deck n w) = w := by rw [deck, deck]; push_cast; ring
  have h := key (-n) (deck n w)
  rwa [e] at h

/-- Next to a point where the chart is finite the images are bounded. -/
theorem near_bounded (J : AnnularCut) (hJ : J.marked) {w : ℂ} (hw : w.re ∈ Icc 0 J.modulus)
    (hpw : J.logPoint w ≠ pole) : ∃ ε > 0, ∃ z₀ : ℂ, nearImage J w ε ⊆ Metric.closedBall z₀ 1 := by
  obtain ⟨z₀, hz₀⟩ := OnePoint.ne_infty_iff_exists.1 hpw
  have ho : pt '' Metric.ball z₀ 1 ∈ 𝓝 (J.logPoint w) :=
    hz₀ ▸ (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨z₀, Metric.mem_ball_self one_pos, rfl⟩
  have hc := (continuousOn_logPoint J hJ w (mem_closure_openStrip J hJ.2.2.2.1 hw)) ho
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hc
  refine ⟨ε, hε, z₀, ?_⟩
  rintro _ ⟨z, ⟨hz, hzb⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := hsub ⟨hzb, subset_closure hz⟩
  have : value (J.logPoint z) = y := by rw [← e]; rfl
  change value (J.logPoint z) ∈ Metric.closedBall z₀ 1
  rw [this]
  exact Metric.ball_subset_closedBall hy

/-- Deterministic part: if one held mean of a success is not locally integrable, then the lowest bad point is the same
for both, it is off the outer edge, it has lifts on both crossings, it is no lift of a start, and the bad points
stay away from the outer edge. -/
theorem bad_point (hp : p.good) (T : OuterTrial) (hT : T.success)
    (hpole : ∀ i : Bool, pole ∉ (pr T.crossing i).trace)
    (hdiff : ∀ j : Bool, LocallyIntegrable fun x => heldValue p T.data (pr T.crossing j) (!j) x -
      heldValue p T.data (pr T.crossing (!j)) j x)
    (hends : T.data.logPoint (value T.crossing.1.finish) ≠ T.data.logPoint (value T.crossing.2.finish)) (j : Bool)
    (h : ¬ LocallyIntegrable (heldValue p T.data (pr T.crossing j) (!j))) :
    lowest (badStrip T.data (heldValue p T.data (pr T.crossing j) (!j))) =
        lowest (badStrip T.data (heldValue p T.data (pr T.crossing (!j)) j)) ∧
      (lowest (badStrip T.data (heldValue p T.data (pr T.crossing j) (!j)))).re ∈ Ico 0 T.data.modulus ∧
      (∀ i : Bool, ∃ k : ℤ,
        pt (deck k (lowest (badStrip T.data (heldValue p T.data (pr T.crossing j) (!j))))) ∈
          (pr T.crossing i).trace) ∧
      (∀ (n : ℤ) (i : Bool),
        pt (deck n (lowest (badStrip T.data (heldValue p T.data (pr T.crossing j) (!j))))) ≠ T.data.start i) ∧
      ∃ η > 0, ∀ z ∈ badStrip T.data (heldValue p T.data (pr T.crossing j) (!j)), z.re ≤ T.data.modulus - η := by
  obtain ⟨-, hmk, hsep, -, -, -, hcr, -⟩ := hT
  set I := T.data with hI
  set H : Bool → ℂ → ℝ := fun i => heldValue p I (pr T.crossing i) (!i) with hH
  have hH2 : ∀ i : Bool, H (!i) = heldValue p I (pr T.crossing (!i)) i := fun i => by simp [hH]
  have hord := hcr.1
  have hHP : ∀ i : Bool, HeldPath I (pr T.crossing i) (!i) := fun i => by
    cases i
    exacts [⟨T.crossing.2, hord⟩, ⟨T.crossing.1, hord⟩]
  have hmeas := fun i => held_measurable p hp I hmk _ _ (hHP i)
  have hmod : 0 < I.modulus := hmk.2.2.2.1
  have hst : I.stub.trace ⊆ I.fill := fun y hy h => connectedComponentIn_subset _ _ h hy
  have hFT : (0 : ℝ) < fullTurn := by
    have := Real.pi_pos
    unfold fullTurn; positivity
  have hdeck : ∀ (n : ℤ) (K : ℂ → ℝ) (w : ℂ), w ∈ badStrip I K → deck n w ∈ badStrip I K := by
    rintro n K w ⟨hw, hpw, hbad⟩
    refine ⟨by simpa [deck] using hw, by rwa [logPoint_deck], fun ε hε => ?_⟩
    rw [nearImage_deck]
    exact hbad ε hε
  have hper : ∀ z : ℂ, ∃ n : ℤ, (deck n z).im ∈ Ico 0 fullTurn := fun z => by
    refine ⟨-⌊z.im / fullTurn⌋, ?_⟩
    have h1 := (le_div_iff₀ hFT).1 (Int.floor_le (z.im / fullTurn))
    have h2 := (div_lt_iff₀ hFT).1 (Int.lt_floor_add_one (z.im / fullTurn))
    have e : (deck (-⌊z.im / fullTurn⌋) z).im = z.im - ⌊z.im / fullTurn⌋ * fullTurn := by
      simp [deck]; ring
    rw [e]
    constructor <;> nlinarith
  have hsame : ∀ i : Bool, badStrip I (H i) ⊆ badStrip I (H (!i)) := by
    rintro i w ⟨hw, hpw, hbad⟩
    refine ⟨hw, hpw, fun ε hε hint => ?_⟩
    obtain ⟨ε₀, hε₀, z₀, hsub⟩ := near_bounded I hmk hw hpw
    have h1 : IntegrableOn (H (!i)) (nearImage I w (min ε ε₀)) :=
      IntegrableOn.mono_set hint (nearImage_mono I w (min_le_left _ _))
    have h2 : IntegrableOn (fun x => H i x - H (!i) x) (nearImage I w (min ε ε₀)) := by
      have h3 : LocallyIntegrable fun x => H i x - H (!i) x := by
        rw [hH2]
        exact hdiff i
      exact (h3.integrableOn_isCompact (isCompact_closedBall z₀ 1)).mono_set
        ((nearImage_mono I w (min_le_right _ _)).trans hsub)
    have e : H i = H (!i) + fun x => H i x - H (!i) x := by
      funext x
      simp
    refine hbad (min ε ε₀) (lt_min hε hε₀) ?_
    rw [e]
    exact h1.add h2
  have heq : badStrip I (H j) = badStrip I (H (!j)) := by
    refine (hsame j).antisymm ?_
    have h := hsame (!j)
    rwa [Bool.not_not] at h
  have hlift : ∀ i : Bool, ∀ w ∈ badStrip I (H i), ∃ n : ℤ, pt (deck n w) ∈ (pr T.crossing i).trace := by
    rintro i w ⟨hw, hpw, hbad⟩
    by_contra hoff
    push Not at hoff
    obtain ⟨C, hC⟩ := held_bounded p hp I hmk _ _ (hHP i) w hw hoff
    obtain ⟨ε₀, hε₀, z₀, hsub⟩ := near_bounded I hmk hw hpw
    obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhdsWithin_iff.1 hC
    refine hbad (min ε₀ ε₁) (lt_min hε₀ hε₁) ?_
    have hfin : volume (nearImage I w (min ε₀ ε₁)) ≠ ∞ :=
      ((measure_mono ((nearImage_mono I w (min_le_left _ _)).trans hsub)).trans_lt
        measure_closedBall_lt_top).ne
    refine Measure.integrableOn_of_bounded hfin (hmeas i).1.aestronglyMeasurable (M := C) ?_
    have hm : MeasurableSet {x | ¬ ‖H i x‖ ≤ C} :=
      (measurableSet_le (hmeas i).1.norm measurable_const).compl
    rw [ae_iff, Measure.restrict_apply hm]
    refine measure_mono_null (fun x hx => ?_) measure_empty
    obtain ⟨hx, z, ⟨hz, hzb⟩, e⟩ := hx
    exact hx (e ▸ hb ⟨Metric.ball_subset_ball (min_le_right _ _) hzb, hz⟩)
  have hne : (badStrip I (H j)).Nonempty := by
    by_contra hne
    refine h fun x => ?_
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    set Q : Set ℂ := Icc 0 I.modulus ×ℂ Icc 0 fullTurn with hQ
    set C : Set ℂ := Q ∩ I.logPoint ⁻¹' (pt '' Metric.closedBall x 1) with hC
    have hQc : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
    have hQs : Q ⊆ closure I.openStrip := fun w hw => mem_closure_openStrip I hmod hw.1
    have hCc : IsCompact C :=
      hQc.of_isClosed_subset (((continuousOn_logPoint I hmk).mono hQs).preimage_isClosed_of_isClosed
        hQc.isClosed ((isCompact_closedBall x 1).image OnePoint.continuous_coe).isClosed) inter_subset_left
    have hloc : ∀ w ∈ C, ∃ ε > 0, IntegrableOn (H j) (nearImage I w ε) := by
      intro w hw
      by_contra hn
      push Not at hn
      obtain ⟨y, -, e⟩ := hw.2
      exact hne ⟨w, hw.1.1, e ▸ OnePoint.coe_ne_infty y, hn⟩
    choose ε hε hi using hloc
    obtain ⟨t, ht⟩ := hCc.elim_nhds_subcover' (fun w hw => Metric.ball w (ε w hw))
      (fun w hw => Metric.ball_mem_nhds w (hε w hw))
    obtain ⟨c, hc⟩ := (hmeas j).2
    have hcover : Metric.closedBall x 1 ⊆ (Metric.closedBall x 1 ∩ {y | H j y = c}) ∪
        ⋃ w ∈ t, nearImage I w (ε w w.2) := by
      intro y hy
      by_cases e : H j y = c
      · exact Or.inl ⟨hy, e⟩
      right
      have him : y ∈ (fun z => value (I.logPoint z)) '' I.openStrip := by_contra fun hn => e (hc y hn)
      obtain ⟨z, hz, rfl⟩ := him
      obtain ⟨n, hn⟩ := hper z
      have hz' : deck n z ∈ I.openStrip := by simpa [AnnularCut.openStrip, deck] using hz
      have hlp : I.logPoint z = pt (value (I.logPoint z)) := by
        have h1 : I.logPoint z ≠ pole := fun e => pole_notMem_outer I hmk (e ▸ (logPoint_mem_region I hmk hz).1)
        obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h1
        rw [← hv]
        rfl
      have hzC : deck n z ∈ C := by
        refine ⟨⟨Ioo_subset_Icc_self hz', Ico_subset_Icc_self hn⟩, ?_⟩
        show I.logPoint (deck n z) ∈ pt '' Metric.closedBall x 1
        rw [logPoint_deck, hlp]
        exact mem_image_of_mem _ hy
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hzC)
      exact mem_iUnion₂.2 ⟨w, hw, deck n z, ⟨hz', hzw⟩, by simp only [logPoint_deck]⟩
    refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hcover
    · have hm : MeasurableSet (Metric.closedBall x 1 ∩ {y | H j y = c}) :=
        measurableSet_closedBall.inter ((hmeas j).1 (measurableSet_singleton c))
      have hfin : volume (Metric.closedBall x 1 ∩ {y | H j y = c}) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
      exact (integrableOn_const (C := c) hfin).congr_fun (fun y hy => hy.2.symm) hm
    · exact (integrableOn_finset_iUnion).2 fun w _ => hi w w.2
  have heta : ∃ η > 0, ∀ z ∈ badStrip I (H j), z.re ≤ I.modulus - η := by
    by_contra hn
    push Not at hn
    choose z hz hzr using fun k : ℕ => hn (1 / ((k : ℝ) + 1)) (by positivity)
    have hF : ∀ i : Bool, IsCompact (pt ⁻¹' (pr T.crossing i).trace) := fun i => by
      have e : pt '' (pt ⁻¹' (pr T.crossing i).trace) = (pr T.crossing i).trace :=
        image_preimage_eq_of_subset fun y hy =>
          OnePoint.ne_infty_iff_exists.1 fun e => hpole i (by rw [show (pole : Sph) = y from e.symm]; exact hy)
      refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isCompact_iff.2 ?_
      show IsCompact (pt '' (pt ⁻¹' (pr T.crossing i).trace))
      rw [e]
      exact isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)
    choose n0 hn0 using fun k => hlift j (z k) (hz k)
    choose n1 hn1 using fun k => hlift (!j) (z k) (heq ▸ hz k)
    obtain ⟨a, ha, φ, hφ, hlim⟩ := (hF j).tendsto_subseq (x := fun k => deck (n0 k) (z k)) hn0
    obtain ⟨b, hb, ψ, hψ, hlim'⟩ := (hF (!j)).tendsto_subseq (x := fun k => deck (n1 (φ k)) (z (φ k)))
      (fun k => hn1 (φ k))
    have hre : Tendsto (fun k => (z k).re) atTop (𝓝 I.modulus) := by
      have h1 : Tendsto (fun k : ℕ => I.modulus - 1 / ((k : ℝ) + 1)) atTop (𝓝 (I.modulus - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => (hzr k).le)
        fun k => (hz k).1.2
    have har : a.re = I.modulus := by
      refine tendsto_nhds_unique ((Complex.continuous_re.tendsto a).comp hlim) ?_
      refine (hre.comp hφ.tendsto_atTop).congr fun k => ?_
      simp [deck]
    have hbr : b.re = I.modulus := by
      refine tendsto_nhds_unique ((Complex.continuous_re.tendsto b).comp hlim') ?_
      refine (hre.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).congr fun k => ?_
      simp [deck]
    have hfinish : ∀ (i : Bool) (c : ℂ), pt c ∈ (pr T.crossing i).trace → c.re = I.modulus →
        value (pr T.crossing i).finish = c := by
      intro i c hc hcr'
      obtain ⟨s, hs, e⟩ := hc
      have h1 : (pr T.crossing i).firstTime I.oneEdge = 1 := (hord.1 i).2.2.2.2.1
      have h2 : (pr T.crossing i).firstTime I.oneEdge ≤ s := by
        refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hs, ?_⟩)
        · rintro v (rfl | hv)
          exacts [zero_le_one, hv.1.1]
        · rw [e]
          exact ⟨c, hcr', rfl⟩
      have h3 : s = 1 := le_antisymm hs.2 (h1 ▸ h2)
      change value ((pr T.crossing i).run 1) = c
      rw [← h3, e]
      rfl
    have hlp : I.logPoint a = I.logPoint b := by
      have hcont : ∀ (c : ℂ), c.re = I.modulus → ∀ f : ℕ → ℂ, Tendsto f atTop (𝓝 c) →
          (∀ k, (f k).re ∈ Icc 0 I.modulus) → Tendsto (fun k => I.logPoint (f k)) atTop (𝓝 (I.logPoint c)) := by
        intro c hc f hf hfr
        refine (continuousOn_logPoint I hmk c (mem_closure_openStrip I hmod (by rw [hc]; exact ⟨hmod.le, le_rfl⟩))).tendsto.comp ?_
        exact tendsto_nhdsWithin_iff.2 ⟨hf, Eventually.of_forall fun k => mem_closure_openStrip I hmod (hfr k)⟩
      have h1 := hcont a har _ (hlim.comp hψ.tendsto_atTop) fun k => by
        simpa [deck] using (hz (φ (ψ k))).1
      have h2 := hcont b hbr _ hlim' fun k => by
        simpa [deck] using (hz (φ (ψ k))).1
      refine tendsto_nhds_unique (h1.congr fun k => ?_) h2
      simp only [Function.comp_apply, logPoint_deck]
    rw [← hfinish j a ha har, ← hfinish (!j) b hb hbr] at hlp
    cases j
    exacts [hends hlp, hends hlp.symm]
  obtain ⟨η, hη, hηr⟩ := heta
  have hex : ∃ w, w ∈ badStrip I (H j) ∧ w.im ∈ Ico 0 fullTurn ∧
      ∀ w' ∈ badStrip I (H j), w'.im ∈ Ico 0 fullTurn → w.im < w'.im ∨ (w.im = w'.im ∧ w.re ≤ w'.re) := by
    set K : Set ℂ := {w | w ∈ badStrip I (H j) ∧ w.im ∈ Icc 0 fullTurn} with hK
    obtain ⟨z, hz⟩ := hne
    obtain ⟨n, hn⟩ := hper z
    have hzK : deck n z ∈ K := ⟨hdeck n _ z hz, Ico_subset_Icc_self hn⟩
    have hKQ : K ⊆ Icc 0 (I.modulus - η) ×ℂ Icc 0 fullTurn := fun w hw => ⟨⟨hw.1.1.1, hηr w hw.1⟩, hw.2⟩
    have hKcl : IsClosed K := by
      refine isClosed_of_closure_subset fun w hw => ?_
      have hwQ := closure_minimal hKQ (isClosed_Icc.reProdIm isClosed_Icc) hw
      have hwre : w.re ∈ Icc 0 I.modulus := ⟨hwQ.1.1, by linarith [hwQ.1.2]⟩
      refine ⟨⟨hwre, logPoint_ne_pole_of I hmk hst ⟨hwre.1, by linarith [hwQ.1.2]⟩, fun ε hε hint => ?_⟩, hwQ.2⟩
      obtain ⟨w', hw', hd⟩ := Metric.mem_closure_iff.1 hw (ε / 2) (half_pos hε)
      refine hw'.1.2.2 (ε / 2) (half_pos hε) (IntegrableOn.mono_set hint (image_mono ?_))
      refine inter_subset_inter_right _ (Metric.ball_subset_ball' ?_)
      rw [dist_comm]
      linarith
    have hKc : IsCompact K :=
      (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset hKcl hKQ
    obtain ⟨m, hm, hmin⟩ := hKc.exists_isMinOn ⟨_, hzK⟩ Complex.continuous_im.continuousOn
    have hK2 : IsCompact (K ∩ {w | w.im = m.im}) :=
      hKc.inter_right (isClosed_eq Complex.continuous_im continuous_const)
    obtain ⟨m', hm', hmin'⟩ := hK2.exists_isMinOn ⟨m, hm, rfl⟩ Complex.continuous_re.continuousOn
    have hlt : m.im < fullTurn := (isMinOn_iff.1 hmin _ hzK).trans_lt hn.2
    refine ⟨m', hm'.1.1, ⟨hm'.1.2.1, by rw [hm'.2]; exact hlt⟩, fun w' hw' hi => ?_⟩
    have hw'K : w' ∈ K := ⟨hw', Ico_subset_Icc_self hi⟩
    have h1 : m.im ≤ w'.im := isMinOn_iff.1 hmin _ hw'K
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl (hm'.2 ▸ h1)
    · exact Or.inr ⟨hm'.2.trans h1, isMinOn_iff.1 hmin' _ ⟨hw'K, h1.symm⟩⟩
  have hspec : lowest (badStrip I (H j)) ∈ badStrip I (H j) := (Classical.epsilon_spec hex).1
  set w := lowest (badStrip I (H j)) with hw
  have hboth : ∀ i : Bool, ∃ k : ℤ, pt (deck k w) ∈ (pr T.crossing i).trace := fun i => by
    rcases Bool.eq_or_eq_not i j with rfl | rfl
    · exact hlift _ w hspec
    · exact hlift _ w (heq ▸ hspec)
  have hre : w.re ∈ Ico 0 I.modulus := ⟨hspec.1.1, by linarith [hηr w hspec]⟩
  refine ⟨?_, hre, hboth, fun n i e => ?_, η, hη, hηr⟩
  · change w = lowest (badStrip I (heldValue p I (pr T.crossing (!j)) j))
    rw [← hH2, ← heq]
  obtain ⟨k, hk⟩ := hboth (!i)
  obtain ⟨s, hs, es⟩ := hk
  have hstart : ∀ b : Bool, I.start b = pt (((if b then I.force else I.driver : ℝ) : ℂ) * Complex.I) := fun b => by
    cases b <;> rfl
  have hde : deck n w = (((if i then I.force else I.driver : ℝ) : ℂ) * Complex.I) :=
    OnePoint.coe_injective (e.trans (hstart i))
  have hwre : w.re = 0 := by
    have h1 := congrArg Complex.re hde
    simpa [deck] using h1
  rcases hs.1.lt_or_eq with h0 | h0
  swap
  · have h1 : (pr T.crossing (!i)).start = I.start (!i) := (hord.1 (!i)).2.1
    have h2 : pt (deck k w) = I.start (!i) := by
      rw [← es, ← h0]
      exact h1
    have h3 : deck k w = (((if (!i) then I.force else I.driver : ℝ) : ℂ) * Complex.I) :=
      OnePoint.coe_injective (h2.trans (hstart _))
    have h4 := congrArg Complex.im h3
    have h5 := congrArg Complex.im hde
    have h6 : (deck k w).im - (deck n w).im = fullTurn * ((k - n : ℤ) : ℝ) := by
      simp [deck]; ring
    have h7 : I.force - I.driver ∈ Ioo 0 fullTurn := hsep
    have h8 : fullTurn * ((k - n : ℤ) : ℝ) = I.force - I.driver ∨
        fullTurn * ((k - n : ℤ) : ℝ) = -(I.force - I.driver) := by
      rw [← h6, h4, h5]
      cases i
      · left; simp
      · right; simp
    rcases h8 with h8 | h8
    · have a1 : (0 : ℝ) < ((k - n : ℤ) : ℝ) := by nlinarith [h7.1]
      have a2 : ((k - n : ℤ) : ℝ) < 1 := by nlinarith [h7.2]
      have b1 : 0 < k - n := by exact_mod_cast a1
      have b2 : k - n < 1 := by exact_mod_cast a2
      omega
    · have a1 : ((k - n : ℤ) : ℝ) < 0 := by nlinarith [h7.1]
      have a2 : (-1 : ℝ) < ((k - n : ℤ) : ℝ) := by nlinarith [h7.2]
      have b1 : k - n < 0 := by exact_mod_cast a1
      have b2 : -1 < k - n := by exact_mod_cast a2
      omega
  rcases hs.2.lt_or_eq with h1 | h1
  · have h2 := (hord.1 (!i)).2.2.2.2.2 (k - n) i
    refine h2 ?_
    have h3 : deck (k - n) (value (I.start i)) = deck k w := by
      have h4 : value (I.start i) = deck n w := by
        rw [hde, hstart]
        rfl
      rw [h4, deck, deck, deck]
      push_cast; ring
    rw [h3]
    exact ⟨s, ⟨h0, h1⟩, es⟩
  · have h2 : (pr T.crossing (!i)).finish ∈ I.oneEdge := (hord.1 (!i)).2.2.1
    have h3 : pt (deck k w) ∈ I.oneEdge := by
      rw [← es, h1]
      exact h2
    obtain ⟨c, hc, e3⟩ := h3
    have h4 : c = deck k w := OnePoint.coe_injective e3
    rw [h4] at hc
    have h5 : w.re = I.modulus := by simpa [deck] using hc
    linarith

/-- The held mean is measurable in the data and the point, for every law of good data (no Borel set is needed). Good
data have the marks of the stub and a proper full path: then the strip crossing of the full path is unique, which for
a cut that is only marked is not known (group L); `heldCross` picks one. -/
theorem held_aemeasurable (hp : p.good) (j : Bool) (M : Measure Held) [SFinite M]
    (h : ∀ᵐ z ∂M, z.2.1.marked ∧ z.2.1.stubMark ∧ z.2.2 ∈ properCurves ∧
      HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)) :
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2)
      (M.prod volume) := by
  sorry

/-- The held mean has, for every law of cuts and held crossings, a version measurable in them and the point. It is as
`held_aemeasurable` with the held crossing given in place of the full path, so that no crossing is selected. -/
theorem held_version (hp : p.good) (second : Bool) (τ : Measure (AnnularCut × Curve)) [SFinite τ] :
    ∃ g : (AnnularCut × Curve) × ℂ → ℝ, Measurable g ∧
      ∀ᵐ w ∂τ, w.1.marked → HeldPath w.1 w.2 second → ∀ᵐ x, g (w, x) = heldValue p w.1 w.2 second x := by
  sorry

/-- The failure of integrability is measurable in the cut and the held crossing, and so is the lowest bad point as
long as the bad points stay away from the outer edge (whether a compact box meets them is then a countable test). -/
theorem bad_measurable (hp : p.good) (second : Bool) (τ : Measure (AnnularCut × Curve)) [SFinite τ] :
    ∃ s : AnnularCut × Curve → ℂ, Measurable s ∧ ∃ b : Set (AnnularCut × Curve), MeasurableSet b ∧
      ∀ᵐ w ∂τ, w.1.marked → HeldPath w.1 w.2 second →
        (w ∈ b ↔ ¬ LocallyIntegrable (heldValue p w.1 w.2 second)) ∧
          ((∃ η > 0, ∀ z ∈ badStrip w.1 (heldValue p w.1 w.2 second), z.re ≤ w.1.modulus - η) →
            s w = lowest (badStrip w.1 (heldValue p w.1 w.2 second))) := by
  obtain ⟨g, hg, hgae⟩ := held_version p hp second τ
  obtain ⟨m, hm, hmae⟩ := logPoint_version (τ.map Prod.fst)
  replace hmae : ∀ᵐ w ∂τ, w.1.marked → ∀ z ∈ w.1.openStrip, m (w.1, z) = value (w.1.logPoint z) :=
    ae_of_ae_map measurable_fst.aemeasurable hmae
  set G : AnnularCut × Curve → Prop := fun w => w.1.marked ∧ HeldPath w.1 w.2 second with hG
  set f : AnnularCut × Curve → ℂ → ℂ := fun w z => value (w.1.logPoint z) with hf
  set Λ : AnnularCut × Curve → Set ℂ → ℝ≥0∞ := fun w V =>
    ∫⁻ x in f w '' (w.1.openStrip ∩ V), ‖g (w, x)‖ₑ with hΛ
  set M : AnnularCut × Curve → ℝ := fun w => w.1.modulus with hMdef
  have hM : Measurable M := measurable_cut_modulus.comp measurable_fst
  have hopen : ∀ I : AnnularCut, IsOpen I.openStrip := fun I => isOpen_Ioo.preimage Complex.continuous_re
  have hΛm : ∀ V, IsOpen V → ∃ l : AnnularCut × Curve → ℝ≥0∞, Measurable l ∧ ∀ᵐ w ∂τ, G w → Λ w V = l w := by
    intro V hV
    set d : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hd
    set E : Set ((AnnularCut × Curve) × ℂ) := ⋃ (i : ℕ) (r : ℚ), {q | 0 < (r : ℝ) ∧
      Metric.closedBall (d i) r ⊆ V ∧ (r : ℝ) < (d i).re ∧ (d i).re + r < M q.1 ∧
      ∀ k : ℕ, ∃ n : ℕ, d n ∈ Metric.closedBall (d i) r ∧ dist (m (q.1.1, d n)) q.2 < 1 / ((k : ℝ) + 1)} with hE
    have hEm : MeasurableSet E := by
      refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun r => measurableSet_setOf.2 ?_
      refine measurable_const.and (measurable_const.and (measurable_const.and (Measurable.and ?_ ?_)))
      · exact measurableSet_setOf.1 (measurableSet_lt measurable_const (hM.comp measurable_fst))
      · refine Measurable.forall fun k => Measurable.exists fun n => measurable_const.and ?_
        exact measurableSet_setOf.1 (measurableSet_lt
          ((hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)).dist measurable_snd)
          measurable_const)
    refine ⟨fun w => ∫⁻ x, E.indicator (fun q => ‖g q‖ₑ) (w, x), (hg.enorm.indicator hEm).lintegral_prod_right', ?_⟩
    filter_upwards [hmae] with w hw hGw
    have hfm : ∀ z ∈ w.1.openStrip, m (w.1, z) = f w z := hw hGw.1
    have hst : w.1.stub.trace ⊆ w.1.fill := fun y hy h => connectedComponentIn_subset _ _ h hy
    have hcont : ∀ z ∈ w.1.openStrip, ContinuousAt (f w) z := by
      intro z hz
      have h1 : ContinuousAt w.1.logPoint z :=
        (continuousOn_logPoint w.1 hGw.1).continuousAt
          (mem_of_superset ((hopen w.1).mem_nhds hz) subset_closure)
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1
        (logPoint_ne_pole_of w.1 hGw.1 hst ⟨hz.1.le, hz.2⟩)
      have h2 : ContinuousAt value (w.1.logPoint z) := by
        rw [← hy]
        exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).continuousAt_iff.1
          (show ContinuousAt (fun u : ℂ => value (pt u)) y from continuousAt_id)
      exact h2.comp h1
    have himg : f w '' (w.1.openStrip ∩ V) = Prod.mk w ⁻¹' E := by
      ext x
      simp only [mem_preimage, hE, mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 ((hopen w.1).inter hV) z hz
        obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 4 by positivity)
        obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z hr0
        rw [← hd] at hi
        have hb : Metric.closedBall (d i) r ⊆ w.1.openStrip ∩ V := fun y hy => hsub (by
          rw [Metric.mem_closedBall] at hy
          have h1 := dist_triangle_right y z (d i)
          rw [Metric.mem_ball]; linarith)
        have h1 := (hb (show d i - ((r : ℝ) : ℂ) ∈ Metric.closedBall (d i) r by
          simp [abs_of_pos hr0])).1.1
        have h2 := (hb (show d i + ((r : ℝ) : ℂ) ∈ Metric.closedBall (d i) r by
          simp [abs_of_pos hr0])).1.2
        rw [Complex.sub_re, Complex.ofReal_re] at h1
        rw [Complex.add_re, Complex.ofReal_re] at h2
        refine ⟨i, r, hr0, hb.trans inter_subset_right, by linarith, h2, fun k => ?_⟩
        obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 (hcont z hz.1) (1 / ((k : ℝ) + 1)) (by positivity)
        obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z
          (lt_min hε (sub_pos.2 hi))
        rw [← hd] at hn
        have hnb : d n ∈ Metric.closedBall (d i) r := by
          rw [Metric.mem_closedBall]
          have h3 := dist_triangle_left (d n) (d i) z
          have h4 := hn.trans_le (min_le_right _ _)
          linarith
        refine ⟨n, hnb, ?_⟩
        rw [hfm _ (hb hnb).1]
        exact h (by rw [dist_comm]; exact hn.trans_le (min_le_left _ _))
      · rintro ⟨i, r, hr0, hrV, h1, h2, h⟩
        have hb : Metric.closedBall (d i) r ⊆ w.1.openStrip ∩ V := fun y hy => by
          refine ⟨?_, hrV hy⟩
          have h3 := (Complex.abs_re_le_norm (y - d i)).trans (mem_closedBall_iff_norm.1 hy)
          rw [Complex.sub_re, abs_le] at h3
          exact ⟨by linarith [h3.1], by change y.re < M w; linarith [h3.2]⟩
        choose n hn hdist using h
        obtain ⟨z, hz, φ, hφ, hlim⟩ := (isCompact_closedBall (d i) (r : ℝ)).tendsto_subseq hn
        refine ⟨z, hb hz, ?_⟩
        have h3 : Tendsto (fun k => f w (d (n (φ k)))) atTop (𝓝 (f w z)) :=
          (hcont z (hb hz).1).tendsto.comp hlim
        have h4 : Tendsto (fun k => f w (d (n (φ k)))) atTop (𝓝 x) := by
          rw [tendsto_iff_dist_tendsto_zero]
          refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
          rw [← hfm _ (hb (hn _)).1]
          exact (hdist (φ k)).le
        exact tendsto_nhds_unique h3 h4
    change ∫⁻ x in f w '' (w.1.openStrip ∩ V), ‖g (w, x)‖ₑ = _
    rw [himg, ← lintegral_indicator (measurable_prodMk_left hEm)]
    rfl
  obtain ⟨s, hs, hsae⟩ := exists_lowest_bad τ G Λ (fun w => by simp [hΛ])
    (fun w U V h => lintegral_mono_set (image_mono (inter_subset_inter_right _ h)))
    (fun w U V => by
      simp only [hΛ, inter_union_distrib_left, image_union]
      exact lintegral_union_le _ _ _) hΛm M hM
  set b : Set (AnnularCut × Curve) := {w | ∃ n : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) n, ‖g (w, x)‖ₑ = ∞} with hb
  have hbm : MeasurableSet b := by
    rw [hb, setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun
      (Measurable.lintegral_prod_right' (ν := volume.restrict (Metric.closedBall (0 : ℂ) n)) hg.enorm)
      measurable_const
  refine ⟨s, hs, b, hbm, ?_⟩
  filter_upwards [hgae, hsae] with w hgw hsw hmk hHP
  have hae := hgw hmk hHP
  set H := heldValue p w.1 w.2 second with hH
  have hint : ∀ S, IntegrableOn H S ↔ ∫⁻ x in S, ‖g (w, x)‖ₑ < ∞ := fun S => by
    have h : IntegrableOn H S ↔ IntegrableOn (fun x => g (w, x)) S :=
      integrable_congr (ae_restrict_of_ae (hae.mono fun x h => h.symm))
    rw [h]
    exact ⟨fun h => h.2, fun h => ⟨(hg.comp measurable_prodMk_left).aestronglyMeasurable, h⟩⟩
  have htop : ∀ S, ∫⁻ x in S, ‖g (w, x)‖ₑ = ∞ ↔ ¬ IntegrableOn H S := fun S => by
    rw [hint, lt_top_iff_ne_top, not_not]
  refine ⟨?_, fun ⟨η, hη, hηr⟩ => ?_⟩
  · change (∃ n : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) n, ‖g (w, x)‖ₑ = ∞) ↔ ¬ LocallyIntegrable H
    simp only [htop]
    rw [← not_forall, not_iff_not]
    constructor
    · intro h x
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨Metric.closedBall 0 n, mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa using hn))
        Metric.ball_subset_closedBall, h n⟩
    · intro h n
      exact h.integrableOn_isCompact (isCompact_closedBall _ _)
  · have hb' : ∀ z ε, Λ w (Metric.ball z ε) = ∞ ↔ ¬ IntegrableOn H (nearImage w.1 z ε) := fun z ε => htop _
    have hK : ∀ z : ℂ, (∀ ε > 0, Λ w (Metric.ball z ε) = ∞) → z.re ∈ Icc 0 w.1.modulus := by
      intro z hz
      by_contra hn
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1
        (isClosed_Icc.preimage Complex.continuous_re).isOpen_compl z hn
      have e : w.1.openStrip ∩ Metric.ball z ε = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hsub hy.2 (Ioo_subset_Icc_self hy.1)
      have := hz ε hε
      simp [hΛ, e] at this
    have hst : w.1.stub.trace ⊆ w.1.fill := fun y hy h => connectedComponentIn_subset _ _ h hy
    have heq : badStrip w.1 H = {z | (∀ ε > 0, Λ w (Metric.ball z ε) = ∞) ∧ z.re < M w} := by
      ext z
      constructor
      · intro hz
        refine ⟨fun ε hε => (hb' z ε).2 (hz.2.2 ε hε), ?_⟩
        have := hηr z hz
        change z.re < w.1.modulus
        linarith
      · rintro ⟨hz, hlt⟩
        have h := hK z hz
        exact ⟨h, logPoint_ne_pole_of w.1 hmk hst ⟨h.1, hlt⟩, fun ε hε => (hb' z ε).1 (hz ε hε)⟩
    rw [heq]
    refine hsw ⟨hmk, hHP⟩ η hη fun z hz => ⟨(hK z hz).1, fun hlt => ?_⟩
    exact hηr z (heq ▸ ⟨hz, hlt⟩)

/-- The success laws of a true decoration have moving laws. The field of the decoration does not enter a moving law, so
it can be taken to be zero. -/
theorem moving_exists (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∃ ρ κ, MovingLaw p (S.R δ u D) j ρ κ := by
  classical
  set δ0 : Decor := ⟨δ.dec, fun _ => 0⟩ with hδ0
  set g : OuterTrial → OuterTrial := fun x => if x.test = true then withField 0 x else x with hg
  have hgm : Measurable g :=
    Measurable.ite measurableSet_trial_test (measurable_withField measurable_const measurable_id) measurable_id
  have htr : S.trial δ0 u D = g ∘ S.trial δ u D := by
    funext ω
    change trialMap e δ0 u D (S.X ω) (S.Γ ω) (S.U ω) = g (trialMap e δ u D (S.X ω) (S.Γ ω) (S.U ω))
    unfold trialMap
    by_cases h : Succeeds e δ u D (S.X ω) (S.Γ ω)
    · have h0 : Succeeds e δ0 u D (S.X ω) (S.Γ ω) := h
      rw [dif_pos h, dif_pos h0]
      rfl
    · have h0 : ¬ Succeeds e δ0 u D (S.X ω) (S.Γ ω) := h
      rw [dif_neg h, dif_neg h0]
      rfl
  have hae0 : AEMeasurable (S.trial δ0 u D) S.μ := htr ▸ hgm.comp_aemeasurable hae
  obtain ⟨ρ, κ, hρ, hκ, hκm, hlaw, hflow⟩ :=
    moving_of_true p P hp hP u hu δ0 hm measurable_const ht J hJ e S D hae0 j
  refine ⟨ρ, κ, hρ, hκ, hκm, fun A B hA hB => ?_, hflow⟩
  rw [← hlaw A B hA hB]
  have hR : S.R δ0 u D = (S.R δ u D).map g := by
    unfold Source.R
    rw [htr, AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hae]
  have hE : MeasurableSet {x : OuterTrial | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} :=
    (((measurable_seenOf j) hA).inter (((measurable_pr (!j)).comp measurable_trial_crossing) hB)).inter
      measurableSet_trial_test
  rw [hR, Measure.map_apply hgm hE]
  congr 1
  ext x
  by_cases h : x.test = true
  · have e1 : g x = withField 0 x := if_pos h
    rw [mem_preimage, e1]
    rfl
  · have e1 : g x = x := if_neg h
    rw [mem_preimage, e1]

/-- Where the moving line may pass through a fixed point `ζ` (`A` the held line). -/
def Meets (I : AnnularCut) (A : Curve) (second : Bool) (ζ : ℂ) : Prop :=
  (pt ζ ∈ A.trace ∧ pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace) ∨
    (ζ.re = 0 ∧ second = true ∧ ζ.im ∈ Ioo I.driver (I.driver + fullTurn) ∧
      (pt ζ ∈ A.trace ∨ pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace))

theorem misses_at (hp : p.good) (I : AnnularCut) (hI : I.marked) (second : Bool) (A : Curve)
    (hA : HeldPath I A second) (ν : Measure Curve) [IsProbabilityMeasure ν] (h : FlowPart I p A second ν)
    (ζ : ℂ) (h0 : ζ.re ∈ Ico 0 I.modulus) (hs : pt ζ ≠ I.start second) :
    ∀ᵐ B ∂ν, pt ζ ∈ B.trace → Meets I A second ζ := by
  rcases h0.1.lt_or_eq with h1 | h1
  · exact ((flowPart_misses p hp I hI second A hA ν h).1 ζ ⟨h1, h0.2⟩).mono fun B h2 h3 => Or.inl (h2 h3)
  · refine (flowPart_misses_bank' p hp I hI second A hA ν h ζ h1.symm hs).mono fun B h2 h3 => ?_
    exact (h2 h3).imp id fun h4 => ⟨h1.symm, h4⟩

/-- **No lift for ever.** A point whose lifts the two lines visit only under `Meets` has no lift on the first line:
above `force` one gets the next lift for ever, below `force - 2π` the lift before for ever, and between these two
heights the first line keeps off the bank. -/
theorem no_lift (I : AnnularCut) (hsep : I.separated) (X : DirectedPair) (o : I.ordered X) (hpl : pole ∉ X.1.trace)
    (w : ℂ) (hw : ∀ n : ℤ, pt (deck n w) ≠ I.start false)
    (h1 : ∀ n : ℤ, pt (deck n w) ∈ X.1.trace → Meets I X.2 false (deck n w))
    (h2 : ∀ n : ℤ, pt (deck n w) ∈ X.2.trace → Meets I X.1 true (deck n w)) (k : ℤ) : pt (deck k w) ∉ X.1.trace := by
  intro hk
  have tp : 0 < fullTurn := by unfold fullTurn; positivity
  have hsep' : I.force - I.driver ∈ Ioo 0 fullTurn := hsep
  have up : ∀ n : ℤ, deck n w - (if false = true then 1 else -1) * (fullTurn * Complex.I) = deck (n + 1) w :=
    fun n => by
      simp only [deck, Bool.false_eq_true, ite_false]; push_cast; ring
  have dn : ∀ n : ℤ, deck n w - (if true = true then 1 else -1) * (fullTurn * Complex.I) = deck (n - 1) w :=
    fun n => by
      simp only [deck, ite_true]; push_cast; ring
  have im : ∀ n : ℤ, (deck n w).im = w.im + fullTurn * n := fun n => by simp [deck]
  have re : ∀ n : ℤ, (deck n w).re = w.re := fun n => by simp [deck]
  have a1 : ∀ n : ℤ, pt (deck n w) ∈ X.1.trace → pt (deck n w) ∈ X.2.trace ∧ pt (deck (n + 1) w) ∈ X.2.trace := by
    intro n h
    rcases h1 n h with h | h
    · rwa [up] at h
    · exact absurd h.2.1 (by simp)
  have a2 : ∀ n : ℤ, pt (deck n w) ∈ X.2.trace → ¬ (w.re = 0 ∧ (deck n w).im ∈ Ioo I.driver (I.driver + fullTurn)) →
      pt (deck n w) ∈ X.1.trace ∧ pt (deck (n - 1) w) ∈ X.1.trace := by
    intro n h h'
    rcases h2 n h with h | h
    · rwa [dn] at h
    · exact absurd ⟨(re n).symm.trans h.1, h.2.2.1⟩ h'
  have hK : IsCompact (pt ⁻¹' X.1.trace) := by
    have h3 : IsCompact X.1.trace := isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' h3 fun y hy => ?_
    induction y using OnePoint.rec with
    | infty => exact absurd hy hpl
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have bdd : ∀ n : ℤ, pt (deck n w) ∈ X.1.trace → |w.im + fullTurn * n| ≤ R := fun n h => by
    rw [← im]; exact (Complex.abs_im_le_norm _).trans (hR _ h)
  have far : ∀ c : ℝ, ∃ m : ℕ, R < fullTurn * m + c := fun c => by
    obtain ⟨m, hm⟩ := exists_nat_gt ((R - c) / fullTurn)
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ tp] at hm; linarith
  by_cases hc : w.re = 0 ∧ (deck k w).im < I.force
  · have h0 : (deck k w).im < I.force - fullTurn := by
      by_contra h3
      have h4 : deck k w = ((deck k w).im : ℂ) * Complex.I := Complex.ext (by simp [re, hc.1]) (by simp)
      refine Set.disjoint_left.1 o.2.1 ⟨hk, fun h' => hw k ?_⟩
        ⟨_, ⟨(deck k w).im, ⟨not_lt.1 h3, hc.2.le⟩, rfl⟩, congrArg pt h4.symm⟩
      exact (mem_singleton_iff.1 h').trans (o.1 false).2.1
    have all : ∀ m : ℕ, pt (deck (k - m) w) ∈ X.1.trace := by
      intro m
      induction m with
      | zero => simpa using hk
      | succ m ih =>
        have h3 := (a2 _ (a1 _ ih).1 fun h => by
          have h4 := h.2.1
          rw [im] at h4 h0
          push_cast at h4
          have : 0 ≤ fullTurn * (m : ℝ) := by positivity
          linarith [hsep'.2]).2
        rwa [show k - ((m + 1 : ℕ) : ℤ) = k - m - 1 by push_cast; ring]
    obtain ⟨m, hm⟩ := far (-(w.im + fullTurn * k))
    have h3 := bdd _ (all m)
    have h4 := neg_abs_le (w.im + fullTurn * ((k - m : ℤ) : ℝ))
    push_cast at h3 h4
    linarith
  · have all : ∀ m : ℕ, pt (deck (k + m) w) ∈ X.1.trace := by
      intro m
      induction m with
      | zero => simpa using hk
      | succ m ih =>
        have h3 := (a2 _ (a1 _ ih).2 fun h => by
          refine hc ⟨h.1, ?_⟩
          have h4 := h.2.2
          rw [im] at h4 ⊢
          push_cast at h4
          have : 0 ≤ fullTurn * (m : ℝ) := by positivity
          linarith [hsep'.1]).1
        rwa [show k + ((m + 1 : ℕ) : ℤ) = k + m + 1 by push_cast; ring]
    obtain ⟨m, hm⟩ := far (w.im + fullTurn * k)
    have h3 := bdd _ (all m)
    have h4 := le_abs_self (w.im + fullTurn * ((k + m : ℤ) : ℝ))
    push_cast at h3 h4
    linarith

/-- A property of the two crossings which the moving law gives almost surely holds on success. -/
theorem ae_of_moving (R : Measure OuterTrial) [IsFiniteMeasure R] (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p R j ρ κ)
    (N : Set ((AnnularCut × Curve) × Curve)) (hN : MeasurableSet N)
    (h : ∀ᵐ z ∂ρ, ∀ᵐ B ∂(κ (z.1, z.2.2)).restrict (Tests z.1 z.2.2 (!j)), ((z.1, z.2.2), B) ∉ N) :
    ∀ᵐ x ∂onSuccess R, ((x.data, pr x.crossing j), pr x.crossing (!j)) ∉ N := by
  have := hML.1
  have hproj : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hk := hML.2.2.1
  set k := hk.mk _ with hkdef
  have hkm : Measurable fun z : Seen => k (z.1, z.2.2) := hk.measurable_mk.comp hproj
  let K : Kernel Seen Curve :=
    ⟨fun z => if k (z.1, z.2.2) univ ≤ 1 then k (z.1, z.2.2) else 0,
      Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hkm) measurable_const)
        hkm measurable_const⟩
  have : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, fun z => by
    change (if k (z.1, z.2.2) univ ≤ 1 then k (z.1, z.2.2) else 0) univ ≤ 1
    split_ifs with h1
    · exact h1
    · simp⟩⟩
  have hKe : ∀ᵐ z ∂ρ, K z = (κ (z.1, z.2.2)).restrict (Tests z.1 z.2.2 (!j)) := by
    filter_upwards [ae_of_ae_map hproj.aemeasurable hk.ae_eq_mk] with z hz
    change (if k (z.1, z.2.2) univ ≤ 1 then k (z.1, z.2.2) else 0) = _
    have := hML.2.1 (z.1, z.2.2)
    have hz' : (κ (z.1, z.2.2)).restrict (Tests z.1 z.2.2 (!j)) = k (z.1, z.2.2) := hz
    rw [← hz', if_pos]
    exact (Measure.restrict_apply_le _ _).trans prob_le_one
  have hmap : Measurable fun x : OuterTrial => (seenOf j x, pr x.crossing (!j)) :=
    (measurable_seenOf j).prodMk ((measurable_pr (!j)).comp measurable_trial_crossing)
  have hμ : (onSuccess R).map (fun x => (seenOf j x, pr x.crossing (!j))) = ρ ⊗ₘ K := by
    have : IsFiniteMeasure (onSuccess R) := by unfold onSuccess; infer_instance
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hmap (hA.prod hB), Measure.compProd_apply_prod hA hB, onSuccess,
      Measure.restrict_apply (hmap (hA.prod hB))]
    refine (hML.2.2.2.1 A B hA hB).trans (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae hKe] with z hz
    rw [hz, Measure.restrict_apply hB]
  have hm' : Measurable fun q : Seen × Curve => ((q.1.1, q.1.2.2), q.2) :=
    (hproj.comp measurable_fst).prodMk measurable_snd
  have h' : ∀ᵐ q ∂ρ ⊗ₘ K, ((q.1.1, q.1.2.2), q.2) ∉ N := by
    refine (Measure.ae_compProd_iff (hm' hN.compl)).2 ?_
    filter_upwards [h, hKe] with z h1 h2
    rw [h2]
    exact h1
  rw [← hμ] at h'
  exact ae_of_ae_map hmap.aemeasurable h'

/-- The held means of a success are locally integrable. -/
theorem held_locallyIntegrable (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j)) := by
  have hfin : IsFiniteMeasure (S.R δ u D) := by
    unfold Source.R
    infer_instance
  have := cut_standardQ
  choose ρ κ hML using fun i => moving_exists p P hp hP u hu δ hm ht J hJ e S D hae i
  have hproj : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hsel : ∀ i : Bool, ∃ s : AnnularCut × Curve → ℂ, Measurable s ∧
      ∃ b : Set (AnnularCut × Curve), MeasurableSet b ∧
        ∀ᵐ w ∂(ρ i).map (fun z => (z.1, z.2.2)), w.1.marked → HeldPath w.1 w.2 (!i) →
          (w ∈ b ↔ ¬ LocallyIntegrable (heldValue p w.1 w.2 (!i))) ∧
            ((∃ η > 0, ∀ z ∈ badStrip w.1 (heldValue p w.1 w.2 (!i)), z.re ≤ w.1.modulus - η) →
              s w = lowest (badStrip w.1 (heldValue p w.1 w.2 (!i)))) := by
    intro i
    have := (hML i).1
    exact bad_measurable p hp (!i) _
  choose s hs b hb hsb using hsel
  have htup : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
    comap_measurable _
  have hmod : Measurable fun I : AnnularCut => I.modulus := htup.snd.snd.snd.fst
  set c : Bool → Set (AnnularCut × Curve) := fun i =>
    {w | (s i w).re ∈ Ico 0 w.1.modulus ∧ ∀ (n : ℤ) (e : Bool), pt (deck n (s i w)) ≠ w.1.start e} with hc
  have hdeck : ∀ (i : Bool) (n : ℤ), Measurable fun w => deck n (s i w) := fun i n =>
    (hs i).add_const _
  have hcm : ∀ i, MeasurableSet (c i) := by
    intro i
    have hre : Measurable fun w => (s i w).re := Complex.measurable_re.comp (hs i)
    have h1 : MeasurableSet {w : AnnularCut × Curve | (s i w).re ∈ Ico 0 w.1.modulus} :=
      (measurableSet_le measurable_const hre).inter (measurableSet_lt hre (hmod.comp measurable_fst))
    have h2 : MeasurableSet {w : AnnularCut × Curve | ∀ (n : ℤ) (e : Bool),
        pt (deck n (s i w)) ≠ w.1.start e} := by
      simp only [setOf_forall]
      refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun e => ?_
      have h : Measurable fun I : AnnularCut => ((if e then I.force else I.driver : ℝ) : ℂ) * Complex.I := by
        cases e
        · exact (Complex.measurable_ofReal.comp htup.snd.snd.snd.snd.fst).mul_const _
        · exact (Complex.measurable_ofReal.comp htup.snd.snd.snd.snd.snd).mul_const _
      have e1 : {w : AnnularCut × Curve | pt (deck n (s i w)) ≠ w.1.start e} =
          {w | deck n (s i w) = ((if e then w.1.force else w.1.driver : ℝ) : ℂ) * Complex.I}ᶜ :=
        Set.ext fun w => not_congr OnePoint.coe_eq_coe
      rw [e1]
      exact (measurableSet_eq_fun (hdeck i n) (h.comp measurable_fst)).compl
    exact h1.inter h2
  set N : Bool → Set ((AnnularCut × Curve) × Curve) := fun i =>
    {q | q.1 ∈ b i ∧ q.1 ∈ c i ∧ ∃ n : ℤ, pt (deck n (s i q.1)) ∈ q.2.trace ∧
      ¬ Meets q.1.1 q.1.2 (!i) (deck n (s i q.1))} with hN
  have hNm : ∀ i, MeasurableSet (N i) := by
    intro i
    have htup : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
      comap_measurable _
    have hdr : Measurable fun w : AnnularCut × Curve => w.1.driver := htup.snd.snd.snd.snd.fst.comp measurable_fst
    have h1 : ∀ n : ℤ, MeasurableSet {q : (AnnularCut × Curve) × Curve | pt (deck n (s i q.1)) ∈ q.2.trace} :=
      fun n => (measurable_id.prodMk measurable_snd) (IGBlueprint.Lib.N15_3.measurableSet_mem_trace
        (X := (AnnularCut × Curve) × Curve) (g := fun q => pt (deck n (s i q.1)))
        (OnePoint.continuous_coe.measurable.comp ((hdeck i n).comp measurable_fst)))
    have h2 : ∀ t : AnnularCut × Curve → ℂ, Measurable t →
        MeasurableSet {w : AnnularCut × Curve | pt (t w) ∈ w.2.trace} :=
      fun t ht => (measurable_id.prodMk measurable_snd)
        (IGBlueprint.Lib.N15_3.measurableSet_mem_trace (X := AnnularCut × Curve) (g := fun w => pt (t w))
          (OnePoint.continuous_coe.measurable.comp ht))
    have h3 : ∀ n : ℤ, MeasurableSet {w : AnnularCut × Curve | Meets w.1 w.2 (!i) (deck n (s i w))} := fun n => by
      have a := h2 _ (hdeck i n)
      have b := h2 _ ((hdeck i n).sub_const ((if (!i) then 1 else -1) * (fullTurn * Complex.I)))
      have c : MeasurableSet {w : AnnularCut × Curve | (deck n (s i w)).re = 0} :=
        measurableSet_eq_fun (Complex.measurable_re.comp (hdeck i n)) measurable_const
      have d : MeasurableSet {w : AnnularCut × Curve |
          (deck n (s i w)).im ∈ Ioo w.1.driver (w.1.driver + fullTurn)} :=
        (measurableSet_lt hdr (Complex.measurable_im.comp (hdeck i n))).inter
          (measurableSet_lt (Complex.measurable_im.comp (hdeck i n)) (hdr.add_const _))
      exact (a.inter b).union (c.inter ((MeasurableSet.const _).inter (d.inter (a.union b))))
    have h4 : MeasurableSet {q : (AnnularCut × Curve) × Curve | ∃ n : ℤ, pt (deck n (s i q.1)) ∈ q.2.trace ∧
        ¬ Meets q.1.1 q.1.2 (!i) (deck n (s i q.1))} := by
      simp only [setOf_exists]
      exact MeasurableSet.iUnion fun n => (h1 n).inter (measurable_fst (h3 n)).compl
    exact (measurable_fst (hb i)).inter ((measurable_fst (hcm i)).inter h4)
  have key : ∀ i : Bool, ∀ᵐ x ∂onSuccess (S.R δ u D), x.data.marked ∧ HeldPath x.data (pr x.crossing i) (!i) ∧
      (((x.data, pr x.crossing i) ∈ b i ↔
          ¬ LocallyIntegrable (heldValue p x.data (pr x.crossing i) (!i))) ∧
        ((∃ η > 0, ∀ z ∈ badStrip x.data (heldValue p x.data (pr x.crossing i) (!i)), z.re ≤ x.data.modulus - η) →
          s i (x.data, pr x.crossing i) =
            lowest (badStrip x.data (heldValue p x.data (pr x.crossing i) (!i))))) ∧
      ((x.data, pr x.crossing i), pr x.crossing (!i)) ∉ N i := by
    intro i
    have := (hML i).1
    set g : Seen → ℝ≥0∞ := fun z => κ i (z.1, z.2.2) (Tests z.1 z.2.2 (!i)) with hg
    have hgm : AEMeasurable g (ρ i) := by
      have h := (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable (hML i).2.2.1
      refine (h.comp_measurable hproj).congr (Eventually.of_forall fun z => ?_)
      simp [hg, Function.comp]
    have hseen : (onSuccess (S.R δ u D)).map (seenOf i) = (ρ i).withDensity g := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply (measurable_seenOf i) hA, withDensity_apply _ hA, onSuccess,
        Measure.restrict_apply ((measurable_seenOf i) hA)]
      have h := (hML i).2.2.2.1 A univ hA MeasurableSet.univ
      simp only [mem_univ, and_true, univ_inter] at h
      exact h
    have hQ := seen_success p P hp hP u hu δ hm ht J hJ e S D hae i
    have hQ' : ∀ᵐ z ∂ρ i, g z ≠ 0 → z.1.marked ∧ HeldPath z.1 z.2.2 (!i) ∧ heldCross z.1 i z.2.1 = z.2.2 :=
      (ae_withDensity_iff' hgm).1 (hseen ▸ hQ)
    have hN' : ∀ᵐ x ∂onSuccess (S.R δ u D), ((x.data, pr x.crossing i), pr x.crossing (!i)) ∉ N i := by
      refine ae_of_moving p (S.R δ u D) i (ρ i) (κ i) (hML i) (N i) (hNm i) ?_
      filter_upwards [hQ', ae_of_ae_map hproj.aemeasurable (hML i).2.2.2.2] with z h1 h2
      by_cases hz : g z = 0
      · rw [Measure.restrict_eq_zero.2 hz, ae_zero]
        exact eventually_bot
      obtain ⟨hI, hA, -⟩ := h1 hz
      have hF : FlowPart z.1 p z.2.2 (!i) (κ i (z.1, z.2.2)) := h2 (pos_iff_ne_zero.2 hz)
      have := (hML i).2.1 (z.1, z.2.2)
      refine ae_restrict_of_ae ?_
      by_cases hwc : (z.1, z.2.2) ∈ c i
      · have hmiss : ∀ n : ℤ, ∀ᵐ B ∂κ i (z.1, z.2.2), pt (deck n (s i (z.1, z.2.2))) ∈ B.trace →
            Meets z.1 z.2.2 (!i) (deck n (s i (z.1, z.2.2))) := fun n =>
          misses_at p hp z.1 hI (!i) z.2.2 hA _ hF _ (by simpa [deck] using hwc.1) (hwc.2 n (!i))
        filter_upwards [ae_all_iff.2 hmiss] with B hB h
        obtain ⟨-, -, n, h3, h4⟩ := h
        exact h4 (hB n h3)
      · exact Eventually.of_forall fun B h => hwc h.2.1
    have hdata : ∀ᵐ x ∂onSuccess (S.R δ u D), x.data.marked ∧ HeldPath x.data (pr x.crossing i) (!i) :=
      (ae_of_ae_map (measurable_seenOf i).aemeasurable hQ).mono fun _ h => ⟨h.1, h.2.1⟩
    have hac : (onSuccess (S.R δ u D)).map (fun x => (x.data, pr x.crossing i)) ≪
        (ρ i).map (fun z => (z.1, z.2.2)) := by
      have h1 : (onSuccess (S.R δ u D)).map (fun x => (x.data, pr x.crossing i)) =
          ((onSuccess (S.R δ u D)).map (seenOf i)).map (fun z => (z.1, z.2.2)) := by
        rw [Measure.map_map hproj (measurable_seenOf i)]
        rfl
      rw [h1, hseen]
      exact (withDensity_absolutelyContinuous _ _).map hproj
    have hsel' := ae_of_ae_map (measurable_trial_data.prodMk
      ((measurable_pr i).comp measurable_trial_crossing)).aemeasurable (hac.ae_le (hsb i))
    filter_upwards [hdata, hsel', hN'] with x h1 h2 h3
    exact ⟨h1.1, h1.2, h2 h1.1 h1.2, h3⟩
  have htest : MeasurableSet {x : OuterTrial | x.test = true} := by
    have h : Measurable fun x : OuterTrial =>
        (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
    exact h.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  have back : ∀ Q : OuterTrial → Prop, (∀ᵐ x ∂onSuccess (S.R δ u D), Q x) →
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Q (S.trial δ u D ω) := fun Q hQ =>
    ae_of_ae_map hae ((ae_restrict_iff' htest).1 hQ)
  have key' := back _ (ae_all_iff.2 key)
  filter_upwards [key', goodOn_of_trueData p P hp hP δ ht J hJ e S,
    ae_all_iff.2 fun i => held_diff p P hp hP u hu δ hm ht J hJ e S D i,
    held_ends p P hp hP u hu δ hm ht J hJ e S D] with ω hQ hG hdiff hends htst
  have hQ := hQ htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (hG hS.1).1 hS).1
  have hpole : pole ∉ (S.trial δ u D ω).crossing.1.trace ∧ pole ∉ (S.trial δ u D ω).crossing.2.trace :=
    trial_pole e δ u D _ _ (S.U ω) hS
  have hdiff := fun i => hdiff i htst
  have hends := hends htst
  set x := S.trial δ u D ω with hx
  have hpl : ∀ i : Bool, pole ∉ (pr x.crossing i).trace := fun i => by
    cases i
    exacts [hpole.1, hpole.2]
  by_contra h
  obtain ⟨he, -, hmem, -, -⟩ := bad_point p hp x hsucc hpl hdiff hends j h
  have hall := bad_point p hp x hsucc hpl hdiff hends j h
  set w := lowest (badStrip x.data (heldValue p x.data (pr x.crossing j) (!j))) with hw
  have h' : ¬ LocallyIntegrable (heldValue p x.data (pr x.crossing (!j)) j) := by
    intro h'
    refine h ?_
    have e : heldValue p x.data (pr x.crossing j) (!j) = heldValue p x.data (pr x.crossing (!j)) j +
        fun y => heldValue p x.data (pr x.crossing j) (!j) y - heldValue p x.data (pr x.crossing (!j)) j y := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact h'.add (hdiff j)
  have both : ∀ i : Bool, lowest (badStrip x.data (heldValue p x.data (pr x.crossing i) (!i))) = w ∧
      ¬ LocallyIntegrable (heldValue p x.data (pr x.crossing i) (!i)) := by
    intro i
    rcases Bool.eq_or_eq_not i j with rfl | rfl
    · exact ⟨rfl, h⟩
    · rw [Bool.not_not]
      exact ⟨he.symm, h'⟩
  have step : ∀ (i : Bool) (n : ℤ), pt (deck n w) ∈ (pr x.crossing (!i)).trace →
      Meets x.data (pr x.crossing i) (!i) (deck n w) := by
    intro i n hn
    obtain ⟨-, -, ⟨hbw, hsw⟩, hNx⟩ := hQ i
    have hsi : s i (x.data, pr x.crossing i) = w :=
      (hsw (bad_point p hp x hsucc hpl hdiff hends i (both i).2).2.2.2.2).trans (both i).1
    have hcx : (x.data, pr x.crossing i) ∈ c i := by
      refine ⟨?_, fun m e => ?_⟩
      · rw [hsi]
        exact hall.2.1
      · rw [hsi]
        exact hall.2.2.2.1 m e
    by_contra hcon
    exact hNx ⟨hbw.2 (both i).2, hcx, n, by rw [hsi]; exact hn, by rw [hsi]; exact hcon⟩
  obtain ⟨k, hk⟩ := hmem false
  exact no_lift x.data hsucc.2.2.1 x.crossing hsucc.2.2.2.2.2.2.1.1 hpole.1 w (fun m => hall.2.2.2.1 m false)
    (step true) (step false) k hk

/-- The held data of a success. -/
theorem held_success (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (heldOf j), z.1 = z.2.1.outer ∧ z.2.1.marked ∧ z.2.1.stubMark ∧
      z.2.2 ∈ properCurves ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
      z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region ∧
      LocallyIntegrable (heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j)) := by
  set T := hae.mk (S.trial δ u D) with hT
  have hTm : Measurable T := hae.measurable_mk
  have heq : S.trial δ u D =ᵐ[S.μ] T := hae.ae_eq_mk
  have hbit : Measurable fun x : OuterTrial => x.test := by
    have h : Measurable fun x : OuterTrial =>
        (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
    exact h.snd.snd.snd.snd.snd.snd
  have htest : MeasurableSet {x : OuterTrial | x.test = true} := hbit (measurableSet_singleton true)
  have e1 : (onSuccess (S.R δ u D)).map (heldOf j) =
      (S.μ.restrict (T ⁻¹' {x | x.test = true})).map (heldOf j ∘ T) := by
    unfold onSuccess Source.R
    rw [Measure.map_congr heq, Measure.restrict_map hTm htest, Measure.map_map (measurable_heldOf j) hTm]
  have hseen : ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      heldCross (S.trial δ u D ω).data j (pr (S.trial δ u D ω).full j) = pr (S.trial δ u D ω).crossing j := by
    have h := seen_success p P hp hP u hu δ hm ht J hJ e S D hae j
    have h2 : ∀ᵐ x ∂onSuccess (S.R δ u D), heldCross (seenOf j x).1 j (seenOf j x).2.1 = (seenOf j x).2.2 :=
      (ae_of_ae_map (measurable_seenOf j).aemeasurable h).mono fun _ h => h.2.2
    exact ae_of_ae_map hae ((ae_restrict_iff' htest).1 h2)
  rw [e1]
  have := held_standard
  refine IGBlueprint.Lib.N78_1Transfer.ae_map_of_ae _ _ ((measurable_heldOf j).comp hTm) _ ?_
  have hsT : MeasurableSet (T ⁻¹' {x : OuterTrial | x.test = true}) := hTm htest
  rw [ae_restrict_iff' hsT]
  filter_upwards [heq, goodOn_of_trueData p P hp hP δ ht J hJ e S,
    held_trace p P hp hP u hu δ hm ht J hJ e S D j,
    held_locallyIntegrable p P hp hP u hu δ hm ht J hJ e S D hae j, hseen] with ω hω hG htr hint hsee hω'
  have htst : (S.trial δ u D ω).test = true := by rw [hω]; exact hω'
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (hG hS.1).1 hS).1
  have htr := htr htst
  have hint := hint htst
  have hsee := hsee htst
  simp only [Function.comp_apply, ← hω]
  set x := S.trial δ u D ω with hx
  obtain ⟨ho, hmk, -, hsm, -, -, hcr, hl0, hl1, -⟩ := hsucc
  have hfull : x.full = S.X ω := by
    rw [hx]
    unfold Source.trial trialMap
    split_ifs <;> rfl
  have hprop : pr x.full j ∈ properCurves := by
    rw [hfull]
    cases j
    · exact hS.1.1
    · exact hS.1.2.1
  show x.observation = x.data.outer ∧ x.data.marked ∧ x.data.stubMark ∧ pr x.full j ∈ properCurves ∧
    HeldCross x.data j (pr x.full j) (heldCross x.data j (pr x.full j)) ∧
    (pr x.full j).trace ∩ x.data.region =
      inRegion x.data (heldCross x.data j (pr x.full j)) ∩ x.data.region ∧
    LocallyIntegrable (heldValue p x.data (heldCross x.data j (pr x.full j)) (!j))
  have hex : ∃ A, HeldCross x.data j (pr x.full j) A := by
    cases j
    · exact ⟨x.crossing.1, ⟨x.crossing.2, hcr.1⟩, hl0⟩
    · exact ⟨x.crossing.2, ⟨x.crossing.1, hcr.1⟩, hl1⟩
  have hA : HeldCross x.data j (pr x.full j) (heldCross x.data j (pr x.full j)) := Classical.epsilon_spec hex
  exact ⟨ho, hmk, hsm, hprop, hA, hsee ▸ htr, hsee ▸ hint⟩

/-- The two paths of a success form good pairs. (`pole ∉` the moving path is no clause of `FlowPart`: it comes from
the chain of chamber pieces, as in `flowPart_unique`.) -/
theorem pair_success (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2),
      z.1.marked ∧ z.1.ordered (pairAt j z.2.2 B) ∧ pole ∉ (pairAt j z.2.2 B).1.trace ∧
        pole ∉ (pairAt j z.2.2 B).2.trace := by
  sorry

/-- The good pairs are measurable for every measure (they need not be Borel). -/
theorem goodPairs_nullMeasurable (ν : Measure (AnnularCut × DirectedPair)) [SFinite ν] :
    NullMeasurableSet {w : AnnularCut × DirectedPair | w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧
      pole ∉ w.2.2.trace} ν := by
  sorry

/-- The graph of the flow laws is analytic: the clauses of `FlowPart` are Borel in the cut, the held path and the
law, up to the fields `G`, which are quantified over. -/
theorem flowGraph_analytic (hp : p.good) (second : Bool) :
    ∃ T : Set (((AnnularCut × Curve) × ProbabilityMeasure Curve) × ℝ), MeasurableSet T ∧
      ∀ (w : AnnularCut × Curve) (ν : ProbabilityMeasure Curve), (∃ r, ((w, ν), r) ∈ T) ↔
        w.1.marked ∧ HeldPath w.1 w.2 second ∧ FlowPart w.1 p w.2 second (ν : Measure Curve) := by
  sorry

/-- The flow law can be chosen measurably in the cut and the held crossing (analytic graph, one value). -/
theorem flowPart_kernel (hp : p.good) (second : Bool) (τ : Measure (AnnularCut × Curve)) [SFinite τ] :
    ∃ K : Kernel (AnnularCut × Curve) Curve, IsMarkovKernel K ∧ ∀ᵐ w ∂τ, w.1.marked →
      HeldPath w.1 w.2 second → (∃ ν : Measure Curve, IsProbabilityMeasure ν ∧ FlowPart w.1 p w.2 second ν) →
        FlowPart w.1 p w.2 second (K w) := by
  classical
  have := cut_standardQ
  obtain ⟨T, hT, hTG⟩ := flowGraph_analytic p hp second
  set G : AnnularCut × Curve → ProbabilityMeasure Curve → Prop := fun w ν =>
    w.1.marked ∧ HeldPath w.1 w.2 second ∧ FlowPart w.1 p w.2 second (ν : Measure Curve) with hG
  have an : ∀ U : Set (ProbabilityMeasure Curve), MeasurableSet U →
      NullMeasurableSet {w | ∃ ν ∈ U, G w ν} τ := by
    intro U hU
    obtain ⟨tW, hbW, hpW⟩ := (inferInstance : StandardBorelSpace (AnnularCut × Curve)).polish
    obtain ⟨tM, hbM, hpM⟩ := (inferInstance : StandardBorelSpace (ProbabilityMeasure Curve)).polish
    have h : {w | ∃ ν ∈ U, G w ν} = (fun x => x.1.1) '' (T ∩ (fun x => x.1.2) ⁻¹' U) := by
      ext w
      constructor
      · rintro ⟨ν, hν, h⟩
        obtain ⟨r, hr⟩ := (hTG w ν).2 h
        exact ⟨((w, ν), r), ⟨hr, hν⟩, rfl⟩
      · rintro ⟨⟨⟨w', ν⟩, r⟩, ⟨hr, hν⟩, rfl⟩
        exact ⟨ν, hν, (hTG w' ν).1 ⟨r, hr⟩⟩
    rw [h]
    have hm : MeasurableSet (T ∩ (fun x => x.1.2) ⁻¹' U) := hT.inter ((measurable_snd.comp measurable_fst) hU)
    exact InteractingSLE.analyticSet_nullMeasurableSet_of_sFinite
      (hm.analyticSet.image_of_continuous (continuous_fst.comp continuous_fst)) τ
  have hE : NullMeasurableSet {w | ∃ ν, G w ν} τ := by
    simpa using an univ MeasurableSet.univ
  set ν0 : ProbabilityMeasure Curve := ⟨Measure.dirac (Curve.const pole), inferInstance⟩
  set f : AnnularCut × Curve → ProbabilityMeasure Curve := fun w =>
    if h : ∃ ν, G w ν then h.choose else ν0 with hfd
  have hf : NullMeasurable f τ := by
    intro U hU
    have h : f ⁻¹' U = {w | ∃ ν ∈ U, G w ν} ∪ ({w | ∃ ν, G w ν}ᶜ ∩ {_w | ν0 ∈ U}) := by
      ext w
      by_cases h : ∃ ν, G w ν
      · have hc := h.choose_spec
        have huni : ∀ ν, G w ν → ν = h.choose := fun ν hν =>
          Subtype.ext (flowPart_unique p hp w.1 hν.1 w.2 second hν.2.1 ν h.choose hν.2.2 hc.2.2)
        have hfw : f w = h.choose := dif_pos h
        constructor
        · intro hw
          rw [mem_preimage, hfw] at hw
          exact Or.inl ⟨_, hw, hc⟩
        · rintro (⟨ν, hν, hGν⟩ | ⟨hn, -⟩)
          · rw [mem_preimage, hfw, ← huni ν hGν]
            exact hν
          · exact absurd h hn
      · have hfw : f w = ν0 := dif_neg h
        constructor
        · intro hw
          rw [mem_preimage, hfw] at hw
          exact Or.inr ⟨h, hw⟩
        · rintro (⟨ν, -, hGν⟩ | ⟨-, hw⟩)
          · exact absurd ⟨ν, hGν⟩ h
          · rw [mem_preimage, hfw]
            exact hw
    rw [h]
    exact (an U hU).union (hE.compl.inter (MeasurableSet.const _).nullMeasurableSet)
  have hfa : AEMeasurable f τ := hf.aemeasurable
  obtain ⟨g, hg, hfg⟩ := hfa
  have hgm : Measurable fun w => (g w : Measure Curve) := measurable_subtype_coe.comp hg
  refine ⟨⟨fun w => (g w : Measure Curve), hgm⟩, ⟨fun w => (g w).2⟩, ?_⟩
  filter_upwards [hfg] with w hw hm hA hex
  have h : ∃ ν, G w ν := by
    obtain ⟨ν, hν, hF⟩ := hex
    exact ⟨⟨ν, hν⟩, hm, hA, hF⟩
  show FlowPart w.1 p w.2 second (g w : Measure Curve)
  rw [← hw, show f w = h.choose from dif_pos h]
  exact h.choose_spec.2.2

/-- Measures which dominate the success laws, concentrated on good data. The success outcomes of all sources and
all moduli are among countably many forms (the experiment, the cut level). -/
theorem means_dom (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (M : Bool → Measure Held) (MP : Measure (AnnularCut × DirectedPair)),
      (∀ j, SFinite (M j)) ∧ SFinite MP ∧
      (∀ j, ∀ᵐ z ∂M j, z.1 = z.2.1.outer ∧ z.2.1.marked ∧ z.2.1.stubMark ∧ z.2.2 ∈ properCurves ∧
        HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
        z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region ∧
        LocallyIntegrable (heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j))) ∧
      (∀ᵐ w ∂MP, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (onSuccess (S.R δ u D)).map (heldOf j) ≪ M j ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            (∀ N : Set Held, M j N = 0 → ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∉ N) ∧
            (∀ N : Set (AnnularCut × DirectedPair), MP N = 0 → ∀ᵐ z ∂ρ,
              0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
                ∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∉ N) ∧
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → heldCross z.1 j z.2.1 = z.2.2 := by
  obtain ⟨R, hR, hdom⟩ := success_dom p P hp hP u hu δ hm ht
  have hfin : ∀ n, IsFiniteMeasure (R n) := by
    intro n
    rcases hR n with h | ⟨J, -, e, S, D, -, h⟩
    · rw [h]
      infer_instance
    · rw [h]
      unfold onSuccess Source.R
      infer_instance
  have hw : ∀ j : Bool, Measurable fun x : OuterTrial => (x.data, pr x.crossing j) := fun j =>
    measurable_trial_data.prodMk ((measurable_pr j).comp measurable_trial_crossing)
  set τ : Bool → Measure (AnnularCut × Curve) := fun j =>
    (Measure.sum R).map fun x => (x.data, pr x.crossing j) with hτ
  have hτs : ∀ j, SFinite (τ j) := fun j => by rw [hτ]; infer_instance
  have hK := fun j => flowPart_kernel p hp (!j) (τ j)
  choose K hKm hKF using hK
  have hf : ∀ j : Bool, Measurable fun a : (AnnularCut × Curve) × Curve => (a.1.1, pairAt j a.1.2 a.2) := by
    intro j
    refine (measurable_fst.comp measurable_fst).prodMk ?_
    cases j
    · exact (measurable_snd.comp measurable_fst).prodMk measurable_snd
    · exact measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  set μ0 : Bool → Measure (AnnularCut × DirectedPair) := fun j =>
    (τ j ⊗ₘ K j).map fun a => (a.1.1, pairAt j a.1.2 a.2) with hμ0
  have hμ0s : ∀ j, SFinite (μ0 j) := fun j => by
    have := hτs j
    have := hKm j
    rw [hμ0]
    infer_instance
  set G0 : Set (AnnularCut × DirectedPair) := {w | w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧
    pole ∉ w.2.2.trace} with hG0
  have hG0n : NullMeasurableSet G0 (μ0 false + μ0 true) := by
    have := hμ0s false
    have := hμ0s true
    exact goodPairs_nullMeasurable _
  obtain ⟨GP, hGP, hGPm, hGPe⟩ := hG0n.exists_measurable_subset_ae_eq
  set μ : Bool → Measure (AnnularCut × DirectedPair) := fun j => (μ0 j).restrict GP with hμ
  have hμs : ∀ j, SFinite (μ j) := fun j => by
    have := hμ0s j
    rw [hμ]
    infer_instance
  have hfacts : ∀ n (j : Bool), ∀ᵐ z ∂(R n).map (heldOf j), z.1 = z.2.1.outer ∧ z.2.1.marked ∧
      z.2.1.stubMark ∧ z.2.2 ∈ properCurves ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
      z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region ∧
      LocallyIntegrable (heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j)) := by
    intro n j
    rcases hR n with h | ⟨J, hJ, e, S, D, hae, h⟩
    · rw [h, Measure.map_zero]
      simp
    · rw [h]
      exact held_success p P hp hP u hu δ hm ht J hJ e S D hae j
  refine ⟨fun j => (Measure.sum R).map (heldOf j), μ false + μ true, fun j => inferInstance, ?_, ?_, ?_, ?_⟩
  · have := hμs false
    have := hμs true
    infer_instance
  · intro j
    dsimp only
    rw [Measure.map_sum (measurable_heldOf j).aemeasurable, Measure.ae_sum_iff]
    exact fun n => hfacts n j
  · have h : ∀ j, ∀ᵐ w ∂μ j, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace :=
      fun j => (ae_restrict_mem hGPm).mono fun w hw => hGP hw
    rw [ae_add_measure_iff]
    exact ⟨h false, h true⟩
  intro J hJ e S D hae j
  have hsucc := hdom J hJ e S D hae
  refine ⟨hsucc.map (measurable_heldOf j), fun ρ κ hML => ?_⟩
  set g : Seen → ℝ≥0∞ := fun z => κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) with hg
  have hproj : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hgm : AEMeasurable g ρ := by
    have h := (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hML.2.2.1
    refine (h.comp_measurable hproj).congr (Eventually.of_forall fun z => ?_)
    simp [hg, Function.comp]
  have hseen : (onSuccess (S.R δ u D)).map (seenOf j) = ρ.withDensity g := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply (measurable_seenOf j) hA, withDensity_apply _ hA, onSuccess,
      Measure.restrict_apply ((measurable_seenOf j) hA)]
    have h := hML.2.2.2.1 A univ hA MeasurableSet.univ
    simp only [mem_univ, and_true, univ_inter] at h
    exact h
  have down : ∀ Q : Seen → Prop, (∀ᵐ z ∂(onSuccess (S.R δ u D)).map (seenOf j), Q z) →
      ∀ᵐ z ∂ρ, g z ≠ 0 → Q z := fun Q hQ => (ae_withDensity_iff' hgm).1 (hseen ▸ hQ)
  have hQ := down _ (seen_success p P hp hP u hu δ hm ht J hJ e S D hae j)
  have hflow := ae_of_ae_map hproj.aemeasurable hML.2.2.2.2
  have hker : ∀ᵐ z ∂ρ, g z ≠ 0 → FlowAt p (!j) (K j) (z.1, z.2.2) := by
    refine down _ ?_
    refine ae_of_ae_map (f := fun z : Seen => (z.1, z.2.2)) hproj.aemeasurable ?_
    rw [Measure.map_map hproj (measurable_seenOf j)]
    exact ((hsucc.map (hw j)).ae_le (hKF j))
  have huniq : ∀ᵐ z ∂ρ, g z ≠ 0 → K j (z.1, z.2.2) = κ (z.1, z.2.2) := by
    filter_upwards [hQ, hflow, hker] with z h1 h2 h3 hz
    obtain ⟨hI, hA, -⟩ := h1 hz
    have hF : FlowPart z.1 p z.2.2 (!j) (κ (z.1, z.2.2)) := h2 (pos_iff_ne_zero.2 hz)
    have hprob := hML.2.1 (z.1, z.2.2)
    have hKF' := h3 hz hI hA ⟨_, hprob, hF⟩
    have := hKm j
    exact flowPart_unique p hp z.1 hI z.2.2 (!j) hA _ _ hKF' hF
  refine ⟨fun N hN => ?_, fun N hN => ?_, ?_⟩
  · have hN' := measure_toMeasurable (μ := (Measure.sum R).map (heldOf j)) N
    rw [hN] at hN'
    have h1 : ∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j),
        y ∉ toMeasurable ((Measure.sum R).map (heldOf j)) N :=
      (hsucc.map (measurable_heldOf j)).ae_le (measure_eq_zero_iff_ae_notMem.1 hN')
    have h2 := ae_of_ae_map (measurable_heldOf j).aemeasurable h1
    have h3 := ae_of_ae_map (measurable_heldOf j).aemeasurable
      (held_success p P hp hP u hu δ hm ht J hJ e S D hae j)
    have h4 : ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (seenOf j),
        (z.1.outer, z.1, z.2.1) ∉ toMeasurable ((Measure.sum R).map (heldOf j)) N := by
      have hm' : Measurable fun z : Seen => (z.1.outer, z.1, z.2.1) :=
        (measurable_outer.comp measurable_fst).prodMk
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      rw [ae_map_iff (measurable_seenOf j).aemeasurable]
      swap
      · exact (hm' (measurableSet_toMeasurable _ _)).compl
      filter_upwards [h2, h3] with x hx hx3
      have e1 : heldOf j x = (x.data.outer, x.data, pr x.full j) := by
        have : x.observation = x.data.outer := hx3.1
        show (x.observation, x.data, pr x.full j) = _
        rw [this]
      rw [e1] at hx
      exact hx
    filter_upwards [down _ h4] with z hz hpos h
    exact hz (pos_iff_ne_zero.1 hpos) (subset_toMeasurable _ _ h)
  · have trans : ∀ N' : Set (AnnularCut × DirectedPair), MeasurableSet N' → μ0 j N' = 0 →
        ∀ᵐ z ∂ρ, g z ≠ 0 → ∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∉ N' := by
      intro N' hN'm hN'
      rw [hμ0] at hN'
      rw [Measure.map_apply (hf j) hN'm] at hN'
      have := hτs j
      have := hKm j
      rw [Measure.compProd_apply ((hf j) hN'm),
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left ((hf j) hN'm))] at hN'
      have h1 : ∀ᵐ z ∂ρ, g z ≠ 0 → K j (z.1, z.2.2)
          (Prod.mk (z.1, z.2.2) ⁻¹' ((fun a => (a.1.1, pairAt j a.1.2 a.2)) ⁻¹' N')) = 0 := by
        refine down _ ?_
        refine ae_of_ae_map (f := fun z : Seen => (z.1, z.2.2)) (p := fun w => K j w
          (Prod.mk w ⁻¹' ((fun a => (a.1.1, pairAt j a.1.2 a.2)) ⁻¹' N')) = 0) hproj.aemeasurable ?_
        rw [Measure.map_map hproj (measurable_seenOf j)]
        exact (hsucc.map (hw j)).ae_le hN'
      filter_upwards [h1, huniq] with z h1 h2 hz
      have h4 := h1 hz
      rw [h2 hz] at h4
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with B hB
      exact hB
    have hNj : μ j N = 0 := by
      cases j
      · exact (le_zero_iff.1 (le_trans (Measure.le_add_right le_rfl _) hN.le))
      · exact (le_zero_iff.1 (le_trans (Measure.le_add_left le_rfl _) hN.le))
    set N' := toMeasurable (μ j) N with hN'd
    have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
    have hN' : μ0 j (N' ∩ GP) = 0 := by
      rw [← Measure.restrict_apply hN'm]
      show μ j N' = 0
      rw [hN'd, measure_toMeasurable, hNj]
    set Bad := toMeasurable (μ0 false + μ0 true) (G0 \ GP) with hBadd
    have hBad : μ0 j Bad = 0 := by
      have h : (μ0 false + μ0 true) Bad = 0 := by
        rw [hBadd, measure_toMeasurable]
        exact (ae_eq_set.1 hGPe).2
      cases j
      · exact (le_zero_iff.1 (le_trans (Measure.le_add_right le_rfl _) h.le))
      · exact (le_zero_iff.1 (le_trans (Measure.le_add_left le_rfl _) h.le))
    filter_upwards [trans _ (hN'm.inter hGPm) hN', trans _ (measurableSet_toMeasurable _ _) hBad,
      pair_success p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z h1 h2 h3 hpos
    have hz : g z ≠ 0 := pos_iff_ne_zero.1 hpos
    filter_upwards [h1 hz, h2 hz, h3 hpos] with B hB1 hB2 hB3 h
    have hBG : (z.1, pairAt j z.2.2 B) ∈ GP := by
      by_contra hc
      exact hB2 (subset_toMeasurable _ _ ⟨hB3, hc⟩)
    exact hB1 ⟨subset_toMeasurable _ _ h, hBG⟩
  · filter_upwards [hQ] with z hz hpos
    exact (hz (pos_iff_ne_zero.1 hpos)).2.2

/-- The mean off both paths is measurable in the data and the point, for every law of good data. (The records of the
terminal chamber must give one value of `flowMean - mean`: `corr_cell`.) -/
theorem pair_aemeasurable (hp : p.good) (M : Measure (AnnularCut × DirectedPair)) [SFinite M]
    (h : ∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) :
    AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ => pairValue p w.1.1 false w.1.2 w.2)
      (M.prod volume) := by
  sorry

/-- The good data, as Borel sets with jointly measurable versions of the two means, and the success outcomes are in
them. -/
theorem means_data (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (G : Bool → Set Held) (GP : Set (AnnularCut × DirectedPair)) (f : Bool → Held × ℂ → ℝ)
      (fP : (AnnularCut × DirectedPair) × ℂ → ℝ),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧ (∀ j, Measurable (f j)) ∧ Measurable fP ∧
      (∀ j, ∀ z ∈ G j, z.1 = z.2.1.outer ∧ z.2.1.marked ∧
        HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
        z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region ∧
        heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) =ᵐ[volume] fun x => f j (z, x)) ∧
      (∀ w ∈ GP, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace ∧
        pairValue p w.1 false w.2 =ᵐ[volume] fun x => fP (w, x)) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧
            LocallyIntegrable (heldValue p y.2.1 (heldCross y.2.1 j y.2.2) (!j))) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧ heldCross z.1 j z.2.1 = z.2.2 ∧
                ∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP := by
  obtain ⟨M, MP, hM, hMP, hMG, hMPG, H⟩ := means_dom p P hp hP u hu δ hm ht
  have hF := fun j => held_aemeasurable p hp j (M j) ((hMG j).mono fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1⟩)
  have hFP := pair_aemeasurable p hp MP hMPG
  have conull : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (Q : α → Prop), (∀ᵐ z ∂μ, Q z) →
      ∃ G : Set α, MeasurableSet G ∧ μ Gᶜ = 0 ∧ ∀ z ∈ G, Q z := by
    intro α _ μ Q h
    refine ⟨(toMeasurable μ {z | ¬ Q z})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun z hz => ?_⟩
    · rw [compl_compl, measure_toMeasurable]
      exact ae_iff.1 h
    · exact not_not.1 fun hn => hz (subset_toMeasurable _ _ hn)
  have hG := fun j => conull (M j) _ ((hMG j).and (Measure.ae_ae_of_ae_prod (hF j).ae_eq_mk))
  have hGP := conull MP _ (hMPG.and (Measure.ae_ae_of_ae_prod hFP.ae_eq_mk))
  choose G hGm hG0 hGf using hG
  obtain ⟨GP, hGPm, hGP0, hGPf⟩ := hGP
  refine ⟨G, GP, fun j => (hF j).mk _, hFP.mk _, hGm, hGPm, fun j => (hF j).measurable_mk, hFP.measurable_mk,
    fun j z hz => ?_, fun w hw => ?_, fun J hJ e S D hae j => ?_⟩
  · obtain ⟨⟨h1, h2, -, -, h3, h4, -⟩, h5⟩ := hGf j z hz
    exact ⟨h1, h2, h3, h4, h5⟩
  · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hGPf w hw
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨hac, hmv⟩ := H J hJ e S D hae j
  refine ⟨?_, fun ρ κ hML => ?_⟩
  · have : ∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j := ae_iff.2 (hac (hG0 j))
    exact this.mono fun y hy => ⟨hy, (hGf j y hy).1.2.2.2.2.2.2⟩
  obtain ⟨h1, h2, h3⟩ := hmv ρ κ hML
  filter_upwards [h1 _ (hG0 j), h2 _ hGP0, h3] with z hz1 hz2 hz3 hpos
  exact ⟨not_not.1 (hz1 hpos), hz3 hpos, (hz2 hpos).mono fun B hB => not_not.1 hB⟩

section Moving

variable (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
  (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
  (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ)
include hp hP hu hm ht hJ hae hML

theorem held_integrable : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    LocallyIntegrable (heldValue p z.1 z.2.2 (!j)) := by
  have hfin : IsFiniteMeasure (S.R δ u D) := by
    unfold Source.R
    infer_instance
  have hL := seen_success p P hp hP u hu δ hm ht J hJ e S D hae j
  have hLI := held_locallyIntegrable p P hp hP u hu δ hm ht J hJ e S D hae j
  obtain ⟨hρ, hκ, hκm, hlaw, -⟩ := hML
  set proj : Seen → AnnularCut × Curve := fun z => (z.1, z.2.2) with hproj
  have hprojm : Measurable proj := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  set d : Seen → ℝ≥0∞ := fun z => κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) with hd
  set L := (onSuccess (S.R δ u D)).map (seenOf j) with hLdef
  obtain ⟨s, -, b, hb, hsb⟩ := bad_measurable p hp (!j) (ρ.map proj)
  have h1 : ∀ᵐ z ∂ρ, z.1.marked → HeldPath z.1 z.2.2 (!j) →
      (proj z ∈ b ↔ ¬ LocallyIntegrable (heldValue p z.1 z.2.2 (!j))) :=
    ae_of_ae_map hprojm.aemeasurable (hsb.mono fun w h hmk hh => (h hmk hh).1)
  have hdm : AEMeasurable d ρ := by
    have h := ((Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hκm).comp_measurable hprojm
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp [hd, hproj]
  have hLρ : L = ρ.withDensity d := by
    refine Measure.ext fun A hA => ?_
    rw [hLdef, Measure.map_apply (measurable_seenOf j) hA, onSuccess,
      Measure.restrict_apply ((measurable_seenOf j) hA), withDensity_apply _ hA]
    have h := hlaw A univ hA MeasurableSet.univ
    simp only [mem_univ, and_true, univ_inter] at h
    exact h
  have h2 : ∀ᵐ z ∂L, z.1.marked ∧ HeldPath z.1 z.2.2 (!j) ∧
      (proj z ∈ b ↔ ¬ LocallyIntegrable (heldValue p z.1 z.2.2 (!j))) := by
    have h : ∀ᵐ z ∂L, z.1.marked → HeldPath z.1 z.2.2 (!j) →
        (proj z ∈ b ↔ ¬ LocallyIntegrable (heldValue p z.1 z.2.2 (!j))) :=
      (hLρ ▸ withDensity_absolutelyContinuous ρ d).ae_le h1
    filter_upwards [hL, h] with z hz hz'
    exact ⟨hz.1, hz.2.1, hz' hz.1 hz.2.1⟩
  have h3 : ∀ᵐ x ∂S.R δ u D, x.test = true → seenOf j x ∉ proj ⁻¹' b := by
    have htest : MeasurableSet {x : OuterTrial | x.test = true} := measurableSet_trial_test
    have h4 := (ae_restrict_iff' htest).1 (ae_of_ae_map (measurable_seenOf j).aemeasurable h2)
    have h5 := ae_of_ae_map hae h4
    have hmeas : MeasurableSet {x : OuterTrial | x.test = true → seenOf j x ∉ proj ⁻¹' b} := by
      have e1 : {x : OuterTrial | x.test = true → seenOf j x ∉ proj ⁻¹' b} =
          {x : OuterTrial | x.test = true}ᶜ ∪ (seenOf j ⁻¹' (proj ⁻¹' b))ᶜ := by
        ext x
        simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
      rw [e1]
      exact htest.compl.union ((measurable_seenOf j) (hprojm hb)).compl
    refine (ae_map_iff hae hmeas).2 ?_
    filter_upwards [h5, hLI] with ω hω hint htst hmem
    exact (hω htst).2.2.1 hmem (hint htst)
  have h6 : ∀ᵐ z ∂L, proj z ∉ b := by
    refine (ae_map_iff (measurable_seenOf j).aemeasurable (hprojm hb).compl).2 ?_
    exact (ae_restrict_iff' measurableSet_trial_test).2 h3
  have h7 : ∀ᵐ z ∂L, LocallyIntegrable (heldValue p z.1 z.2.2 (!j)) := by
    filter_upwards [h2, h6] with z hz hz'
    exact not_not.1 fun hn => hz' (hz.2.2.2 hn)
  rw [hLρ] at h7
  exact ((ae_withDensity_iff' hdm).1 h7).mono fun z h hpos => h (pos_iff_ne_zero.1 hpos)

/-- Off the pair domain the two descriptions agree almost everywhere (no chamber, or a null trace). -/
theorem pair_agree_off : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), ∀ᵐ x ∂(volume : Measure ℂ), x ∉ pairDomain (z.1, pairAt j z.2.2 B) →
      pairValue p z.1 false (pairAt j z.2.2 B) x = pairValue p z.1 true (pairAt j z.2.2 B) x := by
  sorry

/-- Reciprocity: in each component the two descriptions have the same boundary values. (The turning of either order
has no boundary limit: identify the two turnings first, then take limits.) -/
theorem pair_agree_boundary : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), ∀ w ∈ pairDomain (z.1, pairAt j z.2.2 B), ∃ φ : ℂ → ℂ,
      QuantumZipper.K3.IsConformalOnto φ QuantumZipper.H
        (connectedComponentIn (pairDomain (z.1, pairAt j z.2.2 B)) w) ∧
      (∃ C : ℝ, ∀ ζ ∈ QuantumZipper.H, |pairValue p z.1 false (pairAt j z.2.2 B) (φ ζ) -
        pairValue p z.1 true (pairAt j z.2.2 B) (φ ζ)| ≤ C) ∧
      ∃ E : Finset ℝ, ∀ x : ℝ, x ∉ E → Tendsto (fun ζ => pairValue p z.1 false (pairAt j z.2.2 B) (φ ζ) -
        pairValue p z.1 true (pairAt j z.2.2 B) (φ ζ)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  sorry

/-- The two descriptions agree. -/
theorem pair_symm : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), ∀ᵐ x ∂(volume : Measure ℂ),
      pairValue p z.1 false (pairAt j z.2.2 B) x = pairValue p z.1 j (pairAt j z.2.2 B) x := by
  cases hj : j
  · exact Eventually.of_forall fun z _ => Eventually.of_forall fun B => Eventually.of_forall fun x => rfl
  rw [← hj]
  obtain ⟨G, GP, f, fP, hGm, hGPm, hf, hfP, hG, hGP, H⟩ := means_data p P hp hP u hu δ hm ht
  filter_upwards [(H J hJ e S D hae j).2 ρ κ hML, pair_agree_off p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML,
    pair_agree_boundary p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hoff hbd hpos
  obtain ⟨hzG, -, hzP⟩ := hz hpos
  have hI : z.1.marked := (hG j _ hzG).2.1
  filter_upwards [hzP, hoff hpos, hbd hpos] with B hB hoffB hbdB
  obtain ⟨-, hX, h1, h2, -⟩ := hGP _ hB
  filter_upwards [hoffB] with x hx
  by_cases hxV : x ∈ pairDomain (z.1, pairAt j z.2.2 B)
  swap
  · rw [hx hxV, hj]
  obtain ⟨φ, hφ, ⟨C, hC⟩, E, hE⟩ := hbdB x hxV
  have hu0 := pair_harmonic p hp z.1 hI _ hX h1 h2
  have hu1 := pair_harmonic_second p hp z.1 hI _ hX h1 h2
  have hmem : x ∈ φ '' QuantumZipper.H := by
    rw [hφ.image_eq]
    exact mem_connectedComponentIn hxV
  obtain ⟨ζ, hζ, hζx⟩ := hmem
  have hmaps : ∀ z' ∈ QuantumZipper.H, φ z' ∈ pairDomain (z.1, pairAt j z.2.2 B) := fun z' hz' =>
    connectedComponentIn_subset _ _ (hφ.image_eq ▸ mem_image_of_mem φ hz')
  have hharm : InnerProductSpace.HarmonicOnNhd (fun ζ => pairValue p z.1 false (pairAt j z.2.2 B) (φ ζ) -
      pairValue p z.1 true (pairAt j z.2.2 B) (φ ζ)) QuantumZipper.H := fun z' hz' =>
    IGBlueprint.Lib.N4_1.harmonicAt_comp
      (m := fun x => pairValue p z.1 false (pairAt j z.2.2 B) x - pairValue p z.1 true (pairAt j z.2.2 B) x)
      ((hu0 _ (hmaps z' hz')).sub (hu1 _ (hmaps z' hz'))) (hφ.diffOn.analyticAt (hφ.isOpen.mem_nhds hz'))
  have h0 := IGBlueprint.Lib.N11_1Rep.abs_le_of_data (E := E) (g := fun _ => 0) (M := 0) hharm hC hE
    (fun _ => by simp) ζ hζ
  rw [hj]
  have h3 := abs_nonpos_iff.1 h0
  rw [hζx, hj] at h3
  exact sub_eq_zero.1 h3

end Moving

/-! ### The values on the outer edge -/

/-- The covering of the outer edge reads one turn of the disc per turn of the strip. -/
theorem strip_periodic (I : AnnularCut) (hI : I.marked) (n : ℤ) (w : ℂ) (hw : w ∈ I.openStrip) :
    I.diskLift (deck n w) = I.diskLift w + fullTurn * n * Complex.I ∧ I.diskTurn (deck n w) = I.diskTurn w := by
  sorry

/-- Near a point of the outer edge off the full path, one translate of the half disc lies in one chamber, which
reaches the edge. -/
theorem edge_chamber (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve) (hA : HeldCross I j F A) (y : ℝ)
    (hy : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I), I.logPoint w ∈ I.region \ F.trace) :
    ∃ n : ℤ, ∃ D ∈ I.disks A (!j), (closure D.U ∩ I.oneEdge).Nonempty ∧ ∃ g : ℂ → ℂ,
      ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I),
        g w ∈ QuantumZipper.H ∧ D.chart (pt (g w)) = pt w := by
  sorry

theorem terminalWord_exists (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (D : Chamber) (hD : D ∈ I.disks A second)
    (hE : (closure D.U ∩ I.oneEdge).Nonempty) : ∃ v, I.terminalWord p second A D v ∧ TightWord v := by
  sorry

/-- The limit on the outer edge of the chamber formula, in the terminal chamber. -/
theorem terminal_limit (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (D : Chamber) (hD : D ∈ I.disks A second)
    (hE : (closure D.U ∩ I.oneEdge).Nonempty) (v : Word) (hv : I.terminalWord p second A D v) (τ : ℂ → ℝ)
    (hτ : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ) (y : ℝ)
    (hy : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) (g : ℂ → ℂ)
    (hg : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I),
      g w ∈ QuantumZipper.H ∧ D.chart (pt (g w)) = pt w) :
    Tendsto (fun w => v.mean p.q (g w) + chi p.q * τ (g w) - (if second then p.d else 0))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.rightHeight p y)) := by
  sorry

theorem held_takesRight (hp : p.good) (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve)
    (hA : HeldCross I j F A) :
    I.takesRight p {w | I.logPoint w ∈ I.region \ F.trace}
      (fun w => heldValue p I A (!j) (value (I.logPoint w)) - AnnularCut.γ p * (I.diskLift w).im -
        chi p.q * I.diskTurn w) := by
  intro y hy hnear
  obtain ⟨n, D, hD, hE, g, hg⟩ := edge_chamber I hI j F A hA y hnear
  have hT : fullTurn ≠ 0 := by
    have := Real.pi_pos
    unfold fullTurn; positivity
  set y' : ℝ := y - fullTurn * n with hy'
  have hfl : ⌊y' / fullTurn⌋ = ⌊y / fullTurn⌋ - n := by
    rw [show y' / fullTurn = y / fullTurn - n by rw [hy']; field_simp, Int.floor_sub_intCast]
  have hmod : y' - fullTurn * (⌊y' / fullTurn⌋ : ℤ) = y - fullTurn * (⌊y / fullTurn⌋ : ℤ) := by
    rw [hfl, hy']; push_cast; ring
  have hrh : I.rightHeight p y' = I.rightHeight p y + n * p.r := by
    unfold AnnularCut.rightHeight
    simp only [hmod]
    rw [hfl]; push_cast; ring
  obtain ⟨v, hv, hvt⟩ := terminalWord_exists p hp I hI A (!j) hA.1 D hD hE
  obtain ⟨τ, hτ⟩ := chartTurn_terminal I hI A (!j) hA.1 D hD hE
  have lim := terminal_limit p hp I hI A (!j) hA.1 D hD hE v hv τ hτ y' (hmod ▸ hy) g hg
  have hshift : Tendsto (deck (-n)) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) := by
    have e : deck (-n) ((I.modulus : ℂ) + y * Complex.I) = (I.modulus : ℂ) + y' * Complex.I := by
      rw [deck, hy']; push_cast; ring
    rw [← e]
    refine ContinuousWithinAt.tendsto_nhdsWithin ?_ fun w hw => ?_
    · exact (continuous_id.add continuous_const).continuousWithinAt
    · simpa [AnnularCut.openStrip, deck] using hw
  have h := (lim.comp hshift).sub_const ((n : ℝ) * p.r)
  rw [show I.rightHeight p y' - n * p.r = I.rightHeight p y by rw [hrh]; ring] at h
  have hext : Tendsto (fun w => AnnularCut.γ p * (I.edgeExt w - (I.diskLift w).im) - chi p.q * I.diskTurn w)
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 0) := by
    have he := edgeExt_outer I hI y
    have := ((he.1.sub he.2).const_mul (AnnularCut.γ p)).sub
      ((diskTurn_outer I hI y).const_mul (chi p.q))
    simpa using this
  have h' := h.add hext
  rw [add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hshift.eventually hg, self_mem_nhdsWithin] with w hw hwS
  set w' := deck (-n) w with hw'
  have hw'S : w' ∈ I.openStrip := by simpa [hw', AnnularCut.openStrip, deck] using hwS
  have hww : w = deck n w' := by rw [hw', deck, deck]; push_cast; ring
  have hlp : I.logPoint w' = I.logPoint w := by
    have : Complex.exp (w' - (I.modulus : ℂ)) = Complex.exp (w - (I.modulus : ℂ)) := by
      rw [show w' - (I.modulus : ℂ) = (w - I.modulus) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by
        rw [hw', deck, fullTurn]; push_cast; ring]
      exact Complex.exp_periodic.int_mul (-n) _
    unfold AnnularCut.logPoint
    rw [this]
  have hval : HeldValueAt p I A (!j) (value (I.logPoint w))
      (v.mean p.q (g w') + chi p.q * τ (g w') - (if (!j) = true then p.d else 0) +
        AnnularCut.γ p * I.edgeExt w') :=
    Or.inl ⟨D, hD, v, Or.inr ⟨hE, hv, hvt⟩, τ, Or.inl hτ, g w', hw.1, w', hw.2.symm, by rw [hlp], rfl⟩
  have hhv : heldValue p I A (!j) (value (I.logPoint w)) = _ :=
    heldValue_unique p hp I hI A (!j) hA.1 _ _ _ (Classical.epsilon_spec ⟨_, hval⟩) hval
  have hdk : I.edgeExt w = I.edgeExt w' + fullTurn * n := by
    conv_lhs => rw [hww]
    exact edgeExt_deck I hI n w' hw'S.2
  have hγ : AnnularCut.γ p * (fullTurn * n) = n * p.r := by
    unfold AnnularCut.γ; field_simp
  simp only [Function.comp]
  rw [hhv, hdk, mul_sub, mul_add, hγ]
  ring

theorem held_harmonic (hp : p.good) (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve)
    (hA : HeldCross I j F A) (o : OuterObservation) :
    Harmonic (heldDomain (o, I, F)) (heldValue p I A (!j)) := by
  sorry




theorem corr_cell (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) {V : Set ℂ} {W : Curve → Set ℂ} {ν : Measure Curve} (C : Cells p.q V W ν)
    (ch : C.ι → Chamber) (hC : Canon I p A second C ch) :
    ∀ᵐ B ∂ν, ∀ i, ∀ᵐ x ∂volume.restrict (C.U i), cellCorr p I A second B x =
      flowMean p.q (C.w i) (cellPiece I (ch i) B) (C.g i x) - (C.w i).mean p.q (C.g i x) := by
  sorry

theorem corr_off (hp : p.good) (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve)
    (hA : HeldCross I j F A) (hF : F.trace ∩ I.region = inRegion I A ∩ I.region) (o : OuterObservation)
    {ν : Measure Curve} (C : Cells p.q (heldDomain (o, I, F)) (fun B => pairDomain (I, pairAt j A B)) ν)
    (ch : C.ι → Chamber) (hC : Canon I p A (!j) C ch) :
    ∀ᵐ B ∂ν, ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i → cellCorr p I A (!j) B x = 0 := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hb := hI.2.2.2.2.1.1.2.2.1
  /- The logarithmic chart of the cut: the open strip goes into the region, two points with one image differ by
  whole turns, and the edges of the strip go outside the region. -/
  have ringMem : ∀ w : ℂ, w ∈ I.openStrip → Complex.exp (w - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
    intro w hw
    have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    have hw' : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨?_, ?_⟩
    · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
    · rw [e, Real.exp_lt_one_iff]; linarith [hw'.2]
  have poleNot : pole ∉ I.region := by
    intro h
    have h1 : pole ∈ connectedComponentIn ((I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ) (pt 0) := h.1
    apply connectedComponentIn_subset _ _ h1
    left
    have hf : I.outer.paths.1.finish = pole := hI.1.1
    have h2 : I.outer.paths.1.finish ∈ I.outer.paths.1.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact hf ▸ h2
  have logReg : ∀ w : ℂ, w ∈ I.openStrip → I.logPoint w ∈ I.region :=
    fun w hw => hb.mapsTo ⟨_, ringMem w hw, rfl⟩
  have ptL : ∀ w : ℂ, w ∈ I.openStrip → pt (value (I.logPoint w)) = I.logPoint w := by
    intro w hw
    have h : I.logPoint w ≠ pole := fun e => poleNot (e ▸ logReg w hw)
    induction hx : I.logPoint w using OnePoint.rec with
    | infty => exact absurd hx h
    | coe z => rfl
  have ringOpen : IsOpen (AnnularCut.ring I.modulus) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have coordDiff : DifferentiableOn ℂ (localCoord I.map) (AnnularCut.ring I.modulus) := by
    intro u hu
    have hmem : pt u ∈ pt '' AnnularCut.ring I.modulus := ⟨u, hu, rfl⟩
    refine (hI.2.2.2.2.1.1.2.2.2.2 u hmem ?_).differentiableWithinAt
    exact fun e => poleNot (e ▸ hb.mapsTo hmem)
  have coordInj : InjOn (localCoord I.map) (AnnularCut.ring I.modulus) := by
    intro u hu v hv e
    have key : ∀ x ∈ AnnularCut.ring I.modulus, I.map (pt x) = pt (localCoord I.map x) := by
      intro x hx
      have h : I.map (pt x) ≠ pole := fun e => poleNot (e ▸ hb.mapsTo ⟨x, hx, rfl⟩)
      unfold localCoord
      induction hy : I.map (pt x) using OnePoint.rec with
      | infty => exact absurd hy h
      | coe z => simp [Function.comp, hy]; rfl
    have : I.map (pt u) = I.map (pt v) := by rw [key u hu, key v hv, e]
    exact OnePoint.coe_injective (hb.injOn ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ this)
  have logEq : ∀ w v : ℂ, w ∈ I.openStrip → v ∈ I.openStrip → I.logPoint w = I.logPoint v →
      ∃ k : ℤ, w = v + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro w v hw hv e
    have q := coordInj (ringMem w hw) (ringMem v hv) (congrArg value e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 q
    exact ⟨n, by linear_combination hn⟩
  have logSurj : ∀ z : Sph, z ∈ I.region → ∃ w ∈ I.openStrip, I.logPoint w = z := by
    intro z hz
    obtain ⟨x, ⟨u, hu, rfl⟩, e⟩ := hb.surjOn hz
    have u0 : 0 < ‖u‖ := (Real.exp_pos _).trans hu.1
    have un : u ≠ 0 := norm_pos_iff.1 u0
    refine ⟨Complex.log u + I.modulus, ?_, ?_⟩
    · show (Complex.log u + (I.modulus : ℂ)).re ∈ Ioo 0 I.modulus
      rw [Complex.add_re, Complex.log_re, Complex.ofReal_re]
      have a : -I.modulus < Real.log ‖u‖ := (Real.lt_log_iff_exp_lt u0).2 hu.1
      have b : Real.log ‖u‖ < 0 := Real.log_neg u0 hu.2
      exact ⟨by linarith, by linarith⟩
    · unfold AnnularCut.logPoint
      rw [add_sub_cancel_right, Complex.exp_log un, e]
  have logBd : ∀ w : ℂ, w.re ∈ Icc 0 I.modulus → w ∉ I.openStrip → I.logPoint w ∉ I.region := by
    intro w hw hn h
    obtain ⟨v, hv, ev⟩ := logSurj _ h
    set e : ℂ → ℂ := fun w => Complex.exp (w - (I.modulus : ℂ)) with he
    have ec : Continuous e := by fun_prop
    have cl : w ∈ closure I.openStrip := by
      have : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
      rw [this, Complex.closure_preimage_re, closure_Ioo hm.ne]; exact hw
    haveI : (𝓝[I.openStrip] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 cl
    have into : Tendsto (fun x => pt (e x)) (𝓝[I.openStrip] w)
        (𝓝[closure (pt '' AnnularCut.ring I.modulus)] (pt (e w))) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨((OnePoint.continuous_coe.comp ec).tendsto w).mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_nhdsWithin_of_forall fun x hx => subset_closure ⟨_, ringMem x hx, rfl⟩
    have mem : pt (e w) ∈ closure (pt '' AnnularCut.ring I.modulus) :=
      isClosed_closure.mem_of_tendsto (into.mono_right nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => subset_closure ⟨_, ringMem x hx, rfl⟩)
    have lim : Tendsto I.logPoint (𝓝[I.openStrip] w) (𝓝 (I.logPoint w)) :=
      (hI.2.2.2.2.1.2 (pt (e w)) mem).tendsto.comp into
    have ne : e w ≠ e v := by
      intro q
      have n1 : ‖e w‖ = Real.exp (w.re - I.modulus) := by rw [he]; simp [Complex.norm_exp]
      have n2 : ‖e v‖ = Real.exp (v.re - I.modulus) := by rw [he]; simp [Complex.norm_exp]
      rw [q, n2] at n1
      have : v.re = w.re := by linarith [Real.exp_injective n1]
      exact hn (show w.re ∈ Ioo 0 I.modulus from this ▸ hv)
    obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, Metric.ball (e v) δ ⊆ AnnularCut.ring I.modulus ∧
        e w ∉ Metric.closedBall (e v) δ := by
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 ringOpen _ (ringMem v hv)
      have d : 0 < dist (e w) (e v) := dist_pos.2 ne
      refine ⟨min r (dist (e w) (e v) / 2), lt_min r0 (by linarith), ?_, ?_⟩
      · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hr
      · rw [Metric.mem_closedBall, not_le]
        exact (min_le_right _ _).trans_lt (by linarith)
    have op : IsOpen (localCoord I.map '' Metric.ball (e v) δ) :=
      (QuantumZipper.CA.univalentOPH Metric.isOpen_ball (coordDiff.mono hδ.1)
        (coordInj.mono hδ.1)).open_target
    have Op : IsOpen (pt '' (localCoord I.map '' Metric.ball (e v) δ)) := OnePoint.isOpen_image_coe.2 op
    have inO : I.logPoint w ∈ pt '' (localCoord I.map '' Metric.ball (e v) δ) := by
      refine ⟨value (I.logPoint v), ⟨e v, Metric.mem_ball_self δ0, rfl⟩, ?_⟩
      rw [ptL v hv, ev]
    have near : ∀ᶠ x in 𝓝[I.openStrip] w, e x ∈ Metric.closedBall (e v) δ := by
      filter_upwards [lim (Op.mem_nhds inO), self_mem_nhdsWithin] with x hx xs
      obtain ⟨_, ⟨u, hu, rfl⟩, q⟩ := hx
      have q' : value (I.logPoint x) = localCoord I.map u := by
        apply OnePoint.coe_injective
        exact (ptL x xs).trans q.symm
      have : e x = u := coordInj (ringMem x xs) (hδ.1 hu) q'
      exact this ▸ Metric.ball_subset_closedBall hu
    exact hδ.2 (Metric.isClosed_closedBall.mem_of_tendsto
      ((ec.tendsto w).mono_left nhdsWithin_le_nhds) near)
  /- The strip between two lifts of a held path: no two points of it differ by whole turns, the held path lies in
  the closed strip, and no point of the gap inside the open strip lies on a lift of the held path. -/
  have gapF : ∀ s : Bool, (∃ B, I.ordered (if s then (A, B) else (B, A))) →
      (∀ z ∈ I.gap A s, ∀ k : ℤ, z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ I.gap A s → k = 0) ∧
      (∀ a ∈ A.trace, ∃ v : ℂ, a = pt v ∧ v.re ∈ Icc 0 I.modulus) ∧
      (∀ z ∈ I.gap A s, z.re ∈ Ioo 0 I.modulus → ∀ a ∈ A.trace, ∀ k : ℤ,
        z ≠ value a + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
    clear hC hF hA
    intro s hA
    obtain ⟨lifted, hlifted⟩ : ∃ f : Curve → ℤ → ℝ → ℂ, ∀ c k t,
        f c k t = IGBlueprint.Lib.N77_4.uc c t + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I :=
      ⟨_, fun _ _ _ => rfl⟩
    have liftCross : ∀ (Y : Curve) (ρ : ℝ),
        IGBlueprint.Lib.N77_4.Cross I.modulus ρ (IGBlueprint.Lib.N77_4.uc Y) →
        ∀ k : ℤ, IGBlueprint.Lib.N77_4.Cross I.modulus (ρ + 2 * Real.pi * k) (lifted Y k) := by
      intro Y ρ H k
      have e : lifted Y k =
          fun t => IGBlueprint.Lib.N77_4.uc Y t + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I :=
        funext (hlifted Y k)
      have hre : ∀ t, (IGBlueprint.Lib.N77_4.uc Y t + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I).re =
          (IGBlueprint.Lib.N77_4.uc Y t).re := fun t => by simp
      rw [e]
      refine
        { cont := H.cont.add continuousOn_const
          inj := fun s hs t ht q => H.inj hs ht (add_right_cancel q)
          zero := ?_
          re := fun t ht => by simp only [hre]; exact H.re t ht
          one := by simp only [hre]; exact H.one }
      show IGBlueprint.Lib.N77_4.uc Y 0 + _ = _
      rw [H.zero]
      push_cast
      ring
    have pos : ∀ (Y : Curve) (k : ℤ),
        ((I.extendedLine Y).translate k).pos = IGBlueprint.Lib.N77_4.extPath (lifted Y k) := by
      intro Y k
      have e : (I.extendedLine Y).pos = IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc Y) :=
        IGBlueprint.Lib.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
      funext t
      show deck k ((I.extendedLine Y).pos t) = _
      rw [e]
      simp only [deck, IGBlueprint.Lib.N77_4.extPath, hlifted, fullTurn]
      push_cast
      ring
    -- both members of an ordered pair are held paths
    have held : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) →
        (pole ∉ A.trace ∧ A.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) ∧
          ∃ σ, IGBlueprint.Lib.N77_4.Cross I.modulus σ (IGBlueprint.Lib.N77_4.uc A)) ∧
        ∃ σ, IGBlueprint.Lib.N77_4.Cross I.modulus σ (IGBlueprint.Lib.N77_4.uc B) := by
      intro B hB
      have poles : pole ∉ (if s then (A, B) else (B, A)).1.trace ∧
          pole ∉ (if s then (A, B) else (B, A)).2.trace :=
        IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
          ⟨(hB.1 false).1, (hB.1 false).2.1, (hB.1 false).2.2.1, (hB.1 false).2.2.2.1⟩
          ⟨(hB.1 true).1, (hB.1 true).2.1, (hB.1 true).2.2.1, (hB.1 true).2.2.2.1⟩
          (fun j => ⟨(hB.2.2 j).1, (hB.2.2 j).2.1⟩)
      have mk : ∀ (Y : Curve) (e : Bool),
          (Y = if e then (if s then (A, B) else (B, A)).2 else (if s then (A, B) else (B, A)).1) →
          pole ∉ Y.trace → Y.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) ∧
            IGBlueprint.Lib.N77_4.Cross I.modulus (if e then I.force else I.driver)
              (IGBlueprint.Lib.N77_4.uc Y) := by
        intro Y e hY hp
        have q := hB.1 e
        rw [← hY] at q
        obtain ⟨q1, q2, q3, q4, -⟩ := q
        exact ⟨q4, IGBlueprint.Lib.N77_4.cross_uc hm q1 hp q2 q3 q4⟩
      cases s
      · exact ⟨⟨poles.2, (mk A true rfl poles.2).1, _, (mk A true rfl poles.2).2⟩, _,
          (mk B false rfl poles.1).2⟩
      · exact ⟨⟨poles.1, (mk A false rfl poles.1).1, _, (mk A false rfl poles.1).2⟩, _,
          (mk B true rfl poles.2).2⟩
    obtain ⟨B₀, hB₀⟩ := hA
    obtain ⟨⟨hpA, hclA, σ, HA⟩, τ, HB⟩ := held B₀ hB₀
    set P : ℤ → ℝ → ℂ := fun k => IGBlueprint.Lib.N77_4.extPath (lifted A k) with hP
    have PL : ∀ (Y : Curve) (ρ : ℝ), IGBlueprint.Lib.N77_4.Cross I.modulus ρ (IGBlueprint.Lib.N77_4.uc Y) →
        ∀ k, IGBlueprint.Lib.N29_1.ProperLine (IGBlueprint.Lib.N77_4.extPath (lifted Y k)) :=
      fun Y ρ h k => (liftCross Y ρ h k).properLine hm
    have L : ∀ k, IGBlueprint.Lib.N29_1.ProperLine (P k) := PL A σ HA
    have step : ∀ k : ℤ, IGBlueprint.Lib.N29_5Fin.Below (P k) (P (k + 1)) := by
      intro k
      have low : ∀ (Y Z : Curve) (ρ ρ' : ℝ),
          IGBlueprint.Lib.N77_4.Cross I.modulus ρ (IGBlueprint.Lib.N77_4.uc Y) →
          IGBlueprint.Lib.N77_4.Cross I.modulus ρ' (IGBlueprint.Lib.N77_4.uc Z) → ∀ i j : ℤ,
          ((I.extendedLine Y).translate i).lower ((I.extendedLine Z).translate j) →
          IGBlueprint.Lib.N29_5Fin.Below (IGBlueprint.Lib.N77_4.extPath (lifted Y i))
            (IGBlueprint.Lib.N77_4.extPath (lifted Z j)) := by
        intro Y Z ρ ρ' hY hZ i j h
        have q := h.2.2.1
        change range ((I.extendedLine Y).translate i).pos ⊆
          closure (IGBlueprint.Lib.N29_1.downSet ((I.extendedLine Z).translate j).pos) at q
        rw [pos, pos] at q
        exact IGBlueprint.Lib.N29_5Fin.below_of_down (PL Y ρ hY i) (PL Z ρ' hZ j) q
      cases s
      · have o : I.ordered (B₀, A) := hB₀
        exact (low A B₀ σ τ HA HB k (k + 1) (o.2.2 k).2.1).trans
          (low B₀ A τ σ HB HA (k + 1) (k + 1) (o.2.2 (k + 1)).1)
      · have o : I.ordered (A, B₀) := hB₀
        exact (low A B₀ σ τ HA HB k k (o.2.2 k).1).trans (low B₀ A τ σ HB HA k (k + 1) (o.2.2 k).2.1)
    have mono : ∀ j k : ℤ, j ≤ k → IGBlueprint.Lib.N29_5Fin.Below (P j) (P k) := by
      intro j k h
      induction k, h using Int.le_induction with
      | base => exact ⟨Subset.rfl, Subset.rfl⟩
      | succ k _ ih => exact ih.trans (step k)
    have sd := fun k => (L k).sides
    have noBoth : ∀ k z, z ∈ IGBlueprint.Lib.N29_1.upSet (P k) →
        z ∈ IGBlueprint.Lib.N29_1.downSet (P k) → False :=
      fun k z a b => Set.disjoint_left.1 (sd k).2.2.1 a b
    have shift : ∀ (j k : ℤ) (z : ℂ),
        (z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.upSet (P (j + k)) ↔
            z ∈ IGBlueprint.Lib.N29_1.upSet (P j)) ∧
          (z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.downSet (P (j + k)) ↔
            z ∈ IGBlueprint.Lib.N29_1.downSet (P j)) := by
      intro j k z
      refine IGBlueprint.Lib.N29_1.sides_translate (L j) (L (j + k)) ?_ z
      have e : P (j + k) = (fun z => z + (k : ℂ) * (2 * Real.pi * Complex.I)) ∘ P j := by
        funext t
        simp only [hP, Function.comp, IGBlueprint.Lib.N77_4.extPath, hlifted]
        push_cast
        ring
      rw [e, range_comp]
    set k0 : ℤ := if s then 0 else -1 with hk0
    have gapeq : I.gap A s =
        IGBlueprint.Lib.N29_1.upSet (P k0) ∩ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1)) := by
      have t0 : I.extendedLine A = (I.extendedLine A).translate 0 := by
        have : deck 0 = id := by funext w; simp [deck]
        show _ = ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage)
        rw [this]; rfl
      have up : ∀ k : ℤ, ((I.extendedLine A).translate k).above = IGBlueprint.Lib.N29_1.upSet (P k) := by
        intro k
        show IGBlueprint.Lib.N29_1.upSet ((I.extendedLine A).translate k).pos = _
        rw [pos]
      have dn : ∀ k : ℤ, ((I.extendedLine A).translate k).below = IGBlueprint.Lib.N29_1.downSet (P k) := by
        intro k
        show IGBlueprint.Lib.N29_1.downSet ((I.extendedLine A).translate k).pos = _
        rw [pos]
      have up0 : (I.extendedLine A).above = IGBlueprint.Lib.N29_1.upSet (P 0) := by rw [t0]; exact up 0
      have dn0 : (I.extendedLine A).below = IGBlueprint.Lib.N29_1.downSet (P 0) := by rw [t0]; exact dn 0
      unfold AnnularCut.gap
      cases s
      · simp only [hk0, Bool.false_eq_true, if_false]
        rw [up (-1), dn0]; rfl
      · simp only [hk0, if_true]
        rw [up0, dn 1]; rfl
    have inStrip : ∀ a ∈ A.trace, ∃ v : ℂ, a = pt v ∧ v.re ∈ Icc 0 I.modulus := by
      intro a ha
      have c := hclA ha
      induction a using OnePoint.rec with
      | infty => exact absurd ha hpA
      | coe v =>
        refine ⟨v, rfl, ?_⟩
        have : v ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
          rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
          exact c
        have e : {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
        rwa [e, Complex.closure_preimage_re, closure_Ioo hm.ne] at this
    refine ⟨?_, inStrip, ?_⟩
    · intro z hz k hk
      rw [gapeq] at hz hk
      have no : ∀ (z : ℂ) (k : ℤ), 1 ≤ k → z ∈ IGBlueprint.Lib.N29_1.upSet (P k0) →
          z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1)) → False := by
        intro z k k1 u d
        have e : k0 + 1 = (k0 + 1 - k) + k := by ring
        rw [e] at d
        have d' := (shift (k0 + 1 - k) k z).2.1 d
        exact noBoth k0 z u ((mono (k0 + 1 - k) k0 (by omega)).1 d')
      rcases lt_trichotomy k 0 with h | h | h
      · refine (no (z + (k : ℂ) * (2 * Real.pi * Complex.I)) (-k) (by omega) hk.1 ?_).elim
        have : z + (k : ℂ) * (2 * Real.pi * Complex.I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = z := by
          push_cast; ring
        rw [this]; exact hz.2
      · exact h
      · exact (no z k (by omega) hz.1 hk.2).elim
    · intro z hz hzr a ha k e
      rw [gapeq] at hz
      obtain ⟨t, ht, ea⟩ := ha
      have zr : z ∈ range (P k) := by
        refine ⟨t, ?_⟩
        rw [show P k t = lifted A k t from IGBlueprint.Lib.N77_4.extPath_mid _ ht, e, ← ea]
        simp only [hlifted, IGBlueprint.Lib.N77_4.uc]
        push_cast
        ring
      rcases le_or_gt k k0 with h | h
      · have c : z ∈ closure (IGBlueprint.Lib.N29_1.downSet (P k0)) :=
          closure_mono (mono k k0 h).1 ((L k).subset_closure_sides zr).2
        obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c _ (sd k0).1 hz.1
        exact noBoth k0 w w1 w2
      · have c : z ∈ closure (IGBlueprint.Lib.N29_1.upSet (P (k0 + 1))) :=
          closure_mono (mono (k0 + 1) k (by omega)).2 ((L k).subset_closure_sides zr).1
        obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c _ (sd (k0 + 1)).2.1 hz.2
        exact noBoth (k0 + 1) w w2 w1
  have G := gapF (!j) hA.1
  -- A point of a chamber lies in the open strip and in the gap.
  have memS : ∀ D ∈ I.disks A (!j), ∀ w : ℂ, pt w ∈ D.U → w ∈ I.openStrip ∧ w ∈ I.gap A (!j) := by
    intro D hD w hw
    refine ⟨?_, ?_⟩
    · obtain ⟨z, -, e⟩ := hD.1
      have := connectedComponentIn_subset _ _ (e ▸ hw)
      obtain ⟨v, hv, q⟩ := this.1
      have q' : v = w := OnePoint.coe_injective q
      subst q'
      exact hv
    · obtain ⟨v, hv, q⟩ := hD.2.2.1 hw
      have q' : v = w := OnePoint.coe_injective q
      subst q'
      exact hv
  -- Two chambers with a common point are one component of the strip off the pieces.
  have sameU : ∀ D ∈ I.disks A (!j), ∀ E ∈ I.disks A (!j), ∀ y : Sph, y ∈ D.U → y ∈ E.U → D.U = E.U := by
    intro D hD E hE y hyD hyE
    obtain ⟨a, -, ea⟩ := hD.1
    obtain ⟨b, -, eb⟩ := hE.1
    rw [ea] at hyD ⊢
    rw [eb] at hyE ⊢
    exact (connectedComponentIn_eq hyD).trans (connectedComponentIn_eq hyE).symm
  -- The planar domain of a chamber depends on its open set only.
  have cellU : ∀ D E : Chamber, D.U = E.U → cellDomain I D = cellDomain I E := by
    intro D E h
    unfold cellDomain
    rw [h]
  -- For almost every moving path, the part of the domain outside all cells avoids both paths.
  have hB : ∀ᵐ B ∂ν, heldDomain (o, I, F) \ ⋃ i, C.U i ⊆ pairDomain (I, pairAt j A B) := by
    clear hC ch
    cases C
    rename_i hW
    filter_upwards [hW] with B hB
    intro y hy
    have hB' : pairDomain (I, pairAt j A B) = _ := hB
    rw [hB']
    exact Or.inl hy
  filter_upwards [hB] with B hB
  refine Filter.Eventually.of_forall fun x hx => ?_
  unfold cellCorr
  rw [dif_neg]
  rintro ⟨D, hD, hxD, b, hbB, hbD⟩
  have hbT : b ∈ B.trace := by
    obtain ⟨t, ht, e⟩ := hbB
    exact ⟨t, Ioo_subset_Icc_self ht, e⟩
  obtain ⟨w, hwg, rfl⟩ := hD.2.2.1 hbD
  have hws : w ∈ I.openStrip := (memS D hD w hbD).1
  -- The point of the plane which the moving path passes in the chamber.
  have hzB : pt (value (I.logPoint w)) ∈ inRegion I B := by
    rw [inRegion.eq_def, ptL w hws]
    exact ⟨pt w, hbT, rfl⟩
  have hzP : value (I.logPoint w) ∉ pairDomain (I, pairAt j A B) := by
    rw [pairDomain.eq_def]
    rintro ⟨-, h⟩
    apply h
    cases j
    · exact Or.inr hzB
    · exact Or.inl hzB
  have hzV : value (I.logPoint w) ∉ heldDomain (o, I, F) \ ⋃ i, C.U i := fun h => hzP (hB h)
  have hreg : I.logPoint w ∈ I.region := logReg w hws
  have h1 : pt (value (I.logPoint w)) ∈ I.region := by rw [ptL w hws]; exact hreg
  by_cases hzU : value (I.logPoint w) ∈ ⋃ i, C.U i
  · -- The point lies in a cell, so the chamber is that cell and `x` lies in it.
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzU
    rw [(hC i).2.1, cellDomain.eq_def] at hi
    obtain ⟨w', hw'D, hw'e⟩ := hi
    have hw' := memS (ch i) (hC i).1 w' hw'D
    obtain ⟨k, hk⟩ := logEq w w' hws hw'.1 (by rw [hw'e, ptL w hws])
    have k0 := G.1 w' hw'.2 k (by rw [← hk]; exact hwg)
    have hww : w = w' := by rw [hk, k0]; simp
    subst hww
    have e := cellU D (ch i) (sameU D hD (ch i) (hC i).1 _ hbD hw'D)
    exact hx (mem_iUnion.2 ⟨i, by rw [(hC i).2.1, ← e]; exact hxD⟩)
  · -- Otherwise the point is on the full path, hence on a lift of the held path, which the gap avoids.
    have hzF : pt (value (I.logPoint w)) ∈ F.trace := by
      by_contra hn
      apply hzV
      refine ⟨?_, hzU⟩
      rw [heldDomain.eq_def]
      exact ⟨h1, hn⟩
    have hzA : pt (value (I.logPoint w)) ∈ inRegion I A ∩ I.region := by
      rw [← hF]; exact ⟨hzF, h1⟩
    have hzA' := hzA.1
    rw [inRegion.eq_def] at hzA'
    obtain ⟨a, ha, hae⟩ := hzA'
    obtain ⟨v, rfl, hv⟩ := G.2.1 a ha
    have hvw : I.logPoint v = I.logPoint w := by rw [← ptL w hws]; exact hae
    by_cases hvs : v ∈ I.openStrip
    · obtain ⟨k, hk⟩ := logEq w v hws hvs hvw.symm
      exact G.2.2 w hwg hws (pt v) ha k hk
    · exact logBd v hv hvs (by rw [hvw]; exact hreg)

/-! ### The correction is locally integrable -/

/-- The second moment of the change of the mean by the curve: the martingale's quadratic variation is the fall of the
log conformal radius, and the conformal radius at the end is at least the distance to the curve and the line.
(`flowMean - mean` is read in a measurable version.) -/
theorem flowMean_sq_log (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 4) (M : ℝ) : ∃ K : ℝ≥0, ∀ w : Word, w.ready →
    (∀ s r, |w.cum s r| ≤ M) → ∀ S : Set Sph, IsClosed S → ∃ N : Curve × ℂ → ℝ, Measurable N ∧
      (∀ᵐ c ∂(paired q w).map (fun x => x.1.through S), ∀ᵐ z ∂volume.restrict QuantumZipper.H,
        N (c, z) = flowMean q w c z - w.mean q z) ∧
      ∀ z ∈ QuantumZipper.H,
        ∫⁻ c, ENNReal.ofReal (N (c, z) ^ 2) ∂(paired q w).map (fun x => x.1.through S) ≤
          K + ∫⁻ c, ENNReal.ofReal (Real.log (z.im / Metric.infDist z (pt ⁻¹' c.trace)))
            ∂(paired q w).map (fun x => x.1.through S) := by
  sorry

/-- The uniform interior one-point estimate, for any number of force points with bounded cumulative weights. -/
theorem flowLine_one_point (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 4) (M : ℝ) : ∃ K : ℝ≥0, ∀ w : Word, w.ready →
    (∀ s r, |w.cum s r| ≤ M) → ∀ S : Set Sph, IsClosed S → ∀ z ∈ QuantumZipper.H,
      ∫⁻ c, ENNReal.ofReal (Real.log (z.im / Metric.infDist z (pt ⁻¹' c.trace)))
        ∂(paired q w).map (fun x => x.1.through S) ≤ K := by
  sorry

/-- Winding of the flow line: the change of the mean by the curve has a second moment bounded at all points,
uniformly over the words with bounded cumulative weights. -/
theorem flowMean_sq (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 4) (M : ℝ) : ∃ K : ℝ≥0, ∀ w : Word, w.ready →
    (∀ s r, |w.cum s r| ≤ M) → ∀ S : Set Sph, IsClosed S → ∃ N : Curve × ℂ → ℝ, Measurable N ∧
      (∀ᵐ c ∂(paired q w).map (fun x => x.1.through S), ∀ᵐ z ∂volume.restrict QuantumZipper.H,
        N (c, z) = flowMean q w c z - w.mean q z) ∧
      ∀ z ∈ QuantumZipper.H,
        ∫⁻ c, ENNReal.ofReal (N (c, z) ^ 2) ∂(paired q w).map (fun x => x.1.through S) ≤ K := by
  obtain ⟨K1, h1⟩ := flowMean_sq_log q hq M
  obtain ⟨K2, h2⟩ := flowLine_one_point q hq M
  refine ⟨K1 + K2, fun w hw hM S hS => ?_⟩
  obtain ⟨N, hN, hae, hb⟩ := h1 w hw hM S hS
  refine ⟨N, hN, hae, fun z hz => (hb z hz).trans ?_⟩
  rw [ENNReal.coe_add]
  gcongr
  exact h2 w hw hM S hS z hz

/-- The words of the chambers of one held path have bounded cumulative weights. -/
theorem chamberWord_cum_bound (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) : ∃ M : ℝ, ∀ D ∈ I.disks A second, ∀ v : Word,
      ChamberWord p I A second D v → ∀ s r, |v.cum s r| ≤ M := by
  sorry

/-- A function which in every cell is read from the piece of the moving path through a kernel with bounded second
moments, and vanishes off the cells, is almost surely locally integrable. -/
theorem cells_locallyIntegrable {q : ℝ} {V : Set ℂ} {W : Curve → Set ℂ} {ν : Measure Curve}
    [IsProbabilityMeasure ν] (C : Cells q V W ν) (f : Curve → ℂ → ℝ) (N : C.ι → Curve × ℂ → ℝ)
    (hN : ∀ i, Measurable (N i)) (K : ℝ≥0)
    (hK : ∀ i, ∀ z ∈ QuantumZipper.H, ∫⁻ c, ENNReal.ofReal (N i (c, z) ^ 2) ∂ν.map (C.X i) ≤ K)
    (hf : ∀ᵐ B ∂ν, (∀ i, ∀ᵐ x ∂volume.restrict (C.U i), f B x = N i (C.X i B, C.g i x)) ∧
      ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i → f B x = 0) :
    ∀ᵐ B ∂ν, LocallyIntegrable (f B) := by
  have := C.countable
  have hg : ∀ i, Measurable ((C.U i).indicator (C.g i)) := fun i => by
    rw [← Set.piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (C.hg i).diffOn.continuousOn continuousOn_const
      (C.isOpen i).measurableSet
  set F : C.ι → Curve × ℂ → ℝ := fun i => (Prod.snd ⁻¹' C.U i).indicator
    fun a => N i (C.X i a.1, (C.U i).indicator (C.g i) a.2) with hFdef
  have hF : ∀ i, Measurable (F i) := fun i =>
    ((hN i).comp (((C.meas i).comp measurable_fst).prodMk ((hg i).comp measurable_snd))).indicator
      (measurable_snd (C.isOpen i).measurableSet)
  set G : Curve × ℂ → ℝ := fun a =>
    (∑' i, ENNReal.ofReal (F i a)).toReal - (∑' i, ENNReal.ofReal (-F i a)).toReal with hGdef
  have hG : Measurable G :=
    (Measurable.ennreal_tsum fun i => (hF i).ennreal_ofReal).ennreal_toReal.sub
      (Measurable.ennreal_tsum fun i => (hF i).neg.ennreal_ofReal).ennreal_toReal
  have hin : ∀ i (B : Curve) (x : ℂ), x ∈ C.U i → G (B, x) = N i (C.X i B, C.g i x) ∧
      ∑' k, ENNReal.ofReal (F k (B, x) ^ 2) = ENNReal.ofReal (N i (C.X i B, C.g i x) ^ 2) := by
    intro i B x hx
    have h0 : ∀ k, k ≠ i → F k (B, x) = 0 := fun k hk =>
      indicator_of_notMem (show (B, x) ∉ Prod.snd ⁻¹' C.U k from
        fun h => Set.disjoint_left.1 (C.disj hk) h hx) _
    have h1 : F i (B, x) = N i (C.X i B, C.g i x) := by
      simp only [hFdef]
      rw [indicator_of_mem (show (B, x) ∈ Prod.snd ⁻¹' C.U i from hx), indicator_of_mem hx]
    refine ⟨?_, ?_⟩
    · simp only [hGdef]
      rw [tsum_eq_single i fun k hk => by rw [h0 k hk, ENNReal.ofReal_zero],
        tsum_eq_single i fun k hk => by rw [h0 k hk, neg_zero, ENNReal.ofReal_zero], h1,
        ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_eq_self]
    · rw [tsum_eq_single i fun k hk => by rw [h0 k hk]; simp, h1]
  have hout : ∀ (B : Curve) (x : ℂ), x ∉ ⋃ i, C.U i → G (B, x) = 0 ∧
      ∑' k, ENNReal.ofReal (F k (B, x) ^ 2) = 0 := by
    intro B x hx
    have h0 : ∀ k, F k (B, x) = 0 := fun k =>
      indicator_of_notMem (show (B, x) ∉ Prod.snd ⁻¹' C.U k from fun h => hx (mem_iUnion.2 ⟨k, h⟩)) _
    exact ⟨by simp [hGdef, h0], by simp [h0]⟩
  have hsq : ∀ a : Curve × ℂ, ENNReal.ofReal (G a ^ 2) = ∑' k, ENNReal.ofReal (F k a ^ 2) := by
    rintro ⟨B, x⟩
    by_cases hx : x ∈ ⋃ i, C.U i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [(hin i B x hi).1, (hin i B x hi).2]
    · rw [(hout B x hx).1, (hout B x hx).2]
      simp
  have hbound : ∀ x : ℂ, ∫⁻ B, ENNReal.ofReal (G (B, x) ^ 2) ∂ν ≤ K := by
    intro x
    by_cases hx : x ∈ ⋃ i, C.U i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have hgx : C.g i x ∈ QuantumZipper.H := (C.hg i).image_eq ▸ mem_image_of_mem _ hi
      simp_rw [(hin i _ x hi).1]
      rw [← lintegral_map (f := fun c => ENNReal.ofReal (N i (c, C.g i x) ^ 2))
        ((hN i).comp (measurable_id.prodMk measurable_const) |>.pow_const 2).ennreal_ofReal (C.meas i)]
      exact hK i _ hgx
    · simp [fun B => (hout B x hx).1]
  have hfin : ∀ n : ℕ, ∀ᵐ B ∂ν,
      ∫⁻ x in Metric.closedBall (0 : ℂ) n, ENNReal.ofReal (G (B, x) ^ 2) < ∞ := by
    intro n
    have hm : Measurable fun a : Curve × ℂ => ENNReal.ofReal (G a ^ 2) := (hG.pow_const 2).ennreal_ofReal
    refine ae_lt_top hm.lintegral_prod_right' (ne_of_lt ?_)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc ∫⁻ x in Metric.closedBall (0 : ℂ) n, ∫⁻ B, ENNReal.ofReal (G (B, x) ^ 2) ∂ν
        ≤ ∫⁻ _ in Metric.closedBall (0 : ℂ) n, (K : ℝ≥0∞) := lintegral_mono fun x => hbound x
      _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_closedBall_lt_top
  filter_upwards [ae_all_iff.2 hfin, hf] with B hB hfB
  have hfG : f B =ᵐ[volume] fun x => G (B, x) := by
    have h1 : ∀ᵐ x ∂(volume : Measure ℂ), ∀ i, x ∈ C.U i → f B x = N i (C.X i B, C.g i x) :=
      ae_all_iff.2 fun i => (ae_restrict_iff' (C.isOpen i).measurableSet).1 (hfB.1 i)
    filter_upwards [h1, hfB.2] with x h1x h2x
    by_cases hx : x ∈ ⋃ i, C.U i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [h1x i hi, (hin i B x hi).1]
    · rw [h2x hx, (hout B x hx).1]
  have hGB : Measurable fun x => G (B, x) := hG.comp measurable_prodMk_left
  refine locallyIntegrable_iff.2 fun k hk => ?_
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine IntegrableOn.mono_set ?_ (hR.trans (Metric.closedBall_subset_closedBall hn))
  refine Integrable.congr ?_ (ae_restrict_of_ae hfG.symm)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) n)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h2 : Integrable (fun x => G (B, x) ^ 2) (volume.restrict (Metric.closedBall (0 : ℂ) n)) :=
    ⟨(hGB.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).2 (hB n)⟩
  refine ((integrable_const (1 : ℝ)).add h2).mono' hGB.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖G (B, x)‖ ≤ 1 + G (B, x) ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|G (B, x)| - 1), sq_abs (G (B, x))]

/-- A property of almost every point of the half plane holds at the chart of almost every point of a cell. -/
theorem ae_chart {q : ℝ} {V : Set ℂ} {W : Curve → Set ℂ} {ν : Measure Curve} (C : Cells q V W ν) (i : C.ι)
    (P : ℂ → Prop) (h : ∀ᵐ z ∂volume.restrict QuantumZipper.H, P z) :
    ∀ᵐ x ∂volume.restrict (C.U i), P (C.g i x) := by
  have hH : MeasurableSet QuantumZipper.H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  rw [ae_restrict_iff' hH, ae_iff] at h
  rw [ae_restrict_iff' (C.isOpen i).measurableSet, ae_iff]
  refine measure_mono_null (t := C.f i '' {z | ¬ (z ∈ QuantumZipper.H → P z)}) (fun x hx => ?_) ?_
  · obtain ⟨hxU, hxP⟩ := Classical.not_imp.1 hx
    exact ⟨C.g i x, fun h' => hxP (h' ((C.hg i).image_eq ▸ mem_image_of_mem _ hxU)), C.fg i x hxU⟩
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ h
    exact ((C.hf i).diffOn.restrictScalars ℝ).mono fun z hz => (Classical.not_imp.1 hz).1

section Moving2

variable (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
  (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
  (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ)
include hp hP hu hm ht hJ hae hML

/-- The correction by the moving path in its chambers is locally integrable (winding of the moving path). -/
theorem cellCorr_integrable : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (cellCorr p z.1 z.2.2 (!j) B) := by
  obtain ⟨G, GP, f, fP, hGm, hGPm, hf, hfP, hG, hGP, H⟩ := means_data p P hp hP u hu δ hm ht
  filter_upwards [(H J hJ e S D hae j).2 ρ κ hML,
    chambers_exist p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hc hpos
  obtain ⟨hzG, hzA, -⟩ := hz hpos
  obtain ⟨C, ch, hC⟩ := hc hpos
  obtain ⟨-, hI, hA, hF, -⟩ := hG j _ hzG
  change z.1.marked at hI
  change HeldCross z.1 j z.2.1 (heldCross z.1 j z.2.1) at hA
  change z.2.1.trace ∩ z.1.region = inRegion z.1 (heldCross z.1 j z.2.1) ∩ z.1.region at hF
  rw [hzA] at hA hF
  have := C.countable
  have := hML.2.1 (z.1, z.2.2)
  obtain ⟨M, hM⟩ := chamberWord_cum_bound p hp z.1 hI z.2.2 (!j) hA.1
  obtain ⟨K, hK⟩ := flowMean_sq p.q hp.1 M
  have hN := fun i => hK (C.w i) (C.ready i) (hM _ (hC i).1 _ (hC i).2.2.2.2.1) (C.S i) (C.closed i)
  choose N hNm hNae hNb using hN
  refine cells_locallyIntegrable C _ N hNm K (fun i w hw => by rw [C.law i]; exact hNb i w hw) ?_
  have hXa : ∀ᵐ B ∂κ (z.1, z.2.2), ∀ i, C.X i B = cellPiece z.1 (ch i) B :=
    ae_all_iff.2 fun i => (hC i).2.2.2.2.2
  have hNB : ∀ᵐ B ∂κ (z.1, z.2.2), ∀ i, ∀ᵐ w ∂volume.restrict QuantumZipper.H,
      N i (C.X i B, w) = flowMean p.q (C.w i) (C.X i B) w - (C.w i).mean p.q w :=
    ae_all_iff.2 fun i => ae_of_ae_map (C.meas i).aemeasurable (by rw [C.law i]; exact hNae i)
  filter_upwards [corr_cell p hp _ hI _ _ hA.1 C ch hC,
    corr_off p hp _ hI j _ _ hA hF z.1.outer C ch hC, hXa, hNB] with B hcell hoff hX hNB
  refine ⟨fun i => ?_, hoff⟩
  filter_upwards [hcell i, ae_chart C i _ (hNB i)] with x h1 h2
  rw [h1, h2, hX i]

theorem pair_integrable : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (pairValue p z.1 false (pairAt j z.2.2 B)) := by
  filter_upwards [held_integrable p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML,
    pair_symm p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML,
    cellCorr_integrable p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z h1 h2 h3 hpos
  filter_upwards [h2 hpos, h3 hpos] with B hB hc
  have e : pairValue p z.1 j (pairAt j z.2.2 B) =
      heldValue p z.1 z.2.2 (!j) + cellCorr p z.1 z.2.2 (!j) B := by
    funext x
    cases j <;> rfl
  have h : LocallyIntegrable (pairValue p z.1 j (pairAt j z.2.2 B)) := e ▸ (h1 hpos).add hc
  intro x
  obtain ⟨t, ht', hi⟩ := h x
  refine ⟨t, ht', hi.congr_fun_ae (ae_restrict_of_ae ?_)⟩
  exact hB.mono fun y hy => hy.symm

end Moving2

theorem means_sets (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (G : Bool → Set Held) (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, z.1 = z.2.1.outer ∧ z.2.1.marked ∧
        HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
        z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region) ∧
      (∀ w ∈ GP, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) ∧
      (∀ j, Measurable fun z => regular ⊤ (meanHeld p G j z)) ∧
      Measurable (fun w => regular ⊤ (meanPair p GP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧ heldCross z.1 j z.2.1 = z.2.2 ∧
                ∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP := by
  obtain ⟨G, GP, f, fP, hGm, hGPm, hf, hfP, hG, hGP, H⟩ := means_data p P hp hP u hu δ hm ht
  obtain ⟨Pt, hPt, hPv⟩ := cutPoint_measurable
  set G' : Bool → Set Held := fun j => G j ∩ {z | LocallyIntegrable (fun x => f j (z, x))} with hG'
  set GP' : Set (AnnularCut × DirectedPair) := GP ∩ {w | LocallyIntegrable (fun x => fP (w, x))} with hGP'
  have hG'm : ∀ j, MeasurableSet (G' j) := fun j => (hGm j).inter (measurableSet_locallyIntegrable _ (hf j))
  have hGP'm : MeasurableSet GP' := hGPm.inter (measurableSet_locallyIntegrable _ hfP)
  have congr : ∀ (g g' : ℂ → ℝ), g =ᵐ[volume] g' → LocallyIntegrable g → LocallyIntegrable g' := by
    intro g g' h hg x
    obtain ⟨s, hs, hi⟩ := hg x
    exact ⟨s, hs, hi.congr_fun_ae (ae_restrict_of_ae h)⟩
  refine ⟨G', GP', hG'm, hGP'm, fun j z hz => ?_, fun w hw => ?_, fun j => ?_, ?_,
    measurable_greenCov_heldDomain, fun φ => ?_, fun J hJ e S D hae j => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hG j z hz.1
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hGP w hw.1
    exact ⟨h1, h2, h3, h4⟩
  · refine measurable_regular (f j) (hf j) (meanHeld p G' j) (G' j) (hG'm j) (fun z hz => ?_) (fun z hz => ?_)
      fun z hz => if_neg hz
    · rw [show meanHeld p G' j z = heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) from if_pos hz]
      exact (hG j z hz.1).2.2.2.2
    · rw [show meanHeld p G' j z = heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) from if_pos hz]
      exact congr _ _ (hG j z hz.1).2.2.2.2.symm hz.2
  · refine measurable_regular fP hfP (meanPair p GP') GP' hGP'm (fun w hw => ?_) (fun w hw => ?_)
      fun w hw => if_neg hw
    · rw [show meanPair p GP' w = pairValue p w.1 false w.2 from if_pos hw]
      exact (hGP w hw.1).2.2.2.2
    · rw [show meanPair p GP' w = pairValue p w.1 false w.2 from if_pos hw]
      exact congr _ _ (hGP w hw.1).2.2.2.2.symm hw.2
  · refine measurable_greenCov_pairDomain hGP'm (fun w hw => ?_) Pt hPt hPv φ
    obtain ⟨h1, h2, h3, h4, -⟩ := hGP w hw.1
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ha, hb⟩ := H J hJ e S D hae j
  refine ⟨ha.mono fun y hy => ⟨hy.1, congr _ _ (hG j y hy.1).2.2.2.2 hy.2⟩, fun ρ κ hML => ?_⟩
  filter_upwards [hb ρ κ hML, held_integrable p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML,
    pair_integrable p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hint hint' hpos
  obtain ⟨hzG, hzA, hzP⟩ := hz hpos
  refine ⟨⟨hzG, congr _ _ (hG j _ hzG).2.2.2.2 ?_⟩, hzA, ?_⟩
  · change LocallyIntegrable (heldValue p z.1 (heldCross z.1 j z.2.1) (!j))
    rw [hzA]
    exact hint hpos
  · filter_upwards [hzP, hint' hpos] with B hB h
    exact ⟨hB, congr _ _ (hGP _ hB).2.2.2.2 h⟩

/-! ### Assembly -/

theorem held_isHeldMean (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) : IsHeldMean p I A second (heldValue p I A second) := by
  have key : ∀ x y, HeldValueAt p I A second x y → heldValue p I A second x = y := fun x y h =>
    heldValue_unique p hp I hI A second hA _ _ _ (Classical.epsilon_spec ⟨_, h⟩) h
  refine ⟨fun D hD v hv τ hτ ζ hζ w hw => key _ _ ?_, fun hs right D hD τ hτ ζ hζ w hw => key _ _ ?_⟩
  · exact Or.inl ⟨D, hD, v, hv, τ, hτ, ζ, hζ, w, hw, rfl, rfl⟩
  · exact Or.inr ⟨hs, right, D, hD, τ, hτ, ζ, hζ, w, hw, rfl, rfl⟩

theorem means_flow_of_parts (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (m : Bool → Held → ℂ → ℝ) (mP : AnnularCut × DirectedPair → ℂ → ℝ) (G : Bool → Set Held)
      (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, FieldData (heldDomain z) (m j z)) ∧ (∀ w ∈ GP, FieldData (pairDomain w) (mP w)) ∧
      (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧ Measurable (fun w => regular ⊤ (mP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧ y.1 = y.2.1.outer ∧ y.2.1.marked ∧
            y.2.1.takesRight p {w | y.2.1.logPoint w ∈ y.2.1.region \ y.2.2.trace}
              (fun w => m j y (value (y.2.1.logPoint w)) - AnnularCut.γ p * (y.2.1.diskLift w).im -
                chi p.q * y.2.1.diskTurn w)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧
              (∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP) ∧
              ∀ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1))
                  (fun B => pairDomain (z.1, pairAt j z.2.2 B)) (κ (z.1, z.2.2))) (ch : C.ι → Chamber),
                Canon z.1 p z.2.2 (!j) C ch →
                  (∀ᵐ B ∂κ (z.1, z.2.2), (∀ i, ∀ᵐ x ∂volume.restrict (C.U i),
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x +
                        (flowMean p.q (C.w i) (C.X i B) (C.g i x) - (C.w i).mean p.q (C.g i x))) ∧
                    ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i →
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x) ∧
                  LocallyIntegrable (m j (z.1.outer, z.1, z.2.1)) ∧
                  ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (mP (z.1, pairAt j z.2.2 B)) := by
  obtain ⟨G, GP, hGm, hGPm, hG, hGP, hmm, hmP, hgh, hgp, H⟩ := means_sets p P hp hP u hu δ hm ht
  have eh : ∀ j, ∀ z ∈ G j, meanHeld p G j z = heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) :=
    fun j z hz => if_pos hz
  have ep : ∀ w ∈ GP, meanPair p GP w = pairValue p w.1 false w.2 := fun w hw => if_pos hw
  refine ⟨meanHeld p G, meanPair p GP, G, GP, hGm, hGPm, fun j z hz => ?_, fun w hw => ?_, hmm, hmP,
    hgh, hgp, fun J hJ e S D hae j => ?_⟩
  · obtain ⟨-, hI, hA, -⟩ := hG j z hz
    rw [eh j z hz]
    exact ⟨held_admissible _ hI _ z.1, held_harmonic p hp _ hI j _ _ hA z.1⟩
  · obtain ⟨hI, hX, h1, h2⟩ := hGP w hw
    rw [ep w hw]
    exact ⟨pair_admissible _ hI _ hX h1 h2, pair_harmonic p hp _ hI _ hX h1 h2⟩
  obtain ⟨ha, hb⟩ := H J hJ e S D hae j
  refine ⟨ha.mono fun y hy => ?_, fun ρ κ hML => ?_⟩
  · obtain ⟨ho, hI, hA, -⟩ := hG j y hy
    refine ⟨hy, ho, hI, ?_⟩
    rw [eh j y hy]
    exact held_takesRight p hp _ hI j _ _ hA
  filter_upwards [hb ρ κ hML, pair_symm p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML,
    held_integrable p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML,
    pair_integrable p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hsym hint hint' hpos
  obtain ⟨hzG, hzA, hzP⟩ := hz hpos
  obtain ⟨-, hI, hA, hF⟩ := hG j _ hzG
  change z.1.marked at hI
  change HeldCross z.1 j z.2.1 (heldCross z.1 j z.2.1) at hA
  change z.2.1.trace ∩ z.1.region = inRegion z.1 (heldCross z.1 j z.2.1) ∩ z.1.region at hF
  rw [hzA] at hA hF
  have em : meanHeld p G j (z.1.outer, z.1, z.2.1) = heldValue p z.1 z.2.2 (!j) := by
    rw [eh j _ hzG]
    change heldValue p z.1 (heldCross z.1 j z.2.1) (!j) = _
    rw [hzA]
  have e1 : ∀ B, pr (pairAt j z.2.2 B) j = z.2.2 := fun B => by cases j <;> rfl
  have e2 : ∀ B, pr (pairAt j z.2.2 B) (!j) = B := fun B => by cases j <;> rfl
  refine ⟨hzG, hzP, fun C ch hC => ⟨?_, ?_, ?_⟩⟩
  · have := C.countable
    have hXa : ∀ᵐ B ∂κ (z.1, z.2.2), ∀ i, C.X i B = cellPiece z.1 (ch i) B :=
      ae_all_iff.2 fun i => (hC i).2.2.2.2.2
    filter_upwards [hzP, hsym hpos, corr_cell p hp _ hI _ _ hA.1 C ch hC,
      corr_off p hp _ hI j _ _ hA hF z.1.outer C ch hC, hXa] with B hB hs hcell hoff hX
    have hv : ∀ᵐ x ∂(volume : Measure ℂ), meanPair p GP (z.1, pairAt j z.2.2 B) x =
        meanHeld p G j (z.1.outer, z.1, z.2.1) x + cellCorr p z.1 z.2.2 (!j) B x := by
      filter_upwards [hs] with x hx
      rw [ep _ hB, em, hx]
      unfold pairValue
      rw [e1, e2]
    refine ⟨fun i => ?_, ?_⟩
    · filter_upwards [ae_restrict_of_ae hv, hcell i] with x hx hc
      rw [hx, hc, hX i]
    · filter_upwards [hv, hoff] with x hx h0 hxU
      rw [hx, h0 hxU, add_zero]
  · rw [em]
    exact hint hpos
  · filter_upwards [hzP, hint' hpos] with B hB h
    rw [ep _ hB]
    exact h

end IGBlueprint.E3

namespace IGBlueprint.E3
example : type_of% @means_flow := @means_flow_of_parts
end IGBlueprint.E3
