import IGBlueprint.Lib.N79_1RulLocMea
import IGBlueprint.Lib.N79_1RulLocDet
import IGBlueprint.Lib.N79_1RulLocKer
import IGBlueprint.Lib.N79_1RulLocFwd
import IGBlueprint.Lib.N79_1CloSep
import IGBlueprint.Lib.N25_3_ProperConverse
import IGBlueprint.Lib.N25_3FinConst
import IGBlueprint.Lib.N27_4SingleSlitSplit
import IGBlueprint.Lib.N42_1FinOrder

/-!
# `LocStep`: the held line is a local set of the field

`NearGraphs`: a graph follows its rays and edge lines in windows as small as we like. It is reduced to one line for each level in
`N79_1RulLocTop`.
`locStep_of`: `LocStep` from `NearGraphs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law LQGMetric
open IGBlueprint.Lib.N79_1Clo (FollowsNear read_off)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- **Small windows.** Almost surely each graph of either line follows its rays and edge lines in every neighborhood of each of its points. -/
def NearGraphs : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
  I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ (s : Bool) (A : Curve), I.graphAt p h s A → FollowsNear p I h s A

variable {p : PairParameters} {I : AnnularCut} {second : Bool}

theorem line_alt (hL : I.linesGiven p) (second : Bool) : ∀ᵐ h ∂I.gaussian p, I.lineOrConst p h (!second) (line p I second h) := by
  have h1 := (Classical.epsilon_spec (p := AnnularCut.twoGraphs p I) ⟨_, hL.1⟩).2
  filter_upwards [h1] with h hh
  cases second
  · exact hh.2
  · exact hh.1

/-- A held line which lands is a graph. -/
theorem graph_of_lands (hI : I.marked) {h : Fld I.window} {A : Curve} (hA : I.lineOrConst p h (!second) A) (hl : A ∈ Law.lands I second) :
    I.graphAt p h (!second) A := by
  refine hA.resolve_right ?_
  rintro ⟨e, -⟩
  obtain ⟨z, hz, h1⟩ := hl.1
  rw [e, show (Curve.const (I.start (!second))).finish = I.start (!second) from N42_1Fin.finish_const _] at h1
  have h2 := OnePoint.coe_injective h1
  have h3 : z.re = 0 := by rw [h2]; simp
  rw [show z.re = I.modulus from hz] at h3
  exact hI.2.2.2.1.ne' h3

theorem eq_of_restrict_empty {x y : Fld I.window} (e : restrictField (N79_1Clo.off I ∅) x = restrictField (N79_1Clo.off I ∅) y) : x = y := by
  have hp : points (N79_1Clo.off I ∅) = points I.window := by rw [N79_1Clo.points_off isClosed_empty, sdiff_empty]
  have key : ∀ (k : Fld I.window) (φ : Test I.window), restrictField (N79_1Clo.off I ∅) k (asTest (N79_1Clo.off I ∅) φ) = k φ := fun k φ => by
    rw [N2_3R.restrictField_apply N79_1Clo.off_le]
    have e1 : ⇑(asTest (N79_1Clo.off I ∅) φ) = φ := N2_3.coe_asTest φ (by rw [hp]; exact φ.tsupport_subset)
    have e2 : ⇑(asTest I.window φ) = φ := N2_3.coe_asTest φ φ.tsupport_subset
    rw [e1]
    exact congrArg k (DFunLike.ext _ _ fun z => congrFun e2 z)
  exact N25_2.fld_ext fun φ => by rw [← key x φ, ← key y φ, e]

/-- What one field must have. -/
def Fine (p : PairParameters) (I : AnnularCut) (second : Bool) (h : Fld I.window) : Prop :=
  I.lineOrConst p h (!second) (line p I second h) ∧ (∀ s A, I.graphAt p h s A → FollowsNear p I h s A) ∧
    ∀ s A B, I.graphAt p h s A → I.graphAt p h s B → A = B

/-- **The deterministic step.** Two fine fields which agree off `K` have the same record, if the record of the first has its wall off `K`. -/
theorem seen_same (hI : I.marked) {E : Set Curve} {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points I.window) {x y : Fld I.window}
    (hx : Fine p I second x) (hy : Fine p I second y) (e : restrictField (N79_1Clo.off I K) x = restrictField (N79_1Clo.off I K) y)
    (hw : K ⊆ points (seenOff I second E (line p I second x))) :
    seenOff I second E (line p I second y) = seenOff I second E (line p I second x) := by
  by_cases h1 : line p I second x ∈ E ∧ line p I second x ∈ Law.lands I second
  · have h2 : seenOff I second E (line p I second x) = off I (line p I second x) := ite_eq_left h1
    rw [h2] at hw
    have hG := graph_of_lands hI hx.1 h1.2
    have hoff : ∀ t ∈ Ico (0:ℝ) 1, I.logPoint (value ((line p I second x).run t)) ∉ pt '' K := by
      rintro t ht ⟨z, hz, e'⟩
      exact (interior_subset (s := pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' (line p I second x).trace)) (hw hz)).2
        ⟨_, ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, e'.symm⟩
    have hG' := graph_move hI hK e hG (hx.2.1 _ _ hG) hoff
    have hy' : I.graphAt p y (!second) (line p I second y) := hy.1.resolve_right fun h => h.2 _ hG'
    rw [hy.2.2 _ _ _ hy' hG']
  · have h2 : seenOff I second E (line p I second x) = ⊥ := ite_eq_right h1
    rw [h2] at hw
    obtain rfl : K = ∅ := subset_empty_iff.1 hw
    rw [eq_of_restrict_empty e]

/-- **The held line is a local set.** -/
theorem locStep_of (hN : NearGraphs) : LocStep := by
  intro p hp hL I hI hs hma second E hE
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  set P := I.gaussian p with hPd
  have hlin := hL I hI hs
  have hℓ : AEMeasurable (line p I second) P := aemeasurable_line hlin
  have hSm := measurable_seenOff (I := I) hI second hE
  set A : Fld I.window → Window := fun h => seenOff I second E (line p I second h) with hA
  have hAm : AEMeasurable A P := hSm.comp_aemeasurable hℓ
  have hbv := bg_valid (p := p) hI
  have hG := N79_1PosSta.greenian_window hI
  have hne : (bg p I).U ≠ ⊤ := fun e => N25_3Fin.not_adm_top (e ▸ hG.2 : LQGMetric.ZBAdmissible (⊤ : Window))
  have hle : ∀ B : Curve, seenOff I second E B ≤ I.window := fun B => by
    unfold seenOff; split_ifs
    exacts [off_le I B, bot_le]
  have hal : ∀ x, (bg p I).allowed (A x) := fun x => ⟨hle _, fun h => absurd h hne⟩
  have hlaw : HasLawOn P (fun h => h) (bg p I).law := by
    refine ⟨aemeasurable_id, Measure.map_id.trans ?_⟩
    exact (ite_eq_right hne).symm
  have hfine : ∀ᵐ h ∂P, Fine p I second h := by
    filter_upwards [line_alt hlin second, hN p I hp hL hI hs, hlin.2.2.2.2.1] with h h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- a Borel version
  set D : Fld I.window → Window := hAm.mk A with hD
  have hDm : Measurable D := hAm.measurable_mk
  have hDA : A =ᵐ[P] D := hAm.ae_eq_mk
  have hDal : ∀ᵐ x ∂P, (bg p I).allowed (D x) := hDA.mono fun x hx => hx ▸ hal x
  obtain ⟨C⟩ : Nonempty (N25_3Fin.Core (Background.proper I.window (I.physicalMean p)) P fun h => h) := by
    have hm := N79_1PosSta.harmonic_mean p hI
    have hmi : LocallyIntegrableOn (I.physicalMean p) (points I.window) :=
      hm.continuousOn.locallyIntegrableOn I.window.isOpen.measurableSet
    exact ⟨N25_3Fin.coreOf (N25_1Fin.fdProper hG hm (N25_2.gff_gffLaw hG.2 hmi)) fun φ => ⟨fun _ => ⟨0, by simp⟩, fun _ => trivial⟩⟩
  have hcont : N25_3Fin.Cont (bg p I) P (fun h => h) D := by
    refine fwd (Ω := Fld I.window) (P := P) (b := bg p I) (h := fun h => h) hbv C hDm hDal fun T hT B hB hBT => ?_
    refine far_of_known C hT fun K hK hKT => ?_
    have hnull : NullMeasurableSet {h | A h ∈ B} P := hAm.nullMeasurable hB
    obtain ⟨S, hS, hae⟩ := read_off (N2_3R.measurable_restrictField (N79_1Clo.off_le (I := I) (K := K))) hnull hfine
      fun x y hx hy e hxB => by
        have hw : K ⊆ points (A x) := fun z hz => by
          by_contra hz'
          exact (hKT hz).2 (hBT _ hxB ⟨(hKT hz).1, hz'⟩)
        show seenOff I second E (line p I second y) ∈ B
        rw [seen_same hI hK (hKT.trans sdiff_subset) hx hy e hw]
        exact hxB
    refine ⟨S, hS, ?_⟩
    filter_upwards [hae, hDA] with x h1 h2
    refine h1.trans ?_
    show A x ∈ B ↔ D x ∈ B
    rw [h2]
  have hcD : Containment (bg p I) P (fun h => h) D := (N25_3Fin.containment_iff (Ω := Fld I.window) (P := P) (b := bg p I) (h := fun h => h) measurable_id hDm C.le).2 hcont
  -- the mean on the same space
  obtain ⟨D', hD', hDle', hAD', hcD'⟩ := N25_3.WindowVersion (Ω := Fld I.window) (P := P) (b := bg p I) hbv hlaw hDm.aemeasurable hDal hcD
  have had : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (if D' x = (bg p I).U then (⊥ : Window) else D' x) := by
    refine Eventually.of_forall fun x => InteractingSLE.GFF.zbAdmissible_mono ?_ hG.2
    split_ifs
    exacts [bot_le, hDle' x]
  obtain ⟨M, hM⟩ := N25_3.MaskedGerm (Ω := Fld I.window) (P := P) (b := bg p I) hbv hlaw hD' hDle' hcD' (fun h => absurd h hne) had
  have hR := N25_3.RestoreProper (Ω := Fld I.window) (P := P) (b := bg p I) hbv hlaw hD' hDle' hcD' hG hne (N79_1PosSta.harmonic_mean p hI) rfl hM
  exact ⟨_, N27_4.localMean_congr (b := bg p I) (hDA.trans hAD').symm (ae_eq_refl _) hR⟩

end IGBlueprint.Lib.N79_1Rul.Loc
