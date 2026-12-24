import IGBlueprint.Lib.N79_1RulPstPts
import IGBlueprint.Lib.N79_1RulLocAsm

/-!
# `PairLocStep`: windows which are read off the field

`localMean_of_same`: a random window is a local set of the field of the cut if two fields which agree off a compact set in the window of the first have
the same window. This is the last part of the proof of `Loc.locStep_of`, for any window.
`measurable_seenTwo`: the window off two curves is a Borel function of the curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Loc LQGMetric
open IGBlueprint.Lib.N79_1Clo (FollowsNear read_off)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {second : Bool}

/-- **A window which is read off the field is a local set.** -/
theorem localMean_of_same (hp : p.good) (hI : I.marked) {A : Fld I.window → Window} (hAm : AEMeasurable A (I.gaussian p)) (hle : ∀ h, A h ≤ I.window)
    {R : Fld I.window → Prop} (hfine : ∀ᵐ h ∂I.gaussian p, R h)
    (hsame : ∀ {K : Set ℂ}, IsCompact K → K ⊆ points I.window → ∀ {x y : Fld I.window}, R x → R y →
      restrictField (N79_1Clo.off I K) x = restrictField (N79_1Clo.off I K) y → K ⊆ points (A x) → A y = A x) :
    ∃ M : Fld I.window → Fld I.window, LocalMean (bg p I) (I.gaussian p) (fun h => h) A M := by
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  set P := I.gaussian p with hPd
  have hbv := bg_valid (p := p) hI
  have hG := N79_1PosSta.greenian_window hI
  have hne : (bg p I).U ≠ ⊤ := fun e => N25_3Fin.not_adm_top (e ▸ hG.2 : LQGMetric.ZBAdmissible (⊤ : Window))
  have hal : ∀ x, (bg p I).allowed (A x) := fun x => ⟨hle x, fun h => absurd h hne⟩
  have hlaw : HasLawOn P (fun h => h) (bg p I).law := by
    refine ⟨aemeasurable_id, Measure.map_id.trans ?_⟩
    exact (ite_eq_right hne).symm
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
        show A y ∈ B
        rw [hsame hK (hKT.trans sdiff_subset) hx hy e hw]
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


theorem sub_offTwo {G : Set ℂ} (hG : IsOpen G) (A C : Curve) : G ⊆ points (offTwo I A C) ↔ G ⊆ points (off I A) ∧ G ⊆ points (off I C) := by
  have key : ∀ S : Set ℂ, G ⊆ interior S ↔ G ⊆ S := fun S => ⟨fun h => h.trans interior_subset, fun h => interior_maximal h hG⟩
  show G ⊆ interior _ ↔ G ⊆ interior _ ∧ G ⊆ interior _
  rw [key, key, key, ← subset_inter_iff]
  refine Eq.to_iff (congrArg (G ⊆ ·) ?_)
  ext z
  simp only [mem_preimage, Set.mem_sdiff, image_union, mem_union, mem_inter_iff]
  tauto

theorem offTwo_le (A C : Curve) : offTwo I A C ≤ I.window := interior_mono fun _ hz => hz.1

theorem seenTwo_le (E : Set (Curve × Curve)) (A C : Curve) : seenTwo I second E A C ≤ I.window := by
  unfold seenTwo; split_ifs
  exacts [offTwo_le A C, bot_le]

theorem measurable_offTwo (hI : I.marked) : Measurable fun x : Curve × Curve => offTwo I x.1 x.2 := by
  refine measurable_generateFrom ?_
  rintro _ ⟨G, hG, rfl⟩
  have hm : MeasurableSet {V : Window | (G \ points V).Nonempty} := MeasurableSpace.measurableSet_generateFrom ⟨G, hG, rfl⟩
  have e : (fun x : Curve × Curve => offTwo I x.1 x.2) ⁻¹' {V | (G \ points V).Nonempty} =
      (Prod.fst ⁻¹' (off I ⁻¹' {V | (G \ points V).Nonempty})) ∪ (Prod.snd ⁻¹' (off I ⁻¹' {V | (G \ points V).Nonempty})) := by
    ext x
    show (G \ points (offTwo I x.1 x.2)).Nonempty ↔ (G \ points (off I x.1)).Nonempty ∨ (G \ points (off I x.2)).Nonempty
    rw [sdiff_nonempty, sdiff_nonempty, sdiff_nonempty, sub_offTwo hG, not_and_or]
  show MeasurableSet ((fun x : Curve × Curve => offTwo I x.1 x.2) ⁻¹' {V | (G \ points V).Nonempty})
  rw [e]
  exact (measurable_fst (measurable_offWindow hI hm)).union (measurable_snd (measurable_offWindow hI hm))

theorem measurable_seenTwo (hI : I.marked) (second : Bool) {E : Set (Curve × Curve)} (hE : MeasurableSet E) :
    Measurable fun x : Curve × Curve => seenTwo I second E x.1 x.2 :=
  Measurable.ite (hE.inter (measurable_fst (measurableSet_lands hI second))) (measurable_offTwo hI) measurable_const

end IGBlueprint.Lib.N79_1RulPst
