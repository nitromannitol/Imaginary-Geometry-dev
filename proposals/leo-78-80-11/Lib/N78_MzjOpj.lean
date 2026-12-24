import IGBlueprint.Lib.N78_MzjOph
import IGBlueprint.Lib.N78_MzjOpe

/-! Node 78.1, `opening`: the stubs, the good times and `opening_of_pieces` (`Lib/N78_1Opening.lean` of the other group, team/x2, 85702cb5, l. 6546 to 6895, text and names unchanged but
for the suffix `_op` of `ordered_ae`, `translate_zero`, `stub_prefix`, names which other files of our tree have too) -/

section
/-! # The stubs of node 78.1

`StubsAE` from the three facts of node 77.5 about the two random curves (the geometry of the first ray,
the tips off the second curve, the ordered lifts).  The two deterministic facts, that very early stubs are
apart and that single tips are read as `keepsStubs` reads them, are those of node 77.5 at real levels. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.E3

/-- G. Stubs at very negative levels are apart (capacity normalisation: a deterministic bound). -/
theorem stubs_apart : ∀ s t : ℝ, s ≤ -3 → t ≤ -3 → ∀ A : Curve,
    stubGeometry A → stubGeometry (invertedReverse A) → singleEnds A s t →
    Disjoint (innerFill (retainedPair A s t).1) (outerFill (stubD (retainedPair A s t))) := by
  intro s t hs ht A h h' _
  have htr : ∀ C : Curve, stubGeometry C → ∀ u : ℝ,
      (orderedPrefix C u).trace = pt '' (coordinateRay C).trace u := fun C hC u =>
    Lib.N27_1.PrefixState.trace_prefixTo hC.2.1 u
  have hpole : ∀ K : Set ℂ, pole ∈ (pt '' K : Set Sph)ᶜ := by
    rintro K ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have key : ∀ C : Curve, stubGeometry C → ∀ u : ℝ, ∀ z ∈ innerFill (orderedPrefix C u),
      ∃ w : ℂ, z = pt w ∧ ‖w‖ ≤ 4 * Real.exp u := by
    intro C hC u z hz
    have hz' : z ∉ (coordinateRay C).domain u := by
      unfold innerFill at hz
      rw [htr C hC u] at hz
      exact hz
    have hzp : z ≠ pole := fun hp => hz' (hp ▸ mem_connectedComponentIn (hpole _))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hzp
    refine ⟨w, hw.symm, (Lib.KoebeAreaBound.generated_exterior_estimates hC.2.1 u).1 w ?_⟩
    change (w : Sph) ∉ _
    rw [hw]
    exact hz'
  refine Set.disjoint_left.2 fun z hz1 hz2 => ?_
  obtain ⟨a, ha, haN⟩ := key A h s z hz1
  set P := orderedPrefix (invertedReverse A) t with hP
  have hinv : Function.Involutive invert := Lib.SphereTopology.invert_invert
  let e : Sph ≃ₜ Sph :=
    { toEquiv := hinv.toPerm invert
      continuous_toFun := Lib.SphereTopology.continuous_invert
      continuous_invFun := Lib.SphereTopology.continuous_invert }
  have hinv_pt : ∀ w : ℂ, invert (pt w) = if w = 0 then pole else pt w⁻¹ := fun _ => rfl
  have hD : (invertedReverse P).trace = e '' P.trace := by
    show (P.rev.map invert).trace = invert '' P.trace
    rw [Lib.N30_2Trace.trace_map _ Lib.SphereTopology.continuous_invert, Lib.N14_1.trace_rev_eq]
  have hPp : pole ∈ (P.trace)ᶜ := by
    rw [hP, htr _ h' t]
    exact hpole _
  have hout : outerFill (invertedReverse P) = e '' innerFill P := by
    have h0 : (pt 0 : Sph) = e pole := rfl
    unfold outerFill innerFill
    rw [hD, ← e.image_compl, h0, ← e.image_connectedComponentIn hPp, ← e.image_compl]
  have hz3 : z ∈ e '' innerFill P := by
    rw [← hout]
    exact hz2
  obtain ⟨y, hy, hyz⟩ := hz3
  obtain ⟨w, hw, hwN⟩ := key _ h' t y hy
  have hyz' : invert (pt w) = pt a := by
    rw [← hw, ← ha]
    exact hyz
  rw [hinv_pt] at hyz'
  by_cases hw0 : w = 0
  · rw [if_pos hw0] at hyz'
    exact absurd hyz' (OnePoint.infty_ne_coe a)
  have haw : w⁻¹ = a := by
    rw [if_neg hw0] at hyz'
    exact OnePoint.coe_injective hyz'
  have h1 : (1 : ℝ) ≤ (4 * Real.exp s) * (4 * Real.exp t) := by
    have h2 : ‖a‖ * ‖w‖ = 1 := by
      rw [← haw, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    rw [← h2]
    exact mul_le_mul haN hwN (norm_nonneg _) (by positivity)
  have hs' : s ≤ -3 := hs
  have ht' : t ≤ -3 := ht
  have h3 : Real.exp s * Real.exp t ≤ Real.exp (-6) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h4 : (27 : ℝ) ≤ Real.exp 6 := by
    have h5 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h6 : Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [h6]
    nlinarith [mul_le_mul h5 h5 (by norm_num) (Real.exp_pos 2).le]
  have h7 : Real.exp (-6) * Real.exp 6 = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (-6), mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-6)).le]

/-- A level of the ray has a time on the path: the clock of the ray is strictly increasing. -/
theorem stub_prefix_op (C : Curve) (h : stubGeometry C) (s : ℝ) : (orderedPrefix C s).Prefix C := by
  have hm : StrictMono ((coordinateRay C).capTime C) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay C).capTime C u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have hpos : 0 < (coordinateRay C).capTime C s := (h0 (s - 1)).trans_lt (hm (by linarith))
  have hne : {t ∈ unitInterval | C.part 0 t = (coordinateRay C).prefixTo s}.Nonempty := by
    rcases Set.eq_empty_or_nonempty {t ∈ unitInterval | C.part 0 t = (coordinateRay C).prefixTo s} with he | hne
    · rw [PlaneRay.capTime, he, Real.sInf_empty] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact hne
  obtain ⟨t, ht, e⟩ := hne
  exact ⟨t, ht, e⟩

/-- K. On single tips the two stubs and the integer are those which `keepsStubs` reads. -/
theorem stubs_kept (A : Curve) (h1 : stubGeometry A) (h2 : stubGeometry (invertedReverse A))
    (s t : ℝ) (h : singleEnds A s t) :
    let w := retainedPair A s t
    w.1.Prefix A ∧ (stubD w).rev.Prefix A.rev ∧ A.visits w.1.finish = 1 ∧
      A.visits (stubD w).start = 1 ∧
      middleTurns A (A.firstTime {w.1.finish}) (A.firstTime {(stubD w).start}) = w.2.2 := by
  have hA : (coordinateRay A).generated := h1.2.1
  have hB : (coordinateRay (invertedReverse A)).generated := h2.2.1
  have hfin : (orderedPrefix A s).finish = pt ((coordinateRay A).η s) :=
    Lib.N27_1.PrefixState.finish_prefixTo hA s
  have hstart : (invertedReverse (orderedPrefix (invertedReverse A) t)).start
      = invert (pt ((coordinateRay (invertedReverse A)).η t)) := by
    have e1 : ∀ C : Curve, (invertedReverse C).start = invert C.finish := fun C => by
      unfold invertedReverse
      rw [Lib.N6_3OpeningSegment.map_start Lib.SphereTopology.continuous_invert, Lib.N31_6.start_rev]
    rw [e1]
    exact congrArg invert (Lib.N27_1.PrefixState.finish_prefixTo hB t)
  have hin : A.firstTime {(orderedPrefix A s).finish} = (coordinateRay A).capTime A s := by
    have e2 : {u | u ∈ unitInterval ∧ A.run u ∈ ({pt ((coordinateRay A).η s)} : Set Sph)}
        = {(coordinateRay A).capTime A s} := h.1
    have e3 : (coordinateRay A).capTime A s ∈ unitInterval := by
      have : (coordinateRay A).capTime A s ∈ A.times (pt ((coordinateRay A).η s)) := by
        rw [show A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s} from h.1]; rfl
      exact this.1
    rw [hfin]
    unfold Curve.firstTime
    rw [e2, csInf_pair]
    exact inf_eq_right.2 e3.2
  have hout : A.firstTime {(invertedReverse (orderedPrefix (invertedReverse A) t)).start} = outerTime A t := by
    rw [hstart, outerTime]
  refine ⟨stub_prefix_op A h1 s,
    Lib.N77_5Stubs.invertedReverse_prefix (stub_prefix_op _ h2 t), ?_, ?_, ?_⟩
  · show A.visits (orderedPrefix A s).finish = 1
    rw [hfin]
    unfold Curve.visits
    rw [show A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s} from h.1, Set.encard_singleton]
  · show A.visits (invertedReverse (orderedPrefix (invertedReverse A) t)).start = 1
    rw [hstart]
    have := Lib.N77_5Stubs.visits_invertedReverse (invertedReverse A) _ _ h.2.1
    rwa [Lib.N77_5Stubs.invertedReverse_invol] at this
  · show middleTurns A (A.firstTime {(orderedPrefix A s).finish})
      (A.firstTime {(invertedReverse (orderedPrefix (invertedReverse A) t)).start}) = (retainedPair A s t).2.2
    rw [hin, hout]
    rfl

/-- The stub geometry of both directions of the first curve (node 77.2). -/
def GeometryAE (P : Measure DirectedPair) : Prop :=
  ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1)

/-- The tips of the first curve are not on the second one (node 77.5, `tips_free`). -/
def TipsFreeAE (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ s t : ℚ, ∀ᵐ x ∂P, singleEnds x.1 (u + s) (u + t) →
    (retainedPair x.1 (u + s) (u + t)).1.finish ∉ x.2.trace ∧
      (stubD (retainedPair x.1 (u + s) (u + t))).start ∉ x.2.trace

/-- The second curve runs between two ordered lifts of the first one (node 77.5, `lifts_ordered`). -/
def LiftsOrderedAE (P : Measure DirectedPair) : Prop :=
  ∀ᵐ x ∂P, orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x

theorem stubsAE (P : Measure DirectedPair) (u : ℝ) (hm : RetainedMeasurable P u) (hgeo : GeometryAE P)
    (htips : TipsFreeAE P u) (hlift : LiftsOrderedAE P) : StubsAE P u := by
  obtain ⟨N, hN⟩ := exists_nat_ge (u + 3)
  refine ⟨N, fun s t hs ht => ?_⟩
  have key : ∀ q : ℚ, q ≤ -(N : ℚ) → u + q ≤ -3 := by
    intro q hq
    have : (q : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hq
    linarith
  filter_upwards [ae_restrict_of_ae hgeo, ae_restrict_of_ae (htips s t), ae_restrict_of_ae hlift,
    ae_restrict_mem₀ (hm s t).1] with x hg htip hl hx
  have k := stubs_kept x.1 hg.2.1 hg.2.2 (u + s) (u + t) hx
  have hfree := htip hx
  exact ⟨⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, hfree.1, hfree.2, k.2.2.2.2, hl⟩,
    stubs_apart _ _ (key s hs) (key t ht) x.1 hg.2.1 hg.2.2 hx⟩


end IGBlueprint.E3

end
end

section
/-! # `ribbon_supply` of node 78.1 from the pieces of other nodes

Every hypothesis below is the statement of a piece of another node, read at the levels `u+s`, `u+t`:
`RetainedMeasurable` (`retained_measurable`), `GeometryAE` (node 77.2), `TipsFreeAE` and `LiftsOrderedAE`
(node 77.5), `PairSupportAE` (node 77.5), `CellPositive` (node 77.4), and the first clause of node 77.3
(`First p.q p.left p.right`). -/


set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.E3

theorem ribbon_supply_of_pieces (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (hm : RetainedMeasurable P u) (hgeo : GeometryAE P) (htips : TipsFreeAE P u) (hlift : LiftsOrderedAE P)
    (hpair : PairSupportAE p P u) (hcell : CellPositive p)
    (hFirst : ∀ A : Curve, A.Simple → IsChord half (pt 0) pole A → supportAt (chordal p.q p.word) A) :
    RibbonSupply p P u :=
  ribbon_supply_of_parts p P hp hP u hu hm (stubsAE P u hm hgeo htips hlift) hpair hcell (refPaths p hp)
    (refSupport_of_first p hp hFirst) recordMeasurable


end IGBlueprint.E3

end
end

section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib
variable (p : PairParameters) (P : Measure DirectedPair)

/-- Full support of the chordal law at the simple chords, from `N77_3Fin.first`. -/
theorem first_of_good (p : PairParameters) (hp : p.good) :
    ∀ A : Curve, A.Simple → IsChord half (pt 0) pole A → supportAt (chordal p.q p.word) A := by
  have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hl : -2 < p.left := by
    have := div_pos (sub_pos.2 hp.2.2) hlam
    unfold PairParameters.left; linarith
  have hr : -2 < p.right := by
    have := div_pos hp.2.1 hlam
    unfold PairParameters.right; linarith
  exact IGBlueprint.Lib.N77_3Fin.first hp.1 hl hr


/-- `good_times_pos`, from the ribbon supply. -/
theorem good_times_pos (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (hm : RetainedMeasurable P u) (hgeo : GeometryAE P) (htips : TipsFreeAE P u)
    (hpair : PairSupportAE p P u) (hcell : CellPositive p) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
          ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩ {x | ∃ I, goodTimes x I}) :=
  good_times_of_supply p P u
    (ribbon_supply_of_pieces p P hp hP u hu hm hgeo htips (ordered_ae_op p P hp hP u hu) hpair hcell (first_of_good p hp))

end IGBlueprint.E3

end
end

section
/-! Root of `opening` (E6c of node 78.1, lem:openingmoves): five open pieces and, without further gaps, the statement. By
w1. The split follows the member of `Base` in tasks/78.1/MEMBER-Base.md: times on the two paths at which an auxiliary can
be attached; the two lenses, seeds and disks there; the support of one flow ray; the success conditions from these.

* `ordered_ae_op`: the two lifts are ordered. From `OrderedResampling` (disintegration). Writer.
* `good_times_pos`: paths only. Over every set of retained data of positive mass, a set of pairs of positive mass has
  good times. The paper's way (middle resampled given the stubs): the pair support of 77.5 (over 77.4; group L) gives
  positive probability to disjoint ribbons for the middle of the first line and the exterior part of the second, where the
  laws are equivalent to the references, whose lines are simple; on that event good times exist (one deterministic lemma).
  N is that of 77.5 (the two filled stubs are disjoint for s, t <= -N). No range of kappa is special.
* `place_of_times`: at good times the lens between the two colours above, and the one below, exist (Jordan domains,
  Caratheodory), and rational seeds, disks, log branches with a route to the own line. Planar topology.
* `ray_support`: the flow ray of the own angle follows a route and merges with the own line: 24.x, lem:openingmoves. Deep.
  It contains that `flowRayLaw` is a probability (same fact as `aux_kernel`).
* `base_of_place`: deterministic: the two observed lines, their region and a small arc at each attachment. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### The pieces -/
variable (p : PairParameters) (P : Measure DirectedPair)

/-- The statement of `opening`. -/
theorem opening_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (hm : RetainedMeasurable P u) (hgeo : GeometryAE P) (htips : TipsFreeAE P u)
    (hpair : PairSupportAE p P u) (hcell : CellPositive p) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
          ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩
            {x | ∃ e : Exp, 0 < ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | Base e x γ}}) := by
  obtain ⟨N, hN⟩ := good_times_pos p P hp hP u hu hm hgeo htips hpair hcell
  refine ⟨N, fun s t hs ht B hB hpos => ?_⟩
  refine lt_of_lt_of_le (hN s t hs ht B hB hpos) (measure_mono_ae ?_)
  have hJP : P.restrict {x | singleEnds x.1 (u + s) (u + t)} ≪ P :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  filter_upwards [hJP.ae_le hP.2.1, hJP.ae_le (ordered_ae_op p P hp hP u hu), hJP.ae_le (place_of_times p P hp hP u hu),
    hJP.ae_le (ray_support p P hp hP u hu)] with x hx ho hpl hs hmem
  obtain ⟨hxB, I, hI⟩ := hmem
  refine ⟨hxB, ?_⟩
  obtain ⟨e, he⟩ := hpl I hI
  have hprob : ∀ j, IsProbabilityMeasure (auxLaw p e x j) := by
    intro j
    unfold auxLaw
    split_ifs with h
    exacts [h.2, inferInstance]
  have := hprob false
  have := hprob true
  have hpos : 0 < ((auxLaw p e x false).prod (auxLaw p e x true))
      ({γ | rayGood e x I false γ} ×ˢ {γ | rayGood e x I true γ}) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hs e I hI he false).ne' (hs e I hI he true).ne'
  have hsub : {γ | rayGood e x I false γ} ×ˢ {γ | rayGood e x I true γ} ⊆
      ⋃ A : Bool → ℚ × ℚ, {γ : Ray × Ray | Base (e.withArc A) x γ} := by
    rintro γ ⟨hf, ht⟩
    exact mem_iUnion.2 (base_of_place e x I hx.1 hx.2 ho hI (placeNear_place e x I he) γ (Bool.forall_bool.2 ⟨hf, ht⟩))
  have hex : ∃ A : Bool → ℚ × ℚ, 0 < ((auxLaw p e x false).prod (auxLaw p e x true))
      {γ | Base (e.withArc A) x γ} := by
    by_contra h
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at h
    exact hpos.ne' (measure_mono_null hsub (measure_iUnion_null h))
  obtain ⟨A, hA⟩ := hex
  exact ⟨e.withArc A, hA⟩


end IGBlueprint.E3

end
end
