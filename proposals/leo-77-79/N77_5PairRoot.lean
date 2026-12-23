import IGBlueprint.S77Support
import IGBlueprint.S77Ordered
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N77_5Stubs
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N77_5RayOuter
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_5FinFstAll
import IGBlueprint.Lib.N77_5FinPrdAll
import IGBlueprint.Lib.N77_5FinRay
import IGBlueprint.Lib.N77_1FinHeld

/-!
# 77.5, root (the `pairSupport` side)

`n77_5_root` has the words of `n77_5`. It is assembled here from the named pieces below, `n77_2`
and the first part of the new `n77_4`.

Compile with the NEW texts of `S77OrderedData` (`outerTime`, `retainedPair`, `singleEnds`),
`S78AnnulusData` and `S77Support` (board2/leadq/ov774), never with the ones on main.

The route: for fixed rational levels, disintegrate the pair law restricted to `singleEnds` over
the retained data `(A, D', k)`; almost every conditional law satisfies the hypotheses of 77.4 with
`D = invertedReverse D'`, so every common variable is constant under it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Root775

/-- The retained data of one pair. -/
abbrev Data := Curve × Curve × ℤ

/-- The outer stub, directed from its tip to infinity. -/
def stubD (w : Data) : Curve := invertedReverse w.2.1

/-! ## The coordinate ray (proved at group L, `RayLemma.lean`; comes to main as `Lib/N77_5FinRay`)

Their three statements, taken as hypotheses word for word. -/

def hasRay (A : Curve) := ∃ e : PlaneRay, e.generated ∧ Filter.Tendsto e.η Filter.atTop (Bornology.cobounded ℂ) ∧
  e.path = A ∧ ∀ s, A.times (pt (e.η s)) = {e.capTime A s} → e.banksAt s

structure RayWords : Prop where
  future_outside : ∀ (b : Passage), b.line → b.lower (b.translate 1) → ¬ b.sharedAny (b.translate 1) →
    ∀ {t s : ℝ}, t ≤ s → pt (Complex.exp (b.pos s)) ∈
      closure (unboundedComp (insert 0 ((Complex.exp ∘ b.pos) '' Set.Iic t)))
  hasRay_of_selfOrdered : ∀ (b : Passage), b.line → b.lower (b.translate 1) → ¬ b.sharedAny (b.translate 1) →
    hasRay (b.packedLine.map expPacked)
  stubGeometry_of_selfOrdered : ∀ (b : Passage), b.line → b.lower (b.translate 1) →
    ¬ b.sharedAny (b.translate 1) → stubGeometry (b.packedLine.map expPacked)

/-! ## Pieces -/

/-- M3. Reversal of both curves is measurable. -/
theorem reverse_meas (P : Measure DirectedPair) : AEMeasurable directedReverse P := by
  have h : Continuous invertedReverse :=
    (Lib.N17_2Chart.continuous_mapCurve Lib.SphereTopology.continuous_invert).comp
      Lib.N17_2Rev.continuous_rev
  exact ((h.comp continuous_fst).prodMk (h.comp continuous_snd)).measurable.aemeasurable

/-- The almost sure facts on the first curve used for measurability. -/
theorem geometry_ae (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) :
    ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
  have h2 := n77_2 p P hp hP
  have hg1 : ∀ᵐ x ∂P, stubGeometry x.1 := (h2 false).1.mono fun x hx => hx.1
  have hg2 : ∀ᵐ x ∂P, stubGeometry (invertedReverse x.1) := by
    have h' : ∀ᵐ y ∂P.map directedReverse, stubGeometry y.1 := (h2 true).1.mono fun x hx => hx.1
    exact ae_of_ae_map (reverse_meas P) h'
  filter_upwards [hP.2.1, hg1, hg2] with x h1 h3 h4 using ⟨h1.1, h3, h4⟩

/-- M1. The retained data are measurable. -/
theorem retained_meas (hray : RayWords) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℚ) :
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P := by
  haveI : IsProbabilityMeasure P := hP.1
  have h := geometry_ae p hp P hP
  have hA : Measurable (fun x : DirectedPair => x.1) := measurable_fst
  exact (Lib.N77_5RayMeas.aemeasurable_orderedPrefix P hA h s).prodMk
    ((Lib.N77_5RayMeas.aemeasurable_orderedPrefix_reverse P hA h t).prodMk
      (Lib.N77_5RayMeas.aemeasurable_turns P hA h s t))

/-- M2. The event of single tips is measurable. -/
theorem singleEnds_meas (hray : RayWords) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℚ) :
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P := by
  haveI : IsProbabilityMeasure P := hP.1
  have h := geometry_ae p hp P hP
  have hA : Measurable (fun x : DirectedPair => x.1) := measurable_fst
  exact (Lib.N77_5RayMeas.nullMeasurableSet_singleTip P hA h s).inter
    ((Lib.N77_5RayMeas.nullMeasurableSet_singleTip_reverse P hA h t).inter
      (Lib.N77_5RayMeas.nullMeasurableSet_cap_lt_outer P hA h s t))

/-- G. Stubs at very negative levels are apart (capacity normalisation: a deterministic bound). -/
theorem stubs_apart : ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) → ∀ A : Curve,
    stubGeometry A → stubGeometry (invertedReverse A) → singleEnds A s t →
    Disjoint (innerFill (retainedPair A s t).1) (outerFill (stubD (retainedPair A s t))) := by
  refine ⟨3, fun s t hs ht A h h' _ => ?_⟩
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
  have hs' : (s : ℝ) ≤ -3 := by exact_mod_cast hs
  have ht' : (t : ℝ) ≤ -3 := by exact_mod_cast ht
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
theorem stub_prefix (C : Curve) (h : stubGeometry C) (s : ℝ) : (orderedPrefix C s).Prefix C := by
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
    (s t : ℚ) (h : singleEnds A s t) :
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
  refine ⟨stub_prefix A h1 s,
    Lib.N77_5Stubs.invertedReverse_prefix (stub_prefix _ h2 t), ?_, ?_, ?_⟩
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

/-- Z. At fixed levels the tips of the first path are not on the second one. -/
theorem tips_free (hray : RayWords) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℚ) :
    ∀ᵐ x ∂P, singleEnds x.1 s t →
      (retainedPair x.1 s t).1.finish ∉ x.2.trace ∧
        (stubD (retainedPair x.1 s t)).start ∉ x.2.trace := by
  have hgeo := geometry_ae p hp P hP
  have h := Lib.N77_5Tips.tips_free p hp P hP hgeo (s : ℝ) (t : ℝ)
    (Z₁ := fun A => (Lib.N77_5RayMeas.prefMap s A).finish)
    (Z₂ := fun A => invert (Lib.N77_5RayMeas.prefMap t (invertedReverse A)).finish)
    (Lib.N1_1.measurable_finish.comp (Lib.N77_5RayMeas.measurable_prefMap _))
    (Lib.SphereTopology.continuous_invert.measurable.comp (Lib.N1_1.measurable_finish.comp
      ((Lib.N77_5RayMeas.measurable_prefMap _).comp Lib.N77_5RayMeas.continuous_invertedReverse.measurable)))
    (hgeo.mono fun x hx => by rw [Lib.N77_5RayMeas.prefMap_eq hx.1 hx.2.1])
    (hgeo.mono fun x hx => by
      rw [Lib.N77_5RayMeas.prefMap_eq (Lib.N77_5RayMeas.proper_invertedReverse hx.1) hx.2.2,
        Lib.N77_5Tips.start_invertedReverse])
  filter_upwards [h] with x hx hs
  exact ⟨hx.1 hs.1, hx.2 hs.2.1⟩

/-- O. The two paths are ordered in the lifts which `keepsStubs` names. -/
theorem lifts_ordered (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) :
    ∀ᵐ x ∂P, orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x := by
  exact Lib.N77_1Fin.lifts_ordered p P hP

/-- S1. Support of the second path given the first one, under almost every conditional law. -/
theorem support_second (hray : RayWords) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℚ) (K : Kernel Data DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
      (P.restrict {x | singleEnds x.1 s t}).map fun x => (retainedPair x.1 s t, x)) :
    ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t),
      Disjoint (innerFill w.1) (outerFill (stubD w)) →
        Conditional (K w) Prod.fst Prod.snd
          (fun X M => ∀ Y, keepsStubs w.1 (stubD w) w.2.2 (X, Y) → supportAt M Y) := by
  have h := Lib.N77_5Second.support_second p hp P hP (fun A => retainedPair A s t) {A | singleEnds A s t}
    (retained_meas hray p hp P hP s t) (singleEnds_meas hray p hp P hP s t) K hK
  filter_upwards [h] with w hw _
  obtain ⟨M, hM, hR⟩ := hw
  exact ⟨M, hM, hR.mono fun X hX Y hY => hX Y hY.2.2.2.2.2.2.2⟩

/-- S2. Support of the first path given the second one. This is the clause which needs the Markov
property and the reversibility of the chord (two tips in two different lenses). -/
theorem support_first (hray : RayWords) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℚ) (K : Kernel Data DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
      (P.restrict {x | singleEnds x.1 s t}).map fun x => (retainedPair x.1 s t, x)) :
    ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t),
      Disjoint (innerFill w.1) (outerFill (stubD w)) →
        Conditional (K w) Prod.snd Prod.fst
          (fun Y M => ∀ X, keepsStubs w.1 (stubD w) w.2.2 (X, Y) → supportAt M X) := by
  have h := Lib.N77_5FinFst.support_first p hp P hP s t ((geometry_ae p hp P hP).mono fun x hx => hx.2) (retained_meas hray p hp P hP s t)
    (singleEnds_meas hray p hp P hP s t) K hK
  exact h.mono fun w hw _ => hw

/-- An almost sure property of the pair holds under almost every conditional law, together with the
value of the retained data. -/
theorem ae_fibre (R : Measure DirectedPair) [IsFiniteMeasure R] (F F' : DirectedPair → Data)
    (hF' : Measurable F') (hFF : F =ᵐ[R] F') (K : Kernel Data DirectedPair) [IsMarkovKernel K]
    (hK : (R.map F) ⊗ₘ K = R.map fun x => (F x, x))
    (Q : Data → DirectedPair → Prop) (h : ∀ᵐ x ∂ R, Q (F x) x) :
    ∀ᵐ w ∂ R.map F, ∀ᵐ x ∂K w, Q w x := by
  have h' : ∀ᵐ x ∂ R, F' x = F x ∧ Q (F x) x := by
    filter_upwards [hFF, h] with x a b
    exact ⟨a.symm, b⟩
  set N := toMeasurable R {x | ¬(F' x = F x ∧ Q (F x) x)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : R N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h'
  set S : Set (Data × DirectedPair) := {z | F' z.2 = z.1 ∧ z.2 ∉ N} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_eq_fun (hF'.comp measurable_snd) measurable_fst).inter
      (measurable_snd hNm).compl
  have hFa : AEMeasurable F R := hF'.aemeasurable.congr hFF.symm
  have hpair : AEMeasurable (fun x => (F x, x)) R := hFa.prodMk aemeasurable_id
  have hae : ∀ᵐ z ∂(R.map F) ⊗ₘ K, z ∈ S := by
    rw [hK]
    refine (ae_map_iff hpair hSm).2 ?_
    have : ∀ᵐ x ∂ R, x ∉ N := by
      rw [ae_iff]; simpa using hN0
    filter_upwards [this, hFF] with x hx hx'
    exact ⟨hx'.symm, hx⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd hae] with w hw
  filter_upwards [hw] with x hx
  have h1 : F' x = F x ∧ Q (F x) x := by
    by_contra hc
    exact hx.2 (subset_toMeasurable _ _ hc)
  have h2 : F x = w := h1.1.symm.trans hx.1
  exact h2 ▸ h1.2

/-- Under almost every conditional law the pair keeps the stubs. -/
theorem keeps_ae (hray : RayWords) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℚ) (K : Kernel Data DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
      (P.restrict {x | singleEnds x.1 s t}).map fun x => (retainedPair x.1 s t, x)) :
    ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t), ∀ᵐ x ∂K w,
      keepsStubs w.1 (stubD w) w.2.2 x := by
  haveI : IsProbabilityMeasure P := hP.1
  have hWR := (retained_meas hray p hp P hP s t).restrict (s := {x | singleEnds x.1 s t})
  have h2 := n77_2 p P hp hP
  have hg1 : ∀ᵐ x ∂P, stubGeometry x.1 := (h2 false).1.mono fun x hx => hx.1
  have hg2 : ∀ᵐ x ∂P, stubGeometry (invertedReverse x.1) := by
    have h' : ∀ᵐ y ∂P.map directedReverse, stubGeometry y.1 := (h2 true).1.mono fun x hx => hx.1
    exact ae_of_ae_map (reverse_meas P) h'
  have hsR : ∀ᵐ x ∂P.restrict {x | singleEnds x.1 s t}, singleEnds x.1 s t :=
    ae_restrict_mem₀ (singleEnds_meas hray p hp P hP s t)
  refine ae_fibre _ _ (hWR.mk _) hWR.measurable_mk hWR.ae_eq_mk K hK (fun w x => keepsStubs w.1 (stubD w) w.2.2 x) ?_
  filter_upwards [hsR, ae_restrict_of_ae hg1, ae_restrict_of_ae hg2,
    ae_restrict_of_ae (tips_free hray p hp P hP s t),
    ae_restrict_of_ae (lifts_ordered p hp P hP)] with x hs1 h1 h1' htip hord
  obtain ⟨a, b, c, d, e⟩ := stubs_kept x.1 h1 h1' s t hs1
  obtain ⟨f, g⟩ := htip hs1
  exact ⟨a, b, c, d, f, g, e, hord⟩

/-- S3. The product clause: the two exterior parts and the pockets (77.3 wide (3), 77.2). -/
theorem support_product (hray : RayWords) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℚ) (K : Kernel Data DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
      (P.restrict {x | singleEnds x.1 s t}).map fun x => (retainedPair x.1 s t, x)) :
    ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t),
      Disjoint (innerFill w.1) (outerFill (stubD w)) →
        ∃ Z : Sph → Sph → Measure (Curve × Curve), (∀ a b, IsFiniteMeasure (Z a b)) ∧
          ∀ B C, ribbonPair B C w.1 (stubD w) w.2.2 → Positive (K w) {x | inStubRibbons B C x} →
            Equivalent (((K w).restrict {x | inStubRibbons B C x}).map fun x =>
                (x.1.between B.entry B.exit, x.2.outerPart C.entry C.exit,
                  x.2.pocketPart C.entry C.exit))
              ((B.reference p.q .bare).prod ((C.reference p.q p.word).prod (Z C.entry C.exit))) := by
  exact Lib.N77_5FinPrd.support_goal p hp P hP s t (retained_meas hray p hp P hP s t)
    (singleEnds_meas hray p hp P hP s t) K hK (keeps_ae hray p hp P hP s t K hK)

/-! ## Assembly -/

/-- The conditional-law argument, with the retained data `W` kept abstract. -/
theorem assembly (p : PairParameters) (hp : p.good) (R : Measure DirectedPair) [IsFiniteMeasure R]
    (W : DirectedPair → Data) (hWR : AEMeasurable W R) (F : DirectedPair → ℝ)
    (g1 g2 : Curve → ℝ) (hg1m : Measurable g1) (hg2m : Measurable g2) (M : ℝ)
    (hg1e : ∀ᵐ x ∂ R, g1 x.1 = F x) (hg2e : ∀ᵐ x ∂ R, g2 x.2 = F x) (hM : ∀ᵐ x ∂ R, |F x| ≤ M)
    (hkeep : ∀ᵐ x ∂ R, keepsStubs (W x).1 (stubD (W x)) (W x).2.2 x ∧
      Disjoint (innerFill (W x).1) (outerFill (stubD (W x))))
    (hsup : ∀ K : Kernel Data DirectedPair, IsMarkovKernel K → (R.map W) ⊗ₘ K = R.map (fun x => (W x, x)) →
      ∀ᵐ w ∂ R.map W, Disjoint (innerFill w.1) (outerFill (stubD w)) →
        pairSupport (K w) w.1 (stubD w) w.2.2 p) :
    Recovers R W F := by
  obtain ⟨W', hW'm, hWW⟩ : ∃ W' : DirectedPair → Data, Measurable W' ∧ W =ᵐ[R] W' :=
    ⟨hWR.mk W, hWR.measurable_mk, hWR.ae_eq_mk⟩
  -- the disintegration over the retained data
  haveI : Nonempty DirectedPair := ⟨(Classical.choice inferInstance, Classical.choice inferInstance)⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Kernel Data DirectedPair, K = condDistrib id W' R := ⟨_, rfl⟩
  haveI : IsMarkovKernel K := by
    rw [hKdef]
    infer_instance
  have hmap : R.map W = R.map W' := Measure.map_congr hWW
  have hpairs : (R.map fun x => (W x, x)) = R.map fun x => (W' x, x) := by
    refine Measure.map_congr ?_
    filter_upwards [hWW] with x hx
    rw [hx]
  have hK : (R.map W) ⊗ₘ K = R.map fun x => (W x, x) := by
    rw [hmap, hpairs, hKdef]
    exact compProd_map_condDistrib (μ := R) (X := W') (Y := id) hW'm.aemeasurable aemeasurable_id
  have hS := hsup K inferInstance hK
  have T1 := ae_fibre R W W' hW'm hWW K hK
    (fun w x => keepsStubs w.1 (stubD w) w.2.2 x ∧ Disjoint (innerFill w.1) (outerFill (stubD w)))
    hkeep
  have T2 := ae_fibre R W W' hW'm hWW K hK (fun _ x => g1 x.1 = F x ∧ g2 x.2 = F x ∧ |F x| ≤ M)
    (by
      filter_upwards [hg1e, hg2e, hM] with x a b c
      exact ⟨a, b, c⟩)
  set c : Data → ℝ := fun w => ∫ x, g1 x.1 ∂K w with hc
  have hcm : Measurable c :=
    (StronglyMeasurable.integral_kernel (κ := K) (f := fun x : DirectedPair => g1 x.1)
      (hg1m.comp measurable_fst).stronglyMeasurable).measurable
  have hfib : ∀ᵐ w ∂ R.map W, ∀ᵐ x ∂K w, g1 x.1 = c w := by
    filter_upwards [T1, T2, hS] with w h1 h2 s1
    have hdis : Disjoint (innerFill w.1) (outerFill (stubD w)) :=
      (h1.exists.choose_spec).2
    have hsupp : pairSupport (K w) w.1 (stubD w) w.2.2 p := s1 hdis
    have hcom : commonVariable (K w) F := by
      refine ⟨⟨measurable_fst.aemeasurable, g1, hg1m, h2.mono fun x hx => hx.1⟩,
        ⟨measurable_snd.aemeasurable, g2, hg2m, h2.mono fun x hx => hx.2.1⟩,
        M, h2.mono fun x hx => hx.2.2⟩
    obtain ⟨c0, hc0⟩ := (n77_4.1 (K w) w.1 (stubD w) w.2.2 p hp inferInstance hdis
      (h1.mono fun x hx => hx.1) hsupp).1 F hcom
    have hg : ∀ᵐ x ∂K w, g1 x.1 = c0 := by
      filter_upwards [hc0, h2] with x a b
      rw [b.1, a]
    have : c w = c0 := by
      rw [hc]
      change (∫ x, g1 x.1 ∂K w) = c0
      rw [integral_congr_ae hg]
      simp
    rw [this]
    exact hg
  have hjoint : ∀ᵐ x ∂ R, g1 x.1 = c (W' x) := by
    have hm : MeasurableSet {z : Data × DirectedPair | g1 z.2.1 = c z.1} :=
      measurableSet_eq_fun (hg1m.comp (measurable_fst.comp measurable_snd))
        (hcm.comp measurable_fst)
    have h := (Measure.ae_compProd_iff hm).2 hfib
    rw [hK, hpairs] at h
    exact (ae_map_iff (hW'm.prodMk measurable_id).aemeasurable hm).1 h
  refine ⟨hWR, c, hcm, ?_⟩
  filter_upwards [hjoint, hWW, hg1e]
    with x a b d
  change c (W x) = F x
  rw [b, ← a, d]

theorem n77_5_root (hray : RayWords) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (F : DirectedPair → ℝ) (hf : commonVariable P F) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let R := P.restrict {x | singleEnds x.1 s t}
      Recovers R (fun x => retainedPair x.1 s t) F := by
  obtain ⟨N, hN⟩ := stubs_apart
  refine ⟨N, fun s t hs ht => ?_⟩
  show Recovers (P.restrict {x | singleEnds x.1 s t}) (fun x => retainedPair x.1 s t) F
  haveI : IsProbabilityMeasure P := hP.1
  have hWP : AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P := retained_meas hray p hp P hP s t
  -- almost sure facts on the pair
  have h2 := n77_2 p P hp hP
  have hg1 : ∀ᵐ x ∂P, stubGeometry x.1 := by
    have h := (h2 false).1
    exact h.mono fun x hx => hx.1
  have hg2 : ∀ᵐ x ∂P, stubGeometry (invertedReverse x.1) := by
    have h := (h2 true).1
    have h' : ∀ᵐ y ∂P.map directedReverse, stubGeometry y.1 := h.mono fun x hx => hx.1
    exact ae_of_ae_map (reverse_meas P) h'
  have hsR : ∀ᵐ x ∂P.restrict {x | singleEnds x.1 s t}, singleEnds x.1 s t :=
    ae_restrict_mem₀ (singleEnds_meas hray p hp P hP s t)
  have hkeep : ∀ᵐ x ∂P.restrict {x | singleEnds x.1 s t}, keepsStubs (retainedPair x.1 s t).1 (stubD (retainedPair x.1 s t)) (retainedPair x.1 s t).2.2 x ∧
      Disjoint (innerFill (retainedPair x.1 s t).1) (outerFill (stubD (retainedPair x.1 s t))) := by
    filter_upwards [hsR, ae_restrict_of_ae hg1, ae_restrict_of_ae hg2,
      ae_restrict_of_ae (tips_free hray p hp P hP s t),
      ae_restrict_of_ae (lifts_ordered p hp P hP)] with x hs1 h1 h1' htip hord
    obtain ⟨a, b, c, d, e⟩ := stubs_kept x.1 h1 h1' s t hs1
    obtain ⟨f, g⟩ := htip hs1
    exact ⟨⟨a, b, c, d, f, g, e, hord⟩, hN s t hs ht x.1 h1 h1' hs1⟩
  obtain ⟨⟨_, g1, hg1m, hg1e⟩, ⟨_, g2, hg2m, hg2e⟩, M, hM⟩ := hf
  refine assembly p hp _ (fun x => retainedPair x.1 s t) hWP.restrict F g1 g2 hg1m hg2m M
    (ae_restrict_of_ae hg1e) (ae_restrict_of_ae hg2e) (ae_restrict_of_ae hM) hkeep (fun K hK h => ?_)
  haveI := hK
  filter_upwards [support_second hray p hp P hP s t K h, support_first hray p hp P hP s t K h,
    support_product hray p hp P hP s t K h] with w s1 s2 s3 hdis
  exact ⟨s2 hdis, s1 hdis, s3 hdis⟩

/-- The three statements on the coordinate ray. -/
theorem rayWords : RayWords :=
  ⟨IGBlueprint.RayLemma.future_outside, IGBlueprint.RayLemma.hasRay_of_selfOrdered, IGBlueprint.RayLemma.stubGeometry_of_selfOrdered⟩

end IGBlueprint.Root775

#print axioms IGBlueprint.Root775.n77_5_root
#print axioms IGBlueprint.Root775.ae_fibre

#print axioms IGBlueprint.Root775.support_first
#print axioms IGBlueprint.Root775.lifts_ordered

#print axioms IGBlueprint.Root775.support_product

#print axioms IGBlueprint.Root775.rayWords
