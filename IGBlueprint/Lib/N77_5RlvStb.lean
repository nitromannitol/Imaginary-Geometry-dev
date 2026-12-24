import IGBlueprint.Lib.N77_2FinEnd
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
import IGBlueprint.Lib.N77_1FinHeld

/-!
# 77.5 at real levels: the stubs

The helper lemmas of the root of 77.5 (`Lib/N77_0FinPair`, name space `Root775`) with real levels: the retained pair and the event `singleEnds` are measurable
(`retained_meas`, `singleEnds_meas`), stubs at levels at most `-3` are apart (`stubs_apart`), and on single tips the paths keep the stubs (`kept_ae`). The proofs are
unchanged. That file is not imported, since it cannot stand beside the older `Lib/N77_5PairRoot`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5Rlv

/-- The retained data of one pair. -/
abbrev Data := Curve × Curve × ℤ

/-- The outer stub, directed from its tip to infinity. -/
def stubD (w : Data) : Curve := invertedReverse w.2.1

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
  have h2 := Lib.N77_2Fin.corrected p P hp hP
  have hg1 : ∀ᵐ x ∂P, stubGeometry x.1 := (h2 false).1.mono fun x hx => hx.1
  have hg2 : ∀ᵐ x ∂P, stubGeometry (invertedReverse x.1) := by
    have h' : ∀ᵐ y ∂P.map directedReverse, stubGeometry y.1 := (h2 true).1.mono fun x hx => hx.1
    exact ae_of_ae_map (reverse_meas P) h'
  filter_upwards [hP.2.1, hg1, hg2] with x h1 h3 h4 using ⟨h1.1, h3, h4⟩

/-- M1. The retained data are measurable. -/
theorem retained_meas (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℝ) :
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P := by
  haveI : IsProbabilityMeasure P := hP.1
  have h := geometry_ae p hp P hP
  have hA : Measurable (fun x : DirectedPair => x.1) := measurable_fst
  exact (Lib.N77_5RayMeas.aemeasurable_orderedPrefix P hA h s).prodMk
    ((Lib.N77_5RayMeas.aemeasurable_orderedPrefix_reverse P hA h t).prodMk
      (Lib.N77_5RayMeas.aemeasurable_turns P hA h s t))

/-- M2. The event of single tips is measurable. -/
theorem singleEnds_meas (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℝ) :
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P := by
  haveI : IsProbabilityMeasure P := hP.1
  have h := geometry_ae p hp P hP
  have hA : Measurable (fun x : DirectedPair => x.1) := measurable_fst
  exact (Lib.N77_5RayMeas.nullMeasurableSet_singleTip P hA h s).inter
    ((Lib.N77_5RayMeas.nullMeasurableSet_singleTip_reverse P hA h t).inter
      (Lib.N77_5RayMeas.nullMeasurableSet_cap_lt_outer P hA h s t))

/-- G. Stubs at very negative levels are apart (capacity normalisation: a deterministic bound). -/
theorem stubs_apart {s t : ℝ} (hs' : s ≤ -3) (ht' : t ≤ -3) (A : Curve) :
    stubGeometry A → stubGeometry (invertedReverse A) → singleEnds A s t →
    Disjoint (innerFill (retainedPair A s t).1) (outerFill (stubD (retainedPair A s t))) := by
  intro h h' _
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
theorem tips_free (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℝ) :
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

/-- The paths keep the retained stubs, for almost every pair with single tips. -/
theorem kept_ae (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t : ℝ) :
    ∀ᵐ x ∂P.restrict {x | singleEnds x.1 s t},
      keepsStubs (retainedPair x.1 s t).1 (stubD (retainedPair x.1 s t)) (retainedPair x.1 s t).2.2 x := by
  have hsR : ∀ᵐ x ∂P.restrict {x | singleEnds x.1 s t}, singleEnds x.1 s t :=
    ae_restrict_mem₀ (singleEnds_meas p hp P hP s t)
  filter_upwards [hsR, ae_restrict_of_ae (geometry_ae p hp P hP), ae_restrict_of_ae (tips_free p hp P hP s t),
    ae_restrict_of_ae (Lib.N77_1Fin.lifts_ordered p P hP)] with x hs1 h1 htip hord
  obtain ⟨a, b, c, d, e⟩ := stubs_kept x.1 h1.2.1 h1.2.2 s t hs1
  obtain ⟨f, g⟩ := htip hs1
  exact ⟨a, b, c, d, f, g, e, hord⟩

end IGBlueprint.Lib.N77_5Rlv
