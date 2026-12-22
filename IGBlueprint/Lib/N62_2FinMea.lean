import IGBlueprint.Lib.N62_2FinChr
import IGBlueprint.Lib.N43_3FinMeaD
import IGBlueprint.Lib.N43_3FinMeaA
import IGBlueprint.Lib.N43_3FinRsmBnk
import IGBlueprint.Lib.N26_3FinStop

/-!
# Node 62.2: the hydrodynamic chart is read from the ray

`curveOf z g`: the curve of the ray `g`, as a measurable function of `g`. `exists_hyd`: the hydrodynamic chart of a curve in the closed
half-plane with a real end, as a measurable function of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE (IsHPHull IsMapOut fillH)
open InteractingSLE.ConformalImage (mapOut isMapOut_mapOut)
open InteractingSLE.Restart (lowerHalf dyadicSquare IsDyadicHitMeasurable isCompact_dyadicSquare)
open IGBlueprint.Lib.N59_2Fin (hf ext Kf_eq Gf_f)
local notation "QH" => QuantumZipper.H
attribute [local instance] PathMeasurable.sph_borel

/-- The curve of a ray. -/
def curveOf (z : ℂ) (g : Ray) : Curve :=
  CurveMeas.limitCurve fun n => (N22_1Fin.exitCurve (exhauster (around hWin z) n) (g n)).map (translate z)

theorem measurable_curveOf (z : ℂ) : Measurable (curveOf z) := by
  refine CurveMeas.measurable_limitCurve.comp (measurable_pi_iff.2 fun n => ?_)
  exact (N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate z)).comp
    ((N22_1Fin.measurable_exitCurve _).comp (measurable_pi_apply n))

theorem curveOf_eq {z : ℂ} {g : Ray} {p : Seed} (h : N25_1Fin.Rg p (around hWin z) g) : curveOf z g = Ray.limitPath hWin z g := by
  unfold curveOf Ray.limitPath
  show Classical.epsilon _ = _
  congr 1
  funext c
  congr 1
  funext n
  rw [N22_1Fin.exitCurve_eq _ (N26_3Fin.starts_of_adm (h.adm n))]
  rfl

/-- The curves in the closed half-plane with a real end. -/
def Nice : Set Curve := {c | c.trace ⊆ closure half \ {pole} ∧ (value c.finish).im = 0}

theorem isCompact_pt {K : Set ℂ} (h : IsCompact K) : IsCompact (pt '' K) := h.image OnePoint.continuous_coe

theorem measurableSet_nice : MeasurableSet Nice := by
  have h1 : {c : Curve | c.trace ⊆ closure half \ {pole}} = {c | Disjoint c.trace {pole}} ∩
      ⋂ n : ℕ, {c | Disjoint c.trace (pt '' (closedBall (0 : ℂ) n ∩ {z | z.im ≤ -(1 / ((n : ℝ) + 1))}))} := by
    ext c
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, disjoint_singleton_right]
    constructor
    · intro h
      refine ⟨fun h1 => (h h1).2 rfl, fun n => Set.disjoint_left.2 ?_⟩
      rintro _ hu ⟨w, ⟨-, hw⟩, rfl⟩
      have h2 := N59_2Fin.closure_half_im (h hu).1
      have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h4 : w.im ≤ -(1 / ((n : ℝ) + 1)) := hw
      linarith
    · rintro ⟨h1, h2⟩ u hu
      have hne : u ≠ pole := fun h => h1 (h ▸ hu)
      obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne
      refine ⟨N59_2Fin.pt_mem_closure (not_lt.1 fun hw => ?_), hne⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.2 hw)
      obtain ⟨m', hm'⟩ := exists_nat_ge ‖w‖
      refine Set.disjoint_left.1 (h2 (max m m')) hu ⟨w, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_closedBall_zero_iff]; exact hm'.trans (by exact_mod_cast le_max_right _ _)
      · show w.im ≤ _
        have h3 : 1 / (((max m m' : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : (m : ℝ) ≤ ((max m m' : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
          linarith
        linarith
  have h2 : MeasurableSet {c : Curve | c.trace ⊆ closure half \ {pole}} := by
    rw [h1]
    refine (N4_1.measurableSet_disjoint_trace isCompact_singleton).inter (MeasurableSet.iInter fun n => ?_)
    exact N4_1.measurableSet_disjoint_trace (isCompact_pt ((isCompact_closedBall _ _).inter_right
      (isClosed_le Complex.continuous_im continuous_const)))
  have h3 : IsClosed {u : Sph | (value u).im = 0} := by
    have e : {u : Sph | (value u).im = 0} = (pt '' {w : ℂ | w.im ≠ 0})ᶜ := by
      ext u
      induction u using OnePoint.rec with
      | infty =>
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h
        · show ((0 : ℂ)).im = 0; simp
      | coe w =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rintro ⟨v, hv, h'⟩
          rw [OnePoint.coe_injective h'] at hv; exact hv h
        · by_contra h'; exact h ⟨w, h', rfl⟩
    rw [e]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ne_fun Complex.continuous_im continuous_const)).isClosed_compl
  have h4 : MeasurableSet {c : Curve | (value c.finish).im = 0} :=
    N43_3Fin.measurable_finish h3.measurableSet
  exact h2.inter h4

theorem nice_pre {c : Curve} (h : c ∈ Nice) : IsPreconnected (c.finiteTrace ∪ lowerHalf) := by
  have h1 : IsPreconnected c.finiteTrace := by
    unfold Curve.finiteTrace
    rw [N59_2Fin.preimage_pt (N59_2Fin.pole_notMem h.1)]
    refine IsPreconnected.image (isPreconnected_Icc.image _ (N59_2Fin.continuous_run c).continuousOn) _ fun u hu => ?_
    exact (N59_2Fin.continuousAt_value' fun h2 => (h.1 hu).2 h2).continuousWithinAt
  have h2 : IsPreconnected lowerHalf := (convex_halfSpace_le (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0).isPreconnected
  have h3 : value c.finish ∈ c.finiteTrace := by
    show pt (value c.finish) ∈ c.trace
    have h4 : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rwa [N59_2Fin.pt_value fun h5 => (h.1 h4).2 h5]
  exact IsPreconnected.union _ h3 (show (value c.finish).im ≤ 0 from h.2.le) h1 h2

/-- **The hydrodynamic chart is a measurable function of the curve.** -/
theorem exists_hyd : ∃ Ψ : Curve → ℂ → ℂ, (∀ w, Measurable fun c => Ψ c w) ∧
    ∀ c ∈ Nice, SupercriticalConformalCovariance.IsConformalBijection (Ψ c) QH (QH \ fillH c.finiteTrace) ∧
      ∀ w ∈ QH, mapOut (fillH c.finiteTrace) (Ψ c w) = w := by
  classical
  have : Nonempty Curve := ⟨default⟩
  let K' : Curve × ℂ → Set ℂ := fun p => if p.1 ∈ Nice then p.1.finiteTrace else ∅
  have e1 : ∀ p : Curve × ℂ, p.1 ∈ Nice → K' p = p.1.finiteTrace := fun p hp => ite_eq_left hp
  have e2 : ∀ p : Curve × ℂ, p.1 ∉ Nice → K' p = ∅ := fun p hp => ite_eq_right hp
  have h1 : IsDyadicHitMeasurable K' := fun n k => by
    have h2 : {p : Curve × ℂ | (dyadicSquare n k ∩ K' p).Nonempty} =
        Prod.fst ⁻¹' (Nice ∩ {c : Curve | Disjoint c.trace (pt '' dyadicSquare n k)}ᶜ) := by
      ext p
      by_cases hp : p.1 ∈ Nice
      · simp only [mem_ofPred_eq, e1 p hp, mem_preimage, mem_inter_iff, hp, true_and, mem_compl_iff, Set.not_disjoint_iff]
        exact ⟨fun ⟨w, hw, h⟩ => ⟨pt w, h, w, hw, rfl⟩, fun ⟨_, h, w, hw, e⟩ => ⟨w, hw, show pt w ∈ _ from e ▸ h⟩⟩
      · simp only [mem_ofPred_eq, e2 p hp, inter_empty, Set.not_nonempty_empty, mem_preimage, mem_inter_iff, hp, false_and]
    rw [h2]
    exact (measurableSet_nice.inter (N4_1.measurableSet_disjoint_trace (isCompact_pt (isCompact_dyadicSquare n k))).compl).preimage
      measurable_fst
  have h2 : ∀ p, IsCompact (K' p) := fun p => by
    by_cases hp : p.1 ∈ Nice
    · rw [e1 p hp]; exact N59_2Fin.isCompact_slit hp.1
    · rw [e2 p hp]; exact isCompact_empty
  have h3 : ∀ p, IsPreconnected (K' p ∪ lowerHalf) := fun p => by
    by_cases hp : p.1 ∈ Nice
    · rw [e1 p hp]; exact nice_pre hp
    · rw [e2 p hp, empty_union]
      exact (convex_halfSpace_le (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0).isPreconnected
  have hhull : ∀ p, IsHPHull (fillH (K' p)) := fun p =>
    InteractingSLE.isHPHull_fillH_of_isPreconnected (h2 p).isBounded (h3 p)
  have hD := InteractingSLE.Theorem14.SB.Nc.measurableSet_mem_H_diff_fillH_rand h1 h2 (z := Prod.snd) measurable_snd
  have hm := InteractingSLE.Theorem14.SB.Nc.measurable_indicator_mapOut_rand h1 h2 h3 (z := Prod.snd) measurable_snd
  obtain ⟨Ψ, m1, m2⟩ := N4_6ChartInverse.exists_measurable_chart_inverse
    (U := fun c => QH \ fillH (K' (c, 0)))
    (Φ := fun c w => {p : Curve × ℂ | p.2 ∈ QH \ fillH (K' p)}.indicator (fun p => mapOut (fillH (K' p)) p.2) (c, w))
    hD hm fun c z hz w hw e => by
      have e1 : (c, z) ∈ {p : Curve × ℂ | p.2 ∈ QH \ fillH (K' p)} := hz
      have e2 : (c, w) ∈ {p : Curve × ℂ | p.2 ∈ QH \ fillH (K' p)} := hw
      simp only [indicator_of_mem e1, indicator_of_mem e2] at e
      exact (isMapOut_mapOut (hhull (c, 0))).1.2.injOn hz hw e
  refine ⟨Ψ, fun w => m1.comp (measurable_id.prodMk measurable_const), fun c hc => ?_⟩
  have e0 : ∀ w, K' (c, w) = c.finiteTrace := fun w => e1 (c, w) hc
  have hM := isMapOut_mapOut (hhull (c, 0))
  rw [e0] at hM
  have key : ∀ z ∈ QH \ fillH c.finiteTrace, Ψ c (mapOut (fillH c.finiteTrace) z) = z := fun z hz => by
    have h4 := m2 c z (by rw [e0]; exact hz)
    have e3 : (c, z) ∈ {p : Curve × ℂ | p.2 ∈ QH \ fillH (K' p)} := by
      show z ∈ QH \ fillH (K' (c, z)); rw [e0]; exact hz
    simp only [indicator_of_mem e3] at h4
    rw [e0] at h4; exact h4
  have hop : IsOpen (QH \ fillH c.finiteTrace) := by
    have := (hhull (c, 0)).isOpen; rwa [e0] at this
  have hinv := InteractingSLE.isConformalBijection_invFunOn hop hM.1
  have heq : EqOn (Ψ c) (Function.invFunOn (mapOut (fillH c.finiteTrace)) (QH \ fillH c.finiteTrace)) QH := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hM.1.2.surjOn hw
    rw [key z hz, hM.1.2.injOn.leftInvOn_invFunOn hz]
  refine ⟨⟨hinv.1.congr heq, (heq.bijOn_iff).2 hinv.2⟩, fun w hw => ?_⟩
  rw [heq hw]
  exact Function.invFunOn_eq (hM.1.2.surjOn hw)

/-- The chart of a landed ray. -/
theorem Hyd.eq_psi {z : ℂ} {γ : Ray} {c : Curve} {x l r : ℝ} (h : Hyd z γ c x l r) {Ψ : ℂ → ℂ}
    (h1 : MapsTo Ψ QH (QH \ fillH c.finiteTrace)) (h2 : ∀ w ∈ QH, mapOut (fillH c.finiteTrace) (Ψ w) = w) : EqOn Ψ (hf c) QH := by
  intro w hw
  have h3 := Gf_f h.at1 hw
  have h4 := N59_2Fin.mapOut_at h.at1
  have h5 : N29_4Fin.Kf c.halfCut 1 = fillH c.finiteTrace := Kf_eq h.sub
  have h6 : N29_4Fin.Gf c.halfCut 1 = mapOut (fillH c.finiteTrace) := by
    show mapOut (N29_4Fin.Kf c.halfCut 1) = _
    rw [h5]
  rw [h5, h6] at h4
  rw [h6] at h3
  refine h4.1.2.injOn (h1 hw) ?_ ((h2 w hw).trans h3.symm)
  exact h.bij.mapsTo hw

theorem Hyd.nice {z : ℂ} {γ : Ray} {c : Curve} {x l r : ℝ} (h : Hyd z γ c x l r) : c ∈ Nice :=
  ⟨h.sub, by rw [h.wlk.finish]; show ((x : ℂ)).im = 0; simp⟩

end IGBlueprint.Lib.N62_2Fin
