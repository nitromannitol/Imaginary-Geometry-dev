import IGBlueprint.Lib.N27_1Q14One
import IGBlueprint.Lib.N27_1Q14Law

/-!
# Node 27.1, piece Q14: two stops of one ray at the same stage

`cap`: the smaller of a constant and the exit time from a stage. `exists_at`: the field given the record at
this stop. `two_stops`: the difference of the means at an earlier and at a later stop tends to zero at every
point of the earlier past, from the side of every collar which the later past leaves open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q14

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K1 LQGMetric
open IGBlueprint.Lib.N22_1Fin (Good Adm)
open IGBlueprint.Lib.N27_3K2 (arc absR GoodR)

/-- The smaller of a constant and the exit time from a stage. -/
def cap (U : Window) (z : ℂ) (n : ℕ) (q : ℝ) (e : PlaneRay) : ℝ :=
  min q (e.exitTime (exhauster (around U z) n))

/-- The disjointness of a closed ball from the closure of the recorded past is measurable. -/
theorem meas_disj (z : ℂ) (a : ℂ) (t : ℝ) : MeasurableSet {r : Rcd | Disjoint (closedBall a t) (closure (arc z r))} := by
  have e : {r : Rcd | Disjoint (closedBall a t) (closure (arc z r))} =
      ⋃ n : ℕ, {r | Disjoint (closedBall a (t + 1 / ((n : ℝ) + 1))) (arc z r)} := by
    ext r
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      rcases lt_or_ge t 0 with ht | ht
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 ht)
        refine ⟨n, ?_⟩
        rw [closedBall_eq_empty.2 (by linarith)]
        exact empty_disjoint _
      · obtain ⟨δ, hδ, h1⟩ := (isCompact_closedBall a t).exists_cthickening_subset_open
          isClosed_closure.isOpen_compl (disjoint_left.1 h)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
        refine ⟨n, disjoint_left.2 fun w hw hr => h1 (cthickening_mono hn.le _ ?_) (subset_closure hr)⟩
        rw [cthickening_closedBall (by positivity) ht, add_comm]
        exact hw
    · rintro ⟨n, hn⟩
      have h1 : Disjoint (ball a (t + 1 / ((n : ℝ) + 1))) (arc z r) := hn.mono_left ball_subset_closedBall
      exact (h1.closure_right isOpen_ball).mono_left (closedBall_subset_ball (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith))
  rw [e]
  exact MeasurableSet.iUnion fun n => N27_3K2.meas_arc z (isCompact_closedBall _ _)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Window} {m : ℂ → ℝ} {z : ℂ} {θ : ℝ}
  {h : Ω → Fld U} {γ : Ω → Ray}

/-- **The smaller of a constant and the exit time from a stage is a stop.** -/
theorem exit_stop [IsProbabilityMeasure P] (hk : flowing k) (hp : Dom U m)
    (hs : RaySample (.proper U m) (.flow k 0 0) P z θ h γ) (n : ℕ) (q : ℝ) :
    exitStop (exhauster (around U z) n)
      (P.map fun x => (γ x n, moveField (around U z) z (θ * chi k) (h x))) (cap U z n q) := by
  have hE := laws_around hk hp hs.1 (θ * chi k)
  have hlaw := sample_law hp.2.2.1 hs
  have h2 := hE.max.2.2 n
  have h3 := hlaw.2
  have h4 : AEMeasurable (fun x => (γ x, moveField (around U z) z (θ * chi k) (h x))) P := hlaw.1
  change P.map (fun x => (γ x, moveField (around U z) z (θ * chi k) (h x))) =
    maximal (.flow k 0 0) (around U z) (fun w => m (w + z) + θ * chi k) at h3
  rw [← h3] at h2
  have e : P.map (fun x => (γ x n, moveField (around U z) z (θ * chi k) (h x))) =
      exitJoint (.flow k 0 0) (fun w => m (w + z) + θ * chi k) (exhauster (around U z) n) (around U z) := by
    rw [← h2.2, AEMeasurable.map_map_of_aemeasurable h2.1 h4]
    rfl
  rw [e]
  have pres := hE.pres _ (hE.ex.1 n).1
  have : IsProbabilityMeasure (exitJoint (.flow k 0 0) (fun w => m (w + z) + θ * chi k)
      (exhauster (around U z) n) (around U z)) := by
    rw [← e]
    exact (Measure.isProbabilityMeasure_map_iff (h2.1.comp_aemeasurable h4 : AEMeasurable (fun x =>
      (γ x n, moveField (around U z) z (θ * chi k) (h x))) P)).2 inferInstance
  exact N24_3Fin.stop_min (N22_1Fin.ae_adm pres) q

/-- The field given the record at one stop. -/
structure At (P : Measure Ω) (k : ℝ) (U : Window) (m : ℂ → ℝ) (z : ℂ) (θ : ℝ) (h : Ω → Fld U) (γ : Ω → Ray)
    (n : ℕ) (q : ℝ) (M : Ω → Fld U) : Prop where
  meas : AEMeasurable (fun x => rcdAt (cap U z n q) (γ x n)) P
  past : ∀ᵐ x ∂P, Past U z n (cap U z n q) (γ x n)
  green : GreenGiven P (readSigma P fun x => rcdAt (cap U z n q) (γ x n)) h M
    (fun x => points U \ hul z (rcdAt (cap U z n q) (γ x n)))
  split : SplitMean (.proper U m) P (readSigma P fun x => rcdAt (cap U z n q) (γ x n)) h
    (fun x => oneR U z (rcdAt (cap U z n q) (γ x n))) M
  val : ∀ᵐ x ∂P, ∃ g : ℂ → ℝ, Harmonic (points U \ hul z (rcdAt (cap U z n q) (γ x n))) g ∧
    Represents (M x) (points U \ hul z (rcdAt (cap U z n q) (γ x n))) g ∧
    ∀ t : ℝ, Tendsto (fun u => g (chE ((γ x n).trace (cap U z n q (γ x n))) u + z) + θ * chi k -
      (γ x n).extMean (.flow k 0 0) (cap U z n q (γ x n)) (chE ((γ x n).trace (cap U z n q (γ x n))) u))
        (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0)

theorem meas_field [IsProbabilityMeasure P] (hs : RaySample (.proper U m) (.flow k 0 0) P z θ h γ) (hU : U ≠ ⊤) :
    AEMeasurable h P := by
  have h1 := (measurable_snd.comp_aemeasurable (sample_law hU hs).1)
  have h2 := (measurable_back (U := U) (z := z) (c := θ * chi k)).comp_aemeasurable h1
  refine h2.congr (ae_of_all _ fun x => ?_)
  exact N28_2Fin.move_back_self _

theorem exists_at [IsProbabilityMeasure P] (hk : flowing k) (hp : Dom U m)
    (hs : RaySample (.proper U m) (.flow k 0 0) P z θ h γ) (n : ℕ) (q : ℝ) :
    ∃ M : Ω → Fld U, At P k U m z θ h γ n q M := by
  obtain ⟨hR, hpa, M, h1, h2⟩ := one_ray_all hk hp hs n (exit_stop hk hp hs n q)
  refine ⟨M, hR, hpa, h1, split_of_green (N42_1Fin.readSigma_le _) (meas_field hs hp.2.2.1) ?_ ?_ ?_, h2⟩
  · have hm : Measurable (oneR U z) :=
      (meas_restR U fun _ => z).comp (measurable_pi_iff.2 fun _ => measurable_id)
    refine ⟨hm.comp_aemeasurable hR, fun B hB => ?_⟩
    refine ⟨(fun x => oneR U z (hR.mk _ x)) ⁻¹' B, (hm.comp (N30_2Ker.measurable_mk_readSigma hR)) hB, ?_⟩
    filter_upwards [hR.ae_eq_mk] with x hx
    rw [mem_preimage, mem_preimage, ← hx]
  · filter_upwards [hpa, h2] with x a b
    obtain ⟨g, g1, g2, -⟩ := b
    rw [oneR_eq a]
    exact ⟨g, g1, g2⟩
  · refine ⟨h1.1, h1.2.1, fun φ => (h1.2.2 φ).trans ?_⟩
    filter_upwards [hpa] with x a
    show _ = charGaussian _ (greenCov (points (oneR U z _)) φ φ)
    rw [oneR_eq a]

/-- The record at an earlier stop as a function of the record at a later one. -/
def early (q : ℝ) (r : Rcd) : Rcd := (min q r.1, absR (min q r.1, r.2))

theorem meas_early (q : ℝ) : Measurable (early q) := by
  have h1 : Measurable fun r : Rcd => min q r.1 := measurable_const.min measurable_fst
  exact h1.prodMk (N27_3K2.meas_absR.comp (h1.prodMk measurable_snd))

theorem early_eq {n : ℕ} {q' q : ℝ} (hq : q' ≤ q) {e : PlaneRay} (he : e ∈ Good) :
    rcdAt (cap U z n q') e = early q' (rcdAt (cap U z n q) e) := by
  have h1 : cap U z n q' e = min q' (cap U z n q e) := by
    unfold cap; rw [← min_assoc, min_eq_left hq]
  have h2 : (min q' (cap U z n q e), e.absolute (cap U z n q e)) ∈ GoodR := N22_1Fin.good_absolute he _
  unfold early rcdAt
  dsimp only
  rw [N27_3K2.absR_eq h2, ← h1, N22_1Fin.absolute_absolute _ (by rw [h1]; exact min_le_right _ _)]

/-- **The means at two stops.** -/
theorem two_stops [IsProbabilityMeasure P] (hU : U ≠ ⊤) (hs : RaySample (.proper U m) (.flow k 0 0) P z θ h γ)
    {n : ℕ} {q' q : ℝ} (hq : q' ≤ q) {M' M : Ω → Fld U} (h1 : At P k U m z θ h γ n q' M')
    (h2 : At P k U m z θ h γ n q M) :
    ∀ᵐ x ∂P, ∀ F : ℂ ≃ₜ ℂ, F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ hul z (rcdAt (cap U z n q') (γ x n)) →
      F '' (IGBlueprint.H ∩ D) ⊆ points U \ hul z (rcdAt (cap U z n q) (γ x n)) → ∀ t ∈ Ioo (-1 : ℝ) 1,
        Tendsto (hvalue (M x - M' x)) (𝓝[F '' (IGBlueprint.H ∩ D)] (F t)) (𝓝 0) := by
  have hle : readSigma P (fun x => rcdAt (cap U z n q') (γ x n)) ≤
      readSigma P (fun x => rcdAt (cap U z n q) (γ x n)) :=
    sigma_le (meas_early q') (h1.past.mono fun x a => early_eq hq a.good)
  have key := N30_2Fin.bank_vanishing IGBlueprint.n25_5 hle (N42_1Fin.readSigma_le _) (b := .proper U m)
    (meas_field hs hU) ?_ h1.split h2.split
    (K := fun x => closure (arc z (h1.meas.mk _ x))) (fun x => isClosed_closure)
    (fun x => (N27_3K2.isPreconnected_arc z _).closure)
    (fun a t => (N30_2Ker.measurable_mk_readSigma h1.meas) (meas_disj z a t)) ?_
  · filter_upwards [key, h1.meas.ae_eq_mk, h1.past, h2.past] with x a b c d F hF1 hF2
    refine a F ?_ ?_
    · rw [← b, N27_3K2.closure_arc c.rgood c.rgeo]; exact hF1
    · rw [oneR_eq d]; exact hF2
  · filter_upwards [h1.past, h2.past] with x a b
    refine ⟨?_, fun w hw => ?_⟩
    · show points (oneR U z _) ⊆ points (oneR U z _)
      rw [oneR_eq a, oneR_eq b, hul_rcd, hul_rcd]
      exact sdiff_subset_sdiff_right (image_mono (N21_3.trace_mono _ (min_le_min_right _ hq)))
    · have h3 : w ∈ points (oneR U z (rcdAt (cap U z n q') (γ x n))) := hw
      rw [oneR_eq a] at h3; exact h3.1
  · filter_upwards [h1.meas.ae_eq_mk, h1.past] with x b c
    show points U \ points (oneR U z _) = _
    rw [← b, oneR_eq c, N27_3K2.closure_arc c.rgood c.rgeo, Set.sdiff_sdiff_right_self]
    exact inter_eq_self_of_subset_right c.hul_sub

end IGBlueprint.Lib.N27_1Q14
