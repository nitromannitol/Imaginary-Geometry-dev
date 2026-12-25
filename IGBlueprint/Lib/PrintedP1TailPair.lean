import IGBlueprint.Lib.PrintedP1TailDrop
import IGBlueprint.Lib.PrintedP1TailPoincare
import IGBlueprint.Lib.PrintedP1TailStop
import IGBlueprint.Lib.PrintedP1TailSigma
import IGBlueprint.Lib.PrintedP1TailStep
import IGBlueprint.Lib.PrintedP1UpTo

/-!
# A uniform bound for the change of the grounded mean after the exit of a window

The path leaves a window `V'` and goes on in a larger window `V` until it meets a closed set `C` or
leaves `V`. On a ring bump about a point whose disc of radius `s` lies in `C`, the mean square of
the difference of the two grounded means is bounded by a constant which does not depend on the point,
on the size of the bump or on the event, as long as the event is read at the exit of `V'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open scoped NNReal ENNReal Real Classical ContDiff

namespace IGBlueprint.PrintedIV.Tail

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N22_1

/-- Poincaré for the test functions of the domain off the trace of a path which has left a window
containing a disc about the origin. -/
lemma poincare_off_trace {D : Set ℂ} {V' : Window} {e : PlaneRay} {t s₀ R : ℝ} {c : ℂ}
    (hs₀ : 0 < s₀) (hb : ball (0 : ℂ) s₀ ⊆ points V') (h0 : Tendsto e.η atBot (𝓝 0))
    (hc : Continuous e.η) (ht : e.η t ∉ points V') :
    ∀ f ∈ zeroSpace (D \ e.trace t), ∫ x in ball c R, f x ^ 2 ≤
      ((max (‖c‖ + R) s₀ / s₀) ^ 2 * (8 * π ^ 2 * s₀ ^ 2 + 2 * max (‖c‖ + R) s₀ ^ 2))
        * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
  intro f hf
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by exact_mod_cast le_top)
  have hz : ∀ z ∈ e.trace t, f z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => (hf.2.2 h).2 hz
  have hq : e.η t ∈ e.trace t := mem_insert_of_mem _ (mem_image_of_mem _ self_mem_Iic)
  have hS : s₀ ≤ ‖e.η t - 0‖ := by
    rw [sub_zero]
    by_contra h
    exact ht (hb (mem_ball_zero_iff.2 (not_le.1 h)))
  have key := poincare_big (T := max (‖c‖ + R) s₀) hf1 hf.2.1
    (IGBlueprint.Lib.N22_1Fin.trace_isConnected h0 hc.continuousOn).isPreconnected
    (mem_insert 0 _) hq hs₀ hS (le_max_right _ _) hz
  refine le_trans ?_ key
  have hi : Integrable fun x => f x ^ 2 := by
    refine (hf.1.continuous.pow 2).integrable_of_hasCompactSupport ?_
    simpa only [pow_two] using hf.2.1.mul_right (f' := f)
  refine setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun x => sq_nonneg _)
    (Eventually.of_forall fun x (hx : x ∈ ball c R) => ?_)
  rw [mem_ball_iff_norm] at hx
  show x ∈ ball (0 : ℂ) (max (‖c‖ + R) s₀)
  rw [mem_ball_zero_iff]
  have h1 := norm_le_norm_add_norm_sub' x c
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- The uniform bound for the two grounded means, at the exit of `V'` and at the first later time
at which the path meets `C`, cut at the exit of `V`. -/
theorem pair_bound (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ) (hU : properData U m)
    (V' : Window) (h0' : (0 : ℂ) ∈ points V') (C : Set ℂ) (hC : IsClosed C) (c : ℂ) {s R : ℝ}
    (hs : 0 < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Window), exitWindow V U → points V' ⊆ points V →
      ∀ (J : Measure (ExitPair U)), PrintedExitPrescription p m V J →
      ∃ (N1 N2 : ExitPair U → ℤ) (M1 M2 : ExitPair U → Fld U),
      let τ1 := fun a : PlaneRay => a.exitTime V'
      let τ2 := hitStop C V' V
      let e1 := fun x : ExitPair U => liftRay (x.1.noLift (τ1 x.1)) (N1 x)
      let e2 := fun x : ExitPair U => liftRay (x.1.noLift (τ2 x.1)) (N2 x)
      LiftAt p m J τ1 N1 ∧ LiftAt p m J τ2 N2 ∧
      (∀ᵐ x ∂J, (e2 x).absolute (τ1 x.1) = e1 x) ∧
      (∀ N : ExitPair U → ℤ, LiftAt p m J (fun a => a.exitTime V) N → ∀ᵐ x ∂J,
        e2 x = (liftRay (x.1.noLift (x.1.exitTime V)) (N x)).absolute (τ2 x.1)) ∧
      (∀ᵐ x ∂J, (e1 x).grounded p m (τ1 x.1) (M1 x)) ∧
      (∀ᵐ x ∂J, (e2 x).grounded p m (τ2 x.1) (M2 x)) ∧
      AEMeasurable M1 J ∧ AEMeasurable M2 J ∧
      ∀ (z : ℂ) (r : ℝ) (ρ : Test U) (S : Set (ℝ × PlaneRay)), MeasurableSet S →
        (⇑ρ : ℂ → ℝ) = ringBump z r → 0 < r → r ≤ s / 4 → ball z s ⊆ C → ball z s ⊆ ball c R →
        (∀ᵐ x ∂J, (τ1 x.1, e1 x) ∈ S → tsupport ⇑ρ ⊆ points U \ x.1.trace (τ1 x.1)) →
        ∫⁻ x in {x | (τ1 x.1, e1 x) ∈ S}, ENNReal.ofReal ((M2 x ρ - M1 x ρ) ^ 2) ∂J
          ≤ ENNReal.ofReal K := by
  obtain ⟨s₀, hs₀, hb₀⟩ := Metric.isOpen_iff.1 V'.isOpen 0 h0'
  set P : ℝ := (max (‖c‖ + R) s₀ / s₀) ^ 2 * (8 * π ^ 2 * s₀ ^ 2 + 2 * max (‖c‖ + R) s₀ ^ 2)
    with hP
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨K, hK0, hK⟩ := green_drop c (R := R) hs hP0
  refine ⟨K, hK0, fun V hV hsub J hJ => ?_⟩
  have hJ' := hJ
  obtain ⟨hGFF, hadm, -⟩ := hJ'
  have : IsProbabilityMeasure J := hGFF.1
  have h0 : (0 : ℂ) ∈ points V := hV.1
  have hbase : ∀ᵐ x ∂J, x.1 ∈ IGBlueprint.Lib.N20_0.planeCont ∧ Tendsto x.1.η atBot (𝓝 0) ∧
      (x.1.η (x.1.exitTime V') ∉ points V' ∧ ∀ u < x.1.exitTime V', x.1.η u ∈ points V') ∧
      (x.1.η (x.1.exitTime V) ∉ points V ∧ ∀ u < x.1.exitTime V, x.1.η u ∈ points V) := by
    filter_upwards [hadm] with x hx
    exact ⟨IGBlueprint.Lib.N22_1.continuous_stopped_plane hx.1 hx.2.1, hx.2.1.1.1,
      IGBlueprint.Lib.N22_1Fin.Adm.leaves_sub hx h0' hsub,
      IGBlueprint.Lib.N22_1Fin.Adm.leaves_sub hx h0 subset_rfl⟩
  have hPr : ∀ᵐ a ∂J.map Prod.fst, a ∈ IGBlueprint.Lib.N20_0.planeCont ∧
      Tendsto a.η atBot (𝓝 0) ∧
      (a.η (a.exitTime V') ∉ points V' ∧ ∀ u < a.exitTime V', a.η u ∈ points V') ∧
      (a.η (a.exitTime V) ∉ points V ∧ ∀ u < a.exitTime V, a.η u ∈ points V) := by
    exact IGBlueprint.Lib.N22_1.ae_fst_pred (A := fun a : PlaneRay =>
      a ∈ IGBlueprint.Lib.N20_0.planeCont ∧ Tendsto a.η atBot (𝓝 0) ∧
      (a.η (a.exitTime V') ∉ points V' ∧ ∀ u < a.exitTime V', a.η u ∈ points V') ∧
      (a.η (a.exitTime V) ∉ points V ∧ ∀ u < a.exitTime V, a.η u ∈ points V)) hbase
  have r1 : RecordStop (J.map Prod.fst) PlaneRay.past (fun a => a.exitTime V') :=
    IGBlueprint.PrintedIV.UpTo.recordStop_exit_leaves h0'
      (hPr.mono fun a ha => ⟨ha.1, ha.2.2.1, ha.2.1⟩)
  have r2 : RecordStop (J.map Prod.fst) PlaneRay.past (hitStop C V' V) :=
    recordStop_hitStop hC h0' h0 hsub (hPr.mono fun a ha => ⟨ha.1, ha.2.2.1, ha.2.1⟩)
      (hPr.mono fun a ha => ⟨ha.1, ha.2.2.2, ha.2.1⟩)
  have hord : ∀ᵐ x ∂J, x.1.exitTime V' ≤ hitStop C V' V x.1 ∧
      hitStop C V' V x.1 ≤ x.1.exitTime V := by
    filter_upwards [hbase] with x hx
    have h01 : x.1.exitTime V' ≤ x.1.exitTime V :=
      IGBlueprint.Lib.N22_1Fin.exitTime_le h0' hx.2.1 fun h => hx.2.2.2.1 (hsub h)
    exact exit_le_hitStop hC hx.1.1.2 h01
  obtain ⟨N1, N2, M1, M2, hl1, hl2, hc12, hg1, hg2, hm1, hm2, hbound⟩ :=
    two_stop_bound p hp U m hU V hV J hJ V' (fun a => a.exitTime V') (hitStop C V' V) r1 r2
      (hord.mono fun x hx => hx.1.trans hx.2) (hord.mono fun x hx => hx.2)
      (hord.mono fun x hx => hx.1) (by
        filter_upwards [hord, hbase] with x hx hb
        exact IGBlueprint.Lib.N22_1.exitTime_absolute_of_first hx.1 hb.2.2.1.1 hb.2.2.1.2)
  have hsame : ∀ N : ExitPair U → ℤ, LiftAt p m J (fun a => a.exitTime V) N → ∀ᵐ x ∂J,
      liftRay (x.1.noLift (hitStop C V' V x.1)) (N2 x)
        = (liftRay (x.1.noLift (x.1.exitTime V)) (N x)).absolute (hitStop C V' V x.1) :=
    fun N hN => IGBlueprint.PrintedIV.Same.lift_same_of_law lift_law p hp U m hU V hV J hJ
      (hitStop C V' V) r2 (hord.mono fun x hx => hx.2) N2 N hl2 hN
  refine ⟨N1, N2, M1, M2, hl1, hl2, hc12, hsame, hg1, hg2, hm1, hm2, ?_⟩
  intro z r ρ S hS hρ hr hrs hzC hzR hsupp
  refine le_trans (hbound ρ S hS K hK0 ?_)
    (le_trans (mul_le_mul_right prob_le_one _) (mul_one _).le)
  filter_upwards [hsupp, hbase, hord] with x hx hb ho hxS
  have htr : ∀ t, IsClosed (x.1.trace t) := fun t =>
    (IGBlueprint.PrintedIV.Same.isCompact_trace_cont hb.1.1.2 hb.2.1 t).isClosed
  let A : Opens ℂ := ⟨points U \ x.1.trace (x.1.exitTime V'), U.isOpen.sdiff (htr _)⟩
  let A' : Opens ℂ := ⟨points U \ x.1.trace (hitStop C V' V x.1), U.isOpen.sdiff (htr _)⟩
  have hA : ZBAdmissible A :=
    InteractingSLE.GFF.zbAdmissible_mono (show A ≤ U from fun w hw => hw.1) hU.1.2
  have hA' : ZBAdmissible A' :=
    InteractingSLE.GFF.zbAdmissible_mono (show A' ≤ U from fun w hw => hw.1) hU.1.2
  have hAA' : (A : Set ℂ) ∩ ball z s ⊆ A' := by
    rintro w ⟨hwA, hwb⟩
    refine ⟨hwA.1, fun hw => ?_⟩
    rcases hw with rfl | ⟨u, hu, rfl⟩
    · exact hwA.2 (mem_insert _ _)
    have h1 : x.1.exitTime V' < u := by
      by_contra h
      exact hwA.2 (mem_insert_of_mem _ (mem_image_of_mem _ (not_lt.1 h)))
    have hmiss : ∀ v, x.1.exitTime V' ≤ v → v < hitStop C V' V x.1 → x.1.η v ∉ C := by
      intro v hv hlt hvC
      exact (not_le.2 hlt) ((hitStop_le_iff hC hb.1.1.2 (ho.1.trans ho.2)).2
        (Or.inr ⟨v, hv, le_rfl, hvC⟩))
    have h2 : ∀ᶠ v in 𝓝[<] u, x.1.η v ∈ ball z s ∧ x.1.exitTime V' < v ∧ v < u := by
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ self_mem_nhdsWithin)
      · exact (hb.1.1.2.continuousAt.eventually (isOpen_ball.mem_nhds hwb)).filter_mono
          nhdsWithin_le_nhds
      · exact (eventually_gt_nhds h1).filter_mono nhdsWithin_le_nhds
    obtain ⟨v, hvb, hv1, hvu⟩ := h2.exists
    exact hmiss v hv1.le (hvu.trans_le hu) (hzC hvb)
  have hAP : ∀ f ∈ zeroSpace (A : Set ℂ),
      ∫ y in ball c R, f y ^ 2 ≤ P * ∫ y, ‖fderiv ℝ f y‖ ^ 2 :=
    poincare_off_trace hs₀ hb₀ hb.2.1 hb.1.1.2 hb.2.2.1.1
  exact hK A hA hAP z hzR A' hA' hAA' r hr hrs
    ⟨⇑ρ, ρ.contDiff, ρ.hasCompactSupport, hx hxS⟩ hρ

end IGBlueprint.PrintedIV.Tail
