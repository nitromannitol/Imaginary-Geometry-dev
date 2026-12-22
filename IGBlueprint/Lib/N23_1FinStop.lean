import IGBlueprint.Lib.N23_1FinPlane
import IGBlueprint.Lib.N23_1FinCode
import IGBlueprint.Lib.N23_1InvisibleRay
import IGBlueprint.Lib.N23_1Polarity
import IGBlueprint.Lib.N23_1RadialPolarity
import IGBlueprint.Lib.N23_1Approximation
import IGBlueprint.S23

/-! The ordinary path properties of node 23.1 for whole-plane rays, and their
passage to the ray stopped at an exit time. The statement file `S23` is
imported for its definitions only. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib.N23_1

/-- The whole-plane part of node 23.1. -/
theorem ae_ordinary_rayLaw {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T := by
  filter_upwards [ae_injective_logLift hp hq,ae_invisible_rayLaw hp hq] with e he hi
  obtain ⟨hg,hn,l,hlc,hli,hle⟩ := he
  exact fun T => ⟨noCross_of_geometricTo (hg T),⟨l,hlc.continuousOn,hli.injOn,fun t _ => hle t⟩,
    fun t _ => ⟨hn t,hi t⟩⟩

theorem ofFun_congr {f g : ℝ → Sph} (h : ∀ u : unitInterval, f u = g u) : Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  congr 2
  funext p
  exact propext (forall_congr' fun u => by rw [h u])

/-- Before the stopping time the stopped ray has the same geometry. -/
theorem ordinaryTo_absolute {e : PlaneRay} {T : ℝ} (h : e.ordinaryTo T) : (e.absolute T).ordinaryTo T := by
  have hη (t : ℝ) (ht : t ≤ T) : (e.absolute T).η t = e.η t := by
    change e.η (min T t) = e.η t
    rw [min_eq_right ht]
  have htr (s : ℝ) (hs : s ≤ T) : (e.absolute T).trace s = e.trace s := by
    unfold PlaneRay.trace
    congr 1
    exact image_congr fun t ht => hη t (le_trans ht hs)
  have hpre (t : ℝ) (ht : t ≤ T) : (e.absolute T).prefixTo t = e.prefixTo t := by
    refine ofFun_congr fun u => ?_
    by_cases hu : (u : ℝ) ≤ 0
    · simp only [hu,ite_true]
    · simp only [hu,ite_false]
      rw [hη _ (by linarith [Real.log_nonpos u.2.1 u.2.2])]
  have hpo (s t : ℝ) (hst : s < t) (ht : t ≤ T) : (e.absolute T).portion s t = e.portion s t := by
    refine ofFun_congr fun u => ?_
    rw [hη _ (by nlinarith [u.2.1,u.2.2])]
  obtain ⟨h1,⟨l,hlc,hli,hle⟩,h3⟩ := h
  refine ⟨fun s t hst ht => ?_,⟨l,hlc,hli,fun t ht => (hle t ht).trans (hη t ht).symm⟩,fun t ht => ?_⟩
  · rw [hpo s t hst ht,PlaneRay.domain,htr s (hst.le.trans ht)]
    exact h1 s t hst ht
  · rw [hη t ht,hpre t ht]
    exact h3 t ht

/-- Stopping at the exit does not change the exit time. -/
theorem exitTime_exitRay {e : PlaneRay} {V : Window} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hV : 0 ∈ points V) : (e.exitRay V).exitTime V = e.exitTime V := by
  set T := e.exitTime V with hT
  let S := {t | e.η t ∉ points V}
  have hTS : T = sInf S := rfl
  have hS : IsClosed S := V.isOpen.isClosed_compl.preimage hc
  have hb : BddBelow S := by
    obtain ⟨R,hR⟩ := eventually_atBot.1 (h0.eventually (V.isOpen.mem_nhds hV))
    exact ⟨R,fun t ht => le_of_not_ge fun h => ht (hR t h)⟩
  change sInf {t | e.η (min T t) ∉ points V} = T
  rcases S.eq_empty_or_nonempty with hE | hN
  · have h : {t | e.η (min T t) ∉ points V} = ∅ := eq_empty_of_forall_notMem fun t ht => by
      have h' : min T t ∈ S := ht
      rwa [hE] at h'
    rw [h,hTS,hE]
  · have hTm : T ∈ S := hS.csInf_mem hN hb
    have h : {t | e.η (min T t) ∉ points V} = Ici T := by
      ext t
      constructor
      · intro ht
        by_contra hn
        have hlt : t < T := not_le.1 hn
        have ht' : e.η (min T t) ∉ points V := ht
        rw [min_eq_right hlt.le] at ht'
        exact (not_le_of_gt hlt) (csInf_le hb ht')
      · intro ht
        change e.η (min T t) ∉ points V
        rw [min_eq_left ht]
        exact hTm
    rw [h,csInf_Ici]

/-- The stopped whole-plane ray is ordinary up to its exit. -/
theorem ordinaryTo_exitRay {e : PlaneRay} {V : Window} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hV : 0 ∈ points V) (h : ∀ T, e.ordinaryTo T) :
    (e.exitRay V).ordinaryTo ((e.exitRay V).exitTime V) := by
  rw [exitTime_exitRay hc h0 hV]
  exact ordinaryTo_absolute (h _)

/-- Ordinary geometry and the exit time only read the path. -/
theorem ordinaryTo_exit_congr {e e' : PlaneRay} {V : Window} (h : e.η = e'.η)
    (ho : e.ordinaryTo (e.exitTime V)) : e'.ordinaryTo (e'.exitTime V) := by
  obtain ⟨U,X,η⟩ := e
  obtain ⟨U',X',η'⟩ := e'
  obtain rfl : η = η' := h
  exact ho

/-- **The exit part of node 23.1 from absolute continuity alone.** If the
path of a random ray has a law absolutely continuous with respect to the
whole-plane path stopped at its exit of `V`, then the random ray is almost
surely ordinary up to its exit. -/
theorem ae_ordinary_of_absolutelyContinuous {p : Seed} (hp : p.good) (hq : p.q < 4) {V : Window}
    (hV : 0 ∈ points V) {α : Type} [MeasurableSpace α] {J : Measure α} {R : α → PlaneRay}
    (hR : AEMeasurable (fun x => (R x).η) J) (hc : ∀ᵐ x ∂J, Continuous (R x).η)
    (hP : J.map (fun x => (R x).η) ≪ p.rayLaw.map fun e => (e.exitRay V).η) :
    ∀ᵐ x ∂J, (R x).ordinaryTo ((R x).exitTime V) := by
  have hL := N24_5.planeLaw_rayLaw hp
  have := hL.1
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ N24_5.Good := by
    filter_upwards [hL.2.1] with e he
    exact ⟨N24_5.continuous_U_of_generated he.1,N24_5.continuous_η_of_generated he.1,he.2.1⟩
  filter_upwards [ae_exists_stopped hgood V hR hc hP (hL.2.1.and (ae_ordinary_rayLaw hp hq))] with x hx
  obtain ⟨e,heg,⟨he,ho⟩,hex⟩ := hx
  exact ordinaryTo_exit_congr hex (ordinaryTo_exitRay heg.2.1 (he.1 0).1 hV ho)

end IGBlueprint.Lib.N23_1Fin
