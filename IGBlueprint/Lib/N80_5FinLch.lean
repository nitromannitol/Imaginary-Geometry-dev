import IGBlueprint.Lib.N80_5FinLchTrn
import IGBlueprint.Lib.N80_5FinLchGrw
import IGBlueprint.Lib.N80_5FinGltBnk
import IGBlueprint.Lib.N27_1HullRead

/-!
# Node 80.5: `LiftChoice`

`Hst`: what is used of one history and of the ray at it. `through`, `reads`: at each listed cut before the exit the ray runs through the cut and
reads its force mark. `lift_everywhere`: one integer of the lift, at one listed cut before the exit, gives the right lift at all of them.
`liftChoice`: the piece `LiftChoice p (TailCoupled p)`, from node 79.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinLch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5FinGlt
open IGBlueprint.Lib.N80_5FinBnk (ReadsForce)
open IGBlueprint.Lib.N80_5FinApp (RayAt rayAt_cont)
open IGBlueprint.Lib.N80_5FinStb (Fib meas_cut)
open IGBlueprint.Lib.N20_0 (planeContinuous)

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {V : Window} {a : PlaneRay} {x : markedHistory M}

/-- What is used of one history `x` and of the value `a` of the ray at it. -/
structure Hst (V : Window) (a : PlaneRay) (x : markedHistory M) : Prop where
  ray : RayAt V (x.1 0).time ((x.1 0).geometricRay) a
  good : ∀ n, ((x.1 n).marked ∧ (x.1 n).separated) ∧ (x.1 n).outer = M
  nest : ∀ n, 0 < n → (x.1 n).stub.Prefix (x.1 0).stub
  union : (⋃ n, (x.1 n).region) = M.region \ {pt 0}
  grown : ∀ i n, i < n → Grown (x.1 n) (x.1 i)

/-- A stopped ray is not geometric beyond its exit. -/
theorem geo_le_exit (h : a.stoppedAt V) (hg : a.geometricTo (a.exitTime V)) {t : ℝ} (ht : a.geometricTo t) : t ≤ a.exitTime V := by
  by_contra hcon
  have hlt := (not_le.1 hcon).le
  have h1 : ∀ u, a.η (min (a.exitTime V) u) = a.η u := fun u => congrFun (congrArg PlaneRay.η h.2.2) u
  have h2 : a.trace t = a.trace (a.exitTime V) := by
    unfold PlaneRay.trace
    congr 1
    refine Subset.antisymm ?_ (image_mono (Iic_subset_Iic.2 hlt))
    rintro _ ⟨u, -, rfl⟩
    exact ⟨min (a.exitTime V) u, mem_Iic.2 (min_le_left _ _), h1 u⟩
  have h3 := (ht.2.2.2 t le_rfl).2.1.1
  rw [h2] at h3
  exact hcon (N27_1.capacity_eq_of_reciprocalDisk h3 (hg.2.2.2 _ le_rfl).2.1.1 (N74_1Ray.zero_mem_trace a _)).le

section
variable (h : Hst V a x) (hV : (0 : ℂ) ∈ points V)
include h hV

/-- The ray runs through each listed cut before the exit. -/
theorem through (p : PairParameters) {n : ℕ} (hn : (x.1 n).time ≤ a.exitTime V) : Through p M (x.1 n) a := by
  obtain ⟨e, he, hs⟩ := N80_5FinStb.marked_ray (h.good 0).1.1
  have hst : (x.1 n).stub = e.prefixTo (x.1 n).time := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hs
    · exact (N80_5FinStb.stub_on (h.good n).1.1 he (hs ▸ h.nest n hn)).2
  have hT := N80_5FinApf.exit_le hV h.ray
  refine ⟨(h.good n).1, (h.good n).2, rayAt_cont (p.seed 0) h.ray, N30_1PastGeometry.geometricTo_mono h.ray.2.1.1 hn, ?_⟩
  rw [hst]
  refine N29_6Fin.prefixTo_congr (T := (x.1 n).time) (fun u hu => ?_) le_rfl
  rw [N80_5FinStb.geo_eq he hs u (hu.trans (hn.trans hT)), h.ray.2.2.1 u (hu.trans hn)]

omit hV in
/-- Listed cuts with larger indices have smaller times. -/
theorem time_lt {i n : ℕ} (hin : i < n) : (x.1 n).time < (x.1 i).time := by
  obtain ⟨A, r, -, -, -, hg⟩ := h.grown i n hin
  exact hg.2.2.2.1

/-- **The ray reads the force mark** of each listed cut before the exit. -/
theorem reads (p : PairParameters) {n : ℕ} (hn : (x.1 n).time ≤ a.exitTime V) : ReadsForce (x.1 n) a := by
  have ht := through h hV p hn
  refine reads_of_deep ht.good.1 ht.good.2 ⟨ht.geo, N80_5FinApf.passive_mono h.ray.2.1.2 hn⟩ ht.stub fun b => ?_
  obtain ⟨m, hm⟩ := times_low (fun n => ⟨(h.good n).1.1, (h.good n).2⟩) h.nest h.union (min b ((x.1 n).time - 1))
  have hm1 : (x.1 m).time < (x.1 n).time := (hm.trans (min_le_right _ _)).trans_lt (by linarith)
  have hnm : n < m := by
    rcases lt_trichotomy n m with h1 | rfl | h1
    · exact h1
    · exact absurd hm1 (lt_irrefl _)
    · exact absurd hm1 (time_lt h h1).le.not_gt
  exact ⟨x.1 m, (h.good m).1.1, (h.good m).1.2, hm.trans (min_le_left _ _), h.grown n m hnm⟩

/-- The integer of the lift is one for all listed cuts before the exit. -/
theorem same_turn (p : PairParameters) {i n : ℕ} {k : ℤ} (hi : (x.1 i).time ≤ a.exitTime V) (hn : (x.1 n).time ≤ a.exitTime V) (hk : OnLift (x.1 i) a k) :
    OnLift (x.1 n) a k := by
  have key : ∀ {i n : ℕ}, i < n → (x.1 i).time ≤ a.exitTime V → (OnLift (x.1 n) a k ↔ OnLift (x.1 i) a k) := fun {i n} hin hi => by
    have ht := through h hV p hi
    obtain ⟨A, r, h1, h2, h3, h4⟩ := h.grown i n hin
    exact onLift_growth (h.good n).1.1 ht.geo ht.stub h1 h2 h3 h4
  rcases lt_trichotomy i n with h1 | rfl | h1
  · exact (key h1 hi).2 hk
  · exact hk
  · exact (key h1 hn).1 hk

/-- **The right lift at all listed cuts which the ray reaches**, from the integer at one of them. -/
theorem lift_everywhere (hp : p.good) (c : ℝ) {i : ℕ} {k : ℤ} (hi : (x.1 i).time ≤ a.exitTime V) (hk : OnLift (x.1 i) a k) (n : ℕ)
    (hn : (a.addIndex (-k)).geometricTo (x.1 n).time) : SameLift p c (x.1 n) (a.addIndex (-k)) := by
  have hn' : a.geometricTo (x.1 n).time := by
    have := N26_1.geometricTo_addIndex hn k
    have h1 := N26_1Fin.addIndex_neg_cancel (e := a) (n := -k)
    rw [neg_neg] at h1
    rwa [h1] at this
  have hle := geo_le_exit h.ray.1 h.ray.2.1.1 hn'
  have ht := through h hV p hle
  have h2 : OnLift (x.1 n) (a.addIndex (-k)) (k + -k) :=
    onLift_congr (e := a.addIndex (-k)) (e' := a) (n := -k) (fun _ _ => rfl) rfl (same_turn h hV p hi hle hk)
  rw [add_neg_cancel] at h2
  obtain ⟨r1, r2, r3⟩ := reads h hV p hle
  refine sameLift_of (bankTurn hp) ht.good.1 hn ht.stub ⟨?_, r2, r3⟩ h2
  have h3 : (a.addIndex (-k)).v (x.1 n).time = a.v (x.1 n).time := by
    show (a.addIndex (-k)).w _ - a.X _ = a.w _ - a.X _
    rw [N26_1Fin.w_addIndex]
  rw [h3]
  exact r1

end

/-- **The turn on one fibre.** -/
theorem lift_fibre (hp : p.good) (h79 : N79_1) (hM : M.good) (hMm : M.matched p) {P : Measure (markedHistory M)} (F : Fib p M s P)
    (hU : ∀ᵐ x ∂P, (⋃ n, (x.1 n).region) = M.region \ {pt 0})
    (hG : ∀ i n, i < n → Given P (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i))) (hV : (0 : ℂ) ∈ points V)
    {a : markedHistory M → PlaneRay} (ha : AEMeasurable a P) (hax : ∀ᵐ x ∂P, RayAt V (x.1 0).time ((x.1 0).geometricRay) (a x)) (c : ℝ) :
    ∃ k : markedHistory M → ℤ, Measurable k ∧ RightLift p P c (fun x => (a x).addIndex (k x)) := by
  have := F.prob
  have hH : ∀ᵐ x ∂P, Hst V (a x) x := by
    filter_upwards [hax, F.good, F.nest, hU, listed_grown F hp h79 hG] with x h1 h2 h3 h4 h5
    exact ⟨h1, fun n => ⟨⟨(h2 n).1.1, (h2 n).1.2.1⟩, (h2 n).2.1⟩, fun n hn => (h3 0 n hn).1, h4, h5⟩
  -- a measurable version of the exit time
  set τ : markedHistory M → ℝ := fun x => (planeContinuous (ha.mk a x)).exitTime V with hτ
  have hτm : Measurable τ := (N22_1.measurable_exitTime_version V).comp ha.measurable_mk
  have hτa : ∀ᵐ x ∂P, τ x = (a x).exitTime V := by
    filter_upwards [ha.ae_eq_mk, hax] with x h1 h2
    show (planeContinuous (ha.mk a x)).exitTime V = _
    rw [← h1, show planeContinuous (a x) = a x from ite_eq_left (rayAt_cont (p.seed c) h2)]
  have hE : ∀ n, MeasurableSet {x : markedHistory M | (x.1 n).time ≤ τ x} := fun n =>
    measurableSet_le (N80_5FinClk.measurable_time.comp (meas_cut n)) hτm
  have hturn : ∀ n, ∃ k : markedHistory M → ℤ, Measurable k ∧ ∀ᵐ x ∂P, x ∈ {x : markedHistory M | (x.1 n).time ≤ τ x} → OnLift (x.1 n) (a x) (k x) := fun n =>
    turn_meas (p := p) hM hMm (meas_cut n) ha (hE n).nullMeasurableSet (by
      filter_upwards [hH, hτa] with x h1 h2 h3
      exact through h1 hV p (h2 ▸ h3))
  choose k hkm hk using hturn
  -- the first listed cut before the exit
  let Q : markedHistory M → ℕ → Prop := fun x n => (x.1 n).time ≤ τ x ∨ ∀ m, ¬ (x.1 m).time ≤ τ x
  have hQ : ∀ x, ∃ n, Q x n := fun x => by
    by_cases h : ∃ n, (x.1 n).time ≤ τ x
    · exact h.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have hno : MeasurableSet {x : markedHistory M | ∀ m, ¬ (x.1 m).time ≤ τ x} := by
    have h1 : {x : markedHistory M | ∀ m, ¬ (x.1 m).time ≤ τ x} = ⋂ m, {x : markedHistory M | (x.1 m).time ≤ τ x}ᶜ := by ext x; simp
    rw [h1]; exact MeasurableSet.iInter fun m => (hE m).compl
  have hQm : ∀ n, MeasurableSet {x | Q x n} := fun n =>
    (hE n).union hno
  have hfm : Measurable fun x => Nat.find (hQ x) := measurable_find hQ hQm
  have hkk : Measurable fun x => k (Nat.find (hQ x)) x := by
    have h1 : Measurable fun q : ℕ × markedHistory M => k q.1 q.2 := measurable_from_prod_countable_right hkm
    exact h1.comp (hfm.prodMk measurable_id)
  refine ⟨fun x => -k (Nat.find (hQ x)) x, hkk.neg, ?_⟩
  filter_upwards [hH, hτa, ae_all_iff.2 hk] with x h1 h2 h3 n hn
  have h4 : (x.1 (Nat.find (hQ x))).time ≤ τ x := by
    rcases Nat.find_spec (hQ x) with h5 | h5
    · exact h5
    · obtain ⟨m, hm⟩ := times_low (fun n => ⟨(h1.good n).1.1, (h1.good n).2⟩) h1.nest h1.union (τ x)
      exact absurd hm (h5 m)
  exact lift_everywhere h1 hV hp c (h2 ▸ h4) (h3 _ h4) n hn

/-- **The piece `LiftChoice`** for a tail coupled entrance law, from node 79.1. -/
theorem liftChoice (p : PairParameters) (hp : p.good) (h79 : N79_1) : LiftChoice p (TailCoupled p) := by
  intro M hM hMm s μ hsel R hR ζ _ L _ hRL hfib hT
  filter_upwards [N80_5FinClk.fibres hMm hsel hR L hRL hfib hT, hfib] with c hc hf
  intro _ V a hV ha hax
  exact lift_fibre hp h79 hM hMm hc.1 hc.2 hf.2.2.2 hV.1 ha hax c

end IGBlueprint.Lib.N80_5FinLch
