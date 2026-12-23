import IGBlueprint.Lib.N79_1FspSig
import IGBlueprint.Lib.N79_1FspShf
import IGBlueprint.Lib.N29_7FiniteCuts
import IGBlueprint.Lib.N26_1FinIndex

/-!
# Node 79.1, `PlaneStep`: the seen set and the values on the banks at one sample

`seen_eq`: a request shows the trace of the line. `bank_of`: the bank clause of 30.4 for one ray, whose integers are counted from the origin of the run, is the clause `BankOdd`
for the lift of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fsv
open IGBlueprint.Lib.N29_1 (TipProps)
open IGBlueprint.Lib.N22_1Fin (SamePast)
open IGBlueprint.Lib.N25_1Fin (Rg)

variable {q : Seed} {e : PlaneRay}

/-- The stopped ray shows the trace. -/
theorem seen_eq (he : TipProps e) {i : ℤ} (hR : Rg q ⊤ (e.addIndex i).sequence) (T : ℝ) :
    (Ray.front ⊤ 0 (e.addIndex i).sequence T).finiteTrace = e.trace T := by
  obtain ⟨m, hm⟩ := N29_1.exists_lt_exitTime he T
  rw [N37_2Fin.front_trace (k := m) hR (by rw [N29_1.endTime_sequence he]; exact hm.le)]
  have h : ((e.addIndex i).sequence m).η '' Iic T = e.η '' Iic T := image_congr fun s hs => by
    show e.η (min (e.exitTime (exhauster ⊤ m)) s) = e.η s
    rw [min_eq_right ((mem_Iic.1 hs).trans hm.le)]
  unfold PlaneRay.trace
  rw [h]

/-- The mean of a stopped lift. -/
theorem mean_turn (hq : 0 < q.q) (h : Ln q e) (a : ℚ) (n : ℤ) {z : ℂ} (hz : z ∉ e.trace a) :
    ((e.addIndex n).absolute a).mean q a z = e.mean q a z + n * q.r := by
  have h0 : z ≠ 0 := fun h => hz (h ▸ mem_insert 0 _)
  rw [← (SamePast.absolute (e.addIndex n) a).mean h.tip.zero le_rfl q h0]
  exact N26_1Fin.mean_addIndex e n q hq (h.banks a) hz

theorem fresh_turn (h : Ln q e) (a : ℚ) (n : ℤ) : ((e.addIndex n).absolute a).freshTip a := by
  have e1 : ∀ s : ℝ, s ≤ a → ((e.addIndex n).absolute a).η s = e.η s := fun s hs => by
    show e.η (min (a : ℝ) s) = e.η s
    rw [min_eq_right hs]
  refine ⟨by rw [e1 _ le_rfl]; exact (h.fresh a).1, ?_⟩
  rw [e1 _ le_rfl]
  rintro ⟨s, hs, hse⟩
  rw [e1 s (mem_Iio.1 hs).le] at hse
  exact (h.fresh a).2 ⟨s, hs, hse⟩

theorem trace_turn (a : ℝ) (n : ℤ) : ((e.addIndex n).absolute a).trace a = e.trace a := ((SamePast.absolute (e.addIndex n) a).trace le_rfl).symm

/-- **The bank clause of one ray.** `o`: the origin, `θ`: the height of the angle. -/
theorem bank_of (hq : 0 < q.q) (h : Ln q e) {i o : ℤ} {a : ℚ} {θ κ c : ℝ} {V : Set ℂ} {M N : PlaneField} (hV : V ⊆ (e.trace a)ᶜ)
    (hN : ∀ z ∈ V, hvalue N z = hvalue M z + κ) (hc : κ + c = o * q.r + θ)
    (hp : let e' := (Ray.atClock ⊤ (e.addIndex i).sequence a).addIndex (-o)
      Ray.live ⊤ (e.addIndex i).sequence a → e'.freshTip a →
      ∀ f : ℂ → ℂ, ∀ R : ℝ, 0 < R → ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) → DifferentiableOn ℂ f (halfDisk R) →
        MapsTo f (halfDisk R) V → (∀ y ∈ Ioo (-R) R, f y - 0 ∈ e'.trace a) →
        ∀ u ∈ Ioo 0 R, oddAcross u fun w => hvalue M (f w) - (e'.mean q a (f w - 0) - θ)) :
    BankOdd V N (e.addIndex i) q a c := by
  intro f R hR hfc hfi hfd hfm hfy u hu
  have he : (Ray.atClock ⊤ (e.addIndex i).sequence a).addIndex (-o) = (e.addIndex (i + -o)).absolute a := by
    rw [N29_7.Cuts.atClock_sequence h.tip, ← add_add]; rfl
  simp only [he] at hp
  obtain ⟨g, g1, g2, g3⟩ := hp (N29_1.live_sequence h.tip i a) (fresh_turn h a _) f R hR hfc hfi hfd hfm
    (fun y hy => by rw [sub_zero, trace_turn]; exact hfy y hy) u hu
  refine ⟨g, g1, fun w hw => ?_, g3⟩
  have hwV : f w ∈ V := hfm ⟨hw.1, Metric.ball_subset_ball hu.2.le hw.2⟩
  have hz := hV hwV
  rw [g2 hw]
  show hvalue M (f w) - (((e.addIndex (i + -o)).absolute a).mean q a (f w - 0) - θ) = hvalue N (f w) - ((e.addIndex i).mean q a (f w) - c)
  rw [sub_zero, mean_turn hq h a _ hz, N26_1Fin.mean_addIndex e i q hq (h.banks a) hz, hN _ hwV]
  push_cast
  linarith

end IGBlueprint.Lib.N79_1Fsp
