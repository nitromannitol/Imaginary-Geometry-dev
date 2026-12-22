import IGBlueprint.Lib.N25_1FinDisc
import IGBlueprint.Lib.N25_1FinReplay
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N30_2FinDefs

/-!
# Node 30.2, step F: the stub of a ray, read from a stored entry

For a sequence `g` of stopped rays and a small window `W`: `tm W g` the exit time of `W`, `ix W g` the integer at this time and
`rep a W g` the geometric record of the request which cuts the ray at this time (`record_stub`). All are measurable functions of
`g`. A stored entry `v` of a cut at a later time `s` has the same exit time and the same record (`transfer`), and the integers
differ by the integer of the cut. `tm_small`: the exit times of small balls tend to `-∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N30_2FinF

open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas
open N27_3K2 (absR absR_eq meas_absR GoodR meas_ite meas_at)

variable {n : ℕ} {p : Seed} {V W : Window} {g : Ray}

/-! ### Measurable readings -/

/-- The exit time of `W` of the first term. -/
def tm (W : Window) (g : Ray) : ℝ := onGood (fun e => e.exitTime W) (g 0)

/-- The integer at the exit time. -/
def ix (W : Window) (g : Ray) : ℤ := idxv (evalU (g 0, tm W g))

/-- The ray cut at the exit time, with integer zero there. -/
def cutAt (W : Window) (g : Ray) : Ray := Ray.addIndex (fun m => absR (tm W g, g m)) (-ix W g)

/-- The geometric record of the stub. -/
def rep (a : Fin n) (W : Window) (g : Ray) : Reports n := [(a, .cut (tm W g), false, cutAt W g)]

/-- The point at the time of a record. -/
def etaAt (r : ℝ × PlaneRay) : ℂ := open scoped Classical in if r ∈ GoodR then r.2.η r.1 else 0

theorem meas_etaAt : Measurable etaAt :=
  meas_ite 0 (meas_at (u := fun e => e.η) (fun _ he => he.2.1) N22_1Fin.measurable_rayη
    (τ := fun r => r.1.1) (measurable_fst.comp measurable_subtype_coe))

theorem meas_tm (W : Window) : Measurable (tm W) :=
  (measurable_onGood (N22_1Fin.measurable_exitTime W)).comp (measurable_pi_apply 0)

theorem meas_ix (W : Window) : Measurable (ix W) :=
  measurable_idxv.comp (measurable_evalU.comp ((measurable_pi_apply 0).prodMk (meas_tm W)))

theorem meas_cutAt (W : Window) : Measurable (cutAt W) := by
  refine measurable_rayAddIndex.comp (Measurable.prodMk (measurable_pi_iff.2 fun m => ?_) (meas_ix W).neg)
  exact meas_absR.comp ((meas_tm W).prodMk (measurable_pi_apply m))

theorem meas_rep (a : Fin n) (W : Window) : Measurable (rep a W) :=
  measurable_append (f := fun _ => []) measurable_const (measurable_const.prodMk
    ((measurable_cutOf.comp (meas_tm W)).prodMk (measurable_const.prodMk (meas_cutAt W))))

/-! ### Regular rays -/

theorem reg_of (h : Rg p V g) : Reg V g := ⟨⟨(h.adm 0).continuous_U, (h.adm 0).continuous_η⟩, (h.adm 0).fixed⟩

theorem tm_eq (h : Rg p V g) : tm W g = (g 0).exitTime W := onGood_eq (h.adm 0).good

theorem ix_eq (h : Rg p V g) : ix W g = idxv ((g 0).U (tm W g)) := by
  unfold ix evalU; rw [ite_eq_left (reg_of h).1]

theorem cutAt_eq (h : Rg p V g) : cutAt W g = Ray.addIndex (fun m => (g m).absolute (tm W g)) (-ix W g) := by
  unfold cutAt
  congr 1
  funext m
  exact absR_eq (r := (tm W g, g m)) (h.adm m).good

/-- The integer of the request which cuts at the exit time. -/
theorem index_stub {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {a : Fin n} (h : Rg p (around U (z a)) (γ a)) :
    (N30_2Fin.oneCut a none W 0 γ 0).index U z γ = ix W (γ a) := by
  rw [request_index (t := (γ a 0).exitTime W) rfl (reg_of h)]
  unfold ix; rw [tm_eq h]; rfl

/-- **The record of the stub.** -/
theorem record_stub {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {a : Fin n} (h : Rg p (around U (z a)) (γ a)) :
    Schedule.record U z γ (N30_2Fin.oneCut a none W 0 γ) .geometric = rep a W (γ a) := by
  rw [record_eq]
  have h1 : (List.ofFn fun i => rep1 U z γ .geometric (Request.origin U z γ (List.ofFn (N30_2Fin.oneCut a none W 0 γ)))
      (N30_2Fin.oneCut a none W 0 γ i)) = [rep1 U z γ .geometric (Request.origin U z γ
        (List.ofFn (N30_2Fin.oneCut a none W 0 γ))) (N30_2Fin.oneCut a none W 0 γ 0)] := by
    rw [List.ofFn_succ, List.ofFn_zero]
  rw [h1]
  unfold rep rep1
  rw [cutAt_eq h, ← index_stub (U := U) h, tm_eq h]
  rfl

/-! ### Stored entries -/

section

variable (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : points W ⊆ points (exhauster V 0)) (s : ℝ) (j : ℤ)
include h h0 hW

theorem leaves0 : Leaves W (g 0) := (h.adm 0).leaves_sub h0 hW

/-- **A cut after the exit of `W` stores the stub.** -/
theorem transfer (hs : tm W g < s) : tm W (Ray.addIndex (fun m => (g m).absolute s) j) = tm W g ∧
    cutAt W (Ray.addIndex (fun m => (g m).absolute s) j) = cutAt W g ∧
    ix W (Ray.addIndex (fun m => (g m).absolute s) j) = ix W g + j ∧
    etaAt (tm W g, Ray.addIndex (fun m => (g m).absolute s) j 0) ∉ points W := by
  have hgood : ∀ m, ((g m).absolute s).addIndex j ∈ Good := fun m => by
    have h1 := good_absolute (h.adm m).good s
    exact ⟨h1.1.add continuous_const, h1.2.1, h1.2.2⟩
  have hl := leaves0 h h0 hW
  have ht := tm_eq (W := W) h
  have h1 : tm W (Ray.addIndex (fun m => (g m).absolute s) j) = tm W g := by
    rw [ht]
    refine (onGood_eq (hgood 0)).trans ?_
    show ((g 0).absolute s).exitTime W = _
    exact exitTime_congr (SamePast.absolute (g 0) s) hl (by rw [← ht]; exact hs.le)
  have hU : (((g 0).absolute s).addIndex j).U (tm W g) = (g 0).U (tm W g) + j * fullTurn := by
    show (g 0).U (min s (tm W g)) + _ = _
    rw [min_eq_right hs.le]
  have h2 : ix W (Ray.addIndex (fun m => (g m).absolute s) j) = ix W g + j := by
    rw [ix_eq h, ← idxv_add_int, ← hU]
    unfold ix evalU
    rw [h1, ite_eq_left (show Cont (Ray.addIndex (fun m => (g m).absolute s) j 0, tm W g).1 from ⟨(hgood 0).1, (hgood 0).2.1⟩)]
    rfl
  refine ⟨h1, ?_, h2, ?_⟩
  · rw [cutAt_eq h]
    unfold cutAt
    rw [h1, h2]
    funext m
    have h3 : absR (tm W g, Ray.addIndex (fun m => (g m).absolute s) j m) =
        (((g m).absolute s).addIndex j).absolute (tm W g) := absR_eq (r := (tm W g, _)) (hgood m)
    show (absR (tm W g, Ray.addIndex (fun m => (g m).absolute s) j m)).addIndex _ = ((g m).absolute (tm W g)).addIndex _
    rw [h3]
    have h4 := N22_1Fin.absolute_absolute (g m) hs.le
    have h5 : (((g m).absolute s).addIndex j).absolute (tm W g) = (((g m).absolute s).absolute (tm W g)).addIndex j := rfl
    rw [h5, h4]
    unfold PlaneRay.addIndex
    congr 1
    funext u
    push_cast
    ring
  · unfold etaAt
    rw [ite_eq_left (show (tm W g, Ray.addIndex (fun m => (g m).absolute s) j 0) ∈ GoodR from hgood 0)]
    show (g 0).η (min s (tm W g)) ∉ _
    rw [min_eq_right hs.le, ht]
    exact hl.1

omit hW in
/-- The stored entry shows whether the cut is after the exit. -/
theorem lt_of_entry (h1 : tm W (Ray.addIndex (fun m => (g m).absolute s) j) < s)
    (h2 : etaAt (tm W (Ray.addIndex (fun m => (g m).absolute s) j), Ray.addIndex (fun m => (g m).absolute s) j 0) ∉
      points W) : tm W g < s := by
  have hgood : ((g 0).absolute s).addIndex j ∈ Good := by
    have h1 := good_absolute (h.adm 0).good s
    exact ⟨h1.1.add continuous_const, h1.2.1, h1.2.2⟩
  set t := tm W (Ray.addIndex (fun m => (g m).absolute s) j) with ht
  unfold etaAt at h2
  rw [ite_eq_left (show (t, Ray.addIndex (fun m => (g m).absolute s) j 0) ∈ GoodR from hgood)] at h2
  have h3 : (g 0).η (min s t) ∉ points W := h2
  rw [min_eq_right h1.le] at h3
  rw [tm_eq h]
  exact (exitTime_le h0 (h.adm 0).tendsto h3).trans_lt h1

end

/-- **The exit times of small windows tend to `-∞`.** -/
theorem tm_small (h : Rg p V g) {Wk : ℕ → Window} {ρ : ℝ} (hW : ∀ k, points (Wk k) = ball 0 (ρ / (k + 1)))
    (hρ : 0 < ρ) (s : ℝ) : ∀ᶠ k in atTop, tm (Wk k) g < s := by
  have ha := h.adm 0
  set S := min (s - 1) ((g 0).exitTime (exhauster V 0)) with hS
  have hK := N24_3Fin.hull_trace ha.2.1.1 (min_le_right (s - 1) _ : S ≤ _)
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (g 0).trace S, w ≠ 0 := by
    obtain ⟨w, hw, h1⟩ := hK.nontriv.exists_ne 0
    exact ⟨w, hw, h1⟩
  rcases hw with rfl | ⟨u, hu, rfl⟩
  · exact absurd rfl hw0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (ρ / ‖(g 0).η u‖)] with k hk
  have hn : 0 < ‖(g 0).η u‖ := norm_pos_iff.2 hw0
  have h1 : (g 0).η u ∉ points (Wk k) := by
    rw [hW, mem_ball_zero_iff, not_lt, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hn] at hk
    nlinarith
  have h2 : (0 : ℂ) ∈ points (Wk k) := by rw [hW]; exact mem_ball_self (by positivity)
  rw [tm_eq h]
  have h3 : u ≤ s - 1 := (mem_Iic.1 hu).trans (min_le_left _ _)
  exact (exitTime_le h2 ha.tendsto h1).trans_lt (by linarith)

end IGBlueprint.Lib.N30_2FinF
