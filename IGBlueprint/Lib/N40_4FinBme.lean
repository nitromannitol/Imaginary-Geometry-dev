import IGBlueprint.Lib.N40_4FinHit
import IGBlueprint.Lib.N40_2RepExit

/-!
# Node 40.4: the data at the entry are a Borel function of the field

`entry_read`: for each point `w` there is a Borel function which gives, for almost every field, the time at which the line of the
switched ray is at `w`, the index and the observed run at this time. `before_meas`: so `beforeGap` is measurable, given the walls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N40_3Fin (Repaired40_3)
open IGBlueprint.Lib.N22_1Fin (Good)

variable {p : Seed} {K : ℝ} {u : StrictPlan}

/-- The observed run does not see the index. -/
theorem turned_observed (m : ℤ) (c : HeldRay) (s : ℝ) : (turned m c).observedTo s = c.observedTo s := by
  have hi : (turned m c).e.index s = c.e.index s + m := N26_1Fin.index_addIndex ..
  have e1 (x : ℝ) : x + -(2 * π * m) + ((c.e.index s + m : ℤ) : ℝ) * fullTurn = x + (c.e.index s : ℝ) * fullTurn := by
    unfold fullTurn; push_cast; ring
  unfold HeldRay.observedTo
  refine Prod.ext (noLift_addIndex _ _ _) (Prod.ext rfl (funext fun r => ?_))
  simp only [hi]
  show ((tw _ _).w + _, (tw _ _).data.map _) = _
  refine Prod.ext (e1 _) ?_
  simp only [tw, List.map_map]
  congr 1
  funext x
  exact Prod.ext (e1 _) rfl

/-- The index of the section. -/
def secIdx (p : Seed) (h : PlaneField) : ℤ := ⌊h (unitTest ⊤) / p.r⌋

theorem measurable_secIdx (p : Seed) : Measurable (secIdx p) :=
  Int.measurable_floor.comp ((LQGMetric.measurable_distOn_apply _).div_const _)

theorem secIdx_shift (hr : 0 < p.r) (x : WPField p.r) (m : ℤ) : secIdx p (shift x.rep (m * p.r)) = m := by
  have h1 := (N25_2Pin.rep_spec (show (points (⊤ : Window)).Nonempty from ⟨0, trivial⟩) hr x).2 hr.ne'
  rw [abs_of_pos hr] at h1
  unfold secIdx
  rw [N25_2Pin.shift_apply, N21_2.mass_unitTest, mul_one, add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast,
    Int.floor_eq_zero_iff.2 ⟨div_nonneg h1.1 hr.le, (div_lt_one hr).2 h1.2⟩, zero_add]

theorem index_round (e : PlaneRay) (t : ℝ) : e.index t = round ((e.U t - fracTurn (e.U t)) / fullTurn) := by
  have h : fullTurn ≠ 0 := by unfold fullTurn; positivity
  rw [← index_mul, mul_div_cancel_right₀ _ h, round_intCast]

/-- **The data at a point of the line are a Borel function of the field.** -/
theorem entry_read (h403 : Repaired40_3) (hp : p.sector K) (hu : u.valid) :
    ∃ G : ℂ → PlaneField → ℝ × ℤ × PlaneRay × Instructions × (ℝ → WL), (∀ w, Measurable (G w)) ∧
      ∀ᵐ x ∂wpField p.r, ∀ w s, (line u p (sectorField p x)).pos s = w →
        (s, (run u p (sectorField p x)).e.index s, (run u p (sectorField p x)).observedTo s) = G w (sectorField p x) := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  have hF := choice_jointDisk (p := p) hp.2.2.1.1
  obtain ⟨E, A, M, hE, hA, hM, h0⟩ := run_read hp hF hu
  obtain ⟨f, hf, hg, hfe⟩ := exists_goodray (P := wpField p.r) (r := fun x => (run u p x.rep).e) hE (by
    filter_upwards [h0, run_good hp hF hu] with x h1 ⟨_, S, j, θ, y, hs, hy⟩
    exact ⟨h1.1, hy.good hs⟩)
  let R : PlaneField → WPField p.r := reduceField p.r
  have hR : Measurable R := N22_1Fin.measurable_reduceField p.r
  let e : PlaneField → PlaneRay := fun h => (f (R h)).addIndex (secIdx p h)
  have he : Measurable e := meas_index (y := fun (m : ℤ) h => (f (R h)).addIndex m) (measurable_secIdx p) fun m =>
    (PlaneTurn.measurable_planeRay_addIndex m).comp (hf.comp hR)
  have heg : ∀ h, e h ∈ Good := fun h => ⟨(hg (R h)).1.add continuous_const, (hg (R h)).2.1, (hg (R h)).2.2⟩
  choose τ hτ hτs using fun w => exists_time (g := fun h (q : ℚ) => tl q (e h)) (fun q => (measurable_tl q).comp he) w
  have hUe (w : ℂ) : Measurable fun h => (e h).U (τ w h) :=
    meas_at (h := fun t h => (e h).U t) (fun h => (heg h).1) (fun t => (N22_1Fin.measurable_rayU t).comp he) (hτ w)
  have hU (w : ℂ) : Measurable fun h => (f (R h)).U (τ w h) :=
    meas_at (h := fun t h => (f (R h)).U t) (fun h => (hg _).1) (fun t => (N22_1Fin.measurable_rayU t).comp (hf.comp hR)) (hτ w)
  refine ⟨fun w h => (τ w h, round (((e h).U (τ w h) - fracTurn ((e h).U (τ w h))) / fullTurn), (f (R h)).noLift (τ w h),
    (A (R h)).filter (fun i => decide (i.2 ≤ τ w h)), fun t =>
      N40_2Rep.sh ((f (R h)).U (τ w h) - fracTurn ((f (R h)).U (τ w h))) (M (R h, min t (τ w h)))), fun w => ?_, ?_⟩
  · refine (hτ w).prodMk (Measurable.prodMk ?_ ((measurable_noLift (hf.comp hR) (fun h => hg _) (hτ w)).prodMk
      ((measurable_flt (hA.comp hR) (hτ w)).prodMk (Measurable.of_eval fun t => ?_))))
    · have h1 := ((hUe w).sub (N21_2Fin.measurable_fracTurn.comp (hUe w))).div_const fullTurn
      have h2 : ∀ x : ℝ, round x = ⌊x + 1/2⌋ := fun x => round_eq x
      simp only [h2]
      exact Int.measurable_floor.comp (h1.add_const _)
    · exact N40_2Rep.measurable_sh.comp (((hU w).sub (N21_2Fin.measurable_fracTurn.comp (hU w))).prodMk
        (hM.comp (hR.prodMk (measurable_const.min (hτ w)))))
  · filter_upwards [h0, hfe, shiftStep K p u hp hu, btw_ae h403 hp hu] with x ⟨_, h2, h3⟩ h4 h5 B w s hs
    obtain ⟨m, hm⟩ := sector_shift p x
    have hRx : R (sectorField p x) = x := by 
      have h' : reduceField p.r x.rep = reduceField p.r (shift x.rep (m * p.r)) := Quot.sound ⟨m, rfl⟩
      rw [hm]; exact h'.symm.trans (N21_2.reduce_rep hr x)
    have hrun : run u p (sectorField p x) = turned m (run u p x.rep) := by rw [hm, h5 m]
    have hex : e (sectorField p x) = (run u p (sectorField p x)).e := by
      show (f (R (sectorField p x))).addIndex (secIdx p (sectorField p x)) = _
      rw [hRx, hrun, hm, secIdx_shift hr, ← h4]; rfl
    have ht : τ w (sectorField p x) = s := hτs w _ _ B.hb (fun q => by
      show tl q (e (sectorField p x)) = _
      rw [hex, B.pos]
      exact (Classical.choose_spec (N29_2.exists_measurable_tipLog_at q)).2 _ B.gen (B.ne q)) s hs
    simp only [ht, hex, hRx, ← index_round]
    rw [hrun, turned_observed]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show ((run u p x.rep).e.noLift _, (run u p x.rep).stages.filter _, fun t =>
      N40_2Rep.sh ((run u p x.rep).e.index s * fullTurn) ((run u p x.rep).marks (min t s))) = _
    have h2' : (run u p x.rep).stages = A x := h2
    have h3' : ∀ t, (run u p x.rep).marks t = M (x, t) := h3
    simp only [index_mul, h2', h3']
    rw [h4]

/-- **The data at the entry are measurable, given the walls.** -/
theorem before_meas (h403 : Repaired40_3) (hp : p.sector K) (hu : u.valid) {J : Walls → Measure PlaneField}
    (hJ : Given (wpField p.r) (walls p) (sectorField p) J) :
    ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ l : Lens, l.occupied p d → AEMeasurable (beforeGap u p l) (J d) := by
  have := prob_wp hp
  obtain ⟨G, hG, h1⟩ := entry_read h403 hp hu
  have hW := std_walls hp hJ.1
  have hP : N22_1Fin.StdAe (wpField p.r) := stdAe_wp (N21_3Fin.r_pos hp.2.2.1)
  have t1 := trans_ae hJ hP hW (q := fun d h => Btw u p d h) (btw_ae h403 hp hu)
  have t2 := trans_ae hJ hP hW (q := fun _ h => ∀ w s, (line u p h).pos s = w →
        (s, (run u p h).e.index s, (run u p h).observedTo s) = G w h) h1
  obtain ⟨L, hL, he, -⟩ := exists_cl hJ
  filter_upwards [t1, t2, he] with d a1 a2 a4 l hl
  have : IsProbabilityMeasure (J d) := a4 ▸ hL.isProbabilityMeasure d
  by_cases hne : l.entry = pt (-1)
  · have : beforeGap u p l = fun _ => none := funext fun h => by unfold beforeGap; rw [ite_eq_left hne]
    rw [this]; exact aemeasurable_const
  · obtain ⟨h₀, B₀⟩ := a1.exists
    obtain ⟨s₀, hs₀, -⟩ := B₀.hit hl hne
    set w := (line u p h₀).pos s₀
    refine ⟨fun h => some (G w h), N30_2Rec.measurable_some'.comp (hG w), ?_⟩
    filter_upwards [a1, a2] with h B b
    obtain ⟨s, hs, -⟩ := B.hit hl hne
    have h2 : (line u p h).pos s = w := N29_5Fin.pk_injective (OnePoint.coe_injective (hs.trans hs₀.symm))
    rw [← b w s h2]
    unfold beforeGap
    rw [ite_eq_right hne, B.time hs]

end IGBlueprint.Lib.N40_4Fin
