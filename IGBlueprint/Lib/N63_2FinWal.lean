import IGBlueprint.Lib.N63_2FinPrj
import IGBlueprint.Lib.N29_11FinLog
import IGBlueprint.Lib.N34_5FinSamWal
import IGBlueprint.Lib.N34_5FinPrjGeo

/-!
# Node 63.2: the walls of a clean pocket are shores

`Wall d l T e`: the clock of the wall on the side `e` in the coordinates of the lens, with the calibration. `exists_wall`: a clean pocket
has both walls. `wallStep`: seen from the outer chart each wall is a shore, for every secant lift which reads the native field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_2Fin
open IGBlueprint IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_ray mem_clH)
open IGBlueprint.Lib.N27_3Fin (pairLift_mono)

variable {d : Host} {l : Lens} {e s : Side} {x r : ℝ}

/-- The log line of the wall on the side `e` of the pocket. -/
def sheet (d : Host) (e : Side) : Passage :=
  sheets (.flow d.k 0 0) (e.select (-π / 2) (π / 2)) ((d.b.ray d.i .right).companion (d.b.ray d.i e)) 0

theorem companion_eq (h : Regular d) (e : Side) : ∃ (E : PlaneRay) (n : ℤ), N28_4Fin.Nice E ∧
    (d.b.ray d.i .right).companion (d.b.ray d.i e) = (E.addIndex n).sequence := by
  obtain ⟨E, n, hE, he⟩ := h d.i e
  refine ⟨E, n + (d.b.ray d.i .right).groundIndex, hE, ?_⟩
  show Ray.addIndex _ _ = _
  rw [he, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]

theorem sheet_line (h : Regular d) (e : Side) : N29_1.ProperLine (sheet d e).pos ∧ (sheet d e).I = univ := by
  obtain ⟨E, n, hE, he⟩ := companion_eq h e
  unfold sheet
  rw [he]
  refine ⟨by rw [N34_5Fin.sheet_pos hE]; exact N29_11Fin.properLine hE _, ?_⟩
  have h1 : (Passage.fromRay ⊤ 0 (E.addIndex n).sequence (.flow d.k 0 0) (e.select (-π / 2) (π / 2)) 0).I = univ := hE.dom
  unfold Passage.fromRay at h1
  rw [N25_1Fin.around_top rfl] at h1
  exact h1

/-- The wall passage is the projection of the sheet. -/
theorem wall_read (d : Host) (e : Side) :
    (∀ t, (d.passage d.i e).pos t = Complex.exp ((sheet d e).pos t) + d.z) ∧
      ∀ s t, (d.passage d.i e).arg s t = (sheet d e).arg s t + expTurn ((sheet d e).pos s) ((sheet d e).pos t) := by
  have h : around ⊤ d.z = ⊤ := N25_1Fin.around_top rfl _
  constructor
  · intro t
    show Complex.exp ((Passage.logLine (around ⊤ d.z) _ _ _ 0).pos t) + d.z = _
    rw [h]; rfl
  · intro s t
    show (Passage.logLine (around ⊤ d.z) _ _ _ 0).arg s t +
      expTurn ((Passage.logLine (around ⊤ d.z) _ _ _ 0).pos s) ((Passage.logLine (around ⊤ d.z) _ _ _ 0).pos t) = _
    rw [h]; rfl

/-- The clock of the wall on the side `e`. -/
structure Wall (d : Host) (l : Lens) (T : ℝ → ℝ) (e : Side) : Prop where
  cont : ContinuousOn T e.opp.ray
  mono : StrictMonoOn (fun y => e.opp.sign * T y) e.opp.ray
  mem : ∀ y ∈ e.opp.ray, l.liftMap (y : ℝ) = (sheet d e).pos (T y)
  arg : ∀ y ∈ e.opp.ray, ∀ y' ∈ e.opp.ray, T y < T y' → (sheet d e).arg (T y) (T y') = l.turn (y : ℝ) (y' : ℝ) + e.opp.select π 0

theorem exists_wall (hR : Regular d) (hc : d.clean) : LiftOK d.C ∧ ∀ e, ∃ T, Wall d d.C T e := by
  obtain ⟨-, ⟨hinc, hcal⟩, -⟩ := hc
  have hinc : d.C.incident (sheet d .left) (sheet d .right) := hinc
  have hcal : d.C.calibrated (sheet d .left) (sheet d .right) := hcal
  obtain ⟨h1, τ, σ, hW⟩ := N29_7Fin.exists_walls (sheet_line hR .left).1 (sheet_line hR .right).1 hinc.1 hinc.2.2
  have hI := fun e t => ((sheet_line hR e).2 ▸ mem_univ t : t ∈ (sheet d e).I)
  have r1 : Side.right.ray = Ioi 0 := ext fun x => mem_ray.1
  have r2 : Side.left.ray = Iio 0 := ext fun x => mem_ray.2
  refine ⟨h1, fun e => ?_⟩
  cases e
  · have m1 : ∀ y ∈ Side.right.ray, d.C.liftMap (y : ℝ) = (sheet d .left).pos (τ y) := fun y hy => hW.right y (mem_ray.1.1 hy)
    refine ⟨τ, by simpa only [Side.opp, r1] using hW.rc, ?_, m1, fun y hy y' hy' h =>
      hcal.1 _ (hI _ _) _ (hI _ _) h y hy y' hy' (m1 y hy) (m1 y' hy')⟩
    simp only [Side.opp, Side.sign, one_mul, r1]
    exact hW.rm
  · have m1 : ∀ y ∈ Side.left.ray, d.C.liftMap (y : ℝ) = (sheet d .right).pos (σ y) := fun y hy => hW.left y (mem_ray.2.1 hy)
    refine ⟨σ, by simpa only [Side.opp, r2] using hW.lc, ?_, m1, fun y hy y' hy' h =>
      hcal.2 _ (hI _ _) _ (hI _ _) h y hy y' hy' (m1 y hy) (m1 y' hy')⟩
    simp only [Side.opp, Side.sign, r2]
    intro y hy y' hy' h
    have := hW.la hy hy' h
    simp only; linarith

/-- **The outer chart at a finite point.** -/
theorem outC_pt (hl : LiftOK d.C) {w : ℂ} (hw : w ∈ closure H) (h0 : w ≠ 0) :
    d.outC (pt w) = pt (Complex.exp (d.C.liftMap (-w⁻¹)) + d.z) := by
  show translate d.z (expPacked (d.C.chart (exchange (pt w)))) = _
  rw [N6_3.exchange_pt h0, hl.chart _ (inv_closed hw h0), N34_5FinPrj.expPacked_pk]
  rfl

theorem outC_coord (hl : LiftOK d.C) {w : ℂ} (hw : w ∈ closure H) (h0 : w ≠ 0) :
    localCoord d.outC w = Complex.exp (d.C.liftMap (-w⁻¹)) + d.z := congrArg value (outC_pt hl hw h0)

theorem project_inj (hc : d.clean) : InjOn d.C.project H := fun p hp q hq h => by
  obtain ⟨-, ⟨hinc, -⟩, -, hi, -⟩ := hc
  have h1 := N34_5FinPrj.chartAt_pt hinc.1 d.z hp
  have h2 := N34_5FinPrj.chartAt_pt hinc.1 d.z hq
  have m := fun {p : ℂ} (hp : p ∈ H) => (subset_closure (mem_image_of_mem pt hp) : pt p ∈ closure half)
  exact OnePoint.coe_injective (hi (m hp) (m hq) (h1.trans ((congrArg (fun u => pt (u + d.z)) h).trans h2.symm)))

theorem pairLift_congr {K : Set ℂ} {F G : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift K F L) (hFG : EqOn F G K) : PairLift K G L :=
  ⟨h.1, fun z hz w hw hzw => by rw [← hFG hz, ← hFG hw]; exact h.2 z hz w hw hzw⟩

/-- Near a point of a ray, in the coordinates of the lens. -/
theorem ray_near (hx : x ∈ e.ray) (hr : r ≤ |x|) {h : ℝ} (hh : h ∈ Ioo (-r) r) :
    x + h ∈ e.ray ∧ -(x + h)⁻¹ ∈ e.opp.ray := by
  cases e
  · have h1 : x < 0 := mem_ray.2.1 hx
    rw [abs_of_neg h1] at hr
    have h2 : x + h < 0 := by linarith [hh.2]
    exact ⟨mem_ray.2.2 h2, mem_ray.1.2 (by have := inv_lt_zero.2 h2; linarith)⟩
  · have h1 : 0 < x := mem_ray.1.1 hx
    rw [abs_of_pos h1] at hr
    have h2 : 0 < x + h := by linarith [hh.1]
    exact ⟨mem_ray.1.2 h2, mem_ray.2.2 (by have := inv_pos.2 h2; linarith)⟩

theorem inv_lt {p q : ℝ} (hp : p ∈ e.ray) (hq : q ∈ e.ray) (h : p < q) : -p⁻¹ < -q⁻¹ := by
  cases e
  · have h1 : q < 0 := mem_ray.2.1 hq
    exact neg_lt_neg ((inv_lt_inv_of_neg h1 (h.trans h1)).2 h)
  · have h1 : 0 < p := mem_ray.1.1 hp
    exact neg_lt_neg ((inv_lt_inv₀ (h1.trans h) h1).2 h)

theorem arg_ray (hx : x ∈ e.ray) : ((x : ℝ) : ℂ).arg = e.select π 0 := by
  cases e
  · rw [Complex.arg_ofReal_of_neg (mem_ray.2.1 hx)]; simp [Side.select]
  · rw [Complex.arg_ofReal_of_nonneg (mem_ray.1.1 hx).le]; simp [Side.select]

/-- **The walls of a clean pocket are shores.** -/
theorem wallStep : WallStep := by
  intro d hK hR hc s L α hL hα hdg hnat e x hx
  have hk : flowing d.k := N36_2Fin.flw hK.1
  obtain ⟨hl, hW⟩ := exists_wall hR hc
  obtain ⟨T, hT⟩ := hW e
  have hv : d.C.valid := hc.2.1.1.1
  have hx0 : x ≠ 0 := fun h => by rw [h] at hx; exact lt_irrefl _ ((mul_zero e.sign) ▸ (show 0 < e.sign * 0 from hx))
  -- the diagonal
  have hαe : ∀ w ∈ H, α w = lensTerm d.C w + (s.opp.θ - s.θ) := fun w hw => by
    have h1 := native_lift hk hv (project_inj hc) d.z (d.b.actual d.k d.i) (F := localCoord d.outC) (α := α) (c₀ := s.opp.θ)
      (c₁ := s.θ + π - π) (fun w hw => outC_coord hl (subset_closure hw) (N29_7Fin.H_sub hw).2) hα.1 hnat w hw
    rw [h1]; ring
  -- the secant lift near the record
  obtain ⟨r, hr, hrx, hM⟩ := chart_lift hv hl.cont hx0 d.z
  have hne : ∀ {w : ℂ}, w ∈ near x r → w ≠ 0 := near_ne hrx
  have hM' : PairLift (near x r) (localCoord d.outC) (chartTurn d.C) :=
    pairLift_congr hM fun w hw => (outC_coord hl (near_closure hw) (hne hw)).symm
  have hLc := chart_const hv hr (pairLift_mono hL near_closure) hM' hdg hαe
  have hb : ∀ {z : ℂ}, z ∈ base r → (x : ℂ) + z ∈ near x r := fun {z} hz =>
    ⟨by have := hz.1; simpa using this, by rw [add_sub_cancel_left]; exact hz.2⟩
  have hcast : ∀ h : ℝ, -((x : ℂ) + (h : ℝ))⁻¹ = ((-(x + h)⁻¹ : ℝ) : ℂ) := fun h => by push_cast; rfl
  have hon : ∀ h ∈ Ioo (-r) r, (x : ℂ) + (h : ℝ) ∈ near x r := fun h hh => hb (real_mem_base hh)
  obtain ⟨p1, p2⟩ := wall_read d e
  refine ⟨r, fun h => T (-(x + h)⁻¹), hr, ?_, fun z hz => ?_, ?_, ?_, ?_, fun h hh => ?_, fun h hh h' hh' hlt => ?_⟩
  · have h1 : ContinuousOn (fun z : ℂ => Complex.exp (d.C.liftMap (-((x : ℂ) + z)⁻¹)) + d.z) (base r) := by
      refine (Complex.continuous_exp.comp_continuousOn (hl.cont.comp (f := fun z : ℂ => -((x : ℂ) + z)⁻¹) ?_ fun z hz =>
        inv_closed (near_closure (hb hz)) (hne (hb hz)))).add continuousOn_const
      exact ((continuousOn_const.add continuousOn_id).inv₀ fun z hz => hne (hb hz)).neg
    exact h1.congr fun z hz => outC_coord hl (near_closure (hb hz)) (hne (hb hz))
  · rw [outC_coord hl (near_closure (hb hz)) (hne (hb hz)), outC_pt hl (near_closure (hb hz)) (hne (hb hz))]
  · refine (passage_path hR d.i e).arc _ ?_
    obtain ⟨E, n, hE, he⟩ := companion_eq hR e
    show _ ∈ (Passage.ray ⊤ _ ((d.b.ray d.i .right).companion (d.b.ray d.i e)) _ _).I
    rw [he, show (Passage.ray ⊤ (d.b.label d.i) (E.addIndex n).sequence d.k e.opp.θ).I = univ from hE.dom]
    exact mem_univ _
  · refine hT.cont.comp (f := fun h : ℝ => -(x + h)⁻¹) ?_ fun h hh => (ray_near hx hrx hh).2
    refine ((continuousOn_const.add continuousOn_id).inv₀ fun h hh h0 => ?_).neg
    have h1 := (ray_near hx hrx hh).1
    have h0 : x + h = 0 := h0
    rw [h0] at h1
    exact lt_irrefl _ ((mul_zero e.sign) ▸ (show 0 < e.sign * 0 from h1))
  · intro h hh h' hh' hlt
    exact hT.mono (ray_near hx hrx hh).2 (ray_near hx hrx hh').2 (inv_lt (ray_near hx hrx hh).1 (ray_near hx hrx hh').1 (by linarith))
  · rw [outC_coord hl (near_closure (hon h hh)) (hne (hon h hh)), p1, hcast, hT.mem _ (ray_near hx hrx hh).2]
  · obtain ⟨m1, m2⟩ := ray_near hx hrx hh
    obtain ⟨m1', m2'⟩ := ray_near hx hrx hh'
    have hy := hT.mono m2 m2' (inv_lt m1 m1' (by linarith))
    have hpq : (x : ℂ) + (h : ℝ) ≠ (x : ℂ) + (h' : ℝ) := fun h0 => hlt.ne (by exact_mod_cast add_left_cancel h0)
    have a1 : ((x : ℂ) + (h : ℝ)).arg = e.select π 0 := by have := arg_ray m1; push_cast at this; exact this
    have a2 : ((x : ℂ) + (h' : ℝ)).arg = e.select π 0 := by have := arg_ray m1'; push_cast at this; exact this
    have e1 := hLc _ (hon h hh) _ (hon h' hh') hpq
    have e2 := hLc _ (hon h' hh') _ (hon h hh) hpq.symm
    have e3 := (hL.2 _ (near_closure (hon h hh)) _ (near_closure (hon h' hh')) hpq).2
    unfold chartTurn at e1 e2
    rw [hcast, hcast, a1, a2, hT.mem _ m2, hT.mem _ m2'] at e1 e2
    unfold wallTurn
    cases e
    · simp only [Side.opp, Side.sign, one_mul] at hy
      rw [min_eq_left hy.le, max_eq_right hy.le, p2, hT.arg _ m2 _ m2' hy, e1]
      cases s <;> simp only [Side.opp, Side.select, Side.sign, Side.θ, reduceCtorEq, ite_true, ite_false] <;> ring
    · simp only [Side.opp, Side.sign] at hy
      have hy : T (-(x + h')⁻¹) < T (-(x + h)⁻¹) := by linarith
      rw [min_eq_right hy.le, max_eq_left hy.le, p2, hT.arg _ m2' _ m2 hy, e3, e2]
      cases s <;> simp only [Side.opp, Side.select, Side.sign, Side.θ, reduceCtorEq, ite_true, ite_false] <;> ring

end IGBlueprint.Lib.N63_2Fin
