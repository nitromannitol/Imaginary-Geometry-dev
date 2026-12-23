import IGBlueprint.Lib.N63_1FinArk
import IGBlueprint.Lib.N63_1FinShw
import IGBlueprint.Lib.N63_1FinWgt

/-!
# Node 63.1: the old shore runs along the arm of its side

`Lam d s`: the wall of the side `s` of the label `u` in the packed logarithmic plane. `lam_proj`: its projection is the arm. `v_log`: the lower disk
on its walls, in the logarithmic plane. `old_walk`: the outward map on the old shore of the side `s` goes along the arm of the side `s`, from the
entry of the lower disk, and never back.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open Function (invFunOn invFunOn_mem invFunOn_eq)
open IGBlueprint.Lib.N28_4Fin (Nice pathX)
open IGBlueprint.Lib.N24_5Ray (sig sig_pos sig_lt_one sig_mem sig_strictMono log_sig)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_one lineArc_mid)
open IGBlueprint.Host (cut)
open IGBlueprint.Host (driver toV)

local notation "I" => unitInterval

variable {d : Host} {s : Side}

/-- The wall of the side `s` of the second label which bounds its lower disks. -/
def Wl (d : Host) (s : Side) : Passage := s.select (incidentPair d.k (d.b.walls d.j) .left).2 (incidentPair d.k (d.b.walls d.j) .left).1

/-- The wall of the side `s`, packed. -/
def Lam (d : Host) (s : Side) (y : ℝ) : Sph := pt (lineArc (Wl d s).pos y)

/-- The rays of the second label. -/
def Ry (d : Host) (E : Side → PlaneRay) : Prop := ∀ s, Nice (E s) ∧ ∃ n : ℤ, d.b.ray d.j s = ((E s).addIndex n).sequence

variable {E : Side → PlaneRay}

theorem wal_line (hE : Ry d E) (s : Side) : ∃ n : ℤ, (Wl d s).pos = N29_11Fin.line (E s) n := by
  obtain ⟨m, n, w1, w2⟩ := wall_idx hE
  cases s with
  | left =>
    refine ⟨n + 1, ?_⟩
    show (sheets (.flow d.k 0 0) (-π/2) (d.b.walls d.j).2 1).pos = _
    rw [w2]; exact N34_5Fin.sheet_pos (hE .left).1 _ _ _ _
  | right =>
    refine ⟨m + 0, ?_⟩
    show (sheets (.flow d.k 0 0) (π/2) (d.b.walls d.j).1 0).pos = _
    rw [w1]; exact N34_5Fin.sheet_pos (hE .right).1 _ _ _ _

theorem wal_proper (hE : Ry d E) (s : Side) : N29_1.ProperLine (Wl d s).pos := by
  obtain ⟨n, hn⟩ := wal_line hE s
  rw [hn]; exact N29_11Fin.properLine (hE s).1 _

theorem lam_cont (hE : Ry d E) (s : Side) : ContinuousOn (Lam d s) I :=
  OnePoint.continuous_coe.comp_continuousOn (N29_5Fin.lineArc_continuousOn (wal_proper hE s))

theorem lam_inj (hE : Ry d E) (s : Side) : InjOn (Lam d s) I := fun _ hx _ hy e =>
  N29_5Fin.lineArc_injOn (wal_proper hE s) hx hy (OnePoint.coe_injective e)

/-- **The projection of the wall is the arm.** -/
theorem lam_proj (hE : Ry d E) (s : Side) {y : ℝ} (hy : y ∈ I) :
    translate d.u (expPacked (Lam d s y)) = pathX (N28_4Fin.pos (E s) d.u) d.u y := by
  unfold Lam
  rcases N29_5Fin.Icc_cases hy with rfl | rfl | h
  · rw [lineArc_zero, N28_4Fin.pathX_zero]
    unfold expPacked; rw [ite_eq_left rfl]
    exact congrArg pt (zero_add _)
  · rw [lineArc_one, N28_4Fin.pathX_one]
    unfold expPacked
    rw [ite_eq_right (fun e => by have := OnePoint.coe_injective e; norm_num at this), ite_eq_left rfl]; rfl
  · obtain ⟨n, hn⟩ := wal_line hE s
    rw [lineArc_mid h, N34_5FinPrj.expPacked_pk, hn]
    unfold pathX
    rw [ite_eq_right (not_le.2 h.1), ite_eq_left h.2]
    exact congrArg pt (N31_6Fin.exp_line (hE s).1 _ _)

theorem lam_sig (x : ℝ) : Lam d s (sig x) = packed ((Wl d s).pos x) := by
  unfold Lam
  rw [lineArc_mid ⟨sig_pos x, sig_lt_one x⟩, show N29_5Fin.lt (sig x) = x from log_sig x]; rfl

/-- **The lower disk on its walls.** -/
theorem v_log (S : N50_2Fin.Site d) (hE : Ry d E) (e : Side) :
    ∃ T : ℝ → ℝ, StrictMonoOn (fun y => e.sign * T y) e.ray ∧ ∀ y ∈ e.ray, d.V.chart (realPt y) = Lam d e (sig (T y)) := by
  obtain ⟨m, n, w1, w2⟩ := wall_idx hE
  obtain ⟨τ, σ, hW⟩ := lens_wall S.walls (hE .right).1 (hE .left).1 w1 w2
  have hch : ∀ y : ℝ, d.V.chart (realPt y) = packed (d.V.liftMap (y : ℝ)) := fun y =>
    (N48_4Fin.lens_point S.walls.1.1 S.cpt (N7_3Fin.realPt_mem y)).1.symm
  cases e with
  | left =>
    have r2 : Side.left.ray = Iio 0 := ext fun x => N29_7Fin.mem_ray.2
    refine ⟨σ, ?_, fun y hy => ?_⟩
    · rw [r2]; intro y hy y' hy' h
      have := hW.la hy hy' h
      show (-1 : ℝ) * σ y < (-1) * σ y'; linarith
    · rw [hch y, hW.left y (N29_7Fin.mem_ray.2.1 hy), lam_sig]
      show _ = packed ((sheets (.flow d.k 0 0) (-π/2) (d.b.walls d.j).2 1).pos _)
      rw [w2, N34_5Fin.sheet_pos (hE .left).1]
  | right =>
    have r1 : Side.right.ray = Ioi 0 := ext fun x => N29_7Fin.mem_ray.1
    refine ⟨τ, ?_, fun y hy => ?_⟩
    · rw [r1]; intro y hy y' hy' h
      have := hW.rm hy hy' h
      show (1 : ℝ) * τ y < 1 * τ y'; linarith
    · rw [hch y, hW.right y (N29_7Fin.mem_ray.1.1 hy), lam_sig]
      show _ = packed ((sheets (.flow d.k 0 0) (π/2) (d.b.walls d.j).1 0).pos _)
      rw [w1, N34_5Fin.sheet_pos (hE .right).1]

/-- The old shore as a curve. -/
theorem olS_ok {e : Side → ℝ} (he : Dep e) (s : Side) : (olS e s).Simple ∧ (olS e s).start = pt 0 ∧ (olS e s).finish = ft e s ∧
    (olS e s).trace ⊆ closure half := by
  have hr : ∀ {A : Set ℝ}, realPt '' A ⊆ closure half := by rintro A _ ⟨x, -, rfl⟩; exact N7_3Fin.realPt_mem x
  by_cases hs : ft e s = pole
  · have h1 : olS e s = alongRay s := by unfold olS; rw [hs, through_pole]
    rw [h1, hs]
    refine ⟨N7_3Fin.alongRay_simple s, N7_4Fin.alongRay_start s, N14_1.alongRay_finish s, ?_⟩
    rw [N7_3Fin.alongRay_trace]
    exact insert_subset N1_1.pole_mem_closure_half hr
  · have h1 : olS e s = (alongRay s).through {realPt (pos e s)} := by unfold olS; rw [ft_eq hs]
    obtain ⟨a1, a2, a3, a4⟩ := old_facts (pos_ray he hs)
    rw [h1, ft_eq hs]
    exact ⟨a1, a2, a3, a4 ▸ hr⟩

theorem phi_zero (R : resolved d) : Phi d (pt 0) = pt 0 := by
  show exchange ((cut d).hydroChart (translate (driver d) (exchange (pt 0)))) = _
  rw [N7_1C.exchange_zero, show translate (driver d : ℂ) pole = pole from rfl, R.2.2.2.2.2.2.2.2.2.1.2.1, N17_2Ends.exchange_pole]

/-- Moving away from zero on the ray of the side `s`. -/
theorem sgn_ray {t : ℝ} (ht : 0 < t) : s.sign * t ∈ s.ray := by
  show 0 < s.sign * (s.sign * t)
  rw [← mul_assoc, show s.sign * s.sign = 1 by cases s <;> norm_num [Side.sign], one_mul]; exact ht

theorem sgn_eq (x : ℝ) : s.sign * (s.sign * x) = x := by
  rw [← mul_assoc, show s.sign * s.sign = 1 by cases s <;> norm_num [Side.sign], one_mul]

theorem sgn_lt {T : ℝ → ℝ} (hT : StrictMonoOn (fun y => s.sign * T y) s.ray) {t t' : ℝ} (ht : 0 < t) (h : t < t') :
    T (s.sign * t) < T (s.sign * t') := by
  cases s with
  | left =>
    have := hT (sgn_ray (s := .left) (ht.trans h)) (sgn_ray (s := .left) ht) (show (-1 : ℝ) * t' < (-1) * t by linarith)
    have h3 : (-1 : ℝ) * T (Side.left.sign * t') < (-1) * T (Side.left.sign * t) := this
    linarith
  | right =>
    have := hT (sgn_ray (s := .right) ht) (sgn_ray (s := .right) (ht.trans h)) (show (1 : ℝ) * t < 1 * t' by linarith)
    have h3 : (1 : ℝ) * T (Side.right.sign * t) < 1 * T (Side.right.sign * t') := this
    linarith

end IGBlueprint.Lib.N63_1Fin
