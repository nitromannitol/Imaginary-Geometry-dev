import IGBlueprint.Lib.N66_1FinRCel
import IGBlueprint.Lib.N66_1FinRExc
import IGBlueprint.Lib.N47_2FinSliPer

/-!
# Node 66.1, `ReadStep`: the value over an interior point of the bank

`Cel`: what is used of a valid cell. `Cel.int`: at a point of a side where the bank rides with no turn, the outward field in the chart of the cell has the value of the colour.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Gst wk)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N62_8Fin

variable {Z : BankPair} {X : Curve} {C : Chamber} {d : RoundCell} {u : ℂ} {s : Side} {x K k : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {ω : HField}

/-- What is used of a valid cell. -/
structure Cel (Z : BankPair) (X : Curve) (C : Chamber) (d : RoundCell) (u : ℂ) : Prop where
  hu : u ∈ H
  occ : Z.occupiedAt u X
  mem : C ∈ Z.disks
  gst : Gst Z X C d.f
  pair : PairLift (closure H) (localCoord d.f) d.turn
  arg : Lift H (localCoord d.f) d.arg
  lift : Lift H (localCoord ((d.projected u).chart u)) (d.projected u).arg
  ne : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, coverOut u ((Z s).run t) ≠ pole

/-- The relation of the secants of a side with the turns of the cell. -/
def Sec (Z : BankPair) (d : RoundCell) (s : Side) (a : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ioo t 1, ∀ x ∈ s.ray, ∀ y ∈ s.ray, (Z s).run t = d.f (realPt x) → (Z s).run v = d.f (realPt y) → a t v = d.turn x y + s.select π 0

theorem Cel.disc (c : Cel Z X C d u) (K : Clk Z d s φ) (hx : x ∈ s.ray) :
    Disc (img u (Z s)) (φ |x|) (fun z => gc d u (x + z)) (fun z => (d.projected u).arg (x + z)) |x| s (tm φ s x) :=
  cell_disc c.hu c.occ c.mem c.gst c.lift (c.ne s) K hx

theorem Cel.conf (c : Cel Z X C d u) : Conf (gc d u) := gc_conf c.hu c.occ c.mem c.gst.fit

theorem Cel.argp (c : Cel Z X C d u) {z : ℂ} (hz : z ∈ H) : (d.projected u).arg z = d.arg z + coverArgument (localCoord d.f z) :=
  N57_2Fin.proj_arg c.gst.diff (c.gst.inj.mono subset_closure) c.pair u z hz

theorem Cel.back (c : Cel Z X C d u) {χ r v : ℝ} (h : boundaryValue (coordField (hCap r) (fun z => gc d u (x + z)) (fun z => (d.projected u).arg (x + z)) χ ω) (Ioo (-r) r) v) :
    boundaryValue (coordField hWin (gc d u) (d.projected u).arg χ ω) (Ioo (x - r) (x + r)) v :=
  field_back c.conf.hol c.conf.inj c.conf.maps c.lift.1 h

/-- The secant of two points of a small piece. -/
theorem sec_tm (K : Clk Z d s φ) (hS : Sec Z d s a) (hx : x ∈ s.ray) {y y' : ℝ} (hy : y ∈ Ioo (-|x|) |x|) (hy' : y' ∈ Ioo (-|x|) |x|) (h : tm φ s x y < tm φ s x y') :
    a (tm φ s x y) (tm φ s x y') = d.turn ((x : ℂ) + (y : ℝ)) ((x : ℂ) + (y' : ℝ)) + s.select π 0 := by
  have h1 := K.mem _ (ray_add hx hy)
  have h2 := K.mem _ (ray_add hx hy')
  have := hS _ (Ioo_subset_Ico_self h1) _ ⟨h, h2.2⟩ (x + y) (ray_add hx hy) (x + y') (ray_add hx hy')
    ((K.run' hx hy).trans (by rw [← Complex.ofReal_add]; rfl)) ((K.run' hx hy').trans (by rw [← Complex.ofReal_add]; rfl))
  rw [← Complex.ofReal_add, ← Complex.ofReal_add]; exact this

theorem colour (hK : 4 < K) (s : Side) : s.opp.sign * lam (dual K) + offs (dual K) s 0 + chi (dual K) * (s.select π 0 - s.opp.select 0 π) = -s.sign * lam K := by
  obtain ⟨h1, h2, -⟩ := N47_2Fin.consts hK
  unfold offs
  cases s <;> simp only [Side.θ, Side.sign, Side.opp, Side.select] <;> push_cast <;> linarith

/-- **The value over a point where the bank rides with no turn.** -/
theorem Cel.int (c : Cel Z X C d u) (hK : 4 < K) (Q : Clk Z d s φ) (hS : Sec Z d s a) (hx : x ∈ s.ray) (hR : RidAt (dual K) u ω (Z s) a s 0 (φ |x|)) :
    ∃ r > 0, boundaryValue (coordField hWin (gc d u) (d.projected u).arg (chi (dual K)) ω) (Ioo (x - r) (x + r)) (-s.sign * lam K) := by
  have hx0 : 0 < |x| := by rw [← ray_abs hx]; exact hx
  obtain ⟨S, hm⟩ := cell_chart (a := a) c.gst c.pair Q hx (offs (dual K) s 0)
  obtain ⟨r, hr, h⟩ := hR.self_of_nhds.1 _ _ _ _ _ _ S hm
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [hr.1], hr.1⟩
  have h1 : r / 2 ∈ Ioo (-r) r := ⟨by linarith [hr.1], by linarith [hr.1]⟩
  have hb := h r ⟨hr.1, le_rfl⟩ 0 h0 (r / 2) h1 (by linarith [hr.1])
  refine ⟨r, hr.1, c.back ?_⟩
  have hsub : ∀ y ∈ Ioo (-r) r, y ∈ Ioo (-|x|) |x| := fun y hy => ⟨by linarith [hy.1, hr.2], hy.2.trans_le hr.2⟩
  have e1 : bankHeight (dual K) (reoff (cp (Z s) a) (offs (dual K) s 0)) s.opp (fun z w => d.turn (x + z) (x + w)) (tm φ s x) 0 (r / 2) = -s.sign * lam K := by
    have h2 := Q.tmm hx (hsub 0 h0) (hsub _ h1) (by linarith [hr.1])
    have hsy := (c.pair.2 _ (base_cl (x := x) (mem_base h0)) _ (base_cl (x := x) (mem_base h1)) fun e => by
      have := Complex.ofReal_injective (add_left_cancel e); linarith [hr.1]).2
    rw [← colour hK s]
    show s.opp.sign * lam (dual K) + offs (dual K) s 0 + chi (dual K) * (a (min (tm φ s x 0) (tm φ s x (r / 2))) (max (tm φ s x 0) (tm φ s x (r / 2))) -
      d.turn ((x : ℂ) + (0 : ℝ)) ((x : ℂ) + (r / 2 : ℝ)) - s.opp.select 0 π) = _
    have h3 : a (min (tm φ s x 0) (tm φ s x (r / 2))) (max (tm φ s x 0) (tm φ s x (r / 2))) = d.turn ((x : ℂ) + (0 : ℝ)) ((x : ℂ) + (r / 2 : ℝ)) + s.select π 0 := by
      cases s with
      | left =>
        have h4 : tm φ .left x (r / 2) < tm φ .left x 0 := by simp only [Side.sign] at h2; linarith
        rw [min_eq_right h4.le, max_eq_left h4.le, sec_tm Q hS hx (hsub _ h1) (hsub 0 h0) h4, hsy]
      | right =>
        have h4 : tm φ .right x 0 < tm φ .right x (r / 2) := by simp only [Side.sign] at h2; linarith
        rw [min_eq_left h4.le, max_eq_right h4.le, sec_tm Q hS hx (hsub 0 h0) (hsub _ h1) h4]
    rw [h3]; ring
  rw [e1] at hb
  have e2 : coordField (hCap r) (cov u ∘ fun z => localCoord d.f (x + z)) (fun z => d.arg (x + z) + coverArgument (localCoord d.f (x + z))) (chi (dual K)) ω =
      coordField (hCap r) (fun z => gc d u (x + z)) (fun z => (d.projected u).arg (x + z)) (chi (dual K)) ω := by
    refine N4_6FieldRead.pullAdd_congr_on ω (fun z hz => ?_) fun z hz => ?_
    · rw [cap_pts] at hz
      have h5 := c.gst.val (subset_closure (half_up (x := x) hz))
      show value (coverOut u (pt (localCoord d.f (x + z)))) = value (coverOut u (d.f (pt (x + z))))
      rw [h5]
    · rw [cap_pts] at hz
      exact congrArg (fun t : ℝ => -chi (dual K) * t) (c.argp (half_up (x := x) hz)).symm
  rwa [← e2]

end IGBlueprint.Lib.N66_1Fin
