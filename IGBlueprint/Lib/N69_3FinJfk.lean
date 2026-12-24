import IGBlueprint.Lib.N69_3FinJfj

/-!
# Node 69.3, `JunctStep`: the joint in the numbers of the arrival

`jS a`: the side of the joints. `jB a i ψ`: the gap `b` of the joint of the copies `i` and `i+1`, for the angle `ψ`. **`end_view`**, `start_view`: the clauses on the
fields in `fitsJoint`. **`end_place`**, `start_place`: the place map in the coordinates of the two copies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip)
open IGBlueprint.Lib.N62_6Fin.QC (chF chG chI cap_H)
open IGBlueprint.Lib.N69_2Fin (gapV clsV turnV ofV Rm_mob gap_ne)

/-- The side of the joints. -/
def jS (a : Arrival) : Side := if a.index < 0 then .right else .left

/-- The gap of the joint of the copies `i` and `i+1`. -/
def jB (a : Arrival) (i : ℕ) (ψ : ℝ) : ℝ :=
  if jS a = .right then ((i+1 : ℕ) : ℝ) * period a.k - (ψ + π/2) * chi a.k else (i : ℝ) * period a.k + (ψ + π/2) * chi a.k

variable {a : Arrival} {i : ℕ} {r ψ : ℝ}

theorem jS_neg (h : a.index < 0) : jS a = .right := ite_eq_left h
theorem jS_pos (h : ¬ a.index < 0) : jS a = .left := ite_eq_right h

/-- The field at the joint. -/
def jH (a : Arrival) (i : ℕ) (ψ : ℝ) : HField := shift (N62_7Fin.viewed flip a (jS a)) ((jS a).sign * a.cornerShift (jS a) - jB a i ψ)

theorem jS_cls (a : Arrival) : (jS a).sign * clsV a = (jS a).sign * a.port (jS a) - a.width := by
  have hw : a.width = a.port .right - a.port .left := rfl
  by_cases h : a.index < 0
  · rw [jS_neg h, hw]; unfold clsV; rw [ite_eq_left h]; show (1:ℝ) * _ = 1 * _ - _; ring
  · rw [jS_pos h, hw]; unfold clsV; rw [ite_eq_right h]; show (-1:ℝ) * _ = -1 * _ - _; ring

theorem jS_src (a : Arrival) (i : ℕ) : srcV a (i+1) = a.port (jS a) := by
  unfold srcV jS; rw [ite_eq_right (Nat.succ_ne_zero i)]

/-- The gap, seen from the side of the joints. -/
theorem jS_gap (hm : a.seam ∈ Ioo (a.port .left) (a.port .right)) (i : ℕ) : 0 < -((jS a).sign * gapV a i) := by
  unfold gapV clsV srcV
  by_cases h : a.index < 0
  · rw [jS_neg h, ite_eq_left h, ite_eq_left h, show Side.right.sign = (1:ℝ) from rfl]
    split_ifs <;> linarith [hm.1, hm.2]
  · rw [jS_pos h, ite_eq_right h, ite_eq_right h, show Side.left.sign = (-1:ℝ) from rfl]
    split_ifs <;> linarith [hm.1, hm.2]

theorem jS_gap_succ (a : Arrival) (i : ℕ) : (jS a).sign * gapV a (i+1) = -a.width := by
  show (jS a).sign * (clsV a - srcV a (i+1)) = _
  rw [mul_sub, jS_cls, jS_src]; ring

/-- The height at the closing. -/
theorem end_height (hθ : a.θ = Side.right.θ) (ψ : ℝ) (i : ℕ) : (jS a).sign * (ψ * chi a.k - a.θ * chi a.k) - chi a.k * (2 * π * (1 + (jS a).sign * turnV a i)) =
    (jS a).sign * a.cornerShift (jS a) - jB a i ψ := by
  have ht : a.θ = -(π/2) := hθ.trans (by show -(1:ℝ) * π / 2 = _; ring)
  unfold jB turnV Arrival.cornerShift arriveHeight period
  rw [ht]
  by_cases h : a.index < 0
  · simp only [jS_neg h, ite_eq_left h, ite_true, Side.select, show Side.right.sign = (1:ℝ) from rfl]; push_cast; ring
  · simp only [jS_pos h, ite_eq_right h, reduceCtorEq, ite_false, Side.select, show Side.left.sign = (-1:ℝ) from rfl]; push_cast; ring

theorem start_height (hθ : a.θ = Side.right.θ) (ψ : ℝ) (i : ℕ) : (jS a).sign * (ψ * chi a.k - a.θ * chi a.k) - chi a.k * (2 * π * ((jS a).sign * turnV a (i+1))) =
    (jS a).sign * a.cornerShift (jS a) - jB a i ψ := by
  rw [← end_height hθ ψ i]
  unfold turnV
  by_cases h : a.index < 0
  · simp only [jS_neg h, ite_eq_left h, show Side.right.sign = (1:ℝ) from rfl]; push_cast; ring
  · simp only [jS_pos h, ite_eq_right h, show Side.left.sign = (-1:ℝ) from rfl]; push_cast; ring

/-- **The field at the closing of the copy `i`.** -/
theorem end_view (hm : a.seam ∈ Ioo (a.port .left) (a.port .right)) (hθ : a.θ = Side.right.θ) (hi : i ≠ a.index.natAbs) (ψ : ℝ) :
    (chF (-((jS a).sign * gapV a i))).pull a.k r (sgF (jS a) (shift (ofV a i) (ψ * chi a.k))) = moveField (hCap r) ((-a.width : ℝ) : ℂ) 0 (jH a i ψ) := by
  rw [end_field hi (jS_gap hm i) (neg_neg _).symm, end_height hθ, jH, viewed_eq, move_move, jS_cls]
  rfl

theorem restrict_eq (r : ℝ) (h : HField) : restrictField (hCap r) h = moveField (hCap r) ((0 : ℝ) : ℂ) 0 h := by
  rw [← N62_8Fin.coord_id (k := 0) (show hCap r ≤ hWin from cap_H r)]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z _ => ?_) fun z _ => ?_
  · show z = z + ((0:ℝ):ℂ); simp
  · show -chi 0 * 0 = 0; ring

/-- The chart at the source of the copy `i+1`. -/
def chQ (a : Arrival) (i : ℕ) : EndChart := if i + 1 = a.index.natAbs then chI else chG a.width

theorem width_pos (hm : a.seam ∈ Ioo (a.port .left) (a.port .right)) : 0 < a.width := by
  show 0 < a.port .right - a.port .left; linarith [hm.1, hm.2]

/-- **The field at the source of the copy `i+1`.** -/
theorem start_view (hm : a.seam ∈ Ioo (a.port .left) (a.port .right)) (hθ : a.θ = Side.right.θ) (ψ : ℝ) :
    (chQ a i).pull a.k r (sgF (jS a) (shift (ofV a (i+1)) (ψ * chi a.k))) = restrictField (hCap r) (jH a i ψ) := by
  have h : (chQ a i).pull a.k r (sgF (jS a) (shift (ofV a (i+1)) (ψ * chi a.k))) =
      shift (moveField (hCap r) (((jS a).sign * srcV a (i+1) : ℝ) : ℂ) 0 (sgF (jS a) a.unzipped))
        ((jS a).sign * (ψ * chi a.k - a.θ * chi a.k) - chi a.k * (2 * π * ((jS a).sign * turnV a (i+1)))) := by
    unfold chQ
    split_ifs with hl
    · exact start_field_last hl (gap_ne hm) _
    · exact start_field hl (width_pos hm) (jS_gap_succ a i) _
  rw [h, start_height hθ, jH, viewed_eq, restrict_eq, move_move, add_zero, jS_src]

/-! ### The places -/

theorem right_right (s : Side) (p : Sph) : s.toRight (s.toRight p) = p := by
  cases s
  · exact N1_1.mirror_mirror p
  · rfl

theorem toRight_pt (s : Side) (z : ℂ) : s.toRight (pt z) = pt (s.select (-star z) z) := by cases s <;> rfl

/-- The coordinate change and the mirror. -/
theorem target_mirror (e : ℝ) (p : Sph) : targetMap e (mirror p) = mirror (targetMap (-e) p) := by
  induction p using OnePoint.rec with
  | infty => show realPt e = mirror (realPt (-e)); rw [N43_3Fin.mirror_realPt, neg_neg]
  | coe z =>
    have c1 : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => Complex.conj_ofReal x
    show targetMap e (pt (-star z)) = mirror (if z = -((-e : ℝ) : ℂ) then pole else pt (((-e : ℝ) : ℂ) * z / (((-e : ℝ) : ℂ) + z)))
    by_cases h : z = -((-e : ℝ) : ℂ)
    · rw [ite_eq_left h]
      show (if -star z = -(e:ℂ) then pole else _) = _
      rw [ite_eq_left (by rw [h, star_neg, c1]; push_cast; ring)]; rfl
    · rw [ite_eq_right h]
      show (if -star z = -(e:ℂ) then pole else pt ((e:ℂ) * -star z / (e + -star z))) = pt (-star _)
      rw [ite_eq_right fun h2 => h (by have := congrArg star h2; rw [star_neg, star_star, star_neg, c1] at this; rw [neg_inj.1 this]; push_cast; ring)]
      congr 1
      rw [star_div₀, star_mul', star_add, c1]
      push_cast
      rw [show (-(e:ℂ)) + star z = -(e + -star z) by ring, div_neg, neg_neg]; ring

theorem target_right (s : Side) (G : ℝ) (p : Sph) : targetMap (-(s.sign * G)) (s.toRight p) = s.toRight (targetMap (-G) p) := by
  cases s
  · show targetMap (-(-1 * G)) (mirror p) = mirror _
    rw [target_mirror]; congr 2; ring
  · show targetMap (-(1 * G)) p = _; rw [one_mul]; rfl

theorem trans_right (s : Side) (x : ℝ) (p : Sph) : s.toRight (translate (x : ℂ) p) = translate ((s.sign * x : ℝ) : ℂ) (s.toRight p) := by
  cases s
  · induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (-star (z + (x:ℂ))) = pt (-star z + ((-1 * x : ℝ) : ℂ))
      congr 1
      rw [star_add, show star (x : ℂ) = (x : ℂ) from Complex.conj_ofReal x]; push_cast; ring
  · show translate (x:ℂ) p = translate ((1 * x : ℝ) : ℂ) p; rw [one_mul]

theorem trans_trans (x y : ℝ) (p : Sph) : translate (x : ℂ) (translate (y : ℂ) p) = translate ((x + y : ℝ) : ℂ) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + (y:ℂ) + (x:ℂ)) = pt (z + ((x + y : ℝ) : ℂ)); congr 1; push_cast; ring

/-- **The place at the closing of the copy `i`.** -/
theorem end_place (hm : a.seam ∈ Ioo (a.port .left) (a.port .right)) (hi : i ≠ a.index.natAbs) (p : Sph) :
    a.place (jS a) (translate ((-a.width : ℝ) : ℂ) p) = toO a i ((jS a).toRight ((chF (-((jS a).sign * gapV a i))).f p)) := by
  have h0 := jS_gap hm i
  set G := -((jS a).sign * gapV a i) with hG
  have hs : (jS a).sign * (jS a).sign = 1 := by cases jS a <;> simp [Side.sign]
  have hg : gapV a i = -((jS a).sign * G) := by rw [hG, mul_neg, neg_neg, ← mul_assoc, hs, one_mul]
  show a.stem.hydroChart (translate (a.port (jS a) : ℂ) ((jS a).toRight _)) = a.stem.hydroChart (translate (srcV a i : ℂ) ((if i = a.index.natAbs then id else targetMap (gapV a i)) _))
  congr 1
  rw [ite_eq_right hi, hg, target_right, show (chF G).f p = targetMap G (translate (-(G:ℂ)) p) from rfl, N44_2Fin.targ_inv h0.ne', ← Complex.ofReal_neg, trans_right, trans_right,
    trans_trans, trans_trans]
  congr 2
  have h1 := jS_cls a
  have h2 : clsV a = srcV a i + gapV a i := by unfold gapV; ring
  have h3 := congrArg (fun x => (jS a).sign * x) h1
  simp only [mul_sub, ← mul_assoc, hs, one_mul] at h3
  linear_combination -h3 + h2 + hg

/-- **The place at the source of the copy `i+1`.** -/
theorem start_place (hm : a.seam ∈ Ioo (a.port .left) (a.port .right)) (p : Sph) :
    a.place (jS a) p = toO a (i+1) ((jS a).toRight ((chQ a i).f p)) := by
  have h0 := width_pos hm
  have hs : (jS a).sign * (jS a).sign = 1 := by cases jS a <;> simp [Side.sign]
  have hg : gapV a (i+1) = -((jS a).sign * a.width) := by
    have := congrArg (fun x => (jS a).sign * x) (jS_gap_succ a i)
    simp only [← mul_assoc, hs, one_mul] at this
    rw [this]; ring
  show a.stem.hydroChart (translate (a.port (jS a) : ℂ) _) = a.stem.hydroChart (translate (srcV a (i+1) : ℂ) ((if i+1 = a.index.natAbs then id else targetMap (gapV a (i+1))) _))
  rw [jS_src]
  unfold chQ
  split_ifs
  · rfl
  · rw [hg, target_right, show (chG a.width).f p = targetMap a.width p from rfl, N44_2Fin.targ_inv h0.ne']

theorem place_pt (a : Arrival) (s : Side) (p : Sph) : a.place s p = a.stem.hydroChart (translate (a.port s : ℂ) (s.toRight p)) := rfl

end IGBlueprint.Lib.N69_3Fin
