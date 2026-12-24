import IGBlueprint.Lib.N79_1FedRepFld
import IGBlueprint.Lib.N79_1CloChg
import IGBlueprint.Lib.N79_1PosStaLin
import IGBlueprint.Lib.N79_1PosInsCvp
import IGBlueprint.Lib.N62_6FinFlw

/-!
# `follows_edge` of node 79.1, the parts `Stays`: the rays of the strip in a half disc of the edge

`rayIn`: the ray from `z` in a small disc `ball c₁ ε₁` of the strip, read from the field in the half disc (coordinate `ζ`, `w = -iζ`).
`rayIn_edge`: for the field of the edge it is the ray of the strip. `rayIn_disc`: for a field of the half-plane it is the ray of the field turned
into the right half-plane by the chart `turnF`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (aff aff_pt aff_cont aff_inj halfDisc_eq mem_half E)
open IGBlueprint.Lib.N79_1Edge (halfBall rot)
open IGBlueprint.Lib.N79_1Pos (discRay conf_window)
open IGBlueprint.Lib.N62_6Fin (mvf)

variable {p : PairParameters} {I : AnnularCut} {c ε : ℝ}

/-- The half disc in the strip. -/
def stripHalf (c ε : ℝ) : Set ℂ := {v | 0 < v.re ∧ ‖v - (c : ℂ) * Complex.I‖ < ε}

theorem isOpen_stripHalf (c ε : ℝ) : IsOpen (stripHalf c ε) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (f := fun v : ℂ => ‖v - (c : ℂ) * Complex.I‖) (by fun_prop) continuous_const)

theorem turn_back (v : ℂ) : -Complex.I * (Complex.I * v) = v := by
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem maps_half {v : ℂ} (hv : v ∈ stripHalf c ε) : Complex.I * v ∈ points (halfDisc c ε) := by
  rw [halfDisc_eq, mem_half]
  refine ⟨?_, by simpa using hv.1⟩
  have e : Complex.I * v - ((-c : ℝ) : ℂ) = Complex.I * (v - (c : ℂ) * Complex.I) := by
    rw [mul_sub, mul_left_comm, Complex.I_mul_I]; push_cast; ring
  rw [e, norm_mul, Complex.norm_I, one_mul]; exact hv.2

/-- The angle term of the turn. -/
def turnA (p : PairParameters) (_ : ℂ) : ℝ := -(π * chi p.q / 2)

theorem turnA_cont (p : PairParameters) (S : Set ℂ) : ContinuousOn (turnA p) S := continuousOn_const

/-- The ray in a small disc of the strip, read from the field in the half disc of the edge. -/
def rayIn (p : PairParameters) (c₁ z : ℂ) (δ η ε₁ : ℝ) {X : Window} (K : Fld X) : Curve :=
  (Classical.epsilon (N79_1Angle.Reads p.q (win (ball c₁ δ)) (win (ball c₁ η)) (win (ball c₁ ε₁)) z)
    (moveField (around (win (ball c₁ η)) z) z 0 (pullAdd (win (ball c₁ η)) (fun v => Complex.I * v) (turnA p) K))).map (translate z)

theorem mul_inj (S : Set ℂ) : InjOn (fun v : ℂ => Complex.I * v) S := fun _ _ _ _ h => mul_left_cancel₀ Complex.I_ne_zero h

/-- **The ray of the strip.** -/
theorem rayIn_edge (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) {c₁ z : ℂ} {δ η ε₁ : ℝ} (hb : ball c₁ η ⊆ stripHalf c ε)
    (h : Fld I.window) : rayIn p c₁ z δ η ε₁ (I.edgeField p h c ε) =
      I.localRay p false (win (ball c₁ δ)) (win (ball c₁ η)) (win (ball c₁ ε₁)) z h := by
  have hm : 2 * ε < I.modulus := hε.trans_le (min_le_right _ _)
  have hball : points (halfBall (-c) ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [mem_half] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) I.openStrip := fun w hw =>
    ((I.angle_of_harmonic p (N79_1PosSta.turn_facts hI).2.1 (N79_1PosSta.turn_facts hI).2.2.1) w hw).1.continuousAt.continuousWithinAt
  have hcoe : points (halfDisc c ε) = points (halfBall (-c) ε) := by rw [halfDisc_eq]
  have hpt : points (win (ball c₁ η)) = ball c₁ η := N79_1.points_disc _ _
  have e1 : I.edgeField p h c ε = pullAdd (halfDisc c ε) (fun ζ => E I (-Complex.I*ζ))
      (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) h := rfl
  have hcont : ContinuousOn (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) (points (halfDisc c ε)) := by
    rw [hcoe]
    exact (hang.comp (by fun_prop) fun ζ hζ => N79_1PosSta.in_strip hm (hball hζ)).add continuousOn_const
  have key : pullAdd (win (ball c₁ η)) (fun v => Complex.I * v) (turnA p) (I.edgeField p h c ε) = I.angularField p h (win (ball c₁ η)) := by
    rw [e1, N4_6FieldCompose.pullAdd_comp (g := fun v => Complex.I * v)
      (by rw [hcoe]; exact (N79_1PosSta.edge_diff hI hm).mono hball) (by rw [hcoe]; exact (N79_1PosSta.edge_inj hI hε).mono hball)
      (by rw [hcoe]; exact fun ζ hζ => N79_1PosSta.maps_window hI (N79_1PosSta.in_strip hm (hball hζ)))
      hcont (by fun_prop) (mul_inj _) (fun v hv => maps_half (hb (hpt ▸ hv))) (turnA_cont p _) h]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun v _ => ?_) (fun v _ => ?_)
    · show E I (-Complex.I * (Complex.I * v)) = _
      rw [turn_back]; rfl
    · simp only [turn_back, turnA]; ring
  have e0 : pathAngle p false * chi p.q = 0 := by simp [pathAngle]
  unfold rayIn localRay
  rw [key, e0]
  rfl

/-- The ray is read in the half disc. -/
theorem rayIn_restrict {c₁ z : ℂ} {δ η ε₁ : ℝ} (hb : ball c₁ η ⊆ stripHalf c ε) (g : HField) :
    rayIn p c₁ z δ η ε₁ (restrictField (halfDisc c ε) g) = rayIn p c₁ z δ η ε₁ g := by
  have hpt : points (win (ball c₁ η)) = ball c₁ η := N79_1.points_disc _ _
  unfold rayIn
  rw [N27_5.pullAdd_restrict_left (N79_1Clo.halfDisc_le c ε) (by fun_prop) (mul_inj _) (fun v hv => maps_half (hb (hpt ▸ hv))) (turnA_cont p _)]

/-! ### The chart -/

/-- The half-plane to the right half-plane, `ζ` to `-i(ζ+x)`. -/
def turnF (x : ℝ) : SphereMap := aff (-Complex.I) (-Complex.I * x)

/-- The right half-plane. -/
def rightW : Window := win {w : ℂ | 0 < w.re}

theorem points_right : points rightW = {w : ℂ | 0 < w.re} := (isOpen_lt continuous_const Complex.continuous_re).interior_eq

theorem turnF_pt (x : ℝ) (u : ℂ) : turnF x (pt u) = pt (-Complex.I * (u + x)) := by
  unfold turnF; rw [aff_pt, mul_add]

theorem turnF_eq (x : ℝ) : turnF x = rot ∘ translate (x : ℂ) := by
  funext q
  induction q using OnePoint.rec with
  | infty => rfl
  | coe u => exact turnF_pt x u

theorem right_ne : rightW ≠ ⊤ := fun e => by
  have h1 : points rightW = univ := by rw [e]; rfl
  have h2 : (0 : ℂ) ∈ points rightW := h1 ▸ mem_univ _
  rw [points_right] at h2
  have h3 : (0:ℝ) < (0:ℂ).re := h2
  exact lt_irrefl _ h3

theorem right_adm : LQGMetric.ZBAdmissible rightW := by
  refine N22_1.zbAdmissible_of_disjoint_ball (c := -1) one_pos ?_
  rw [points_right, disjoint_left]
  intro w hw hw'
  rw [mem_ball_iff_norm] at hw'
  have h1 := (Complex.abs_re_le_norm (w - -1)).trans_lt hw'
  have hw : 0 < w.re := hw
  rw [Complex.sub_re, Complex.neg_re, Complex.one_re] at h1
  linarith [le_abs_self (w.re - -1)]

theorem coord_turn (x : ℝ) : localCoord (turnF x) = fun u => -Complex.I * (u + x) := funext fun u => by
  show value (turnF x (pt u)) = _
  rw [turnF_pt]; rfl

theorem turn_ext (x : ℝ) : Extended (turnF x) half (onSphere rightW) := by
  have hc : Continuous (turnF x) := aff_cont (neg_ne_zero.2 Complex.I_ne_zero) _
  have hi : Function.Injective (turnF x) := aff_inj (neg_ne_zero.2 Complex.I_ne_zero) _
  have hb : BijOn (turnF x) half (onSphere rightW) := by
    refine ⟨?_, hi.injOn, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [turnF_pt]
      refine ⟨_, ?_, rfl⟩
      rw [points_right]
      show 0 < (-Complex.I * (u + x)).re
      have : 0 < u.im := hu
      simpa using this
    · rintro _ ⟨w, hw, rfl⟩
      rw [points_right] at hw
      refine ⟨pt (Complex.I * w - x), ⟨_, ?_, rfl⟩, ?_⟩
      · show 0 < (Complex.I * w - x).im
        have : 0 < w.re := hw
        simpa using this
      · rw [turnF_pt, sub_add_cancel, turn_back]
  refine ⟨⟨N1_2.isRegion_half, ?_, hb, hc.continuousOn, fun u _ _ => ?_⟩, hc.continuousOn⟩
  · refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ rightW.isOpen, ?_⟩
    rw [← hb.image_eq]
    exact N1_2.isRegion_half.2.image _ hc.continuousOn
  · rw [coord_turn]; fun_prop

theorem turn_lift (x : ℝ) : Lift H (localCoord (turnF x)) fun _ => -(π / 2) := by
  refine ⟨continuousOn_const, fun u _ => ?_⟩
  have h1 : deriv (localCoord (turnF x)) u = -Complex.I := by
    rw [coord_turn]
    have : HasDerivAt (fun u : ℂ => -Complex.I * (u + x)) (-Complex.I * 1) u := ((hasDerivAt_id u).add_const (x : ℂ)).const_mul _
    rw [this.deriv, mul_one]
  rw [h1]
  refine ⟨neg_ne_zero.2 Complex.I_ne_zero, ?_⟩
  rw [norm_neg, Complex.norm_I]
  unfold cis
  rw [show ((-(π/2) : ℝ) : ℂ) * Complex.I = -(π/2 * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  simp

/-- **The ray of the turned field.** -/
theorem rayIn_disc (x : ℝ) {c₁ z : ℂ} {δ η ε₁ : ℝ} (hb : ball c₁ η ⊆ {w : ℂ | 0 < w.re}) (g : HField) :
    discRay p.q c₁ z δ η ε₁ (pullAdd rightW (localCoord (InverseOn (turnF x) half))
      (fun v => chi p.q * (fun _ => -(π / 2)) (localCoord (InverseOn (turnF x) half) v)) (mvf p.q x (pathAngle p false) g)) =
      rayIn p c₁ z δ η ε₁ g := by
  obtain ⟨-, C⟩ := conf_window (turn_ext x).1 (turn_lift x)
  have hpt : points (win (ball c₁ η)) = ball c₁ η := N79_1.points_disc _ _
  have hle : win (ball c₁ η) ≤ rightW := by
    change points _ ⊆ points _
    rw [hpt, points_right]; exact hb
  have e0 : pathAngle p false * chi p.q = 0 := by simp [pathAngle]
  unfold discRay rayIn mvf
  congr 3
  rw [N21_2.restrictField_pullAdd hle C.gd C.gi C.gmaps continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (f := fun z => z + (x : ℂ)) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (fun u hu => ?_) continuousOn_const
      (C.gd.mono hle) (C.gi.mono hle) (C.gmaps.mono_left hle) continuousOn_const]
  · refine congrArg (fun k => Classical.epsilon (N79_1Angle.Reads p.q (win (ball c₁ δ)) (win (ball c₁ η)) (win (ball c₁ ε₁)) z)
      (moveField (around (win (ball c₁ η)) z) z 0 k)) ?_
    refine N4_6FieldRead.pullAdd_congr_on _ (fun v hv => ?_) (fun v _ => ?_)
    · have hv' : v ∈ points rightW := hle hv
      have hu : Complex.I * v - x ∈ H := by
        rw [points_right] at hv'
        show 0 < (Complex.I * v - x).im
        have : 0 < v.re := hv'
        simpa using this
      have h1 := C.inv.1 hu
      rw [coord_turn] at h1
      simp only [sub_add_cancel, turn_back] at h1
      show localCoord (InverseOn (turnF x) half) v + x = _
      rw [h1]; ring
    · simp only [e0, turnA]; ring
  · show 0 < (u + x).im
    have : 0 < u.im := hu
    simpa using this

end IGBlueprint.Lib.N79_1Fed
