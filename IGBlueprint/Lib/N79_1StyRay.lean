import IGBlueprint.Lib.N79_1FedStyRay
import IGBlueprint.Lib.N79_1FedStyTrn
import IGBlueprint.Lib.N79_1TrwTsp

/-!
# Second line of node 79.1: rays of the disk field in the collar

`ae_apartS`: two rays of the strip of the angle `pathAngle p s` do not branch. `rayInS`: a ray read from the field in the half disc of the edge.
The proofs of `N79_1FedStyRay` and `N79_1FedStyTrn`, with the constant `pathAngle p s * χ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1Trw
open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3
open IGBlueprint.Lib.N79_1PosSta (E halfDisc_eq mem_half)
open IGBlueprint.Lib.N79_1Pos (ApartRays inj_near im_near reads_epsilon discRay conf_window)
open IGBlueprint.Lib.N79_1Edge (halfBall rot)
open IGBlueprint.Lib.N62_6Fin (mvf)

variable {s : Bool} {p : PairParameters} {I : AnnularCut} {x' c ε : ℝ}

/-- A constant in the field, moved. -/
theorem move_shift {U V : Window} {z : ℂ} (hm : MapsTo (fun w => w + z) (points V) (points U)) (u : ℝ) (h : Fld U) :
    moveField V z u h = moveField V z 0 (shift h u) :=
  (move_const hm u h).trans (pull_shift (V := V) (U := U) (f := fun w => w + z) (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
    hm (g := fun _ => 0) continuousOn_const u h).symm

/-- **Two rays of the strip do not branch**, for the field of the reference. -/
theorem ae_apartS (s : Bool) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x' ∈ Ioo 0 I.modulus) {c z c' z' : ℂ} {δ η ε δ' η' ε' : ℝ}
    (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 x'})
    (hz' : z' ∈ ball c' δ') (h1' : δ' < η') (h2' : η' < ε') (h3' : 2 * ε' < π) (hU' : ball c' ε' ⊆ {u : ℂ | u.re ∈ Ioo 0 x'}) :
    ∀ᵐ φ ∂refLaw p I, ∀ h : Fld I.window, restrictField (collar I x') h = toCollar p I x' φ →
      ApartRays (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h)
        (I.localRay p s (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h) := by
  have hq : flowing p.q := hp.1
  obtain ⟨hd, hn, -, hinj, -⟩ := ref_read I hI ht
  obtain ⟨α, -, -, -, -, -, -, ⟨-, -, hah, -, -⟩, ⟨-, hbh, -, -⟩⟩ := ref_data hI ht
  have hsub : ball c ε ⊆ I.openStrip := fun u hu => ⟨(hU hu).1, (hU hu).2.trans hx.2⟩
  have hsub' : ball c' ε' ⊆ I.openStrip := fun u hu => ⟨(hU' hu).1, (hU' hu).2.trans hx.2⟩
  -- the chart of the stub is injective on flat sets
  have hinj' : ∀ S : Set ℂ, S ⊆ I.openStrip → (∀ x ∈ S, ∀ y ∈ S, |x.im - y.im| < 2 * π) → InjOn (stubMap I) S := by
    intro S hS hf x hx y hy e
    obtain ⟨j, hj⟩ := hinj x (hS hx) y (hS hy) e
    refine inj_near hI hS hf hx hy ?_
    show value (I.logPoint x) = value (I.logPoint y)
    rw [show y = _ from hj, log_period]
  have hm : MapsTo (stubMap I) I.openStrip (points dWin) := fun w hw => by
    rw [N21_1Pair.points_diskWin]; exact mem_ball_zero_iff.2 (hn w hw)
  have hβ0 : Harmonic I.openStrip (stripArg p I) :=
    (hah.const_smul (c := (refWord p I).strength p.q)).sub (hbh.const_smul (c := chi p.q))
  have hβ : Harmonic I.openStrip (fun w => stripArg p I w + pathAngle p s * chi p.q) := fun w hw =>
    (hβ0 w hw).add (InnerProductSpace.harmonicAt_const _)
  have key := N79_1Angle.ae_noBranch_annulus hq 0 N40_2Rep.greenian_dWin.2 (m := refMean p I) (β := fun w => stripArg p I w + pathAngle p s * chi p.q) (φ := stubMap I)
    (show Harmonic (points dWin) _ by rw [N21_1Pair.points_diskWin]; exact collar_ref_harmonic p I)
    hz h1 h2 hz' h1' h2' (hd.mono hsub) (hd.mono hsub') (hinj' _ hsub (ball_flat h3)) (hinj' _ hsub' (ball_flat h3')) (by
      rintro ⟨u, hu, hu'⟩
      refine hinj' _ (union_subset hsub hsub') ?_
      have hu := mem_closedBall.1 hu
      have hu' := mem_closedBall.1 hu'
      have hx : ∀ x ∈ ball c ε ∪ ball c' ε', dist x u < π := by
        rintro x (hx | hx)
        · have h5 := dist_triangle_right x u c
          have h6 := mem_ball.1 hx
          linarith
        · have h5 := dist_triangle_right x u c'
          have h6 := mem_ball.1 hx
          linarith
      intro x hx1 y hy1
      have h4 := im_near (x := x) (y := y)
      have h5 := dist_triangle_right x y u
      linarith [hx x hx1, hx y hy1]) (hm.mono_left hsub) (hm.mono_left hsub') (fun x hx => hβ x (hsub hx)) (fun x hx => hβ x (hsub' hx))
    (reads_epsilon hq hz h1 h2) (reads_epsilon hq hz' h1' h2')
  have hread : ∀ (c z : ℂ) (δ η ε : ℝ), η < ε → 2 * ε < π → ball c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 x'} → ∀ (φ : DiskField) (h : Fld I.window),
      restrictField (collar I x') h = toCollar p I x' φ →
      I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h =
        (Classical.epsilon (N79_1Angle.Reads p.q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z)
          (moveField (around (win (ball c η)) z) z 0 (pullAdd (win (ball c η)) (stubMap I) (fun w => stripArg p I w + pathAngle p s * chi p.q) φ))).map (translate z) := by
    intro c z δ η ε b1 b2 b3 φ h hh
    have hpt : points (win (ball c η)) = ball c η := N79_1.points_disc _ _
    have hc1 : ball c η ⊆ {u : ℂ | u.re ∈ Ioo 0 x'} := (ball_subset_ball b1.le).trans b3
    have hc2 : points (win (ball c η)) ⊆ I.openStrip := fun u hu => ⟨(hc1 (hpt ▸ hu)).1, (hc1 (hpt ▸ hu)).2.trans hx.2⟩
    have hmv : MapsTo (fun w => w + z) (points (around (win (ball c η)) z)) (points (win (ball c η))) := fun u hu => by
      rw [N79_1.around_disc, N79_1.points_disc, mem_ball_iff_norm] at hu
      rw [hpt, mem_ball_iff_norm, ← sub_sub_eq_add_sub]; exact hu
    unfold localRay
    rw [move_shift hmv, angular_is_read hp hI hs ht hx (by linarith) hc1 hh, ← pull_const (hd.mono hc2)
      (hinj' _ hc2 (by rw [hpt]; exact ball_flat (by linarith))) (hm.mono_left hc2) (fun u hu => (hβ0 u (hc2 hu)).1.continuousAt.continuousWithinAt)]
    rfl
  filter_upwards [key] with φ hφ h hh
  rw [hread c z δ η ε h2 h3 hU φ h hh, hread c' z' δ' η' ε' h2' h3' hU' φ h hh]
  exact hφ

/-- The angle term of the turn, with the angle of the line. -/
def turnAS (s : Bool) (p : PairParameters) (v : ℂ) : ℝ := turnA p v + pathAngle p s * chi p.q

theorem turnAS_cont (s : Bool) (p : PairParameters) (S : Set ℂ) : ContinuousOn (turnAS s p) S := by
  unfold turnAS turnA; exact continuousOn_const

/-- The ray in a small disc of the strip, read from the field in the half disc of the edge. -/
def rayInS (s : Bool) (p : PairParameters) (c₁ z : ℂ) (δ η ε₁ : ℝ) {X : Window} (K : Fld X) : Curve :=
  (Classical.epsilon (N79_1Angle.Reads p.q (win (ball c₁ δ)) (win (ball c₁ η)) (win (ball c₁ ε₁)) z)
    (moveField (around (win (ball c₁ η)) z) z 0 (pullAdd (win (ball c₁ η)) (fun v => Complex.I * v) (turnAS s p) K))).map (translate z)

/-- **The ray of the strip.** -/
theorem rayInS_edge (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) {c₁ z : ℂ} {δ η ε₁ : ℝ} (hb : ball c₁ η ⊆ stripHalf c ε)
    (h : Fld I.window) : rayInS s p c₁ z δ η ε₁ (I.edgeField p h c ε) =
      I.localRay p s (win (ball c₁ δ)) (win (ball c₁ η)) (win (ball c₁ ε₁)) z h := by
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
  have hmv : MapsTo (fun w => w + z) (points (around (win (ball c₁ η)) z)) (points (win (ball c₁ η))) := fun u hu => by
    rw [N79_1.around_disc, N79_1.points_disc, mem_ball_iff_norm] at hu
    rw [hpt, mem_ball_iff_norm, ← sub_sub_eq_add_sub]; exact hu
  have key' : pullAdd (win (ball c₁ η)) (fun v => Complex.I * v) (turnAS s p) (I.edgeField p h c ε) =
      shift (I.angularField p h (win (ball c₁ η))) (pathAngle p s * chi p.q) := by
    rw [← key]
    exact pull_const (by fun_prop) (mul_inj _) (fun v hv => maps_half (hb (hpt ▸ hv))) (turnA_cont p _) _ _
  unfold rayInS localRay
  rw [key', move_shift hmv (pathAngle p s * chi p.q)]
  rfl

/-- The ray is read in the half disc. -/
theorem rayInS_restrict {c₁ z : ℂ} {δ η ε₁ : ℝ} (hb : ball c₁ η ⊆ stripHalf c ε) (g : HField) :
    rayInS s p c₁ z δ η ε₁ (restrictField (halfDisc c ε) g) = rayInS s p c₁ z δ η ε₁ g := by
  have hpt : points (win (ball c₁ η)) = ball c₁ η := N79_1.points_disc _ _
  unfold rayInS
  rw [N27_5.pullAdd_restrict_left (N79_1Clo.halfDisc_le c ε) (by fun_prop) (mul_inj _) (fun v hv => maps_half (hb (hpt ▸ hv))) (turnAS_cont s p _)]

/-- **The ray of the turned field.** -/
theorem rayInS_disc (x : ℝ) {c₁ z : ℂ} {δ η ε₁ : ℝ} (hb : ball c₁ η ⊆ {w : ℂ | 0 < w.re}) (g : HField) :
    discRay p.q c₁ z δ η ε₁ (pullAdd rightW (localCoord (InverseOn (turnF x) half))
      (fun v => chi p.q * (fun _ => -(π / 2)) (localCoord (InverseOn (turnF x) half) v)) (mvf p.q x (pathAngle p s) g)) =
      rayInS s p c₁ z δ η ε₁ g := by
  obtain ⟨-, C⟩ := conf_window (turn_ext x).1 (turn_lift x)
  have hpt : points (win (ball c₁ η)) = ball c₁ η := N79_1.points_disc _ _
  have hle : win (ball c₁ η) ≤ rightW := by
    change points _ ⊆ points _
    rw [hpt, points_right]; exact hb
  unfold discRay rayInS mvf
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
    · simp only [turnAS, turnA]; ring
  · show 0 < (u + x).im
    have : 0 < u.im := hu
    simpa using this

end IGBlueprint.Lib.N79_1Sty
