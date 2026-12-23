import IGBlueprint.Lib.N65_4FinICon
import IGBlueprint.Lib.N65_3FinLan
import IGBlueprint.Lib.N59_1FinCut
import IGBlueprint.Lib.N43_3FinChoWrd

/-!
# Node 65.4, `RideStep`: the receiver at a contact with the old lap

`exists_rcv`: at a contact of the next level (`StageAt`) whose image is in the open half-plane, the chart of the stage followed by `outChart d` is a receiver for the contact rule.
The wall is the listed ray of `WallAt`. The turns of the angle go into the lift of the argument.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N64_3Fin (outChart outLift chartStep centered_root)
open IGBlueprint.Lib.N65_3Fin (lray near near_of)
open QuantumZipper (Hbar)

theorem hbar_im {z : ℂ} : z ∈ Hbar ↔ 0 ≤ z.im := Iff.rfl

theorem pt_cl {z : ℂ} (h : z ∈ Hbar) : pt z ∈ closure half := N59_2Fin.pt_mem_closure h

/-- The rim is the closed half disc. -/
theorem rim_sub {R : Receiver} {p : Sph} (hp : p ∈ R.rim) : ∃ z ∈ Hbar, ‖z - R.center‖ ≤ R.radius ∧ p = pt z := by
  have hc : IsCompact (Hbar ∩ closedBall (R.center : ℂ) R.radius) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have h1 : R.rim ⊆ pt '' (Hbar ∩ closedBall (R.center : ℂ) R.radius) := by
    refine closure_minimal ?_ (hc.image OnePoint.continuous_coe).isClosed
    rintro _ ⟨z, hz, rfl⟩
    rw [N62_8Fin.cap_points] at hz
    exact ⟨z, ⟨le_of_lt (show (0 : ℝ) < z.im from hz.1), ball_subset_closedBall hz.2⟩, rfl⟩
  obtain ⟨z, ⟨h2, h3⟩, rfl⟩ := h1 hp
  exact ⟨z, h2, by rwa [← dist_eq_norm], rfl⟩

/-- Whole turns do not change an angle. -/
theorem argOf_sub_turn {a : ℝ} {z : ℂ} (h : ArgOf a z) (n : ℤ) : ArgOf (a - n * (2 * π)) z := by
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  rw [show ((a - n * (2 * π) : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I - n * (2 * π * Complex.I) by push_cast; ring, Complex.exp_sub,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- The cumulative is constant near a point which is no mark. -/
theorem cum_marks {w : Word} (hw : w.ordered) {e : Side} {x : ℝ} (hx : x ∈ e.ray) (hb : x ∉ w.marks) : ∀ᶠ z in 𝓝 x, w.cum e |z| = w.cum e |x| := by
  have h4 : ∀ᶠ z in 𝓝 x, z ∈ e.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
  have h5 : ∀ᶠ z in 𝓝 x, z ∉ w.marks := (N7_1H.finite_marks w).isClosed.isOpen_compl.mem_nhds hb
  filter_upwards [h4, h5, N42_1Fin.heights_near 1 w hb] with z h6 h7 h8
  rw [N42_1Fin.cum_heights one_pos hw h6 h7, N42_1Fin.cum_heights one_pos hw hx hb, h8]

/-- The chart of the old lap on the open half-plane. -/
structure Lapped (d : Fusion) : Prop where
  cont : ContinuousOn (outChart d) (closure half)
  pt_ : ∀ z ∈ H, outChart d (pt z) = pt (localCoord (outChart d) z)
  diff : DifferentiableOn ℂ (localCoord (outChart d)) H
  inj : InjOn (localCoord (outChart d)) H
  maps : MapsTo (localCoord (outChart d)) H H
  lift : Lift H (localCoord (outChart d)) (outLift d)
  fld : centeredOut (dual d.K) (lowField d) = coordField hWin (localCoord (outChart d)) (outLift d) (chi (dual d.K)) (originalField d)

theorem lapped {d : Fusion} (hC : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) : Lapped d := by
  obtain ⟨-, -, -, c4, c5, c6, c7, -, c9⟩ := chartStep d hC
  set F := localCoord (outChart d) with hF
  have hFpt : ∀ z ∈ H, outChart d (pt z) = pt (F z) := fun z hz => (N59_1Fin.half_val (c6 ⟨_, ⟨z, hz, rfl⟩, rfl⟩)).symm
  refine ⟨c4, hFpt, fun z hz => (c5.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [hFpt z hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt,
    fun z hz w hw e => N62_8Fin.pt_inj (c5.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by rw [hFpt z hz, hFpt w hw]; exact congrArg pt e)), fun z hz => ?_, c7, ?_⟩
  · obtain ⟨w, hw, e⟩ := c6 ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hFpt z hz] at e
    have h1 : w = F z := N62_8Fin.pt_inj e
    exact (h1 ▸ hw : F z ∈ H)
  · exact (centered_root (K := d.K) (Fusion.unsigned d)).trans c9

/-- **The field of the next level in the chart of the old lap**, with an angle. -/
theorem Lapped.low {d : Fusion} (h : Lapped d) (c φ : ℝ) :
    shift (centeredOut (dual d.K) (lowField d)) ((φ + c) * chi (dual d.K)) =
      coordField hWin (localCoord (outChart d)) (fun z => outLift d z - c) (chi (dual d.K)) (shift (originalField d) (φ * chi (dual d.K))) := by
  have h2 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := localCoord (outChart d)) (g := fun z => -chi (dual d.K) * outLift d z)
    (g' := fun z => -chi (dual d.K) * (outLift d z - c)) h.diff h.inj h.maps (continuousOn_const.mul h.lift.1) (φ * chi (dual d.K))
    (-(c * chi (dual d.K))) (fun z _ => by ring) (originalField d)
  rw [h.fld]
  refine Eq.trans ?_ h2.symm
  unfold coordField
  congr 1; ring

/-- The receiver: the chart of the stage, followed by the chart of the old lap. -/
def rcv (d : Fusion) (f : ℂ → ℂ) (θ : ℂ → ℝ) (c v r : ℝ) : Receiver :=
  ⟨v, r, (Fusion.side d).opp, fun p => outChart d (atInfinity f p), fun z => outLift d (f z) + θ z - c⟩

theorem rcv_pt {d : Fusion} {f : ℂ → ℂ} {θ : ℂ → ℝ} {c v r : ℝ} (z : ℂ) : (rcv d f θ c v r).F (pt z) = outChart d (pt (f z)) := rfl

/-- What a contact needs apart from the clocks (`Faced`). -/
structure Ported (d : Fusion) (s : Side) (i : ℕ) (w : Word) (X : Stage) (G : HField) (f : ℂ → ℂ) (v : ℝ) (R : Receiver) (q : ℝ) (ρ : ℝ → ℝ) : Prop where
  pos : 0 < R.radius
  low : -2 < q
  read : OpenReading w R.s R.base q
  cont : ContinuousOn R.F R.rim
  inj : InjOn R.F R.rim
  diff : DifferentiableOn ℂ (localCoord R.F) (points R.cap)
  lift : Lift (points R.cap) (localCoord R.F) R.arg
  trans : R.transports (dual d.K) s.θ (originalField d) (heldOf w X G)
  mid : v ∈ R.base
  wcont : ContinuousOn ρ R.base
  wmono : StrictMonoOn (fun x => R.s.sign * ρ x) R.base
  wall : ∀ x ∈ R.base, ρ x ∈ (lray d (Fusion.side d) i).I ∧ R.F (realPt x) = pt ((lray d (Fusion.side d) i).pos (ρ x))
  map : ∀ z, R.F (pt z) = outChart d (pt (f z))
  near : ∃ r > 0, ∀ z ∈ Hbar, ‖z - v‖ < r → pt z ∈ R.rim

theorem exists_rcv {d : Fusion} (hC : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) {E : Set (Word × (Stage × HField))} {s : Side} {m : ℕ} {Y : Curve}
    {t y : ℝ} {w : Word} {X : Stage} {G : HField} {f : ℂ → ℂ} {θ : ℂ → ℝ} {v r ε : ℝ} {κ : ℝ → ℝ} {i : ℕ}
    (S : StageAt E (dual d.K) (turnAngle s (Fusion.side d).opp m) (centeredOut (dual d.K) (lowField d)) Y (Fusion.side d).opp t y w X G f θ v r ε κ)
    (ho : w.ordered) (hW : WallAt d y i) (hin : outChart d (realPt y) ∈ half) : ∃ R q ρ, Ported d s i w X G f v R q ρ := by
  have hL := lapped hC
  obtain ⟨δ, hδ, b, hl, b1, b2, b3⟩ := hW
  obtain ⟨δ', hδ', L, W⟩ := N65_3Fin.land_joint hC hδ hl b1 b2 b3
  have hP := S.plate
  have hfH : ∀ z ∈ Hbar, f z ∈ Hbar := fun z hz => hP.maps hz
  have hvH : (v : ℂ) ∈ Hbar := by show 0 ≤ ((v : ℝ) : ℂ).im; simp
  -- the points near `y` go to the open half-plane
  obtain ⟨r₁, hr₁, h1⟩ : ∃ r₁ > 0, ∀ z ∈ Hbar, ‖z - y‖ < r₁ → outChart d (pt z) ∈ half := by
    have hc : ContinuousWithinAt (fun z : ℂ => outChart d (pt z)) Hbar (y : ℂ) :=
      (hL.cont _ (pt_cl (by show 0 ≤ ((y : ℝ) : ℂ).im; simp))).comp OnePoint.continuous_coe.continuousWithinAt fun z hz => pt_cl hz
    obtain ⟨r₁, hr₁, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hc (N60_1Fin.half_open.mem_nhds hin))
    exact ⟨r₁, hr₁, fun z hz hzr => h2 ⟨by rwa [mem_ball, dist_eq_norm], hz⟩⟩
  -- the chart of the stage is continuous at `v`
  set e := min r₁ (min δ δ') with he
  have he0 : 0 < e := lt_min hr₁ (lt_min hδ hδ')
  obtain ⟨r₂, hr₂, h2⟩ : ∃ r₂ > 0, ∀ z ∈ Hbar, ‖z - v‖ < r₂ → ‖f z - y‖ < e := by
    obtain ⟨r₂, hr₂, h3⟩ := Metric.continuousWithinAt_iff.1 (hP.cont _ hvH) e he0
    refine ⟨r₂, hr₂, fun z hz hzr => ?_⟩
    have := h3 hz (by rwa [dist_eq_norm])
    rwa [S.at_, dist_eq_norm] at this
  obtain ⟨r₃, hr₃, h3⟩ := S.real
  obtain ⟨r₄, hr₄, h4⟩ := Metric.eventually_nhds_iff.1 (cum_marks ho S.side S.free)
  have hv0 : 0 < |v| := abs_pos.2 fun h => N7_2Fin.ray_ne S.side h
  set ρ := min (min r₂ r₃) (min r₄ |v|) / 2 with hρ
  have hm : 0 < min (min r₂ r₃) (min r₄ |v|) := lt_min (lt_min hr₂ hr₃) (lt_min hr₄ hv0)
  have hρ0 : 0 < ρ := half_pos hm
  have a2 : ρ < r₂ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a3 : ρ < r₃ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have a4 : ρ < r₄ := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a5 : ρ < |v| := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hfe : ∀ z ∈ Hbar, ‖z - v‖ ≤ ρ → ‖f z - y‖ < e := fun z hz hr => h2 z hz (hr.trans_lt a2)
  have hreal : ∀ x : ℝ, |x - v| ≤ ρ → f x = ((f x).re : ℝ) := fun x hx =>
    Complex.ext rfl (h3 x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩)
  have hmono : StrictMonoOn (fun x : ℝ => (f x).re) (Ioo (v - r₃) (v + r₃)) := N59_1Fin.real_strict hP fun u hu => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hu
    exact h3 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hI : ∀ x : ℝ, |x - v| ≤ ρ → x ∈ Ioo (v - r₃) (v + r₃) := fun x hx => ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
  -- the chart of the stage is injective on the closed half disc
  have hfi : ∀ z ∈ Hbar, ‖z - v‖ ≤ ρ → ∀ z' ∈ Hbar, ‖z' - v‖ ≤ ρ → f z = f z' → z = z' := by
    have cs : ∀ z ∈ Hbar, ‖z - v‖ ≤ ρ → z ∈ H ∨ ∃ x : ℝ, z = x ∧ |x - v| ≤ ρ := fun z hz hr => by
      rcases (hbar_im.1 hz).lt_or_eq with h | h
      · exact Or.inl h
      · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h.symm
        rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hr
        exact Or.inr ⟨z.re, e, hr⟩
    have mix : ∀ z ∈ H, ∀ x : ℝ, |x - v| ≤ ρ → f z ≠ f x := fun z hz x hx h => by
      have h5 : 0 < (f z).im := hP.up hz
      rw [h, hreal x hx, Complex.ofReal_im] at h5
      exact lt_irrefl _ h5
    intro z hz hr z' hz' hr' h
    rcases cs z hz hr with h5 | ⟨x, rfl, hx⟩ <;> rcases cs z' hz' hr' with h6 | ⟨x', rfl, hx'⟩
    · exact hP.inj h5 h6 h
    · exact absurd h (mix z h5 x' hx')
    · exact absurd h.symm (mix z' h6 x hx)
    · rw [hmono.injOn (hI x hx) (hI x' hx') (congrArg Complex.re h)]
  set c := (Fusion.side d).opp.sign * (2 * π * m) with hc
  set R := rcv d f θ c v ρ with hR
  have hcap : points R.cap ⊆ H := by rw [N62_8Fin.cap_points]; exact inter_subset_left
  have hrim : ∀ p ∈ R.rim, ∃ z ∈ Hbar, ‖z - v‖ ≤ ρ ∧ p = pt z := fun p hp => rim_sub hp
  have hmaps : MapsTo R.F R.rim (onSphere hWin) := fun p hp => by
    obtain ⟨z, hz, hr, rfl⟩ := hrim p hp
    exact h1 _ (hfH z hz) ((hfe z hz hr).trans_le (min_le_left _ _))
  have hnear : ∀ z ∈ Hbar, ‖z - v‖ ≤ ρ → f z ∈ near y δ' := fun z hz hr =>
    near_of (hfH z hz) ((hfe z hz hr).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hbase : ∀ x ∈ R.base, |x - v| ≤ ρ := fun x hx => abs_le.2 ⟨by have : v - ρ < x := hx.1; linarith, by have : x < v + ρ := hx.2; linarith⟩
  have hfb : ∀ x ∈ R.base, (f x).re ∈ Ioo (y - min δ δ') (y + min δ δ') := fun x hx => by
    have h5 := hfe x (by show 0 ≤ ((x : ℝ) : ℂ).im; simp) (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hbase x hx)
    rw [hreal x (hbase x hx), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5
    have h6 := abs_lt.1 (h5.trans_le (min_le_right _ _))
    exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have hfb1 : ∀ x ∈ R.base, (f x).re ∈ Ioo (y - δ) (y + δ) := fun x hx =>
    Ioo_subset_Ioo (by linarith [min_le_left δ δ']) (by linarith [min_le_left δ δ']) (hfb x hx)
  have hfb2 : ∀ x ∈ R.base, (f x).re ∈ Ioo (y - δ') (y + δ') := fun x hx =>
    Ioo_subset_Ioo (by linarith [min_le_right δ δ']) (by linarith [min_le_right δ δ']) (hfb x hx)
  have hlift : Lift H (fun z => localCoord (outChart d) (f z)) (fun z => outLift d (f z) + θ z) :=
    N14_1.lift_comp_on QuantumZipper.isOpen_H QuantumZipper.isOpen_H hL.diff hP.hol hP.up hL.lift hP.lift
  have hF : ContinuousOn R.F R.rim := by
    intro p hp
    obtain ⟨z, hz, hr, rfl⟩ := hrim p hp
    have k1 : ContinuousWithinAt value R.rim (pt z) := (N1_1.continuousAt_value z).continuousWithinAt
    have k2 : ContinuousWithinAt (fun p => f (value p)) R.rim (pt z) := ContinuousWithinAt.comp (t := Hbar) (f := value) (g := f)
      (hP.cont z hz) k1 fun p hp => by obtain ⟨z', hz', -, rfl⟩ := hrim p hp; exact hz'
    have k3 : ContinuousWithinAt (fun p => outChart d (pt (f (value p)))) R.rim (pt z) := ContinuousWithinAt.comp (t := closure half)
      (f := fun p => pt (f (value p))) (g := outChart d) (hL.cont _ (pt_cl (hfH z hz)))
      (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt k2) fun p hp => by
        obtain ⟨z', hz', -, rfl⟩ := hrim p hp; exact pt_cl (hfH z' hz')
    exact k3.congr (fun p hp => by obtain ⟨z', -, -, rfl⟩ := hrim p hp; rfl) rfl
  refine ⟨R, w.cum (Fusion.side d).opp |v|, fun x => b (f x).re, hρ0, S.read, ⟨isOpen_Ioo, isConnected_Ioo (by show v - ρ < v + ρ; linarith), fun x hx => ?_, fun x hx => ?_⟩,
    hF, fun p hp p' hp' h => ?_, ?_, ?_, ⟨hmaps, ?_⟩, ⟨by show v - ρ < v; linarith, by show v < v + ρ; linarith⟩, ?_, fun x hx x' hx' hxx => ?_, fun x hx => ?_,
    rcv_pt, ρ, hρ0, fun z hz hr => N62_8Fin.mem_rim (d := R) hρ0 hz hr.le⟩
  · have h5 := abs_le.1 (hbase x hx)
    have h6 : 0 < (Fusion.side d).opp.sign * v := S.side
    show 0 < (Fusion.side d).opp.sign * x
    cases hs : (Fusion.side d).opp <;> rw [hs] at h6 <;> simp only [Side.sign] at h6 ⊢
    · rw [abs_of_neg (by linarith)] at a5; linarith [h5.2]
    · rw [abs_of_pos (by linarith)] at a5; linarith [h5.1]
  · exact h4 (by rw [Real.dist_eq]; exact (hbase x hx).trans_lt a4)
  · obtain ⟨z, hz, hr, rfl⟩ := hrim p hp
    obtain ⟨z', hz', hr', rfl⟩ := hrim p' hp'
    rw [hfi z hz hr z' hz' hr' (L.inj (hnear z hz hr) (hnear z' hz' hr') (congrArg value h))]
  · exact (hL.diff.comp hP.hol hP.up).mono hcap
  · refine ⟨((hlift.1.sub continuousOn_const).mono hcap), fun z hz => ?_⟩
    have h5 := argOf_sub_turn (hlift.2 z (hcap hz)) ((Fusion.side d).opp.select (-(m : ℤ)) (m : ℤ))
    have h6 : (((Fusion.side d).opp.select (-(m : ℤ)) (m : ℤ) : ℤ) : ℝ) * (2 * π) = c := by
      rw [hc]; cases (Fusion.side d).opp <;> simp [Side.select, Side.sign] <;> ring
    rw [h6] at h5
    exact h5
  · have k1 : G = coordField hWin (fun z => localCoord (outChart d) (f z)) (fun z => outLift d (f z) + θ z - c) (chi (dual d.K))
        (shift (originalField d) (s.θ * chi (dual d.K))) := by
      rw [S.fld, show turnAngle s (Fusion.side d).opp m = s.θ + c from rfl, hL.low c s.θ]
      exact N14_1.coordField_comp_on (chi (dual d.K)) hL.diff hL.inj hL.maps (hL.lift.1.sub continuousOn_const) hP.hol hP.inj hP.up hP.lift.1
        (fun _ _ => rfl) (fun z _ => by show outLift d (f z) - c + θ z = _; ring) _
    show restrictField R.cap G = _
    rw [k1]
    exact N27_5FinHR.restrict_pull (U := hWin) (A := R.cap) (B := hWin) hcap (hL.diff.comp hP.hol hP.up) (hL.inj.comp hP.inj hP.up)
      (hL.maps.comp hP.up) (continuousOn_const.mul (hlift.1.sub continuousOn_const)) _
  · refine b1.comp (Complex.continuous_re.comp_continuousOn ((hP.cont.comp Complex.continuous_ofReal.continuousOn fun x _ => ?_).mono (subset_univ _))) hfb1
    show 0 ≤ ((x : ℝ) : ℂ).im; simp
  · exact b2 (hfb1 x hx) (hfb1 x' hx') (hmono (hI x (hbase x hx)) (hI x' (hbase x' hx')) hxx)
  · refine ⟨(W.mem _ (hfb2 x hx)).1, ?_⟩
    rw [b3 _ (hfb1 x hx)]
    show outChart d (pt (f x)) = outChart d (pt (((f x).re : ℝ) : ℂ))
    rw [← hreal x (hbase x hx)]

end IGBlueprint.Lib.N65_4Fin
