import IGBlueprint.Lib.N5_3FinBase
import IGBlueprint.Lib.N5_3LiftOrder

/-! A pocket chart in round coordinates, and its calibrated divided-difference lift. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint IGBlueprint.Lib.N4_2
open IGBlueprint.Lib.N5_3LiftBase IGBlueprint.Lib.N5_3LiftDivide IGBlueprint.Lib.N5_3LiftTransport
open IGBlueprint.Lib.N5_3LiftRoundBase
open QuantumZipper.CA (cayley cayleyInv)

variable {c : Curve} {p : Pocket}

/-- The pocket chart read in round coordinates on both sides. -/
def roundChart (p : Pocket) (z : ℂ) : ℂ := toRound (p.chart (ofRound z))

theorem closure_unit : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero

theorem mem_closure_unit {z : ℂ} : z ∈ closure (ball (0:ℂ) 1) ↔ ‖z‖ ≤ 1 := by
  rw [closure_unit,mem_closedBall_zero_iff]

theorem chart_closed (hp : p.ofChord c) : MapsTo p.chart (closure half) (closure half) := fun z hz => by
  have h : p.chart z ∈ closure (onSphere p.dom) :=
    N6_6Region.dom_in hp |> fun _ => (N6_6Branch.closed_image hp) ▸ mem_image_of_mem _ hz
  exact closure_mono ((N6_6Region.dom_in hp).trans diff_subset) h

theorem round_cont (hp : p.ofChord c) : ContinuousOn (roundChart p) (closure (ball (0:ℂ) 1)) := by
  refine continuousOn_toRound.comp ((chart_cont hp).comp (closure_unit ▸ continuousOn_ofRound)
    fun z hz => ofRound_mem (mem_closure_unit.1 hz)) fun z hz => ?_
  exact chart_closed hp (ofRound_mem (mem_closure_unit.1 hz))

theorem round_inj (hp : p.ofChord c) : InjOn (roundChart p) (closure (ball (0:ℂ) 1)) := by
  intro z hz w hw h
  have hz' := ofRound_mem (mem_closure_unit.1 hz)
  have hw' := ofRound_mem (mem_closure_unit.1 hw)
  have e := chart_inj hp hz' hw' (injOn_toRound (chart_closed hp hz') (chart_closed hp hw') h)
  rw [← toRound_ofRound z,e,toRound_ofRound]

theorem round_maps (hp : p.ofChord c) :
    MapsTo (roundChart p) (closure (ball (0:ℂ) 1)) (closure (ball (0:ℂ) 1)) := fun _ hz =>
  mem_closure_unit.2 (norm_toRound (chart_closed hp (ofRound_mem (mem_closure_unit.1 hz))))

theorem round_eq (hp : p.ofChord c) :
    EqOn (roundChart p) (cayley ∘ localCoord p.chart ∘ cayleyInv) (ball (0:ℂ) 1) := by
  intro z hz
  have h := upper_finite hp (QuantumZipper.CA.cayleyInv_mem_H hz)
  unfold roundChart
  rw [ofRound_ball hz]
  change _ = cayley (value (p.chart (pt (cayleyInv z))))
  generalize p.chart (pt (cayleyInv z)) = q at h ⊢
  induction q using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl

theorem round_ball (hp : p.ofChord c) : MapsTo (roundChart p) (ball (0:ℂ) 1) (ball (0:ℂ) 1) := by
  intro z hz
  rw [round_eq hp hz]
  exact QuantumZipper.CA.cayley_mem_ball ((N4_5J.pocket_facts hp).2.1 (QuantumZipper.CA.cayleyInv_mem_H hz))

theorem round_diff (hp : p.ofChord c) : DifferentiableOn ℂ (roundChart p) (ball (0:ℂ) 1) := by
  refine DifferentiableOn.congr (f := cayley ∘ localCoord p.chart ∘ cayleyInv) ?_ (round_eq hp)
  intro z hz
  have h1 := QuantumZipper.CA.cayleyInv_mem_H hz
  have h2 := (N4_5J.pocket_facts hp).2.1 h1
  have hne : z ≠ 1 := fun h => by subst h; simp at hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.comp z (QuantumZipper.CA.differentiableAt_cayley
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (show 0 < Complex.im _ from h2).le)) ?_
  exact ((N4_5J.pocket_facts hp).1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds h1)).comp z
    (QuantumZipper.CA.differentiableAt_cayleyInv hne)

theorem round_real (hp : p.ofChord c) {u : ℝ} (hu : u ∈ p.side.ray) :
    roundChart p (cayley (u:ℂ)) = cayley (p.atReal u : ℂ) := by
  unfold roundChart
  rw [show cayley (u:ℂ) = toRound (realPt u) from rfl,
    ofRound_toRound (N9_8.realPt_mem_closure_half u),(coord_base hp hu).1]
  rfl

theorem round_neg_one : roundChart p (-1) = toRound (p.chart (pt 0)) := by
  have h : ofRound (-1) = pt 0 := by
    rw [← toRound_zero,ofRound_toRound]
    simpa [realPt] using N9_8.realPt_mem_closure_half 0
  rw [roundChart,h]

theorem round_one : roundChart p 1 = toRound (p.chart pole) := by
  rw [roundChart,show ofRound 1 = pole from ite_eq_left rfl]

theorem ray_abs (s : Side) {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    s.sign * r ∈ s.ray ∧ s.sign * t ∈ s.ray := by
  have h := N6_6.sign_mul_self s
  constructor
  · change 0 < s.sign * (s.sign * r); rw [← mul_assoc,h,one_mul]; exact hr
  · change 0 < s.sign * (s.sign * t); rw [← mul_assoc,h,one_mul]; exact hr.trans hrt

/-- The base coordinate increases away from the origin. -/
theorem atReal_outward (hp : p.ofChord c) {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    |p.atReal (p.side.sign * r)| < |p.atReal (p.side.sign * t)| := by
  obtain ⟨h1,h2⟩ := ray_abs p.side hr hrt
  have a := (coord_base hp h1).2.2
  have b := (coord_base hp h2).2.2
  have hm := atReal_mono hp
  cases hs : p.side with
  | left =>
    rw [hs] at h1 h2 a b hm
    simp only [Side.ray,Side.sign,mem_ofPred_eq] at a b h1 h2
    rw [abs_of_neg (by simpa [Side.sign] using a),abs_of_neg (by simpa [Side.sign] using b)]
    exact neg_lt_neg (hm h2 h1 (by simp [Side.sign,hrt]))
  | right =>
    rw [hs] at h1 h2 a b hm
    simp only [Side.ray,Side.sign,mem_ofPred_eq] at a b h1 h2
    rw [abs_of_pos (by simpa [Side.sign] using a),abs_of_pos (by simpa [Side.sign] using b)]
    exact hm h1 h2 (by simp [Side.sign,hrt])

theorem tendsto_round_end (hp : p.ofChord c) :
    Tendsto (fun r : ℝ => (toRound (p.chart (realPt (p.side.sign * r)))).re) atTop
      (𝓝 (roundChart p 1).re) := by
  rw [round_one]
  have h1 : Tendsto (fun r : ℝ => realPt (p.side.sign * r)) atTop (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨N1_1.tendsto_pole_of_norm ?_,
      Eventually.of_forall fun r => N9_8.realPt_mem_closure_half _⟩
    have e : (fun r : ℝ => ‖((p.side.sign * r : ℝ):ℂ)‖) = fun r => |r| := by
      funext r
      rw [norm_real,Real.norm_eq_abs,abs_mul]
      cases p.side <;> simp [Side.sign]
    rw [e]; exact tendsto_abs_atTop_atTop
  have h2 := (continuousOn_toRound.comp (chart_cont hp) (chart_closed hp)) pole N17_2Chart.pole_mem
  exact (continuous_re.tendsto _).comp (h2.tendsto.comp h1)

theorem tendsto_round_start (hp : p.ofChord c) :
    Tendsto (fun r : ℝ => (toRound (p.chart (realPt (p.side.sign * r)))).re) (𝓝[>] 0)
      (𝓝 (roundChart p (-1)).re) := by
  rw [round_neg_one]
  have h1 : Tendsto (fun r : ℝ => realPt (p.side.sign * r)) (𝓝[>] 0) (𝓝[closure half] (pt 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall fun r => N9_8.realPt_mem_closure_half _⟩
    have h : Continuous fun r : ℝ => realPt (p.side.sign * r) :=
      OnePoint.continuous_coe.comp (continuous_ofReal.comp (continuous_const.mul continuous_id))
    have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [realPt] using h'
  have h0 : pt 0 ∈ closure half := by simpa [realPt] using N9_8.realPt_mem_closure_half 0
  have h2 := (continuousOn_toRound.comp (chart_cont hp) (chart_closed hp)) _ h0
  exact (continuous_re.tendsto _).comp (h2.tendsto.comp h1)

theorem round_ends_re (hp : p.ofChord c) : (roundChart p (-1)).re < (roundChart p 1).re := by
  have hm {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
      (toRound (p.chart (realPt (p.side.sign * r)))).re <
        (toRound (p.chart (realPt (p.side.sign * t)))).re := by
    obtain ⟨h1,h2⟩ := ray_abs p.side hr hrt
    rw [(coord_base hp h1).1,(coord_base hp h2).1]
    exact real_re_lt (atReal_outward hp hr hrt)
  have h1 : (roundChart p (-1)).re ≤ (toRound (p.chart (realPt (p.side.sign * 1)))).re := by
    refine le_of_tendsto (tendsto_round_start hp) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr using (hm hr.1 hr.2).le
  have h2 : (toRound (p.chart (realPt (p.side.sign * 2)))).re ≤ (roundChart p 1).re := by
    refine ge_of_tendsto (tendsto_round_end hp) ?_
    filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr using (hm two_pos hr).le
  exact h1.trans_lt ((hm one_pos one_lt_two).trans_le h2)

/-- A round-coordinate divided-difference lift of a pocket chart, calibrated on the genuine base. -/
structure PocketLift (p : Pocket) (B : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn B (ball (0:ℂ) 1 ×ˢ ball (0:ℂ) 1)
  arg : ∀ q ∈ ball (0:ℂ) 1 ×ˢ ball (0:ℂ) 1, ArgOf (B q) (dd (roundChart p) q.1 q.2)
  diag : ∀ z ∈ ball (0:ℂ) 1, B (z,z) =
    cayleyCorrection (localCoord p.chart (cayleyInv z)) (localCoord p.chart (cayleyInv z)) +
      p.arg (cayleyInv z) - cayleyCorrection (cayleyInv z) (cayleyInv z)
  ends : extendFrom (ball (0:ℂ) 1 ×ˢ ball (0:ℂ) 1) B (-1,1) =
    Complex.arg (roundChart p 1 - roundChart p (-1))

theorem exists_pocketLift (hp : p.ofChord c) : ∃ B, PocketLift p B := by
  obtain ⟨hf,hm,hi,-,ha⟩ := N4_5J.pocket_facts hp
  have hLift := hp.2.2.2.2.2.2.2.2.2.1
  obtain ⟨b,hb,hb',hd⟩ := exists_dd_lift InteractingSLE.convex_H QuantumZipper.isOpen_H
    (z₀ := I) (show 0 < I.im by simp) hf hi (fun z hz => (hLift.2 z hz).1) hLift
  obtain ⟨B,hB,hB',hform⟩ := N5_3LiftRoundChart.exists_round_dd_lift hf hm hi hb hb'
  have hBarg : ∀ q ∈ ball (0:ℂ) 1 ×ˢ ball (0:ℂ) 1, ArgOf (B q) (dd (roundChart p) q.1 q.2) := fun q hq => by
    rw [N5_3LiftComposition.dd_eq_of_eqOn isOpen_ball (round_eq hp) q hq]
    exact hB' q hq
  refine ⟨B,hB,hBarg,fun z hz => ?_,?_⟩
  · rw [hform (z,z) ⟨hz,hz⟩,hd _ (QuantumZipper.CA.cayleyInv_mem_H hz)]
  let S := {q : ℂ × ℂ | ∃ r t : ℝ, 0 < r ∧ r < t ∧
    q = (cayley ((p.side.sign*r : ℝ) : ℂ), cayley ((p.side.sign*t : ℝ) : ℂ))}
  have hσ : |p.side.sign| = 1 := by cases p.side <;> simp [Side.sign]
  have hreal (x : ℝ) : cayley (x:ℂ) ∈ closure (ball (0:ℂ) 1) :=
    mem_closure_unit.2 (norm_toRound (N9_8.realPt_mem_closure_half x))
  have hinj {x y : ℝ} (h : cayley (x:ℂ) = cayley (y:ℂ)) : x = y :=
    N9_8.realPt_injective (injOn_toRound (N9_8.realPt_mem_closure_half x) (N9_8.realPt_mem_closure_half y) h)
  have hS : S ⊆ distinctClosurePairs (ball (0:ℂ) 1) := by
    rintro _ ⟨r,t,hr,hrt,rfl⟩
    refine ⟨hreal _,hreal _,fun h => hrt.ne ?_⟩
    have := hinj h
    exact mul_left_cancel₀ (fun h0 => by simp [h0] at hσ) this
  have key := N5_3LiftEndPair.boundary_end_pair_calibration (convex_ball (0:ℂ) 1) isOpen_ball
    (round_diff hp) (round_cont hp) (round_inj hp) hB hBarg hS (q := (-1,1))
    ⟨mem_closure_unit.2 (by simp),mem_closure_unit.2 (by simp),by norm_num⟩
    (N5_3LiftEndPair.round_ray_end_pair_mem_closure hσ) (by norm_num)
    (by simpa using round_ends_re hp) ?_
  · rw [key]
    have h2 : Complex.arg ((1:ℂ) - -1) = 0 := by
      rw [show (1:ℂ) - -1 = ((2:ℝ):ℂ) by push_cast; ring]
      exact arg_ofReal_of_nonneg (by norm_num)
    change _ - Complex.arg ((1:ℂ) - -1) = _
    rw [h2,sub_zero]
  rintro _ ⟨r,t,hr,hrt,rfl⟩
  obtain ⟨hx,hy⟩ := ray_abs p.side hr hrt
  set x := p.side.sign * r
  set y := p.side.sign * t
  have hxy : x ≠ y := fun h => hrt.ne (mul_left_cancel₀ (fun h0 => by simp [h0] at hσ) h)
  have hcl {u : ℝ} (hu : u ∈ p.side.ray) : ContinuousWithinAt (localCoord p.chart) IGBlueprint.H (u:ℂ) :=
    (coord_cont hp (by simp) (base_finite hp hu)).mono fun z hz => (show 0 < z.im from hz).le
  have him {u : ℝ} (hu : u ∈ p.side.ray) : (localCoord p.chart (u:ℂ)).im = 0 := by
    rw [(coord_base hp hu).2.1,ofReal_im]
  have hlim := round_dd_boundary_limit (hcl hx) (hcl hy) (him hx) (him hy)
    (base_dd_limit' hp hb hb' hd hx hy hxy) hform
  have hmem : (cayley (x:ℂ),cayley (y:ℂ)) ∈ closure (ball (0:ℂ) 1 ×ˢ ball (0:ℂ) 1) := by
    rw [closure_prod_eq]; exact ⟨hreal x,hreal y⟩
  rw [extendFrom_eq hmem hlim,(coord_base hp hx).2.1,(coord_base hp hy).2.1]
  simp only
  rw [round_real hp hx,round_real hp hy]
  refine principal_difference_of_corrections ?_
  have hX := (coord_base hp hx).2.2
  have hY := (coord_base hp hy).2.2
  have hm' := atReal_mono hp
  cases hs : p.side with
  | left =>
    right
    have e : x = -r ∧ y = -t := by simp [x,y,hs,Side.sign]
    rw [hs] at hx hy hX hY hm'
    simp only [Side.ray,Side.sign,mem_ofPred_eq] at hX hY
    refine ⟨by linarith [e.1],by linarith [e.1,e.2],by linarith,hm' hy hx (by linarith [e.1,e.2])⟩
  | right =>
    left
    have e : x = r ∧ y = t := by simp [x,y,hs,Side.sign]
    rw [hs] at hx hy hX hY hm'
    simp only [Side.ray,Side.sign,mem_ofPred_eq] at hX hY
    refine ⟨by linarith [e.1],by linarith [e.1,e.2],by linarith,hm' hx hy (by linarith [e.1,e.2])⟩

end IGBlueprint.Lib.N5_3Fin
