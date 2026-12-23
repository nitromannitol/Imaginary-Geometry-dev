import IGBlueprint.Lib.N62_6FinDefs
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N44_2FinTgt
import IGBlueprint.Lib.N44_2FinCrv
import IGBlueprint.Lib.N51_3FinBrb
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N62_8FinPrHlp
import IGBlueprint.Lib.N64_3FinRoot

/-!
# Node 62.6, `CopiesStep`: the charts at the joints

The chord with the number `j < turns` is drawn in the slit chart with the map `targetMap (-W)`, `W` the width. `chG W` is the chart at its start and `chF W` the
chart at its end; both are inverse to this map, the second one up to the translation by the width. `chI` is the chart at the start of the last chord. The three are
sectors, and in them the layers of the chords are restrictions of the field of the slit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1FinBd (mob_target coord_target)
open IGBlueprint.Lib.N44_2Fin (targ_inv targ_inv' targ_lift psi)

/-- The chart at the start of a chord which is not the last one. -/
def chG (W : ℝ) : EndChart := ⟨targetMap W, targetArgument W⟩

/-- The chart at the end of a chord which is not the last one. -/
def chF (W : ℝ) : EndChart := ⟨targetMap W ∘ translate (-(W:ℂ)), fun u => 2 * π - 2 * u.arg⟩

/-- The chart at the start of the last chord. -/
def chI : EndChart := ⟨id, fun _ => 0⟩

theorem trn_mob (c : ℝ) : Continuous (translate (c:ℂ)) ∧ (∀ x, translate (c:ℂ) (translate (-(c:ℂ)) x) = x) ∧ (∀ x, translate (-(c:ℂ)) (translate (c:ℂ) x) = x) ∧
    MapsTo (translate (c:ℂ)) half half := by
  refine ⟨N5_2.continuous_translate _, fun x => ?_, fun x => ?_, ?_⟩
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + -(c:ℂ) + c) = pt z; rw [neg_add_cancel_right]
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + (c:ℂ) + -c) = pt z; rw [add_neg_cancel_right]
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨z + c, ?_, rfl⟩
    have : 0 < z.im := hz
    show 0 < (z + (c:ℂ)).im
    simpa using this

/-- **A sector from a homeomorphism of the sphere.** -/
theorem sector_of {f g : SphereMap} {A : ℂ → ℝ} {r : ℝ} {s : Side} {y : Sph} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f (g x) = x)
    (hgf : ∀ x, g (f x) = x) (gh : MapsTo g half half) (fh : MapsTo f half half) (hd : DifferentiableOn ℂ (localCoord f) H)
    (hL : Lift H (localCoord f) A) (hr : 0 < r) (h0 : f (pt 0) = y)
    (hv : ∀ v ∈ Ioo (0 : ℝ) r, f (realPt (s.sign*v)) ∈ (if y = pole then s.opp else s).physicalRay ∧
      f (realPt (-s.sign*v)) ∈ (if y = pole then s.opp else s).opp.physicalRay ∧ Tendsto A (𝓝[halfDisk r] ((s.sign*v : ℝ) : ℂ)) (𝓝 0)) :
    (⟨f, A⟩ : EndChart).sector r s y := by
  have hsub : halfDisk r ⊆ H := inter_subset_left
  refine ⟨hr, h0, hf.continuousOn, fun a _ b _ e => by rw [← hgf a, ← hgf b]; exact congrArg g e, ?_, hd.mono hsub, ?_, ⟨hL.1.mono hsub, fun z hz => hL.2 z (hsub hz)⟩, hv⟩
  · have h1 : g ⁻¹' (pt '' ball (0:ℂ) r) ∈ 𝓝 y := by
      refine hg.continuousAt.preimage_mem_nhds ?_
      rw [← h0, hgf]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hr, rfl⟩
    have gc : MapsTo g (closure half) (closure half) := gh.closure hg
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q h2 h3
    obtain ⟨w, hw, h4⟩ := h2
    have h4 : pt w = g q := h4
    have h5 := gc h3
    rw [← h4] at h5
    refine ⟨pt w, mem_base ?_ (mem_ball_zero_iff.1 hw), by show f (pt w) = q; rw [h4, hfg]⟩
    rw [show closure (H : Set ℂ) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
    exact N10_8Fin.mem_closed.1 h5
  · rintro _ ⟨u, hu, rfl⟩; exact fh ⟨u, hsub hu, rfl⟩

/-! ### The start of a chord -/

variable {W r : ℝ}

theorem target_real' {e x : ℝ} (hx : x ≠ -e) : targetMap e (realPt x) = realPt (e * x / (e + x)) := by
  have h := N44_2Fin.target_pt (e := e) (z := (x:ℂ)) (N44_2Fin.real_ne hx)
  refine h.trans ?_
  show pt _ = pt _
  push_cast; rfl

theorem chG_sector (hW : 0 < W) (hr : 0 < r) (h : r < W) : (chG W).sector r .right (pt 0) := by
  have hne : W ≠ 0 := hW.ne'
  refine sector_of (g := targetMap (-W)) (N33_1Fin.continuous_targetMap hne) (N33_1Fin.continuous_targetMap (neg_ne_zero.2 hne)) (targ_inv' hne) (targ_inv hne)
    (mob_target (neg_ne_zero.2 hne)).half.mapsTo (mob_target hne).half.mapsTo (N44_2Fin.psi_diff W) (targ_lift hne) hr (N51_3Fin.target_zero hne) fun v hv => ?_
  have hs : Side.right.sign = (1:ℝ) := rfl
  rw [ite_eq_right (show ¬ pt 0 = pole from OnePoint.coe_ne_infty _), hs, one_mul, neg_one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [target_real' (by linarith [hv.1])]
    exact ⟨_, by show 0 < (1:ℝ) * _; rw [one_mul]; exact div_pos (mul_pos hW hv.1) (by linarith [hv.1]), rfl⟩
  · rw [target_real' (by linarith [hv.2])]
    refine ⟨_, ?_, rfl⟩
    show 0 < (-1:ℝ) * _
    rw [neg_one_mul, neg_pos]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hW (neg_lt_zero.2 hv.1)) (by linarith [hv.2])
  · have h1 : ContinuousAt (targetArgument W) (v:ℂ) := by
      have h2 : ContinuousAt (fun z : ℂ => (z + W).arg) (v:ℂ) := ContinuousAt.comp (f := fun z : ℂ => z + W) (g := Complex.arg)
        (Complex.continuousAt_arg (.inl (by simp; linarith [hv.1]))) (by fun_prop)
      exact continuousAt_const.mul (h2.sub continuousAt_const)
    have h3 : targetArgument W (v:ℂ) = 0 := by
      show -2 * (((v:ℂ) + W).arg - if W < 0 then π else 0) = 0
      rw [ite_eq_right (not_lt.2 hW.le), ← Complex.ofReal_add, Complex.arg_ofReal_of_nonneg (by linarith [hv.1])]; ring
    have h4 := h1.tendsto
    rw [h3] at h4
    exact h4.mono_left nhdsWithin_le_nhds

theorem chI_sector (hr : 0 < r) : chI.sector r .right (pt 0) := by
  have e : EqOn (localCoord id) (fun z => z) H := fun z _ => rfl
  refine sector_of (g := id) continuous_id continuous_id (fun _ => rfl) (fun _ => rfl) (mapsTo_id _) (mapsTo_id _) (differentiableOn_id.congr e)
    ⟨continuousOn_const, fun z hz => ?_⟩ hr rfl fun v hv => ?_
  · have h1 : localCoord id =ᶠ[𝓝 z] fun z => z := (QuantumZipper.isOpen_H.mem_nhds hz) |> fun h => by filter_upwards [h] with w hw using e hw
    rw [h1.deriv_eq, deriv_id'']; exact ⟨one_ne_zero, by simp [cis]⟩
  · have hs : Side.right.sign = (1:ℝ) := rfl
    rw [ite_eq_right (show ¬ pt 0 = pole from OnePoint.coe_ne_infty _), hs, one_mul, neg_one_mul]
    exact ⟨⟨v, by show 0 < (1:ℝ) * v; linarith [hv.1], rfl⟩, ⟨-v, by show 0 < (-1:ℝ) * -v; linarith [hv.1], rfl⟩, tendsto_const_nhds⟩

/-! ### The end of a chord -/

theorem chF_real (hW : 0 < W) {v : ℝ} (hv : v ≠ 0) : (chF W).f (realPt v) = realPt (W - W * W / v) := by
  show targetMap W (pt ((v:ℂ) + -(W:ℂ))) = _
  rw [show pt ((v:ℂ) + -(W:ℂ)) = realPt (v - W) by show pt _ = pt _; push_cast; rw [sub_eq_add_neg], target_real' (by intro h; exact hv (by linarith))]
  congr 1
  rw [show W + (v - W) = v by ring]; field_simp

theorem sub_mem {z : ℂ} (hz : z ∈ H) (c : ℝ) : z + -(c:ℂ) ∈ H := by show 0 < (z + -(c:ℂ)).im; have : 0 < z.im := hz; simpa using this

theorem chF_lift (hW : 0 < W) : Lift H (localCoord (chF W).f) (chF W).arg := by
  refine ⟨continuousOn_const.sub (continuousOn_const.mul fun u hu => (Complex.continuousAt_arg (.inr (ne_of_gt (show 0 < u.im from hu)))).continuousWithinAt),
    fun z hz => ?_⟩
  have h1 := (targ_lift hW.ne').2 _ (sub_mem hz W)
  have h2 : deriv (localCoord (chF W).f) z = deriv (psi W) (z + -(W:ℂ)) := deriv_comp_add_const (f := psi W) (-(W:ℂ)) z
  rw [h2]
  have h3 := N27_3Fin.argOf_add_turn h1 1
  convert h3 using 1
  show 2 * π - 2 * z.arg = -2 * ((z + -(W:ℂ) + W).arg - if W < 0 then π else 0) + ((1:ℤ):ℝ) * (2 * π)
  rw [ite_eq_right (not_lt.2 hW.le), neg_add_cancel_right]; push_cast; ring

theorem chF_sector (hW : 0 < W) (hr : 0 < r) (h : r < W) : (chF W).sector r .left pole := by
  have hne : W ≠ 0 := hW.ne'
  obtain ⟨c1, c2, c3, c4⟩ := trn_mob W
  obtain ⟨d1, -, -, d4⟩ := trn_mob (-W)
  rw [Complex.ofReal_neg] at d1 d4
  refine sector_of (f := targetMap W ∘ translate (-(W:ℂ))) (g := translate (W:ℂ) ∘ targetMap (-W)) ((N33_1Fin.continuous_targetMap hne).comp d1)
    (c1.comp (N33_1Fin.continuous_targetMap (neg_ne_zero.2 hne))) (fun x => ?_) (fun x => ?_)
    (c4.comp (mob_target (neg_ne_zero.2 hne)).half.mapsTo) ((mob_target hne).half.mapsTo.comp d4) ?_ (chF_lift hW) hr ?_ fun v hv => ?_
  · show targetMap W (translate (-(W:ℂ)) (translate (W:ℂ) (targetMap (-W) x))) = x
    rw [c3, targ_inv' hne]
  · show translate (W:ℂ) (targetMap (-W) (targetMap W (translate (-(W:ℂ)) x))) = x
    rw [targ_inv hne, c2]
  · exact (N44_2Fin.psi_diff W).comp (differentiableOn_id.add_const _) fun z hz => sub_mem hz W
  · show targetMap W (pt (0 + -(W:ℂ))) = pole
    rw [zero_add, ← Complex.ofReal_neg]; exact N51_3Fin.target_pole' W
  · have hs : Side.left.sign = (-1:ℝ) := rfl
    rw [ite_eq_left rfl, hs, neg_neg, one_mul, neg_one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [show targetMap W ∘ translate (-(W:ℂ)) = (chF W).f from rfl, chF_real hW (neg_ne_zero.2 hv.1.ne')]
      refine ⟨_, ?_, rfl⟩
      show 0 < (1:ℝ) * _
      rw [one_mul, div_neg, sub_neg_eq_add]; exact add_pos hW (div_pos (mul_pos hW hW) hv.1)
    · rw [show targetMap W ∘ translate (-(W:ℂ)) = (chF W).f from rfl, chF_real hW hv.1.ne']
      refine ⟨_, ?_, rfl⟩
      show 0 < (-1:ℝ) * _
      have : W < W * W / v := by rw [lt_div_iff₀ hv.1]; exact mul_lt_mul_of_pos_left (hv.2.trans h) hW
      linarith
    · have h2 : Tendsto (fun u : ℂ => 2 * π - 2 * u.arg) (𝓝[{z : ℂ | 0 ≤ z.im}] ((-v : ℝ) : ℂ)) (𝓝 (2 * π - 2 * π)) :=
        tendsto_const_nhds.sub ((Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using hv.1) (by simp)).const_mul 2)
      rw [sub_self] at h2
      exact h2.mono_left (nhdsWithin_mono _ fun z hz => le_of_lt (show 0 < z.im from hz.1))

/-! ### The layers in the charts -/

theorem cap_H (r : ℝ) : points (hCap r) ⊆ H := by rw [cap_pts']; exact inter_subset_left

/-- The argument at the far corner: the two changes of target cancel. -/
theorem arg_back (hW : 0 < W) {z : ℂ} (hz : z ∈ H) : targetArgument (-W) (localCoord (targetMap W) z) = 2 * (z + W).arg := by
  have hs : z + (W:ℂ) ∈ H := by show 0 < (z + (W:ℂ)).im; have : 0 < z.im := hz; simpa using this
  have hne : z + (W:ℂ) ≠ 0 := fun h => by have h1 : 0 < (z + (W:ℂ)).im := hs; rw [h] at h1; exact lt_irrefl _ h1
  have e1 : localCoord (targetMap W) z + ((-W : ℝ) : ℂ) = ((W * W : ℝ) : ℂ) * (-(z + (W:ℂ))⁻¹) := by
    rw [coord_target hz, add_comm (W:ℂ) z]; push_cast; field_simp; ring
  show -2 * ((localCoord (targetMap W) z + ((-W : ℝ) : ℂ)).arg - if -W < 0 then π else 0) = _
  rw [e1, Complex.arg_real_mul _ (mul_pos hW hW), N64_3Fin.arg_neg_inv hs, ite_eq_left (neg_lt_zero.2 hW)]; ring

theorem cont_targ (e : ℝ) : ContinuousOn (targetArgument e) H := N33_1FinBd.cont_targetArgument

theorem coord_back (hW : 0 < W) {z : ℂ} (hz : z ∈ H) : localCoord (targetMap (-W)) (localCoord (targetMap W) z) = z := by
  have h1 := targ_inv hW.ne' (pt z)
  rw [((mob_target hW.ne').at hz).1] at h1
  show value (targetMap (-W) (pt (localCoord (targetMap W) z))) = z
  rw [h1]; rfl

/-- **The layer at the start of its chord.** -/
theorem chG_pull (hW : 0 < W) (k r : ℝ) (f : HField) : (chG W).pull k r (targetField k (-W) f) = restrictField (hCap r) f := by
  have hne : W ≠ 0 := hW.ne'
  have hsub := cap_H r
  rw [← N62_8Fin.coord_id (k := k) (show hCap r ≤ hWin from hsub) f]
  refine N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap r) (chi k) (N44_2Fin.psi_diff (-W)) (N44_2Fin.psi_injOn (neg_ne_zero.2 hne))
    (fun z hz => N44_2Fin.psi_H (neg_ne_zero.2 hne) hz) (cont_targ _) ((N44_2Fin.psi_diff W).mono hsub) ((N44_2Fin.psi_injOn hne).mono hsub)
    (fun z hz => N44_2Fin.psi_H hne (hsub hz)) ((cont_targ _).mono hsub) (fun z hz => coord_back hW (hsub hz)) (fun z hz => ?_) f
  show targetArgument (-W) (localCoord (targetMap W) z) + -2 * ((z + W).arg - if W < 0 then π else 0) = 0
  rw [arg_back hW (hsub hz), ite_eq_right (not_lt.2 hW.le)]; ring

/-- **The layer at the end of its chord**: one period less. -/
theorem chF_pull (hW : 0 < W) (k r : ℝ) (f : HField) :
    (chF W).pull k r (targetField k (-W) (shift f (period k))) = moveField (hCap r) (-(W:ℂ)) 0 f := by
  have hne : W ≠ 0 := hW.ne'
  have hsub := cap_H r
  have hm : ∀ z ∈ points (hCap r), z + -(W:ℂ) ∈ H := fun z hz => sub_mem (hsub hz) W
  have e1 : (chF W).pull k r (targetField k (-W) (shift f (period k))) = coordField (hCap r) (fun z => z + -(W:ℂ)) (fun _ => 2 * π) (chi k) (shift f (period k)) := by
    refine N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap r) (chi k) (N44_2Fin.psi_diff (-W)) (N44_2Fin.psi_injOn (neg_ne_zero.2 hne))
      (fun z hz => N44_2Fin.psi_H (neg_ne_zero.2 hne) hz) (cont_targ _) (((N44_2Fin.psi_diff W).comp (differentiableOn_id.add_const _) fun z hz => sub_mem hz W).mono hsub)
      (fun a ha b hb e => add_right_cancel (N44_2Fin.psi_injOn hne (hm a ha) (hm b hb) e))
      (fun z hz => N44_2Fin.psi_H hne (hm z hz)) ((chF_lift hW).1.mono hsub) (fun z hz => coord_back hW (hm z hz)) (fun z hz => ?_) _
    show targetArgument (-W) (localCoord (targetMap W) (z + -(W:ℂ))) + (2 * π - 2 * z.arg) = 2 * π
    rw [arg_back hW (hm z hz), neg_add_cancel_right]; ring
  rw [e1]
  have e2 := N21_2Fin.pullAdd_shift (U := hWin) (V := hCap r) (f := fun z => z + -(W:ℂ)) (g := fun _ => 0) (g' := fun _ => -chi k * (2 * π)) (by fun_prop)
    (fun _ _ _ _ e => add_right_cancel e) hm continuousOn_const (period k) (period k) (fun _ _ => by show -chi k * (2 * π) = 0 - 2 * π * chi k; ring) f
  rw [sub_self, N25_2Pin.shift_zero] at e2
  exact e2

theorem chI_pull (k r : ℝ) (f : HField) : chI.pull k r f = restrictField (hCap r) f :=
  N62_8Fin.coord_id (k := k) (show hCap r ≤ hWin from cap_H r) f

/-! ### The inverse maps -/

theorem inv_right {F : EndChart} {r : ℝ} {p : Sph} (hp : p ∈ F.f '' EndChart.base r) : F.f (F.inv r p) = p := by
  obtain ⟨q, hq, h⟩ := hp
  exact (Classical.epsilon_spec (p := fun x => x ∈ EndChart.base r ∧ F.f x = p) ⟨q, hq, h⟩).2

theorem chG_inv (hW : 0 < W) {p : Sph} (hp : p ∈ (chG W).f '' EndChart.base r) : (chG W).inv r p = targetMap (-W) p := by
  have h := congrArg (targetMap (-W)) (inv_right hp)
  rw [show (chG W).f = targetMap W from rfl, targ_inv hW.ne'] at h
  exact h

theorem chF_inv (hW : 0 < W) {p : Sph} (hp : p ∈ (chF W).f '' EndChart.base r) : translate (-(W:ℂ)) ((chF W).inv r p) = targetMap (-W) p := by
  have h := congrArg (targetMap (-W)) (inv_right hp)
  rw [show (chF W).f = targetMap W ∘ translate (-(W:ℂ)) from rfl, Function.comp_apply, targ_inv hW.ne'] at h
  exact h

theorem chI_inv {p : Sph} (hp : p ∈ chI.f '' EndChart.base r) : chI.inv r p = p := inv_right hp

end IGBlueprint.Lib.N62_6Fin.QC
