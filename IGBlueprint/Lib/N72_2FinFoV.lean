import IGBlueprint.Lib.N72_2FinFoU
import IGBlueprint.Lib.N72_2FinFoQ
import IGBlueprint.Lib.N29_12FinFlow
import IGBlueprint.Lib.PullAddCongr
import IGBlueprint.Lib.N36_2FinRadKer

/-!
# Node 72.2, FollowStep: the window in the disc and the reading of the field

`win_bij`, `win_hol`, `win_start`, `win_read`: the clauses of `Frame.Good` on the inverse chart, its argument and the completed field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE.GFF (testIncl coe_testIncl)
open IGBlueprint.Lib.N31_1Fin (img img_bij psh pull_mean)

variable {o : Wop}

/-- The neighbourhood of the window, seen in the disc. -/
def Ow (o : Wop) : Set ℂ := {v | v ≠ o.poleImage ∧ o.inv v ∈ o.N}

/-- The window of the comparison. -/
def ovw (o : Wop) : Window := win (D ∩ Ow o)

/-- The argument of the derivative of the inverse chart. -/
def thw (o : Wop) (v : ℂ) : ℝ := 2 * Real.pi - dw o (o.inv v)

theorem isOpen_Ow (g : Geo o) : IsOpen (Ow o) := by
  have h1 : ContinuousOn o.inv {v | v ≠ o.poleImage} := fun v hv => (diff_inv hv).continuousAt.continuousWithinAt
  exact h1.isOpen_inter_preimage isOpen_ne g.open_N

theorem points_ovw (g : Geo o) : points (ovw o) = D ∩ Ow o := (isOpen_ball.inter (isOpen_Ow g)).interior_eq

theorem z_notMem (g : Geo o) : o.z ∉ o.N := fun h => by
  have h1 := g.br_exp o.z h
  rw [div_self (z_ne g.z_pos), sub_self] at h1
  exact Complex.exp_ne_zero _ h1

theorem inv_zero (g : Geo o) : o.inv 0 = o.z := by
  have h1 := inv_f g.z_pos g.z_pos.le
  rwa [f_center] at h1

theorem zero_notMem (g : Geo o) : (0 : ℂ) ∉ Ow o := fun h => z_notMem g (by rw [← inv_zero g]; exact h.2)

theorem on_sphere (g : Geo o) : onSphere (ovw o) = pt '' Ow o ∩ disc := by
  unfold onSphere
  rw [points_ovw g, inter_comm]
  exact image_inter OnePoint.coe_injective

theorem contAt_poleLog (g : Geo o) {w : ℂ} (hw : 0 ≤ w.im) : ContinuousAt (poleLog (conj o.z)) w := by
  have hs := slit_conj g.z_pos hw
  unfold poleLog
  exact (continuousAt_const.sub (continuousAt_id.div_const _)).clog hs

theorem contAt_thw (g : Geo o) {v : ℂ} (hv : ‖v‖ ≤ 1) (hne : v ≠ o.poleImage) : ContinuousAt (thw o) v := by
  have h1 := (contAt_poleLog g (inv_pt g.z_pos hv hne)).comp_of_eq (diff_inv hne).continuousAt rfl
  exact continuousAt_const.sub (continuousAt_const.sub (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp h1)))

theorem win_bij (g : Geo o) : let F := InverseOn (chS o) (closure half)
    let V := closure half ∩ (chS o) ⁻¹' (pt '' Ow o ∩ closure disc)
    BijOn (chS o) V (pt '' Ow o ∩ closure disc) ∧ ContinuousOn F (pt '' Ow o ∩ closure disc) ∧ MapsTo F (onSphere (ovw o)) half := by
  have hz := g.z_pos
  have hF : ∀ v ∈ Ow o ∩ closedBall 0 1, InverseOn (chS o) (closure half) (pt v) = pt (o.inv v) := fun v hv =>
    chS_inverse hz (by simpa using hv.2) hv.1.1
  have hS : pt '' Ow o ∩ closure disc = pt '' (Ow o ∩ closedBall 0 1) := by
    rw [N76.closure_disc]; exact (image_inter OnePoint.coe_injective).symm
  refine ⟨⟨fun x hx => hx.2, (chS_inj hz).mono inter_subset_left, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨⟨v, hv, rfl⟩, hv'⟩
    obtain ⟨u, hu, hu'⟩ := cl_disc hv'
    rw [← OnePoint.coe_injective hu'] at hu
    have h1 : chS o (pt (o.inv v)) = pt v := by rw [chS_pt, f_inv hz hv.1]
    exact ⟨pt (o.inv v), ⟨pt_mem_cl (inv_pt hz hu hv.1), by rw [mem_preimage, h1]; exact ⟨⟨v, hv, rfl⟩, hv'⟩⟩, h1⟩
  · rw [hS]
    rintro _ ⟨v, hv, rfl⟩
    show Tendsto _ (𝓝[_] (pt v)) _
    rw [hF v hv]
    have he := OnePoint.isOpenEmbedding_coe (X := ℂ)
    have h1 : 𝓝[pt '' (Ow o ∩ closedBall 0 1)] (pt v) = Filter.map pt (𝓝[Ow o ∩ closedBall 0 1] v) :=
      (he.isEmbedding.map_nhdsWithin_eq _ _).symm
    rw [h1, tendsto_map'_iff]
    have h2 : Tendsto (fun u => pt (o.inv u)) (𝓝[Ow o ∩ closedBall 0 1] v) (𝓝 (pt (o.inv v))) :=
      (OnePoint.continuous_coe.continuousAt.comp (diff_inv hv.1.1).continuousAt).continuousWithinAt
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (hF u hu).symm
  · rw [on_sphere g]
    rintro _ ⟨⟨v, hv, rfl⟩, ⟨u, hu, hu'⟩⟩
    rw [OnePoint.coe_injective hu'] at hu
    have h1 : ‖v‖ < 1 := by simpa [D] using hu
    rw [hF v ⟨hv, by simpa using h1.le⟩]
    exact ⟨_, (f_inv_D hz hu).2, rfl⟩

/-- The local coordinate of the inverse chart. -/
theorem win_hol (g : Geo o) : let F := InverseOn (chS o) (closure half)
    DifferentiableOn ℂ (localCoord F) (points (ovw o)) ∧ InjOn (localCoord F) (points (ovw o)) ∧
      Lift (points (ovw o)) (localCoord F) (thw o) := by
  have hz := g.z_pos
  rw [points_ovw g]
  intro F
  have he : EqOn (localCoord F) o.inv (D ∩ Ow o) := fun v hv => loc_inverse hz hv.1
  have hO : IsOpen (D ∩ Ow o) := isOpen_ball.inter (isOpen_Ow g)
  refine ⟨fun v hv => ((diff_inv hv.2.1).differentiableWithinAt).congr he (he hv), fun u hu v hv h => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [he hu, he hv] at h
    exact inv_injOn hz hu.2.1 hv.2.1 h
  · exact (contAt_thw g (by have : ‖v‖ < 1 := by simpa [D] using hv.1
                            exact this.le) hv.2.1).continuousWithinAt
  · have hH := (f_inv_D hz hv.1).2
    have h1 : deriv (localCoord F) v = (deriv o.f (o.inv v))⁻¹ := by
      rw [(he.eventuallyEq_of_mem (hO.mem_nhds hv)).deriv_eq, deriv_inv hz hv.1]
    have h2 := deriv_f_ne hz hH
    rw [h1]
    refine ⟨inv_ne_zero h2, ?_⟩
    have h3 := df_polar g (le_of_lt hH)
    have h4 : cis (thw o v) = (cis (dw o (o.inv v)))⁻¹ := by
      unfold thw cis
      rw [← Complex.exp_neg]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, Complex.exp_neg]
    rw [h4, norm_inv]
    conv_lhs => rw [h3]
    rw [mul_inv]
    push_cast; rfl

theorem win_start (g : Geo o) (hw : o.a.w = 0) : Tendsto (thw o) (𝓝[points (ovw o)] 1) (𝓝 (3 * Real.pi / 2)) := by
  have hz := g.z_pos
  have h1 : (1 : ℂ) ≠ o.poleImage := by rw [← f_zero hz hw]; exact f_ne_pole hz (by simp)
  have h2 : thw o 1 = 3 * Real.pi / 2 := by
    have h3 : o.inv 1 = 0 := by rw [← f_zero hz hw]; exact inv_f hz (by simp)
    unfold thw dw
    rw [h3, hw]
    simp [poleLog]
    ring
  rw [← h2]
  exact ((contAt_thw g (by simp) h1).tendsto).mono_left nhdsWithin_le_nhds

/-! ### The field -/

theorem inv_diffOn (hz : 0 < o.z.im) : DifferentiableOn ℂ o.inv (points dWin) := fun v hv => by
  rw [N36_2Fin.Rad.points_dWin] at hv
  exact (diff_inv (ne_pole hz hv)).differentiableWithinAt

theorem inv_inj' (hz : 0 < o.z.im) : InjOn o.inv (points dWin) := (inv_injOn hz).mono fun v hv => by
  rw [N36_2Fin.Rad.points_dWin] at hv
  exact ne_pole hz hv

theorem inv_maps (hz : 0 < o.z.im) : MapsTo o.inv (points dWin) (points hWin) := fun v hv => by
  rw [N36_2Fin.Rad.points_dWin] at hv
  exact (f_inv_D hz hv).2

/-- The two pushes are inverse to each other. -/
theorem push_push (hz : 0 < o.z.im) (h : DiskField) (φ : DiskTest) :
    h φ = distPullback (fbij hz) h (psh hWin (inv_diffOn hz) (inv_inj' hz) φ) := by
  show _ = h (confPushTest (fbij hz) _)
  congr 1
  ext v
  set ψ := psh hWin (inv_diffOn hz) (inv_inj' hz) φ with hψ
  by_cases hv : v ∈ D
  · have hH := (f_inv_D hz hv).2
    have hfv := (f_inv_D hz hv).1
    have h1 := confPush_val (fbij hz) ψ (z := o.inv v) hH
    rw [hfv] at h1
    have h2 : ψ (o.inv v) * ‖deriv o.inv v‖ ^ 2 = φ v := by
      have h3 := confPush_val (img_bij (inv_diffOn hz) (inv_inj' hz)) φ (z := v) (by rw [N36_2Fin.Rad.points_dWin]; exact hv)
      rw [← h3, hψ, psh, coe_testIncl (image_subset_iff.2 (inv_maps hz))]
    rw [deriv_inv hz hv, norm_inv] at h2
    have h4 : ‖deriv o.f (o.inv v)‖ ≠ 0 := norm_ne_zero_iff.2 (deriv_f_ne hz hH)
    rw [← h2, ← h1]
    field_simp
  · have h0 : ∀ χ : DiskTest, χ v = 0 := fun χ => image_eq_zero_of_notMem_tsupport fun h => hv (by
      have := χ.tsupport_subset h
      rwa [← N36_2Fin.Rad.points_dWin])
    rw [h0, h0]

/-- **The reading of the completed field in the window**, when the constant is the right one. -/
theorem win_read (g : Geo o) (hw : o.a.w = 0) {q b C : ℝ} (hC : calC o q C 0 = -(2 * Real.pi * chi q)) :
    ∃ ω : ℂ → ℝ, ContinuousOn ω (points (ovw o)) ∧ (∀ v ∈ points (ovw o), ArgOf (ω v) v) ∧
    Tendsto ω (𝓝[points (ovw o)] 1) (𝓝 0) ∧
    ∀ h : DiskField, coordField (ovw o) (localCoord (InverseOn (chS o) (closure half))) (thw o) (chi q) (XF g q b C h) =
      restrictField (ovw o) h + regular (ovw o) (fun v => o.a.strength q * ω v + b * Real.log ‖v‖) := by
  have hz := g.z_pos
  have hP := points_ovw g
  have hle : ovw o ≤ dWin := fun v hv => by
    have : v ∈ points (ovw o) := hv
    rw [hP] at this
    show v ∈ points dWin
    rw [N36_2Fin.Rad.points_dWin]; exact this.1
  have hca : ∀ v, ‖v‖ ≤ 1 → v ∈ Ow o → ContinuousAt (fun v => aw o (o.inv v)) v := fun v hv hvO => by
    have hi := (diff_inv hvO.1).continuousAt
    have h1 := (contAt_poleLog g (inv_pt hz hv hvO.1)).comp_of_eq hi rfl
    have h2 := ((g.br_cont _ hvO.2).continuousAt (g.open_N.mem_nhds hvO.2)).comp_of_eq hi rfl
    exact (continuousAt_const.add (Complex.continuous_im.continuousAt.comp h2)).sub (Complex.continuous_im.continuousAt.comp h1)
  have hn : ∀ v ∈ D ∩ Ow o, ‖v‖ ≤ 1 := fun v hv => by
    have : ‖v‖ < 1 := by simpa [D] using hv.1
    exact this.le
  have hvz : ∀ v ∈ D ∩ Ow o, v ≠ 0 := fun v hv h => zero_notMem g (by rw [← h]; exact hv.2)
  have hne : ∀ v ∈ D ∩ Ow o, o.inv v ≠ o.z := fun v hv h => z_notMem g (by rw [← h]; exact hv.2.2)
  refine ⟨fun v => aw o (o.inv v), ?_, ?_, ?_, fun h => ?_⟩
  · rw [hP]; exact fun v hv => (hca v (hn v hv) hv.2).continuousWithinAt
  · rw [hP]; intro v hv
    refine ⟨hvz v hv, ?_⟩
    have h1 := (f_polar g hv.2.2 (inv_pt hz (hn v hv) hv.2.1) (hne v hv)).1
    rwa [(f_inv_D hz hv.1).1] at h1
  · have h1 : (1 : ℂ) ≠ o.poleImage := by rw [← f_zero hz hw]; exact f_ne_pole hz (by simp)
    have h3 : o.inv 1 = 0 := by rw [← f_zero hz hw]; exact inv_f hz (by simp)
    have h4 : (1 : ℂ) ∈ Ow o := ⟨h1, by rw [h3]; exact g.zero_N⟩
    have h5 := (hca 1 (by simp) h4).tendsto
    have h6 : aw o (o.inv 1) = 0 := by
      have h7 := g.br_real 0 (by simpa using g.zero_N)
      simp only [Complex.ofReal_zero] at h7
      rw [h3, aw, hw, h7]; simp [poleLog]
    rw [h6] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  · have he : EqOn (localCoord (InverseOn (chS o) (closure half))) o.inv (points (ovw o)) := fun v hv => by
      rw [hP] at hv; exact loc_inverse hz hv.1
    have hL : ContinuousOn (fun v => -chi q * thw o v) (points (ovw o)) := by
      rw [hP]; exact fun v hv => (continuousAt_const.mul (contAt_thw g (hn v hv) hv.2.1)).continuousWithinAt
    unfold coordField
    rw [PullAddCongr.pullAdd_congr he, XF, pull_mean (inv_diffOn hz) (inv_inj' hz) (inv_maps hz) hle hL (continuousOn_cH g q b C) _
      (push_push hz h)]
    congr 1
    refine N29_12Fin.regular_congr fun v hv => ?_
    rw [hP] at hv
    show cH g q b C (o.inv v) + -chi q * thw o v = _
    rw [cH_win g q b C hv.2.2 (f_inv_D hz hv.1).2 (hne v hv), hC, (f_inv_D hz hv.1).1]
    unfold thw
    ring

end IGBlueprint.Lib.N72_2Fin.Fo
