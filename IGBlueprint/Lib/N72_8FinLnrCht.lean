import IGBlueprint.Lib.N72_8FinLnrMap
import IGBlueprint.Lib.N72_8FinLstFld
import IGBlueprint.Lib.N72_8FinLstBnk
import IGBlueprint.Lib.N72_7FinFnrBnk
import IGBlueprint.Lib.N72_8FinInnAsm

/-!
# Node 72.8, `LandRun`: the chart of the walk

`mp d q r`: the half-plane goes to the half disc of radius `r` at the real point `q` (`mE`), and then to the cover (`embed`). `am`: its argument. `mp_facts`: it is a chart in the open
half-plane, on which the projection is injective. `mp_half`: only the open half-plane goes over the open disk of the collision, near `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_8Fin.Lnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_3Fin.Lap (em)
open IGBlueprint.Lib.N72_4Fin (crc crc_inj_ball)
open IGBlueprint.Lib.N72_5Fin (mE mE_mem mE_cont mE_inj mE_open mE_diff)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_deriv mu_real)
open IGBlueprint.Lib.N72_7Fin.Fnr
open Inn (ins ins_open ins_half)
open Lst (tw tw_lift tw_cont fm_H fm_diff fm_hasDeriv crc_om emb_cont)

/-- The chart. -/
def mp (d : IGBlueprint.ConeCollision) (q r : ℝ) : SphereMap := fun w => d.embed (pt (r * mE w + q))

/-- Its argument. -/
def am (W : Angle) (T : ℝ≥0) (q r : ℝ) (z : ℂ) : ℝ := tw W T (r * mu z + q) + va z

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision} {q r : ℝ}

theorem sm_im (hr : 0 < r) {w : Sph} (hw : w ∈ closure half) : 0 ≤ (r * mE w + q : ℂ).im := by
  have h := (mE_mem hw).1
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_nonneg hr.le h

theorem mu_H (hr : 0 < r) {z : ℂ} (hz : z ∈ H) : (r * mu z + q : ℂ) ∈ H := by
  have h : 0 < (mu z).im := (mE_open hz).1
  show 0 < (r * mu z + q : ℂ).im
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_pos hr h

/-- The projection in the plane, on the chart of the lap. -/
theorem proj_fm {W : Angle} {T : ℝ≥0} (g : AllGen W) {z : ℂ} (h : z ∈ H) : localCoord coneProjection (Fm W T z) = radialInv W T (crc (W T) z) := by
  rw [Goi.proj_plane (fm_H g h), turn_em g h, crc_om, Complex.exp_add]
  have h2 : Complex.exp (Complex.I * (W T + 2 * π * z)) = om W T z := by unfold om cis; rw [← Complex.exp_add]; congr 1; ring
  have hw := om_mem (W := W) (T := T) h
  have hw0 : om W T z ≠ 0 := om_ne _
  have h7 := (lr_spec (T := T) g).2.2 _ hw
  rw [ite_eq_right hw0] at h7
  rw [h2, h7, mul_div_cancel₀ _ hw0]

/-- **The projection is injective on the lap near `q`.** -/
theorem proj_inj {W : Angle} {T : ℝ≥0} (g : AllGen W) : InjOn (fun z => localCoord coneProjection (Fm W T z)) (H ∩ ball (q : ℂ) (1/2)) := fun z hz w hw e => by
  dsimp only at e
  rw [proj_fm g hz.1, proj_fm g hw.1] at e
  exact crc_inj_ball _ q hz.2 hw.2 ((g.gen0 T).2.2.1.injOn (N72_4Fin.crc_H hz.1) (N72_4Fin.crc_H hw.1) e)

theorem mp_cont (hd : d.record p x) (hr : 0 < r) : ContinuousOn (mp d q r) (closure half) :=
  (emb_cont hd).comp (OnePoint.continuous_coe.comp_continuousOn ((continuousOn_const.mul mE_cont).add continuousOn_const)) fun _ hw => N4_5.pt_mem_closure_half (sm_im hr hw)

theorem mp_inj (hg : Good p x.1) (hd : d.record p x) (hr : 0 < r) : InjOn (mp d q r) (closure half) := fun w hw v hv e => by
  have h1 := N72_6Fin.emb_inj hg hd (N4_5.pt_mem_closure_half (sm_im hr hw)) (N4_5.pt_mem_closure_half (sm_im hr hv)) e
  have h2 : (r * mE w + q : ℂ) = r * mE v + q := OnePoint.coe_injective h1
  exact mE_inj hw hv (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_right_cancel h2))

theorem mp_val (hg : Good p x.1) (hd : d.record p x) (hr : 0 < r) {z : ℂ} (hz : 0 ≤ z.im) : localCoord (mp d q r) z = Fm x.1.W (T p x.1) (r * mu z + q) :=
  emb_val hg hd (sm_im hr (N4_5.pt_mem_closure_half hz))

theorem mp_ins (hr : 0 < r) {z : ℂ} (hz : z ∈ H) : mp d q r (pt z) ∈ ins d := ⟨_, ⟨_, mu_H hr hz, rfl⟩, rfl⟩

theorem mu_ball (hr : 0 < r) {z : ℂ} (hz : z ∈ H) : ‖(r * mu z + q : ℂ) - q‖ < r := by
  have h : ‖mu z‖ < 1 := (mE_open hz).2.1
  rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  nlinarith

/-- **The chart.** -/
theorem mp_facts (hg : Good p x.1) (hd : d.record p x) (hr : 0 < r) (hr2 : r < 1/2) :
    ChordChart (mp d q r) (mp d q r '' half) (mp d q r (pt 0)) (mp d q r pole) ∧ mp d q r '' half ⊆ half ∧ InjOn coneProjection (mp d q r '' half) ∧
      Lift H (localCoord (mp d q r)) (am x.1.W (T p x.1) q r) := by
  have g := hg.sound.gen
  have hh : mp d q r '' half ⊆ half := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ins_half hd (mp_ins hr hz)
  have fp : ∀ z ∈ H, mp d q r (pt z) = pt (localCoord (mp d q r) z) := fun z hz =>
    (N57_2Fin.pt_value fun e => N17_2Comp.pole_not_mem_half (e ▸ ins_half hd (mp_ins (q := q) hr hz))).symm
  have e1 : EqOn (localCoord (mp d q r)) (fun z => Fm x.1.W (T p x.1) (r * mu z + q)) H := fun z hz => mp_val hg hd hr (le_of_lt hz)
  have hdv : ∀ z ∈ H, HasDerivAt (fun z => (r * mu z + q : ℂ)) (r * deriv mu z) z := fun z hz => by
    have h := mu_deriv hz
    rw [h.deriv]; exact (h.const_mul (r : ℂ)).add_const _
  have hdf : DifferentiableOn ℂ (localCoord (mp d q r)) H :=
    ((fm_diff g).comp (fun z hz => (hdv z hz).differentiableAt.differentiableWithinAt) fun z hz => mu_H hr hz).congr e1
  have hinj := (mp_inj (q := q) hg hd hr).mono subset_closure
  have li : InjOn (localCoord (mp d q r)) H := fun z hz w hw e => OnePoint.coe_injective (hinj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ((fp z hz).trans ((congrArg pt e).trans (fp w hw).symm)))
  have im : mp d q r '' half = pt '' (localCoord (mp d q r) '' H) := by
    show mp d q r '' (pt '' H) = _
    rw [image_image, image_image]; exact image_congr fp
  have ho : IsOpen (mp d q r '' half) := by
    rw [im]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (N24_3Fin.isOpen_image N59_2Fin.isOpen_uh hdf li)
  have hc := mp_cont (q := q) hd hr
  refine ⟨⟨⟨⟨N1_2.isRegion_half, ⟨ho, N1_2.isRegion_half.2.image _ (hc.mono subset_closure)⟩, ⟨mapsTo_image _ _, hinj, surjOn_image _ _⟩, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, rfl, rfl⟩,
    hh, ?_, ?_⟩
  · obtain ⟨v, hv, e⟩ := hz
    obtain rfl : v = z := OnePoint.coe_injective e
    exact hdf.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds hv)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ e
    have h1 : ∀ v ∈ H, value (coneProjection (mp d q r (pt v))) = localCoord coneProjection (Fm x.1.W (T p x.1) (r * mu v + q)) := fun v hv => by
      rw [fp v hv, e1 hv]; rfl
    have h2 : ∀ v ∈ H, (r * mu v + q : ℂ) ∈ H ∩ ball (q : ℂ) (1/2) := fun v hv => ⟨mu_H hr hv, by rw [mem_ball, dist_eq_norm]; exact (mu_ball hr hv).trans hr2⟩
    have h3 := proj_inj (q := q) (T := T p x.1) g (h2 z hz) (h2 w hw) (by dsimp only; rw [← h1 z hz, ← h1 w hw, e])
    show d.embed (pt (r * mu z + q)) = d.embed (pt (r * mu w + q))
    rw [h3]
  · refine ⟨?_, fun z hz => ?_⟩
    · exact ((tw_cont g).comp (fun z hz => (hdv z hz).continuousAt.continuousWithinAt) fun z hz => mu_H hr hz).add (mu_lift hr).1
    · rw [(e1.eventuallyEq_of_mem (N59_2Fin.isOpen_uh.mem_nhds hz)).deriv_eq]
      have h1 := fm_hasDeriv (T := T p x.1) g (mu_H (q := q) hr hz)
      have h2 := h1.comp z (hdv z hz)
      have h3 : deriv (fun z => Fm x.1.W (T p x.1) (r * mu z + q)) z = _ := h2.deriv
      rw [h3, ← h1.deriv]
      have h4 := (mu_lift hr).2 z hz
      rw [((mu_deriv hz).differentiableAt.hasDerivAt.const_mul (r : ℂ)).deriv] at h4
      have h5 := (tw_lift (T := T p x.1) (z := 0) g (S := H) fun y hy => by simpa using hy).2 _ (mu_H (q := q) hr hz)
      simp only [Complex.ofReal_zero, add_zero] at h5
      exact amul h5 h4

/-- **Only the open half-plane goes over the disk.** -/
theorem mp_half (hg : Good p x.1) (hd : d.record p x) (hr : 0 < r) {z : ℂ} (h0 : 0 ≤ z.im) (hz : ‖z‖ < 1/4) (h : mp d q r (pt z) ∈ ins d) : pt z ∈ half := by
  obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h
  have h1 := N72_6Fin.emb_inj hg hd (N4_5.pt_mem_closure_half (le_of_lt hw)) (N4_5.pt_mem_closure_half (sm_im hr (N4_5.pt_mem_closure_half h0))) e
  have h2 : w = r * mu z + q := OnePoint.coe_injective h1
  refine ⟨z, h0.lt_of_ne fun h3 => ?_, rfl⟩
  have h4 : z = (z.re : ℝ) := Complex.ext (by simp) (by simp [← h3])
  have h5 : (mu z).im = 0 := by
    rw [h4]; refine (mu_real ?_).1
    exact (Complex.abs_re_le_norm z).trans_lt (hz.trans (by norm_num))
  have h6 : 0 < w.im := hw
  rw [h2, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, h5] at h6
  simp at h6

end IGBlueprint.Lib.N72_8Fin.Lnr
