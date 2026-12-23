import IGBlueprint.Lib.N62_8FinArc
import IGBlueprint.Lib.N59_2FinRead
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N26_2

/-!
# Node 62.8: boundary values in small windows

`bv_restrict`: a boundary value passes to a half disc.
`bv_move`: a boundary value of a half-plane field read at a real point.
`coord_change`: the frozen relation of the two fields of a receiver, read through a chart into its cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

theorem cap_pts (r : ℝ) : points (hCap r) = halfDisk r := (N26_2.isOpen_halfDisk r).interior_eq

theorem bv_mono {U : Window} {h : Fld U} {I J : Set ℝ} {b : ℝ} (hb : boundaryValue h J b) (hI : I ⊆ J) :
    boundaryValue h I b := fun K h1 h2 h3 => hb K h1 h2 (h3.trans hI)

/-- **A boundary value passes to a half disc.** -/
theorem bv_restrict {U V : Window} (hVU : V ≤ U) {h : Fld U} {I J : Set ℝ} {b q ε : ℝ} (hV : points V = ball (q : ℂ) ε ∩ H)
    (hb : boundaryValue h J b) (hI : I ⊆ J) (hq : ∀ x ∈ I, x ∈ Ioo (q - ε) (q + ε)) :
    boundaryValue (restrictField V h) I b := by
  intro K hK hKH hKI Φ hΦ hc
  obtain ⟨h1, h2⟩ := hb K hK hKH (hKI.trans hI) Φ hΦ hc
  have hsub : ∀ᶠ n in atTop, tsupport (thinTest (Φ n) n) ⊆ points V := by
    rcases K.eq_empty_or_nonempty with he | hne
    · refine Eventually.of_forall fun n z hz => ?_
      have h3 : thinTest (Φ n) n = 0 := by
        funext w
        show (2 : ℝ) ^ n * _ = 0
        rw [image_eq_zero_of_notMem_tsupport (f := Φ n) fun hw => by simpa [he] using hΦ n hw, mul_zero]
      rw [h3, tsupport_zero] at hz
      exact absurd hz (notMem_empty z)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (Complex.continuous_im.continuousOn)
    obtain ⟨a, ha, hKa⟩ : ∃ a > 0, ∀ w ∈ K, |w.re - q| + a ≤ ε := by
      obtain ⟨w₀, hw₀, hmax⟩ := hK.exists_isMaxOn hne
        (f := fun w => |w.re - q|) (by fun_prop)
      have := hq _ (hKI ⟨w₀, hw₀, rfl⟩)
      refine ⟨ε - |w₀.re - q|, ?_, fun w hw => ?_⟩
      · rw [gt_iff_lt, sub_pos, abs_lt]; constructor <;> linarith [this.1, this.2]
      · have := hmax hw; dsimp only [mem_ofPred_eq] at this; linarith
    have hlim : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * a) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const ha
    filter_upwards [hlim.eventually_gt_atTop M] with n hn
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have h3 : tsupport (thinTest (Φ n) n) ⊆ {z : ℂ | (z.re + ↑((2 : ℝ) ^ n * z.im) * Complex.I : ℂ) ∈ K} := by
      refine closure_minimal (fun z hz => hΦ n (subset_tsupport _ ?_)) (hK.isClosed.preimage (by fun_prop))
      intro h0
      exact hz (by show (2 : ℝ) ^ n * _ = 0; rw [show Φ n _ = 0 from h0, mul_zero])
    intro z hz
    have h4 := h3 hz
    have h5 := hKa _ h4
    have h6 := hM _ h4
    have h7 : 0 < (z.re + ↑((2 : ℝ) ^ n * z.im) * Complex.I : ℂ).im := hKH h4
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add, Real.norm_eq_abs] at h5 h6 h7
    have hz0 : 0 < z.im := (mul_pos_iff_of_pos_left hp).1 h7
    rw [abs_of_pos h7] at h6
    have h8 : z.im < a := lt_of_mul_lt_mul_left (h6.trans_lt hn) hp.le
    rw [hV]
    refine ⟨?_, hz0⟩
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz0]
    linarith
  refine ⟨hsub, h2.congr' ?_⟩
  filter_upwards [hsub] with n hn
  rw [N2_3R.restrictField_apply hVU]
  congr 2
  ext z
  rw [N21_2.asTest_apply_of_le hVU, N59_2Fin.asTest_thin (hn.trans hVU), N59_2Fin.asTest_thin hn]

theorem germ_add (x : ℝ) (R : ℝ) : N59_2Fin.Germ (fun z => (x : ℂ) + z) (fun z => z - x) 0 x R R where
  rhG := ⟨by fun_prop, fun y _ => by simp⟩
  rhΨ := ⟨by fun_prop, fun y _ => by simp⟩
  injΨ := fun z _ w _ h => sub_left_injective h
  val := by simp
  re := fun z _ => by rw [deriv_const_add, deriv_id'']; simp
  maps := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    simpa using hz
  left := fun z _ => by ring

/-- **A boundary value read at a real point.** -/
theorem bv_move {g : HField} {J : Set ℝ} {b x r : ℝ} (σ : ℝ) (hb : boundaryValue g J b) (s : Side)
    (hJ : Ioo (x - r) (x + r) ⊆ J) :
    boundaryValue (coordField (hCap r) (fun z => (x : ℂ) + z) (fun _ => 0) σ g)
      {y | s.sign * y ∈ Ioo 0 r} b := by
  set V := win (ball (x : ℂ) r ∩ H) with hV
  have hVp : points V = ball (x : ℂ) r ∩ H := N59_2Fin.points_half x r
  have hVU : V ≤ hWin := fun z hz => by
    have : z ∈ points V := hz
    rw [hVp] at this; exact this.2
  have hUp : points (hCap r) = ball ((0 : ℝ) : ℂ) r ∩ H := by
    rw [cap_pts, halfDisk, inter_comm, Complex.ofReal_zero]
  have hm : MapsTo (fun z => (x : ℂ) + z) (ball ((0 : ℝ) : ℂ) r) (ball (x : ℂ) r) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢; simpa using hz
  have h1 : ∀ y : ℝ, s.sign * (y - x) ∈ Ioo 0 r → y ∈ Ioo (x - r) (x + r) := fun y hy => by
    cases s <;> simp only [Side.sign] at hy <;> constructor <;> linarith [hy.1, hy.2]
  have h2 := N59_2Fin.bv_transport (germ_add x (r + 1)) (ε := r) (ε' := r) (by linarith) (by linarith) hm hUp hVp
    (β := fun _ => 0) (β₀ := 0) continuousOn_const (fun _ _ => rfl) (s := s)
    (bv_restrict hVU (I := {y | s.sign * (y - x) ∈ Ioo 0 r}) hVp hb (fun y hy => hJ (h1 y hy)) h1)
  rw [add_zero] at h2
  have h3 : pullAdd (hCap r) (fun z => (x : ℂ) + z) (fun _ => 0) (restrictField V g) =
      coordField (hCap r) (fun z => (x : ℂ) + z) (fun _ => 0) σ g := by
    have hmV : MapsTo (fun z => (x : ℂ) + z) (points (hCap r)) (points V) := fun z hz => by
      rw [hUp] at hz
      rw [hVp]
      exact ⟨hm hz.1, by have : 0 < z.im := hz.2; show 0 < ((x : ℂ) + z).im; simpa using this⟩
    have h4 := N14_1.coordField_restrict_ambient hVU (f := fun z => (x : ℂ) + z) (a := fun _ => 0) σ
      (by fun_prop) (fun z _ w _ h => add_left_cancel h) hmV continuousOn_const g
    rw [← h4]
    unfold coordField
    congr 1
    funext z; ring
  rw [h3] at h2
  simpa only [sub_zero] using h2

/-- **The fields of a receiver, read through a chart into its cap.** -/
theorem coord_change {U : Window} {d : Receiver} {k θ : ℝ} {h : Fld U} {g : HField}
    (hdiff : DifferentiableOn ℂ (localCoord d.F) (points d.cap)) (hinj : InjOn (localCoord d.F) (points d.cap))
    (hmap : MapsTo (localCoord d.F) (points d.cap) (points U)) (hlift : Lift (points d.cap) (localCoord d.F) d.arg)
    (hfield : restrictField d.cap g = coordField d.cap (localCoord d.F) d.arg (chi k) (shift h (θ * chi k)))
    {V : Window} {T : ℂ → ℂ} {a : ℂ → ℝ} (hT : DifferentiableOn ℂ T (points V)) (hTi : InjOn T (points V))
    (hTm : MapsTo T (points V) (points d.cap)) (ha : ContinuousOn a (points V)) :
    coordField V T a (chi k) g =
      shift (coordField V (localCoord d.F ∘ T) (fun z => a z + d.arg (T z)) (chi k) h) (θ * chi k) := by
  have hcap : d.cap ≤ hWin := fun z hz => by
    have : z ∈ points d.cap := hz
    rw [cap_points] at this; exact this.1
  have h1 := N14_1.coordField_comp_on (chi k) hdiff hinj hmap hlift.1 hT hTi hTm ha
    (j := localCoord d.F ∘ T) (c := fun z => a z + d.arg (T z)) (fun _ _ => rfl) (fun _ _ => add_comm _ _)
    (shift h (θ * chi k))
  rw [← hfield, N14_1.coordField_restrict_ambient hcap (chi k) hT hTi hTm ha g] at h1
  rw [h1]
  exact N21_2.pullAdd_shift_window (hdiff.comp hT hTm) (hinj.comp hTi hTm) (hmap.comp hTm)
    (continuousOn_const.mul (ha.add (hlift.1.comp hT.continuousOn hTm))) h _

theorem bv_shift {U : Window} {h : Fld U} {I : Set ℝ} {b c : ℝ} (hb : boundaryValue h I b) :
    boundaryValue (shift h c) I (b + c) := by
  intro K hK hKH hKI Φ hΦ hc
  obtain ⟨h1, h2⟩ := hb K hK hKH hKI Φ hΦ hc
  refine ⟨h1, h2.congr' ?_⟩
  filter_upwards [h1] with n hn
  have h3 : (∫ z, asTest U (thinTest (Φ n) n) z) = ∫ z, Φ n z := by
    have := N59_2Fin.integral_thin_mul (Φ n) n (fun _ => 1)
    simp only [one_mul] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun z => N59_2Fin.asTest_thin hn z)
  rw [show shift h c (asTest U (thinTest (Φ n) n)) = h (asTest U (thinTest (Φ n) n)) +
    regular U (fun _ => c) (asTest U (thinTest (Φ n) n)) from rfl, N26_1Fin.regular_zs continuous_const,
    integral_const_mul, h3]
  ring

/-- A reading in a half disc is a reading in the smaller ones. -/
theorem bv_shrink {U : Window} {h : Fld U} {T : ℂ → ℂ} {a : ℂ → ℝ} {σ r m b : ℝ} (hmr : m ≤ r)
    (hT : DifferentiableOn ℂ T (halfDisk r)) (hTi : InjOn T (halfDisk r)) (hTm : MapsTo T (halfDisk r) (points U))
    (ha : ContinuousOn a (halfDisk r)) (hb : boundaryValue (coordField (hCap r) T a σ h) (Ioo (-r) r) b) :
    boundaryValue (coordField (hCap m) T a σ h) (Ioo (-m) m) b := by
  have hsub : halfDisk m ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball hmr hz.2⟩
  have hVU : hCap m ≤ hCap r := fun z hz => by
    have : z ∈ points (hCap m) := hz
    rw [cap_pts] at this
    show z ∈ points (hCap r)
    rw [cap_pts]; exact hsub this
  have h1 := bv_restrict hVU (q := 0) (ε := m) (I := Ioo (-m) m)
    (by rw [cap_pts, halfDisk, inter_comm, Complex.ofReal_zero]) hb (Ioo_subset_Ioo (by linarith) hmr)
    (fun x hx => by simpa using hx)
  rw [← cap_pts] at hT hTi hTm ha
  have h2 : restrictField (hCap m) (coordField (hCap r) T a σ h) = coordField (hCap m) T a σ h :=
    N21_2.restrictField_pullAdd hVU hT hTi hTm (continuousOn_const.mul ha) h
  rwa [h2] at h1

end IGBlueprint.Lib.N62_8Fin
