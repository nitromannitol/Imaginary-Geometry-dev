import IGBlueprint.Lib.N62_6FinDefsC
import IGBlueprint.Lib.N62_6FinFrw
import IGBlueprint.Lib.N62_6FinGlu

/-!
# Node 62.6: the chart of the western corner

`chE`: the chart at the pole for a line which starts at the point `ξ` of the frame. `chE_sector`: it is a sector at the pole with the genuine side on the left.
`chE_field`: in this chart the field of the line is the field of the slit at the western corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_1Fin (points_hv hv_le)

variable {k φ : ℝ}

/-- The chart. -/
def chE (ξ : ℝ) : EndChart := ⟨translate (-(ξ:ℂ)) ∘ exchange, fun u => 2 * π - 2 * u.arg⟩

theorem chE_pt (ξ : ℝ) {u : ℂ} (hu : u ≠ 0) : (chE ξ).f (pt u) = pt (-u⁻¹ - ξ) := by
  show translate (-(ξ:ℂ)) (exchange (pt u)) = _
  rw [N33_1Fin.exchange_pt hu]
  show pt (-u⁻¹ + -(ξ:ℂ)) = _
  rw [sub_eq_add_neg]

theorem chE_real (ξ : ℝ) {u : ℝ} (hu : u ≠ 0) : (chE ξ).f (realPt u) = realPt (-u⁻¹ - ξ) := by
  have h := chE_pt ξ (u := (u:ℂ)) (Complex.ofReal_ne_zero.2 hu)
  refine h.trans ?_
  show pt _ = pt _
  push_cast; rfl

theorem chE_zero (ξ : ℝ) : (chE ξ).f (pt 0) = pole := by
  show translate (-(ξ:ℂ)) (exchange (pt 0)) = _
  rw [N33_1Fin.exchange_zero]; rfl

theorem chE_cont (ξ : ℝ) : Continuous (chE ξ).f := (N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange

theorem chE_inj (ξ : ℝ) : Function.Injective (chE ξ).f := (N5_2L.translate_injective _).comp N7_1C.exchange_injective

/-- The point of the chart for a point of the half-plane. -/
theorem chE_back (ξ : ℝ) (q : Sph) : (chE ξ).f (exchange (translate (ξ:ℂ) q)) = q := by
  show translate (-(ξ:ℂ)) (exchange (exchange (translate (ξ:ℂ) q))) = q
  rw [N3_2.exchange_exchange, trn_back]

/-- A real translation preserves the closed half-plane. -/
theorem trn_up (ξ : ℝ) {q : Sph} (hq : q ∈ closure half) : translate (ξ:ℂ) q ∈ closure half := by
  induction q using OnePoint.rec with
  | infty => exact hq
  | coe z =>
    show pt (z + (ξ:ℂ)) ∈ closure half
    refine N10_8Fin.mem_closed.2 ?_
    have : 0 ≤ z.im := N10_8Fin.mem_closed.1 hq
    simpa using this

/-- **The sector.** -/
theorem chE_sector {ξ ρ : ℝ} (hξ : 0 < ξ) (hρ : 0 < ρ) (h : ρ * ξ < 1) : (chE ξ).sector ρ .left pole := by
  have hne : ∀ u ∈ halfDisk ρ, u ≠ 0 := fun u hu h0 => by
    have : 0 < u.im := hu.1
    rw [h0] at this; exact lt_irrefl _ this
  have hloc : EqOn (chE ξ).coord (fun u => -u⁻¹ - ξ) (halfDisk ρ) := fun u hu => by
    show value ((chE ξ).f (pt u)) = _
    rw [chE_pt ξ (hne u hu)]; rfl
  have hder : ∀ u ∈ halfDisk ρ, HasDerivAt (fun u : ℂ => -u⁻¹ - ξ) ((u ^ 2)⁻¹) u := fun u hu => by
    simpa using ((hasDerivAt_inv (hne u hu)).neg).sub_const (ξ:ℂ)
  have hop : IsOpen (halfDisk ρ) := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  refine ⟨hρ, chE_zero ξ, (chE_cont ξ).continuousOn, (chE_inj ξ).injOn, ?_, ?_, ?_, ⟨?_, fun u hu => ?_⟩, fun v hv => ?_⟩
  · have h1 : (fun q : Sph => exchange (translate (ξ:ℂ) q)) ⁻¹' (EndChart.base ρ) ∈ 𝓝[closure half] pole := by
      have hc : Continuous fun q : Sph => exchange (translate (ξ:ℂ) q) := N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate _)
      have h2 : (pt '' ball (0:ℂ) ρ) ∈ 𝓝 (exchange (translate (ξ:ℂ) pole)) := by
        rw [show translate (ξ:ℂ) pole = pole from rfl, N33_1Fin.exchange_pole]
        exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hρ, rfl⟩
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds h2), self_mem_nhdsWithin] with q h3 h4
      obtain ⟨w, hw, h5⟩ := h3
      have h6 : exchange (translate (ξ:ℂ) q) ∈ closure half := N3_2.mapsTo_exchange (trn_up ξ h4)
      have h5' : pt w = exchange (translate (ξ:ℂ) q) := h5
      rw [← h5'] at h6
      rw [mem_preimage, ← h5']
      refine mem_base ?_ (mem_ball_zero_iff.1 hw)
      rw [show closure (H : Set ℂ) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
      exact N10_8Fin.mem_closed.1 h6
    exact mem_of_superset h1 fun q hq => ⟨_, hq, chE_back ξ q⟩
  · exact (fun u hu => ((hder u hu).differentiableAt.differentiableWithinAt)) |> fun h => DifferentiableOn.congr h hloc
  · rintro _ ⟨u, hu, rfl⟩
    rw [chE_pt ξ (hne u hu)]
    refine ⟨_, ?_, rfl⟩
    show 0 < (-u⁻¹ - (ξ:ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hu.1 (Complex.normSq_pos.2 (hne u hu))
  · exact continuousOn_const.sub (continuousOn_const.mul fun u hu => (Complex.continuousAt_arg (.inr (ne_of_gt (show 0 < u.im from hu.1)))).continuousWithinAt)
  · have h1 : (chE ξ).coord =ᶠ[𝓝 u] fun u => -u⁻¹ - ξ := by filter_upwards [hop.mem_nhds hu] with w hw using hloc hw
    rw [h1.deriv_eq, (hder u hu).deriv]
    have h2 := N27_1Fin.argOf_inv' (N27_3Fin.argOf_mul (N27_3Fin.argOf_arg (hne u hu)) (N27_3Fin.argOf_arg (hne u hu)))
    rw [← pow_two] at h2
    have h3 := N27_3Fin.argOf_add_turn h2 1
    convert h3 using 1
    show 2 * π - 2 * u.arg = _
    show _ = -(u.arg + u.arg) + ((1:ℤ):ℝ) * (2 * π)
    push_cast; ring
  · have hv0 : 0 < v := hv.1
    have h1 : ξ < v⁻¹ := by
      rw [lt_inv_comm₀ hξ hv0]
      refine hv.2.trans ?_
      rw [lt_inv_comm₀ hρ hξ, ← one_div, lt_div_iff₀ hρ]; linarith
    have e1 : (chE ξ).f (realPt (Side.left.sign * v)) = realPt (v⁻¹ - ξ) := by
      rw [show Side.left.sign * v = -v from by show (-1:ℝ) * v = -v; ring, chE_real ξ (neg_ne_zero.2 hv0.ne'), inv_neg, neg_neg]
    have e2 : (chE ξ).f (realPt (-Side.left.sign * v)) = realPt (-v⁻¹ - ξ) := by
      rw [show -Side.left.sign * v = v from by show -(-1:ℝ) * v = v; ring, chE_real ξ hv0.ne']
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, ite_eq_left rfl]
      exact ⟨v⁻¹ - ξ, by show 0 < (1:ℝ) * (v⁻¹ - ξ); linarith, rfl⟩
    · rw [e2, ite_eq_left rfl]
      exact ⟨-v⁻¹ - ξ, by show 0 < (-1:ℝ) * (-v⁻¹ - ξ); linarith [inv_pos.2 hv0], rfl⟩
    · have h2 : Tendsto (fun u : ℂ => 2 * π - 2 * u.arg) (𝓝[{z : ℂ | 0 ≤ z.im}] ((-v : ℝ) : ℂ)) (𝓝 (2 * π - 2 * π)) :=
        tendsto_const_nhds.sub ((Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using hv0) (by simp)).const_mul 2)
      rw [sub_self] at h2
      rw [show Side.left.sign * v = -v from by show (-1:ℝ) * v = -v; ring]
      exact h2.mono_left (nhdsWithin_mono _ fun z hz => le_of_lt (show 0 < z.im from hz.1))

/-- **The field in the chart.** -/
theorem chE_pull {ξ ρ : ℝ} (g : HField) : (chE ξ).pull k ρ (mvf k ξ φ (invM k g)) = shift (restrictField (hCap ρ) g) (φ * chi k) := by
  have hcap : points (hCap ρ) = halfDisk ρ := N63_6Fin.cap_points ρ
  have hsub : points (hCap ρ) ⊆ H := by rw [hcap]; exact inter_subset_left
  have hne : ∀ u ∈ points (hCap ρ), u ≠ 0 := fun u hu h0 => by
    have : 0 < u.im := hsub hu
    rw [h0] at this; exact lt_irrefl _ this
  have hloc : ∀ u ∈ points (hCap ρ), (chE ξ).coord u = -u⁻¹ - ξ := fun u hu => by
    show value ((chE ξ).f (pt u)) = _
    rw [chE_pt ξ (hne u hu)]; rfl
  obtain ⟨⟨j1, j2, j3⟩, -⟩ := conf_inv
  have hta : ContinuousOn (fun z : ℂ => -chi k * (-2 * z.arg)) H := continuousOn_const.mul (continuousOn_const.mul fun z hz =>
    (Complex.continuousAt_arg (.inr (ne_of_gt (show 0 < z.im from hz)))).continuousWithinAt)
  have hca : ContinuousOn (fun z : ℂ => -chi k * (2 * π - 2 * z.arg)) (points (hCap ρ)) := continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul fun z hz =>
    (Complex.continuousAt_arg (.inr (ne_of_gt (show 0 < z.im from hsub hz)))).continuousWithinAt))
  have hmv : MapsTo (fun w : ℂ => w + (ξ:ℂ)) (points hWin) (points hWin) := fun w hw => (N27_3K4.add_mem ξ).2 hw
  have i1 : DifferentiableOn ℂ (fun u : ℂ => -u⁻¹ - (ξ:ℂ)) (points (hCap ρ)) := (j1.mono hsub).sub_const _
  have i2 : InjOn (fun u : ℂ => -u⁻¹ - (ξ:ℂ)) (points (hCap ρ)) := fun a ha b hb e => j2 (hsub ha) (hsub hb) (sub_left_injective e)
  have i3 : MapsTo (fun u : ℂ => -u⁻¹ - (ξ:ℂ)) (points (hCap ρ)) (points hWin) := fun u hu => by
    have h1 : 0 < (-u⁻¹).im := j3 (hsub hu)
    show 0 < (-u⁻¹ - (ξ:ℂ)).im
    simpa using h1
  show coordField (hCap ρ) (chE ξ).coord (chE ξ).arg (chi k) (mvf k ξ φ (invM k g)) = _
  have e1 : coordField (hCap ρ) (chE ξ).coord (chE ξ).arg (chi k) (mvf k ξ φ (invM k g)) =
      pullAdd (hCap ρ) (fun u : ℂ => -u⁻¹ - (ξ:ℂ)) (fun z : ℂ => -chi k * (2 * π - 2 * z.arg)) (mvf k ξ φ (invM k g)) :=
    N4_6FieldRead.pullAdd_congr_on _ hloc fun _ _ => rfl
  rw [e1]
  unfold mvf invM
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hCap ρ) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) hmv continuousOn_const i1 i2 i3 hca]
  have i1' : DifferentiableOn ℂ ((fun w : ℂ => w + (ξ:ℂ)) ∘ fun u : ℂ => -u⁻¹ - (ξ:ℂ)) (points (hCap ρ)) := i1.add_const _
  have hcs : ContinuousOn (fun z : ℂ => φ * chi k + -chi k * (2 * π - 2 * z.arg)) (points (hCap ρ)) := continuousOn_const.add hca
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hCap ρ) j1 j2 j3 hta i1' (fun a ha b hb e => i2 ha hb (add_right_cancel e))
    (fun u hu => hmv (i3 hu)) hcs]
  have e3 := N21_2Fin.pullAdd_shift (U := hWin) (V := hCap ρ) (f := fun z => z) (g := fun _ => 0) (g' := fun _ => 0) differentiableOn_id (injOn_id _)
    (fun _ hz => hsub hz) continuousOn_const (φ * chi k) 0 (fun _ _ => by simp) g
  have e4 := N21_2Fin.pullAdd_shift (U := hWin) (V := hCap ρ) (f := fun z => z) (g := fun _ => φ * chi k) (g' := fun _ => 0) differentiableOn_id (injOn_id _)
    (fun _ hz => hsub hz) continuousOn_const (φ * chi k) (φ * chi k) (fun _ _ => (sub_self _).symm) g
  rw [sub_self, N25_2Pin.shift_zero] at e4
  rw [sub_zero] at e3
  rw [← N27_3Fin.pullAdd_self (show hCap ρ ≤ hWin from hsub) g, ← e3, e4]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun u hu => ?_) fun u hu => ?_
  · show -(-u⁻¹ - (ξ:ℂ) + (ξ:ℂ))⁻¹ = u
    rw [sub_add_cancel, inv_neg, inv_inv, neg_neg]
  · show -chi k * (-2 * (-u⁻¹ - (ξ:ℂ) + (ξ:ℂ)).arg) + (φ * chi k + -chi k * (2 * π - 2 * u.arg)) = φ * chi k
    rw [sub_add_cancel, N25_6Fin.arg_neg_inv (hsub hu)]; ring

variable {θ b : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {pr : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField} {h g : HField}

/-- **The field of the slit in the chart.** -/
theorem chE_field (hR : Read k θ d z G pr p x t Z) (hh : h ∈ G) {R ρ ξ : ℝ} (hρ : ρ ≤ R) (hg : restrictField (capW R) g = cFld k θ p .left R (pr h, Z h))
    (hφ : φ * chi k = θ * chi k + ((⟨k,θ,d,z,h⟩ : Arrival).cornerShift .right - b)) :
    (chE ξ).pull k ρ (mvf k ξ φ (invM k g)) = moveField (hCap ρ) (-(⟨k,θ,d,z,h⟩ : Arrival).width) 0 (slitF ⟨k,θ,d,z,h⟩ b) := by
  set a : Arrival := ⟨k,θ,d,z,h⟩ with ha
  have hcap : points (hCap ρ) = halfDisk ρ := N63_6Fin.cap_points ρ
  have hsub : points (hCap ρ) ⊆ H := by rw [hcap]; exact inter_subset_left
  have hle : hCap ρ ≤ capW R := by
    show points _ ⊆ points _
    rw [hcap, capW_pts]; exact inter_subset_inter_right _ (ball_subset_ball hρ)
  have hc : a.port .left = p .left (pr h) := hR.port h hh .left
  have mv : ∀ (c : ℝ) (W : Window), points W ⊆ H → MapsTo (fun w : ℂ => w + (c:ℂ)) (points W) (points hWin) := fun c W hW w hw => (N27_3K4.add_mem c).2 (hW hw)
  have ms : ∀ (c u : ℝ) (W : Window), points W ⊆ H → ∀ V : HField, moveField W (c:ℂ) 0 (shift V u) = shift (moveField W (c:ℂ) 0 V) u := fun c u W hW V => by
    have := N21_2Fin.pullAdd_shift (U := hWin) (V := W) (f := fun w : ℂ => w + ((c:ℝ):ℂ)) (g := fun _ => 0) (g' := fun _ => 0) (by fun_prop)
      (fun _ _ _ _ e => add_right_cancel e) (mv c W hW) continuousOn_const u 0 (fun _ _ => by simp) V
    rwa [sub_zero] at this
  have ss : ∀ (W : Window) (V : Fld W) (u u' : ℝ), shift (shift V u) u' = shift V (u + u') := fun W V u u' => by
    refine N25_2Pin.fld_ext fun ψ => ?_
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring
  have rs : ∀ (V : HField) (u : ℝ), restrictField (hCap ρ) (shift V u) = shift (restrictField (hCap ρ) V) u := fun V u => by
    have := N21_2Fin.pullAdd_shift (U := hWin) (V := hCap ρ) (f := fun z => z) (g := fun _ => 0) (g' := fun _ => 0) differentiableOn_id (injOn_id _)
      (fun _ hz => hsub hz) continuousOn_const u 0 (fun _ _ => by simp) V
    rwa [sub_zero, N27_3Fin.pullAdd_self (show hCap ρ ≤ hWin from hsub), N27_3Fin.pullAdd_self (show hCap ρ ≤ hWin from hsub)] at this
  have e1 : restrictField (hCap ρ) g = shift (moveField (hCap ρ) (a.port .left : ℂ) 0 a.unzipped) (-(θ * chi k)) := by
    rw [← N28_2Fin.restrict_restrict hle (capW_le R), hg]
    show restrictField (hCap ρ) (restrictField (capW R) (shift (moveField hWin (p .left (pr h) : ℂ) 0 (Z h)) _)) = _
    rw [N28_2Fin.restrict_restrict hle (capW_le R), rs, ← hc, ← hR.unz h hh]
    congr 1
    unfold moveField
    exact N27_5FinHR.restrict_pull (U := hWin) (B := hWin) hsub (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) (mv _ hWin subset_rfl) continuousOn_const _
  have e2 : moveField (hCap ρ) (-a.width : ℂ) 0 (moveField hWin (a.port .right : ℂ) 0 a.unzipped) = moveField (hCap ρ) (a.port .left : ℂ) 0 a.unzipped := by
    unfold moveField
    have m1 : MapsTo (fun w : ℂ => w + (-a.width : ℂ)) (points (hCap ρ)) (points hWin) := by
      have := mv (-a.width) (hCap ρ) hsub
      rwa [Complex.ofReal_neg] at this
    rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hCap ρ) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) (mv _ hWin subset_rfl) continuousOn_const
      (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) m1 continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun u _ => ?_) fun _ _ => add_zero _
    show u + (-a.width : ℂ) + (a.port .right : ℂ) = u + (a.port .left : ℂ)
    have : (a.port .right : ℂ) = (a.port .left : ℂ) + (a.width : ℂ) := by
      rw [← Complex.ofReal_add]; congr 1
      show a.corners.2 = a.corners.1 + (a.corners.2 - a.corners.1); ring
    rw [this]; ring
  rw [chE_pull, e1, ss]
  show _ = moveField (hCap ρ) (-a.width : ℂ) 0 (shift (moveField hWin (a.port .right : ℂ) 0 a.unzipped) (a.cornerShift .right - b))
  have e3 := ms (-a.width) (a.cornerShift .right - b) (hCap ρ) hsub (moveField hWin (a.port .right : ℂ) 0 a.unzipped)
  rw [Complex.ofReal_neg] at e3
  rw [e3, e2, hφ]
  congr 1; ring

end IGBlueprint.Lib.N62_6Fin
