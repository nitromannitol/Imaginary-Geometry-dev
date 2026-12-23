import IGBlueprint.Lib.N72_4FinUseCar
import IGBlueprint.Lib.N72_4FinPrbCht
import IGBlueprint.Lib.N77_3FinInner
import IGBlueprint.Lib.N62_8FinPrHlp

/-!
# Node 72.4, the restarts: the chart and the field

`Past`: the chart `Z` of the past of a path, with its lift and the field of the restart. `chF`: the chart from the half-plane to the half disc of radius `r` in the
coordinate of the restart, then through `Z`, then moved by `z`. `chF_field`: the partner field on a small half disc is the field of the window in this chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Use

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N72_4Fin.Prb

/-- **The chart of the past.** -/
structure Past (k : ℝ) (G G₁ : HField) (Z : SphereMap) (u : ℂ → ℂ) (α : ℂ → ℝ) : Prop where
  sem : Sem Z
  eqn : ∀ y ∈ H, Z (pt y) = pt (u y)
  lift : Lift H u α
  fld : G₁ = coordField hWin u α (chi k) G

variable {k r z R : ℝ} {G G₁ G' : HField} {Z : SphereMap} {u : ℂ → ℂ} {α : ℂ → ℝ}

theorem Past.loc (P : Past k G G₁ Z u α) {y : ℂ} (hy : y ∈ H) : localCoord Z y = u y := by
  show value (Z (pt y)) = _; rw [P.eqn y hy]; rfl

theorem Past.diff (P : Past k G G₁ Z u α) : DifferentiableOn ℂ u H := P.sem.diff.congr fun _ hy => (P.loc hy).symm

theorem Past.maps (P : Past k G G₁ Z u α) : MapsTo u H H := fun y hy => by
  have h := P.sem.up (show pt y ∈ half from ⟨y, hy, rfl⟩)
  rw [P.eqn y hy] at h
  exact N59_2Fin.mem_half.1 h

theorem Past.inj (P : Past k G G₁ Z u α) : InjOn u H := fun y hy w hw e =>
  OnePoint.coe_injective (P.sem.injh ⟨y, hy, rfl⟩ ⟨w, hw, rfl⟩ (by
    show Z (pt y) = Z (pt w); rw [P.eqn y hy, P.eqn w hw, e]))

/-- No past. -/
theorem past_id (k : ℝ) (G : HField) : Past k G G id (fun y => y) (fun _ => 0) where
  sem := ⟨continuousOn_id, injOn_id _, mapsTo_id _, differentiableOn_id⟩
  eqn _ _ := rfl
  lift := ⟨continuousOn_const, fun y _ => by
    have : deriv (fun y : ℂ => y) y = 1 := deriv_id y
    rw [this]; exact ⟨one_ne_zero, by simp [cis]⟩⟩
  fld := by
    have h := N62_8Fin.coord_id (k := k) (O := hWin) (U := hWin) le_rfl G
    rw [N21_2.restrictField_self] at h
    exact h.symm

/-- The half disc of radius `r` in the coordinate of the restart. -/
def rv (r : ℝ) (y : ℂ) : ℂ := (r : ℂ) * iv y

theorem rv_mem (hr : 0 < r) {y : ℂ} (hy : y ∈ H) : rv r y ∈ H ∧ ‖rv r y‖ < r := by
  obtain ⟨h1, h2, -⟩ := iv_mem hy
  refine ⟨by show 0 < (rv r y).im; unfold rv; rw [Complex.im_ofReal_mul]; exact mul_pos hr h1, ?_⟩
  unfold rv; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; nlinarith

theorem iv_inj : InjOn iv H := fun y hy w hw e => by rw [← (iv_mem hy).2.2, ← (iv_mem hw).2.2, e]

theorem iv_diff : DifferentiableOn ℂ iv H := fun _ hy => (iv_deriv hy).differentiableAt.differentiableWithinAt

theorem rv_lift (hr : 0 < r) : Lift H (rv r) psa := by
  have h := psi_lift (z := 0) hr
  refine ⟨h.1, fun y hy => ?_⟩
  have e : localCoord (psi 0 r) = rv r := by
    funext v; show ((0 : ℝ) : ℂ) + (r : ℂ) * ivs (pt v) = _; rw [Complex.ofReal_zero, zero_add]; rfl
  rw [← e]; exact h.2 y hy

/-- **The chart.** -/
def chF (r z : ℝ) (Z : SphereMap) (p : Sph) : Sph := translate (z : ℂ) (Z (pt ((r : ℂ) * ivs p)))
/-- Its coordinate. -/
def cht (r z : ℝ) (u : ℂ → ℂ) (y : ℂ) : ℂ := u (rv r y) + (z : ℂ)
/-- Its argument. -/
def cha (r : ℝ) (α : ℂ → ℝ) (y : ℂ) : ℝ := α (rv r y) + psa y

theorem chF_pt (hr : 0 < r) (P : Past k G G₁ Z u α) {y : ℂ} (hy : y ∈ H) : chF r z Z (pt y) = pt (cht r z u y) := by
  show translate (z : ℂ) (Z (pt (rv r y))) = _
  rw [P.eqn _ (rv_mem hr hy).1]; rfl

theorem chF_sem (hr : 0 < r) (P : Past k G G₁ Z u α) : Sem (chF r z Z) where
  cont := by
    refine (N5_2.continuous_translate _).comp_continuousOn (P.sem.cont.comp (OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul ivs_cont)) fun p hp => ?_)
    refine N4_5.pt_mem_closure_half ?_
    rw [Complex.im_ofReal_mul]; exact mul_nonneg hr.le (ivs_mem hp).1.1
  injh := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩ e
    change chF r z Z (pt y) = chF r z Z (pt w) at e
    rw [chF_pt hr P hy, chF_pt hr P hw] at e
    have h1 := P.inj (rv_mem hr hy).1 (rv_mem hr hw).1 (add_right_cancel (OnePoint.coe_injective e))
    have h2 := iv_inj hy hw (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h1)
    rw [h2]
  up := by
    rintro _ ⟨y, hy, rfl⟩
    rw [chF_pt hr P hy]
    refine ⟨_, ?_, rfl⟩
    have := P.maps (rv_mem hr hy).1
    show 0 < (u (rv r y) + (z:ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact this
  diff := by
    have h : DifferentiableOn ℂ (cht r z u) H := (P.diff.comp (iv_diff.const_mul _) fun y hy => (rv_mem hr hy).1).add_const _
    exact h.congr fun y hy => by show value (chF r z Z (pt y)) = _; rw [chF_pt hr P hy]; rfl

theorem chF_lift (hr : 0 < r) (P : Past k G G₁ Z u α) : Lift H (localCoord (chF r z Z)) (cha r α) := by
  have l := rv_lift hr
  have hm : MapsTo (rv r) H H := fun y hy => (rv_mem hr hy).1
  have hd : DifferentiableOn ℂ (rv r) H := iv_diff.const_mul _
  refine ⟨(P.lift.1.comp hd.continuousOn hm).add l.1, fun y hy => ?_⟩
  have h1 : localCoord (chF r z Z) =ᶠ[𝓝 y] cht r z u := by
    filter_upwards [N1_1.isOpen_H.mem_nhds hy] with v hv
    show value (chF r z Z (pt v)) = _; rw [chF_pt hr P hv]; rfl
  have d1 := (P.diff.differentiableAt (N1_1.isOpen_H.mem_nhds (hm hy))).hasDerivAt
  have d2 := (hd.differentiableAt (N1_1.isOpen_H.mem_nhds hy)).hasDerivAt
  have d3 : HasDerivAt (cht r z u) (deriv u (rv r y) * deriv (rv r) y) y := (d1.comp y d2).add_const _
  rw [h1.deriv_eq, d3.deriv]
  exact N4_5X.argOf_mul (P.lift.2 _ (hm hy)) (l.2 y hy)

/-! ### The field -/

theorem iv_small {y : ℂ} (hy : y ∈ halfDisk (1/3)) : ‖iv y‖ < 1/2 := by
  obtain ⟨-, h2, h3⟩ := iv_mem hy.1
  have h4 : ‖y‖ < 1/3 := mem_ball_zero_iff.1 hy.2
  by_contra hn
  push Not at hn
  have h5 : ‖1 + iv y ^ 2‖ ≤ 1 + ‖iv y‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one, norm_pow]
  have h6 : 0 < ‖1 + iv y ^ 2‖ := norm_pos_iff.2 (sq_ne h2)
  have h7 : ‖y‖ * ‖1 + iv y ^ 2‖ = ‖iv y‖ := by
    have e : ‖y‖ = ‖iv y‖ / ‖1 + iv y ^ 2‖ := by rw [← norm_div]; exact congrArg norm h3.symm
    rw [e, div_mul_cancel₀ _ h6.ne']
  nlinarith [norm_nonneg y]

theorem le_jh (w : ℂ) : le w = jh (w/2) := by unfold le jh; rw [N72_5Fin.sE_eq]

/-- **The partner field in the window.** -/
theorem chF_field (hr : 0 < r) (P : Past k G G₁ Z u α)
    (hL : coordField (hCap 1) (ln r) (fun w => (ln' r w).im) (chi k) G₁ = coordField (hCap 1) le (fun w => (le' w).im) (chi k) G')
    (hs : ∀ y ∈ H, ‖y‖ < r → ‖u y‖ < R) {f : Fld (hb z R)}
    (hf : restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f) :
    restrictField (hCap (1/3)) G' = coordField (hCap (1/3)) (localCoord (chF r z Z)) (cha r α) (chi k) f := by
  have p1 : points (hCap 1) = halfDisk 1 := N5_2Fin.points_hCap 1
  have p3 : points (hCap (1/3)) = halfDisk (1/3) := N5_2Fin.points_hCap _
  have pR : points (hCap R) = halfDisk R := N5_2Fin.points_hCap R
  have hsub : halfDisk (1/3) ⊆ H := inter_subset_left
  set m : ℂ → ℂ := fun y => 2 * iv y with hm
  have mm : MapsTo m (halfDisk (1/3)) (halfDisk 1) := fun y hy => by
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · show 0 < (2 * iv y).im
      have := (iv_mem (hsub hy)).1
      have e : (2 * iv y).im = 2 * (iv y).im := by simp
      rw [e]; positivity
    · show ‖2 * iv y‖ < 1
      rw [norm_mul]; have := iv_small hy; norm_num; linarith
  have md : DifferentiableOn ℂ m (points (hCap (1/3))) := by rw [p3]; exact (iv_diff.mono hsub).const_mul _
  have mi : InjOn m (points (hCap (1/3))) := by
    rw [p3]; exact fun y hy w hw e => iv_inj (hsub hy) (hsub hw) (mul_left_cancel₀ two_ne_zero e)
  have mM : MapsTo m (points (hCap (1/3))) (points (hCap 1)) := by rw [p1, p3]; exact mm
  have ac : ContinuousOn psa (points (hCap (1/3))) := by rw [p3]; exact (rv_lift one_pos).1.mono hsub
  have rm : MapsTo (rv r) H H := fun y hy => (rv_mem hr hy).1
  have rd : DifferentiableOn ℂ (rv r) H := iv_diff.const_mul _
  have ri : InjOn (rv r) H := fun y hy w hw e => iv_inj hy hw (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') e)
  have Sl := symB_ln hr
  have Se := symB_le
  have hN : hCap (1/3) ≤ hWin := fun y hy => by
    have : y ∈ points (hCap (1/3)) := hy
    rw [p3] at this; exact hsub this
  -- the two sides of the partner relation, through `m`
  have E1 : coordField (hCap (1/3)) m psa (chi k) (coordField (hCap 1) le (fun w => (le' w).im) (chi k) G') = restrictField (hCap (1/3)) G' := by
    rw [N14_1.coordField_comp_on (U := hWin) (chi k) (by rw [p1]; exact Se.hol.mono inter_subset_right) (by rw [p1]; exact Se.inj.mono inter_subset_right)
      (by rw [p1]; exact Se.maps) (by rw [p1]; exact Se.lift.1) md mi mM ac (j := id) (c := fun _ => 0) (fun y hy => ?_) (fun y hy => ?_)]
    · exact N62_8Fin.coord_id hN G'
    · rw [p3] at hy
      show le (2 * iv y) = y
      rw [le_jh, mul_div_cancel_left₀ _ (two_ne_zero)]; exact (iv_mem (hsub hy)).2.2
    · rw [p3] at hy
      show (le' (2 * iv y)).im + -(th (iv y)).im = 0
      unfold le' th
      rw [mul_div_cancel_left₀ _ (two_ne_zero), Complex.sub_im _ (((Real.log 2 : ℝ)) : ℂ), Complex.ofReal_im, sub_zero, add_neg_cancel]
  have E2 : coordField (hCap (1/3)) m psa (chi k) (coordField (hCap 1) (ln r) (fun w => (ln' r w).im) (chi k) G₁) = coordField (hCap (1/3)) (rv r) psa (chi k) G₁ := by
    refine N14_1.coordField_comp_on (U := hWin) (chi k) (by rw [p1]; exact Sl.hol.mono inter_subset_right) (by rw [p1]; exact Sl.inj.mono inter_subset_right)
      (by rw [p1]; exact Sl.maps) (by rw [p1]; exact Sl.lift.1) md mi mM ac (fun y _ => ?_) (fun y _ => ?_) G₁
    · show ((r/2 : ℝ) : ℂ) * (2 * iv y) = (r:ℂ) * iv y
      push_cast; ring
    · show ((Real.log (r/2) : ℝ) : ℂ).im + psa y = psa y
      rw [Complex.ofReal_im, zero_add]
  have jm : MapsTo (fun y => u (rv r y)) (points (hCap (1/3))) (points (hCap R)) := by
    rw [p3, pR]
    exact fun y hy => ⟨P.maps (rm (hsub hy)), mem_ball_zero_iff.2 (hs _ (rm (hsub hy)) (rv_mem hr (hsub hy)).2)⟩
  have jd : DifferentiableOn ℂ (fun y => u (rv r y)) (points (hCap (1/3))) := by rw [p3]; exact (P.diff.comp rd rm).mono hsub
  have ji : InjOn (fun y => u (rv r y)) (points (hCap (1/3))) := by
    rw [p3]; exact fun y hy w hw e => ri (hsub hy) (hsub hw) (P.inj (rm (hsub hy)) (rm (hsub hw)) e)
  have jc : ContinuousOn (cha r α) (points (hCap (1/3))) := by rw [p3]; exact (chF_lift (z := z) hr P).1.mono hsub
  have E3 : coordField (hCap (1/3)) (rv r) psa (chi k) G₁ = coordField (hCap (1/3)) (fun y => u (rv r y)) (cha r α) (chi k) G := by
    rw [P.fld]
    exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (chi k) P.diff P.inj P.maps P.lift.1 (by rw [p3]; exact rd.mono hsub) (by rw [p3]; exact ri.mono hsub)
      (by rw [p3]; exact rm.mono_left hsub) ac (fun _ _ => rfl) (fun _ _ => rfl) G
  have hRw : hCap R ≤ hWin := fun y hy => by
    have : y ∈ points (hCap R) := hy
    rw [pR] at this; exact this.1
  have E4 : coordField (hCap (1/3)) (fun y => u (rv r y)) (cha r α) (chi k) (restrictField (hCap R) G) =
      coordField (hCap (1/3)) (fun y => u (rv r y)) (cha r α) (chi k) G := by
    rw [← N62_8Fin.coord_id (k := k) hRw G]
    exact N14_1.coordField_comp_on (U := hWin) (V := hCap R) (chi k) differentiableOn_id (injOn_id _) hRw continuousOn_const jd ji jm jc (fun _ _ => rfl)
      (fun _ _ => zero_add _) G
  have hf' : restrictField (hCap R) G = coordField (hCap R) (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f := hf
  have hbm : MapsTo (fun y : ℂ => y + (z:ℂ)) (points (hCap R)) (points (hb z R)) := by
    rw [pR, points_hb]
    refine fun y hy => ⟨?_, ?_⟩
    · show 0 < (y + (z:ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hy.1
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 hy.2
  have E5 : coordField (hCap (1/3)) (fun y => u (rv r y)) (cha r α) (chi k) (coordField (hCap R) (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f) =
      coordField (hCap (1/3)) (localCoord (chF r z Z)) (cha r α) (chi k) f := by
    refine N14_1.coordField_comp_on (chi k) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) hbm continuousOn_const jd ji jm jc (fun y hy => ?_)
      (fun _ _ => zero_add _) f
    rw [p3] at hy
    show u (rv r y) + z = value (chF r z Z (pt y))
    rw [chF_pt hr P (hsub hy)]; rfl
  rw [← E1, ← hL, E2, E3, ← E4, hf', E5]

end IGBlueprint.Lib.N72_4Fin.Use
