import IGBlueprint.Lib.N72_3FinLapGam
import IGBlueprint.Lib.N23_1FinFlow

/-!
# Node 72.3: the domain over the line of the wall

`em θ T` is the lift of the chart of the domain at the time `T`, with period one. If the line of a wall lies on the lifted path and the lifted path does not
come above the line, then `em` maps the open half-plane onto the upper side of the line (`em_image`), it is injective up to the real line (`em_inj`; the order on
the real line is that of the line: `orient_up` for `em ∘ (log/π)`), and one period of the real line goes to the first piece of the wall (`em_lap`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_3Fin.Lap

open IGBlueprint IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverInv_bijOn radialCoverLog radialCoverLog_spec radialCoverInv_boundary_ne_interior)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The lift of the chart of the domain, with period one. -/
def em (θ : Angle) (T : ℝ≥0) (ζ : ℂ) : ℂ := radialCoverInv θ T (θ T + 2 * π * ζ)

variable {θ : Angle} {T : ℝ≥0} {A : ℝ → ℂ} {a : ℝ}

theorem em_arg (ζ : ℂ) : ((θ T : ℂ) + 2 * π * ζ).im = 2 * π * ζ.im := by
  rw [show (2 * π * ζ : ℂ) = ((2 * π : ℝ) : ℂ) * ζ by push_cast; ring, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, zero_add]

theorem em_pos {ζ : ℂ} : (θ T + 2 * π * ζ : ℂ) ∈ QuantumZipper.H ↔ ζ ∈ QuantumZipper.H := by
  show 0 < (_ : ℂ).im ↔ 0 < ζ.im
  rw [em_arg]; exact mul_pos_iff_of_pos_left Real.two_pi_pos

theorem em_nonneg {ζ : ℂ} (h : 0 ≤ ζ.im) : 0 ≤ (θ T + 2 * π * ζ : ℂ).im := by rw [em_arg]; exact mul_nonneg Real.two_pi_pos.le h

theorem two_pi_ne : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'

theorem arg_inj : Function.Injective fun ζ : ℂ => (θ T + 2 * π * ζ : ℂ) := fun _ _ h => mul_left_cancel₀ two_pi_ne (add_left_cancel h)

theorem real_adh (x : ℝ) : (x : ℂ) ∈ closure QuantumZipper.H := mem_closure_iff_nhdsWithin_neBot.2 (N43_5Fin.Two.neBot x)

section
variable (g : AllGen θ)
include g

theorem em_cont : ContinuousOn (em θ T) {z | 0 ≤ z.im} :=
  (radialCoverInv_spec g.cont (g.gen0 T)).1.comp (by fun_prop) fun _ h => em_nonneg h

theorem em_diff : DifferentiableOn ℂ (em θ T) QuantumZipper.H :=
  (radialCoverInv_spec g.cont (g.gen0 T)).2.1.comp (by fun_prop) fun _ h => em_pos.2 h

theorem em_int (z : ℂ) (n : ℤ) : em θ T (z + n) = em θ T z + 2 * π * n := by
  unfold em
  rw [← (radialCoverInv_spec g.cont (g.gen0 T)).2.2.2.2.2.2]; congr 1; ring

theorem em_exp {z : ℂ} (hz : 0 ≤ z.im) : Complex.exp (Complex.I * em θ T z) = radialInv θ T (cis (θ T) * Complex.exp (2 * π * Complex.I * z)) := by
  unfold em
  rw [(radialCoverInv_spec g.cont (g.gen0 T)).2.2.2.2.2.1 _ (em_nonneg hz)]
  unfold cis; rw [← Complex.exp_add]; congr 2; ring

theorem em_bij : BijOn (em θ T) QuantumZipper.H {z : ℂ | Complex.exp (Complex.I * z) ∈ radialDomain θ T} := by
  have h := radialCoverInv_bijOn g.cont (g.gen0 T)
  refine ⟨fun z hz => h.mapsTo (em_pos.2 hz), fun z hz w hw e => arg_inj (h.injOn (em_pos.2 hz) (em_pos.2 hw) e), fun w hw => ?_⟩
  obtain ⟨z, hz, e⟩ := h.surjOn hw
  have h1 : (θ T + 2 * π * ((z - θ T) / (2 * π)) : ℂ) = z := by rw [mul_div_cancel₀ _ two_pi_ne]; ring
  refine ⟨(z - θ T) / (2 * π), em_pos.1 (by rw [h1]; exact hz), ?_⟩
  unfold em; rw [h1]; exact e

theorem em_off {z : ℂ} (hz : z ∈ QuantumZipper.H) (x : ℝ) : em θ T z ≠ em θ T x :=
  radialCoverInv_boundary_ne_interior g.cont (g.gen0 T) (em_pos.2 hz) (by rw [em_arg, Complex.ofReal_im, mul_zero])

/-- The lift is near `2π z`. -/
theorem em_near : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖em θ T z - 2 * π * z‖ ≤ C := by
  obtain ⟨h1, -⟩ := radialCoverLog_spec g.cont (g.gen0 T)
  have h2 : IsCompact (closure D) := by
    rw [D, closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := (h2.image_of_continuousOn h1).isBounded.exists_norm_le
  refine ⟨|θ T| + M, fun z hz => ?_⟩
  have h3 : Complex.exp (Complex.I * (θ T + 2 * π * z)) ∈ closure D := by
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    linarith [em_nonneg (θ := θ) (T := T) hz]
  have h4 := hM _ ⟨_, h3, rfl⟩
  have e : em θ T z - 2 * π * z = θ T - Complex.I * radialCoverLog θ T (Complex.exp (Complex.I * (θ T + 2 * π * z))) := by
    unfold em radialCoverInv; ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real]; exact le_rfl
  · rw [norm_mul, Complex.norm_I, one_mul]; exact h4

/-! ### The image -/

variable (W : Wl A a) (h1 : ∀ w ∈ upSet (gam A a), Complex.exp (Complex.I * w) ∉ radialTip θ '' Icc 0 T)
  (h2 : ∀ w ∈ range (gam A a), Complex.exp (Complex.I * w) ∉ radialDomain θ T)
include W h1 h2

omit g h1 h2 in
theorem high {S : Set ℂ} (hS : S ∈ 𝓝 (0 : ℂ)) : ∃ w ∈ upSet (gam A a), Complex.exp (Complex.I * w) ∈ S := by
  obtain ⟨-, -, -, -, -, -, ⟨Y, hY⟩, -⟩ := W.line.sides
  have h3 : Tendsto (fun y : ℝ => Complex.exp (Complex.I * ((y : ℂ) * Complex.I))) atTop (𝓝 0) := by
    have e : (fun y : ℝ => Complex.exp (Complex.I * ((y : ℂ) * Complex.I))) = fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ) := funext fun y => by
      rw [show Complex.I * ((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) by push_cast; linear_combination (y : ℂ) * Complex.I_sq, Complex.ofReal_exp]
    rw [e, ← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  obtain ⟨y, h4, h5⟩ := ((h3.eventually hS).and (eventually_ge_atTop Y)).exists
  exact ⟨_, hY y h5, h4⟩

theorem up_eq : {z : ℂ | Complex.exp (Complex.I * z) ∈ radialDomain θ T} = upSet (gam A a) := by
  obtain ⟨o1, o2, d, c, p1, -⟩ := W.line.sides
  have hdom : radialDomain θ T = connectedComponentIn (D \ radialTip θ '' Icc 0 T) 0 := (g.gen0 T).2.2.2.2.2
  have hop : IsOpen (radialDomain θ T) := RadGen.isOpen_radialDomain (RadSew.contW g.cont T)
  have h0 : (0 : ℂ) ∈ radialDomain θ T := RadGen.zero_mem_radialDomain (RadSew.contW g.cont T)
  apply Subset.antisymm
  · have h3 : IsPreconnected {z : ℂ | Complex.exp (Complex.I * z) ∈ radialDomain θ T} := by
      rw [← (em_bij g).image_eq]; exact Wl.H_pre.image _ (em_diff g).continuousOn
    obtain ⟨w, hw, hw'⟩ := high W (hop.mem_nhds h0)
    refine h3.subset_left_of_subset_union o1 o2 d (fun z hz => ?_) ⟨w, hw', hw⟩
    rw [c]; exact fun h => h2 z h hz
  · have hec : Continuous fun z : ℂ => Complex.exp (Complex.I * z) := by fun_prop
    have h3 : IsPreconnected (insert (0 : ℂ) ((fun z => Complex.exp (Complex.I * z)) '' upSet (gam A a))) := by
      refine (p1.image _ hec.continuousOn).subset_closure (subset_insert _ _) (insert_subset (mem_closure_iff_nhds.2 fun S hS => ?_) subset_closure)
      obtain ⟨w, hw, hw'⟩ := high W hS
      exact ⟨_, hw', w, hw, rfl⟩
    intro z hz
    show _ ∈ radialDomain θ T
    rw [hdom]
    refine h3.subset_connectedComponentIn (mem_insert _ _) (insert_subset ?_ ?_) (Or.inr ⟨z, hz, rfl⟩)
    · rw [hdom] at h0; exact connectedComponentIn_subset _ _ h0
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨?_, h1 w hw⟩
      rw [D, mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      linarith [W.im_up hw]

/-- **The open half-plane goes onto the upper side.** -/
theorem em_image : em θ T '' QuantumZipper.H = upSet (gam A a) := by rw [(em_bij g).image_eq, up_eq g W h1 h2]

theorem em_real (x : ℝ) : em θ T x ∈ range (gam A a) := by
  obtain ⟨o1, o2, d, c, -⟩ := W.line.sides
  by_contra h
  have h3 : em θ T x ∈ upSet (gam A a) ∪ downSet (gam A a) := by rw [c]; exact h
  have h4 : em θ T x ∈ closure (upSet (gam A a)) := by
    rw [← em_image g W h1 h2]
    have h5 : QuantumZipper.H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => (show 0 < z.im from hz).le
    exact (((em_cont g) x (by simp)).mono h5).mem_closure_image (real_adh x)
  rcases h3 with h3 | h3
  · rw [← em_image g W h1 h2] at h3
    obtain ⟨z, hz, e⟩ := h3
    exact em_off g hz x e
  · obtain ⟨w, h5, h6⟩ := mem_closure_iff.1 h4 _ o2 h3
    exact disjoint_left.1 d h6 h5

/-- **The order on the real line is that of the line of the wall.** -/
theorem em_ord : ∃ τ : ℝ → ℝ, StrictMono τ ∧ ∀ x : ℝ, em θ T x = gam A a (τ x) := by
  choose τ hτ using fun x => em_real g W h1 h2 x
  refine ⟨τ, ?_, fun x => (hτ x).symm⟩
  obtain ⟨C, hC⟩ := em_near (T := T) g
  obtain ⟨M, hM0, hM⟩ := W.bdd
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  have him : ∀ z : ℂ, (Complex.log z / π).im = z.arg / π := fun z => by rw [Complex.div_ofReal_im, Complex.log_im]
  have harg : ∀ z ∈ QuantumZipper.H, 0 < z.arg ∧ z.arg < π := fun z hz => by
    have hz' : 0 < z.im := hz
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun e => ?_, lt_of_le_of_ne (Complex.arg_le_pi z) fun e => ?_⟩
    · exact hz'.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    · exact hz'.ne' (Complex.arg_eq_pi_iff.1 e).2
  have hne : ∀ z ∈ QuantumZipper.H, z ≠ 0 := fun z hz e => by rw [e] at hz; exact lt_irrefl _ (show (0:ℝ) < (0 : ℂ).im from hz)
  have hsl : ∀ z ∈ QuantumZipper.H, z ∈ Complex.slitPlane := fun z hz => Or.inr (ne_of_gt hz)
  have hlH : MapsTo (fun z : ℂ => Complex.log z / π) QuantumZipper.H QuantumZipper.H := fun z hz => by
    show 0 < (Complex.log z / π).im; rw [him]; exact div_pos (harg z hz).1 hp
  have hld : DifferentiableOn ℂ (fun z : ℂ => Complex.log z / π) QuantumZipper.H :=
    (DifferentiableOn.clog differentiableOn_id hsl).div_const _
  have key : ∀ R : ℝ, StrictMonoOn (fun x => τ (Real.log x / π)) (Ioo 0 R) := fun R => by
    refine orient_up W.line (M := max M (2 * π + C + 1)) (fun t => (W.im_lt hM t).trans_le (le_max_left _ _)) (Φ := fun z => em θ T (Complex.log z / π))
      ((em_diff g).comp hld hlH) (fun z hz w hw e => ?_) (fun z hz => ?_) (fun z hz => lt_of_lt_of_le ?_ (le_max_right _ _)) fun x hx => ?_
    · have h3 := (em_bij g).injOn (hlH hz) (hlH hw) e
      have h4 := (div_left_inj' hpc).1 h3
      rw [← Complex.exp_log (hne z hz), h4, Complex.exp_log (hne w hw)]
    · rw [← em_image g W h1 h2]; exact ⟨_, hlH hz, rfl⟩
    · have h3 := (Complex.abs_im_le_norm _).trans (hC _ (le_of_lt (hlH hz)))
      rw [show (2 * π * (Complex.log z / π) : ℂ) = ((2 * π : ℝ) : ℂ) * (Complex.log z / π) by push_cast; ring, Complex.sub_im, Complex.im_ofReal_mul, him] at h3
      have h4 := (abs_le.1 h3).2
      have h5 : z.arg / π < 1 := (div_lt_one hp).2 (harg z hz).2
      have := mul_lt_mul_of_pos_left h5 Real.two_pi_pos
      linarith
    · rw [hτ]
      have h3 : ContinuousAt (fun z : ℂ => Complex.log z / π) (x : ℂ) := (continuousAt_clog (Complex.ofReal_mem_slitPlane.2 hx.1)).div_const _
      have e : Complex.log (x : ℂ) / π = ((Real.log x / π : ℝ) : ℂ) := by rw [← Complex.ofReal_log hx.1.le]; push_cast; ring
      have h4 := (em_cont (T := T) g) ((Real.log x / π : ℝ) : ℂ) (by simp)
      refine Tendsto.comp (g := em θ T) h4 (tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩)
      · rw [← e]; exact h3.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using le_of_lt (hlH hz)
  intro x y hxy
  have h3 := Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hxy hp)
  have h4 := key (Real.exp (y * π) + 1) (a := Real.exp (x * π)) ⟨Real.exp_pos _, by linarith⟩ (b := Real.exp (y * π)) ⟨Real.exp_pos _, by linarith⟩ h3
  simpa only [Real.log_exp, mul_div_cancel_right₀ _ hp.ne'] using h4

theorem em_inj : InjOn (em θ T) {z | 0 ≤ z.im} := by
  obtain ⟨τ, h3, h4⟩ := em_ord g W h1 h2
  have hr : ∀ {z : ℂ}, 0 = z.im → z = (z.re : ℂ) := fun h => Complex.ext (by simp) (by simp [← h])
  intro z hz w hw e
  rcases (show 0 ≤ z.im from hz).eq_or_lt with hz0 | hz0 <;> rcases (show 0 ≤ w.im from hw).eq_or_lt with hw0 | hw0
  · rw [hr hz0, hr hw0, h4, h4] at e
    rw [hr hz0, hr hw0, h3.injective (W.inj_gam e)]
  · rw [hr hz0] at e; exact (em_off g hw0 _ e.symm).elim
  · rw [hr hw0] at e; exact (em_off g hz0 _ e).elim
  · exact (em_bij g).injOn hz0 hw0 e

variable (h3 : em θ T 0 = A 0)
include h3

theorem em_left : em θ T (-1) = A a := by
  have := em_int (T := T) g (-1) 1
  rw [show (-1 + ((1 : ℤ) : ℂ)) = 0 by simp, h3, W.fin] at this
  push_cast at this; linear_combination -this

/-- **One period of the real line goes to the first piece of the wall.** -/
theorem em_lap : (fun x : ℝ => em θ T x) '' Icc (-1) 0 = A '' Icc 0 a := by
  obtain ⟨τ, h4, h5⟩ := em_ord g W h1 h2
  have ha := W.mem.1
  have t0 : τ 0 = 1 := W.inj_gam (by rw [← h5, Complex.ofReal_zero, h3, W.gam_on ⟨zero_le_one, le_rfl⟩, sub_self, mul_zero])
  have t1 : τ (-1) = 0 := W.inj_gam (by
    have := h5 (-1)
    rw [← this, W.gam_on ⟨le_rfl, zero_le_one⟩, sub_zero, mul_one]; push_cast; exact em_left g W h1 h2 h3)
  have hS : IsPreconnected (τ '' Icc (-1) 0) := by
    rw [← (N29_9Fin.line_embedding W.line).isInducing.isPreconnected_image, image_image]
    simp only [← h5]
    exact isPreconnected_Icc.image _ ((em_cont g).comp Complex.continuous_ofReal.continuousOn fun x _ => by simp)
  have hS' : τ '' Icc (-1) 0 = Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨t1 ▸ h4.monotone hx.1, t0 ▸ h4.monotone hx.2⟩
    · exact hS.Icc_subset ⟨-1, by simp, t1⟩ ⟨0, by simp, t0⟩
  calc (fun x : ℝ => em θ T x) '' Icc (-1) 0 = gam A a '' (τ '' Icc (-1) 0) := by rw [image_image]; simp only [h5]
    _ = A '' Icc 0 a := by
      rw [hS']
      ext w; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨a * (1 - t), ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩, (W.gam_on ht).symm⟩
      · rintro ⟨u, hu, rfl⟩
        have h6 : u / a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 ha.le, (div_le_one ha).2 hu.2⟩
        exact ⟨1 - u / a, ⟨by linarith [h6.2], by linarith [h6.1]⟩, W.gam_par hu⟩

end

end IGBlueprint.Lib.N72_3Fin.Lap
