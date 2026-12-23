import IGBlueprint.Lib.N29_13FinLps
import IGBlueprint.Lib.N52_1FinHei

/-!
# Node 53.1, landing of the arms: tools near a point of a path

`exists_inv`: a flattening, read in the logarithmic plane, has a local inverse. `str_const`: near its straight point the secants of a
straight passage have one branch. `Chart.shear`: a chart in which the negative half-line is bent to one side. `half_sub`: a half disc at a
straight arc of a compact set is outside of this set if one point of it is.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N28_2FinPer (outer)
open IGBlueprint.Lib.N27_3Fin (argOf_diff argOf_arg argOf_mul)

/-! ### Outside -/

theorem outer_off {C : Set ℂ} {z : ℂ} (h : z ∈ outer C) : z ∉ C := fun h' => by
  obtain ⟨U, h1, -, h2, -⟩ := h
  exact h1 h2 h'

/-- A connected set off `C` with one point outside is outside. -/
theorem outer_conn {C P : Set ℂ} (hP : IsPreconnected P) (hC : P ⊆ Cᶜ) {z : ℂ} (hz : z ∈ P) (h : z ∈ outer C) : P ⊆ outer C := by
  obtain ⟨U, h1, h2, h3, h4⟩ := h
  exact fun w hw => ⟨U ∪ P, union_subset h1 hC, h2.union z h3 hz hP, Or.inr hw, fun hb => h4 (hb.subset subset_union_left)⟩

theorem outer_open {C : Set ℂ} (hC : IsClosed C) : IsOpen (outer C) := by
  refine Metric.isOpen_iff.2 fun z hz => ?_
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hC.isOpen_compl z (outer_off hz)
  exact ⟨ε, hε, outer_conn (convex_ball z ε).isPreconnected h1 (mem_ball_self hε) hz⟩

/-! ### The local inverse -/

/-- **A local inverse.** -/
theorem exists_inv {F : ℂ ≃ₜ ℂ} {x : ℂ} (h0 : F (Complex.exp x) = 0) {O : Set ℂ} (hO : O ∈ 𝓝 x) :
    ∃ ρ > 0, ∃ κ : ℂ → ℂ, ContinuousOn κ (ball 0 ρ) ∧ κ 0 = x ∧ (∀ ζ ∈ ball (0 : ℂ) ρ, κ ζ ∈ O ∧ F (Complex.exp (κ ζ)) = ζ) ∧
      ∀ᶠ w in 𝓝 x, F (Complex.exp w) ∈ ball (0 : ℂ) ρ ∧ κ (F (Complex.exp w)) = w := by
  let κ : ℂ → ℂ := fun ζ => x + Complex.log (F.symm ζ * Complex.exp (-x))
  have hs0 : F.symm 0 = Complex.exp x := by rw [← h0, F.symm_apply_apply]
  have hone : F.symm 0 * Complex.exp (-x) = 1 := by rw [hs0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hmc : Continuous fun ζ => F.symm ζ * Complex.exp (-x) := F.symm.continuous.mul continuous_const
  have hκ0 : κ 0 = x := by simp only [κ]; rw [hone, Complex.log_one, add_zero]
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ ζ ∈ ball (0 : ℂ) ρ, F.symm ζ * Complex.exp (-x) ∈ Complex.slitPlane ∧ κ ζ ∈ O := by
    have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), F.symm ζ * Complex.exp (-x) ∈ Complex.slitPlane :=
      hmc.continuousAt.eventually_mem (by rw [hone]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    have h2 : ContinuousAt κ 0 := continuousAt_const.add
      (hmc.continuousAt.clog (by rw [hone]; exact Complex.one_mem_slitPlane))
    exact Metric.eventually_nhds_iff_ball.1 (h1.and (h2.eventually_mem (by rw [hκ0]; exact hO)))
  have hκe : ∀ ζ ∈ ball (0 : ℂ) ρ, F (Complex.exp (κ ζ)) = ζ := fun ζ hζ => by
    have h1 : Complex.exp (κ ζ) = F.symm ζ := by
      simp only [κ]
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hball ζ hζ).1), mul_comm, mul_assoc, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, mul_one]
    rw [h1, F.apply_symm_apply]
  refine ⟨ρ, hρ, κ, fun ζ hζ => ?_, hκ0, fun ζ hζ => ⟨(hball ζ hζ).2, hκe ζ hζ⟩, ?_⟩
  · exact (continuousAt_const.add (hmc.continuousAt.clog (hball ζ hζ).1)).continuousWithinAt
  · have hG : ContinuousAt (fun w => F (Complex.exp w)) x := (F.continuous.comp Complex.continuous_exp).continuousAt
    filter_upwards [hG.eventually_mem (by rw [h0]; exact ball_mem_nhds _ hρ), ball_mem_nhds x one_pos] with w h1 h2
    refine ⟨h1, ?_⟩
    show x + Complex.log (F.symm (F (Complex.exp w)) * Complex.exp (-x)) = w
    have h3 : |(w - x).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact h2)
    rw [abs_lt] at h3
    rw [F.symm_apply_apply, ← Complex.exp_add, ← sub_eq_add_neg, Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
    ring

/-- The open half disc on the side `e`. -/
def Hf (e : Side) (ρ : ℝ) : Set ℂ := {ζ | ζ ∈ ball (0 : ℂ) ρ ∧ 0 < -e.sign * ζ.im}

theorem hf_conv (e : Side) (ρ : ℝ) : Convex ℝ (Hf e ρ) := by
  refine (convex_ball (0 : ℂ) ρ).inter ?_
  have h1 : IsLinearMap ℝ fun ζ : ℂ => -e.sign * ζ.im := ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩
  exact convex_halfSpace_gt h1 0

/-- **A half disc is outside** if one point of it is, for a compact set which is straight near the point. -/
theorem half_sub {C : Set ℂ} {ρ : ℝ} {κ : ℂ → ℂ} (hκ : ContinuousOn κ (ball 0 ρ))
    (hC : ∀ ζ ∈ ball (0 : ℂ) ρ, κ ζ ∈ C → ζ.im = 0) {e : Side} {ζ : ℂ} (hζ : ζ ∈ Hf e ρ) (h : κ ζ ∈ outer C) :
    κ '' Hf e ρ ⊆ outer C := by
  refine outer_conn ((hf_conv e ρ).isPreconnected.image κ (hκ.mono fun _ h => h.1)) ?_ (mem_image_of_mem κ hζ) h
  rintro _ ⟨ξ, h1, rfl⟩ h2
  have := h1.2
  rw [hC ξ h1.1 h2, mul_zero] at this
  exact lt_irrefl _ this

/-- One of the two half discs is outside if the point is in the closure of the outside. -/
theorem half_ex {F : ℂ ≃ₜ ℂ} {C : Set ℂ} (hCc : IsClosed C) {x : ℂ} (hx : x ∈ closure (outer C)) {ρ : ℝ} {κ : ℂ → ℂ}
    (hκ : ContinuousOn κ (ball 0 ρ)) (hC : ∀ ζ ∈ ball (0 : ℂ) ρ, κ ζ ∈ C → ζ.im = 0)
    (hw : ∀ᶠ w in 𝓝 x, F (Complex.exp w) ∈ ball (0 : ℂ) ρ ∧ κ (F (Complex.exp w)) = w) : ∃ e, κ '' Hf e ρ ⊆ outer C := by
  obtain ⟨w, h1, h2, h3⟩ := (mem_closure_iff_frequently.1 hx |>.and_eventually hw).exists
  set ζ := F (Complex.exp w)
  have h4 : ∀ᶠ ξ in 𝓝 ζ, ξ ∈ ball (0 : ℂ) ρ ∧ κ ξ ∈ outer C := by
    have h5 : ContinuousAt κ ζ := hκ.continuousAt (isOpen_ball.mem_nhds h2)
    exact (isOpen_ball.eventually_mem h2).and (h5.eventually_mem (by rw [h3]; exact (outer_open hCc).mem_nhds h1))
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 h4
  have h6 : ∃ t : ℝ, |t| < ε ∧ ζ.im + t ≠ 0 := by
    by_cases h : ζ.im = 0
    · exact ⟨ε / 2, by rw [abs_of_pos (by linarith)]; linarith, by rw [h]; linarith⟩
    · exact ⟨0, by simpa using hε, by simpa using h⟩
  obtain ⟨t, ht, h7⟩ := h6
  obtain ⟨h8, h9⟩ := h5 (ζ + (t : ℂ) * Complex.I) (by rw [mem_ball, dist_eq_norm]; simpa using ht)
  rcases lt_or_gt_of_ne h7 with h | h
  · exact ⟨.right, half_sub hκ hC (e := .right) ⟨h8, by simp [Side.sign]; linarith⟩ h9⟩
  · exact ⟨.left, half_sub hκ hC (e := .left) ⟨h8, by simp [Side.sign]; linarith⟩ h9⟩

/-! ### One branch -/

/-- Near its straight point the secants of a straight passage have one branch. -/
theorem str_const {A : Passage} {s : ℝ} {F : Flattening} (hF : F.straight A s) (hA : A.localArc s) :
    ∃ m : ℤ, ∀ᶠ q in 𝓝 (s, s), q.1 < q.2 → F.angle A q.1 q.2 = fullTurn * m := by
  obtain ⟨hL, -, N, hN, hmono, hreal⟩ := hF
  obtain ⟨d, hd, -, hc, hi, hsec⟩ := hA
  obtain ⟨δ', hδ', hsub'⟩ := Metric.mem_nhds_iff.1 hN
  set δ := min d δ' with hδd
  have hδ : 0 < δ := lt_min hd hδ'
  set J := Ioo (s - δ) (s + δ) with hJ
  have hJN : J ⊆ N := fun y hy => hsub' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, min_le_right d δ'])
  have hJI : J ⊆ Icc (s - d) (s + d) := fun y hy =>
    ⟨by linarith [hy.1, min_le_left d δ'], by linarith [hy.2, min_le_left d δ']⟩
  set T : Set (ℝ × ℝ) := (J ×ˢ J) ∩ {p | p.1 < p.2} with hT
  have hTc : Convex ℝ T := by
    refine ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter ?_
    have h0 : {p : ℝ × ℝ | p.1 < p.2} = {p | p.1 - p.2 < 0} := by
      ext p; exact (sub_neg (a := p.1) (b := p.2)).symm
    rw [h0]
    exact convex_halfSpace_lt (𝕜 := ℝ) (E := ℝ × ℝ) (f := fun p => p.1 - p.2)
      ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) 0
  have hTs : T ⊆ secantDomain (Icc (s - d) (s + d)) := fun p hp => ⟨hJI hp.1.1, hJI hp.1.2, hp.2⟩
  have hne : ∀ p ∈ T, A.pos p.1 ≠ A.pos p.2 := fun p hp h => (show p.1 < p.2 from hp.2).ne (hi (hJI hp.1.1) (hJI hp.1.2) h)
  have hpc : ContinuousOn (fun p : ℝ × ℝ => (A.pos p.1, A.pos p.2)) T :=
    (hc.comp continuousOn_fst fun p hp => hJI hp.1.1).prodMk (hc.comp continuousOn_snd fun p hp => hJI hp.1.2)
  have h1 : ContinuousOn (fun p : ℝ × ℝ => F.angle A p.1 p.2) T :=
    (hsec.1.mono hTs).add (hL.1.comp hpc fun p hp => ⟨mem_univ _, mem_univ _, hne p hp⟩)
  have g1 : ∀ p ∈ T, ArgOf (F.angle A p.1 p.2) (F.F (A.pos p.2) - F.F (A.pos p.1)) := fun p hp => by
    have h2 := N27_3Fin.argOf_mul (hsec.2 p (hTs hp)) (hL.2 _ (mem_univ _) _ (mem_univ _) (hne p hp)).1
    rwa [mul_div_cancel₀ _ (sub_ne_zero.2 (hne p hp).symm)] at h2
  have g2 : ∀ p ∈ T, ArgOf 0 (F.F (A.pos p.2) - F.F (A.pos p.1)) := fun p hp => by
    have h2 : 0 < (F.F (A.pos p.2)).re - (F.F (A.pos p.1)).re := sub_pos.2 (hmono (hJN hp.1.1) (hJN hp.1.2) hp.2)
    have h3 : F.F (A.pos p.2) - F.F (A.pos p.1) = (((F.F (A.pos p.2)).re - (F.F (A.pos p.1)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hreal _ (hJN hp.1.1), hreal _ (hJN hp.1.2)])
    rw [h3]
    exact N27_3Fin.argOf_of_pos h2
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const hTc.isPreconnected h1 (continuousOn_const (c := (0 : ℝ))) g1 g2
  refine ⟨j, ?_⟩
  have hJs : J ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [prod_mem_nhds hJs hJs] with q hq hlt
  rw [hj q ⟨hq, hlt⟩]; unfold fullTurn; ring

/-! ### The bent chart -/

/-- The slope of the bent half-line. -/
def Kn (p : ℂ) : ℝ := max (-p.re) 0

/-- The negative half-line is bent. -/
def shr (η : ℝ) (p : ℂ) : ℂ := p + ((η * Kn p : ℝ) : ℂ) * Complex.I

/-- The difference quotient of `shr`. -/
def dqs (η : ℝ) (p q : ℂ) : ℂ := 1 + ((η * (Kn q - Kn p) : ℝ) : ℂ) * Complex.I / (q - p)

theorem kn_lip (p q : ℂ) : |Kn q - Kn p| ≤ ‖q - p‖ := by
  have h1 : |Kn q - Kn p| ≤ |(-q.re) - (-p.re)| := abs_max_sub_max_le_abs _ _ _
  refine h1.trans ?_
  have h2 := Complex.abs_re_le_norm (q - p)
  rw [Complex.sub_re] at h2
  rwa [show -q.re - -p.re = -(q.re - p.re) by ring, abs_neg]

theorem kn_cont : Continuous Kn := by unfold Kn; fun_prop

theorem dqs_re {η : ℝ} (hη : |η| ≤ 1 / 2) {p q : ℂ} (h : p ≠ q) : 0 < (dqs η p q).re := by
  have h0 : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  have h1 : ‖((η * (Kn q - Kn p) : ℝ) : ℂ) * Complex.I / (q - p)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, div_le_iff₀ h0]
    exact mul_le_mul hη (kn_lip p q) (abs_nonneg _) (by norm_num)
  have h2 := (Complex.abs_re_le_norm _).trans h1
  rw [abs_le] at h2
  show 0 < (1 + _ : ℂ).re
  rw [Complex.add_re, Complex.one_re]; linarith

theorem shr_sub (η : ℝ) {p q : ℂ} (h : p ≠ q) : shr η q - shr η p = (q - p) * dqs η p q := by
  unfold shr dqs
  have := sub_ne_zero.2 h.symm
  field_simp
  push_cast; ring

/-- **The bent chart.** -/
theorem _root_.IGBlueprint.Lib.N29_13Fin.Chart.shear {x : ℂ} {ρ η : ℝ} {G : ℂ → ℂ} {Λ : ℂ → ℂ → ℝ} (h : Chart x ρ G Λ) (hη : |η| ≤ 1 / 2) :
    Chart x ρ (fun w => shr η (G w)) (fun z w => Λ z w + (dqs η (G z) (G w)).arg) := by
  have hne : ∀ z ∈ ball x ρ, ∀ w ∈ ball x ρ, z ≠ w → G z ≠ G w := fun z hz w hw hn he => hn (h.inj hz hw he)
  have hsc : Continuous (shr η) := continuous_id.add ((Complex.continuous_ofReal.comp (continuous_const.mul kn_cont)).mul continuous_const)
  refine ⟨h.pos, hsc.comp_continuousOn h.cont, fun z hz w hw he => ?_, ?_, ?_, fun z hz w hw hn => ?_, fun z hz w hw hn => ?_⟩
  · by_contra hn
    have h1 := shr_sub η (hne z hz w hw hn)
    have he : shr η (G z) = shr η (G w) := he
    rw [he, sub_self] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact hne z hz w hw hn (sub_eq_zero.1 h2).symm
    · have := dqs_re hη (hne z hz w hw hn)
      rw [h2] at this; simp at this
  · show shr η (G x) = 0
    rw [h.zero]; simp [shr, Kn]
  · refine h.lift.add fun q hq => ?_
    have h1 : ContinuousOn (fun q : ℂ × ℂ => (G q.1, G q.2)) {z | z.1 ∈ ball x ρ ∧ z.2 ∈ ball x ρ ∧ z.1 ≠ z.2} :=
      (h.cont.comp continuousOn_fst fun q hq => hq.1).prodMk (h.cont.comp continuousOn_snd fun q hq => hq.2.1)
    have h2 : ContinuousAt (fun q : ℂ × ℂ => (dqs η q.1 q.2).arg) (G q.1, G q.2) := by
      refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl (dqs_re hη (hne _ hq.1 _ hq.2.1 hq.2.2)))) ?_
      refine continuousAt_const.add (ContinuousAt.div ?_ (by fun_prop) (sub_ne_zero.2 (hne _ hq.1 _ hq.2.1 hq.2.2).symm))
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul ((kn_cont.comp continuous_snd).sub
        (kn_cont.comp continuous_fst)))).mul continuous_const).continuousAt
    exact h2.comp_continuousWithinAt (f := fun q : ℂ × ℂ => (G q.1, G q.2)) (h1 q hq)
  · have h1 := argOf_mul (h.arg z hz w hw hn) (argOf_arg (z := dqs η (G z) (G w)) fun h0 => by
      have := dqs_re hη (hne z hz w hw hn); rw [h0] at this; simp at this)
    have h2 : (shr η (G w) - shr η (G z)) / (w - z) = (G w - G z) / (w - z) * dqs η (G z) (G w) := by
      rw [shr_sub η (hne z hz w hw hn)]; ring
    show ArgOf _ ((shr η (G w) - shr η (G z)) / (w - z))
    rw [h2]; exact h1
  · show Λ z w + _ = Λ w z + _
    rw [h.symm z hz w hw hn]
    have h1 : dqs η (G z) (G w) = dqs η (G w) (G z) := by
      unfold dqs
      have := sub_ne_zero.2 (hne z hz w hw hn)
      have := sub_ne_zero.2 (hne z hz w hw hn).symm
      rw [show G z - G w = -(G w - G z) by ring, div_neg, show Kn (G z) - Kn (G w) = -(Kn (G w) - Kn (G z)) by ring]
      push_cast; ring
    rw [h1]

end IGBlueprint.Lib.N53_1Fin
