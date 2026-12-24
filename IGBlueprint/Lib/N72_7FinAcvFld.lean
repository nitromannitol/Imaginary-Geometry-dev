import IGBlueprint.Lib.N72_7FinAcnMob
import IGBlueprint.Lib.N4_6FieldCompose

/-!
# Node 72.7, `WinStep`: the field in one window

`wn b e l M c`: the wide opening of the word `b` with the far point at the angle `e`. `fldAt_of`: if the window contains the half disc about `y`, the field `XF` of the window
is there the field of the disc with the change of the mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (opb mE)
open IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N24_1Fin hiding Geo
open IGBlueprint.Lib.N72_7Fin.Abf (ph mu ph_ne ph_norm ph_D ph_cont ph_diff ph_inj)

variable {p : ConeProfile} {y ρ e : ℝ} {b : CircleWord} {l : List ℂ} {M c : ℝ}

/-- The opening of the window. -/
def wn (b : CircleWord) (e : ℝ) (l : List ℂ) (M c : ℝ) : Wop := wp b (ze e) l M c

theorem wn_op : (wn b e l M c).f = (opb b e).f ∧ (wn b e l M c).inv = (opb b e).inv ∧ (wn b e l M c).word = (opb b e).word ∧
    (wn b e l M c).poleImage = cis (b.w + e) := ⟨rfl, rfl, rfl, pole_opb b e⟩

theorem cis_inj {s t : ℝ} (h : cis s = cis t) (h1 : |s - t| < 2 * π) : s = t := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e1 : s = t + n * (2 * π) := by
    have h2 := congrArg Complex.im hn
    simpa using h2
  have h3 : |(n : ℝ)| < 1 := by
    rw [e1, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at h1
    nlinarith [Real.two_pi_pos]
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [e1, h4]; simp

theorem Far.ioo (h0 : 0 < ρ) (h : Far p y ρ e b) : e ∈ Ioo 0 (2 * π) := ⟨by linarith [h.lo, h.wd.gap], h.hi⟩

theorem Far.marks (h0 : 0 < ρ) (h : Far p y ρ e b) (i : b.Idx) : cis (b.v i) ≠ cis (b.w + e) := fun he => by
  have h1 := h.wd.lo i
  have h2 := h.wd.hi i
  have h3 := h.lo
  have h4 := h.hi
  have := cis_inj he (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

/-- **It is a wide opening.** -/
theorem Far.geo (h0 : 0 < ρ) (h : Far p y ρ e b) (hw : Pw (ze e) l M c) : Geo (wn b e l M c) :=
  geo_wp hw h.wd.legal.1 fun i => by
    show cis (b.v i) ≠ (opb b e).poleImage
    rw [pole_opb]; exact h.marks h0 i

/-- The half disc does not meet the far point. -/
theorem nbh_ne (h0 : 0 < ρ) (h : Far p y ρ e b) : cis (b.w + e) ∉ nbh y ρ := by
  rintro ⟨z, hz, he⟩
  obtain ⟨h1, h2⟩ := N72_5Fin.mE_mem hz
  set m := mE z
  have he' : Complex.exp (Complex.I * ((y : ℂ) + ρ * m)) = cis (b.w + e) := he
  have h3 : (m.im) = 0 := by
    have := congrArg norm he'
    rw [Complex.norm_exp, norm_cis, Real.exp_eq_one_iff] at this
    simp at this
    rcases this with h | h
    · linarith
    · exact h
  have h4 : m = (m.re : ℂ) := Complex.ext rfl (by simp [h3])
  have h5 : |m.re| ≤ 1 := (Complex.abs_re_le_norm m).trans h2
  have h6 : cis (y + ρ * m.re) = cis (b.w + e) := by
    rw [← he', h4]; unfold cis; push_cast; simp only [Complex.ofReal_re]; congr 1; ring
  have h7 := abs_le.1 h5
  have a1 := h.lo
  have a2 := h.hi
  have a3 := h.wd.gap
  have a4 : ρ * m.re ≤ ρ := by nlinarith
  have a5 : -ρ ≤ ρ * m.re := by nlinarith
  have := cis_inj h6 (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

theorem cap_nbh {z : ℂ} (hz : z ∈ points cap) : ph y ρ z ∈ nbh y ρ := ⟨pt z, subset_closure ⟨z, cap_im hz, rfl⟩, rfl⟩

theorem ph_D' (h0 : 0 < ρ) {z : ℂ} (hz : z ∈ points cap) : ph y ρ z ∈ D := ph_D h0 (cap_im hz)

theorem cap_conv : IsPreconnected (points cap) := by
  rw [cap_pts]
  refine Convex.isPreconnected ?_
  exact (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

theorem strength_eq (h : b.total = p.c) (K : ℝ) : b.strength K = p.circular.strength K := by
  unfold CircleWord.strength
  rw [h, N72_2Fin.Fo.circ_total]

/-- The field of a window is the pullback of the field. (ADAPTED COPY of `N25_6Fin.pullAdd_eq`.) -/
theorem XF_pull {o : Wop} (g : Geo o) (q b C : ℝ) (h : DiskField) : XF g q b C h = pullAdd hWin o.f (cH g q b C) h := by
  have hz := g.z_pos
  have hf := fbij hz
  have hd0 : ∀ z ∈ points hWin, deriv o.f z ≠ 0 := fun z hz' => QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hf.1 hf.2.injOn hz'
  have hP : PullAdd o.f (cH g q b C) h (XF g q b C h) := fun φ =>
    ⟨pushD hz φ, (tsupport_pushD hz φ).trans (image_mono φ.tsupport_subset), fun z hz' => confPush_gen hf φ hz', XF_apply g q b C h φ⟩
  exact N4_1.pullAdd_unique hd0 hP (Classical.epsilon_spec (p := PullAdd o.f (cH g q b C) h) ⟨_, hP⟩)

/-- **The field near `y`.** -/
theorem fldAt_of (h0 : 0 < ρ) (h1 : ρ < 1) (h : Far p y ρ e b) (g : Geo (wn b e l M c)) (hN : ∀ v ∈ nbh y ρ, (opb b e).inv v ∈ Np (ze e) l M c)
    (x : DiskField) : FldAt p y ρ e b x (XF g p.K (-p.b) p.C x) := by
  set o := wn b e l M c with ho
  have hz1 : 0 < o.z.im := g.z_pos
  have hP : o.poleImage = cis (b.w + e) := pole_opb b e
  set I : ℂ → ℂ := fun z => o.inv (ph y ρ z) with hI
  have hne : ∀ z ∈ points cap, ph y ρ z ≠ o.poleImage := fun z hz => ne_pole hz1 (ph_D' h0 hz)
  have hf : ∀ z ∈ points cap, o.f (I z) = ph y ρ z ∧ 0 < (I z).im := fun z hz => f_inv_D hz1 (ph_D' h0 hz)
  have hIN : ∀ z ∈ points cap, I z ∈ o.N := fun z hz => hN _ (cap_nbh hz)
  have hIz : ∀ z ∈ points cap, I z ≠ o.z := fun z hz he => by
    have := (hf z hz).1
    rw [he, f_center] at this
    exact ph_ne z this.symm
  have hsH : points cap ⊆ H := fun z hz => cap_im hz
  have hId : DifferentiableOn ℂ I (points cap) := fun z hz =>
    ((diff_inv (hne z hz)).comp z ((ph_diff z (hsH hz)).differentiableAt (N59_2Fin.isOpen_uh.mem_nhds (hsH hz)))).differentiableWithinAt
  have hIi : InjOn I (points cap) := fun z hz z' hz' he => by
    refine ph_inj (y := y) h0 (by linarith [Real.pi_gt_three]) (hsH hz) (hsH hz') ?_
    exact (hf z hz).1.symm.trans ((congrArg o.f he).trans (hf z' hz').1)
  have hpl : ContinuousOn (fun z => (poleLog ((starRingEnd ℂ) o.z) (I z)).im) (points cap) := fun z hz => by
    have h2 : ContinuousAt (poleLog ((starRingEnd ℂ) o.z)) (I z) := by
      unfold poleLog
      exact (continuousAt_const.sub (continuousAt_id.div_const _)).clog (slit_conj hz1 (hf z hz).2.le)
    exact (Complex.continuous_im.continuousAt.comp h2).comp_continuousWithinAt (hId z hz).continuousWithinAt
  have hac : ContinuousOn (fun z => aw o (I z)) (points cap) :=
    (continuousOn_const.add (Complex.continuous_im.comp_continuousOn (g.br_cont.comp hId.continuousOn hIN))).sub hpl
  have hmc : ContinuousOn (fun z => (mu z).re) (points cap) := (Complex.continuous_re.comp_continuousOn Abf.mu_cont).mono fun z hz => (cap_im hz).le
  -- the sheet of the argument
  have key : ∀ z ∈ points cap, ∃ n : ℤ, aw o (I z) - (y + ρ * (mu z).re) = n * (2 * π) := fun z hz => by
    have a1 := (f_polar g (hIN z hz) (hf z hz).2.le (hIz z hz)).1
    rw [(hf z hz).1] at a1
    have a2 : ph y ρ z = (‖ph y ρ z‖ : ℂ) * cis (y + ρ * (mu z).re) := by
      rw [ph_norm]
      unfold ph cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp
    have a3 : cis (aw o (I z)) = cis (y + ρ * (mu z).re) := by
      have h3 : (‖ph y ρ z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ph_ne z))
      exact mul_left_cancel₀ h3 (a1.symm.trans a2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 a3
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp at h2
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ z ∈ points cap, aw o (I z) = y + ρ * (mu z).re + c₀ := by
    have hcont : ContinuousOn (fun z => aw o (I z) - (y + ρ * (mu z).re)) (points cap) :=
      hac.sub (continuousOn_const.add (continuousOn_const.mul hmc))
    have hz4 : ((1/8 : ℝ) : ℂ) * Complex.I ∈ points cap := by
      rw [cap_pts]
      refine ⟨show 0 < (((1/8 : ℝ) : ℂ) * Complex.I).im by rw [Complex.im_ofReal_mul]; simp, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, Complex.norm_real]; norm_num
    refine ⟨aw o (I (((1/8 : ℝ) : ℂ) * Complex.I)) - (y + ρ * (mu (((1/8 : ℝ) : ℂ) * Complex.I)).re), fun z hz => ?_⟩
    have a1 := cap_conv.constant_of_mapsTo N4_5.isDiscrete_TT hcont (fun z hz => by
        obtain ⟨n, hn⟩ := key z hz
        show aw o (I z) - (y + ρ * (mu z).re) ∈ _
        rw [hn]; exact N4_5.mem_TT n) hz hz4
    linarith
  refine ⟨fun z => dw o (I z), continuousOn_const.sub (continuousOn_const.mul hpl), fun z hz => ⟨?_, df_polar g (hf z hz).2.le⟩,
    p.circular.strength p.K * (y + c₀) - calC o p.K p.C 0, ?_⟩
  · exact QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen (fbij hz1).1 (fbij hz1).2.injOn (hf z hz).2
  · have hXF : XF g p.K (-p.b) p.C x = pullAdd hWin o.f (cH g p.K (-p.b) p.C) x := XF_pull g _ _ _ x
    show pullAdd cap I (fun _ => 0) _ = _
    rw [hXF, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (fbij hz1).1 (fbij hz1).2.injOn (fbij hz1).2.mapsTo (continuousOn_cH g _ _ _) hId hIi (fun z hz => (hf z hz).2) continuousOn_const]
    refine N14_1.pullAdd_congrOn (fun z hz => (hf z hz).1) (fun z hz => ?_) x
    have e1 := cH_win g p.K (-p.b) p.C (hIN z hz) (hf z hz).2 (hIz z hz)
    have e2 : Real.log ‖o.f (I z)‖ = -(ρ * (mu z).im) := by rw [(hf z hz).1, ph_norm, Real.log_exp]
    have e3 : o.a.strength p.K = p.circular.strength p.K := strength_eq h.wd.tot p.K
    show cH g p.K (-p.b) p.C (I z) + 0 = _
    rw [e1, e2, e3, hc₀ z hz]
    ring

end IGBlueprint.Lib.N72_7Fin.Acn
