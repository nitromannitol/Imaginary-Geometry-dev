import IGBlueprint.Lib.N72_7FinAcfAng

/-!
# Node 72.7: `FldStep`

`rd_jj`: the outward field of the chord to `y` in the coordinate `et` is one pullback of the field of the far chord. `ang_const`: the two arguments differ by a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (opb chi_dual')
open IGBlueprint.Lib.N72_7Fin.Abf (ph ad mu ta ph_D ph_diff ph_inj ph_deriv ta_lift mu_cont)
open IGBlueprint.Lib.N63_1Fin (Ji Ji_map Ji_inj Ji_diff)

variable {p : ConeProfile} {y ρ e τ : ℝ} {b : CircleWord}

theorem capH : points cap ⊆ H := fun _ hz => cap_im hz

theorem cap_conn : IsPreconnected (points cap) := by
  rw [cap_pts]; exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

theorem cap_open : IsOpen (points cap) := cap.isOpen

/-- **One pullback.** -/
theorem rd_jj {K x c : ℝ} (hK : 0 < K) (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) (hx : 0 < x) (hc : 0 < c) (g : HField) :
    rd (dual K) ρ τ (centeredOut (dual K) (sw K x c g)) = pullAdd cap (jj ρ τ x c) (fun z => chi K * ja ρ τ x c z + chi K * π) (-g) := by
  have m1 := et_H h0 h1 hτ
  have d1 := (et_sym h0 h1 hτ).diff.mono cap_sub
  have i1 := (et_sym h0 h1 hτ).inj.mono cap_sub
  have a1 : ContinuousOn (fun z => chi K * sa x c z) (points hWin) := continuousOn_const.mul (sa_cont hc)
  have a2 : ContinuousOn (fun z : ℂ => chi (dual K) * (2 * z.arg - π)) (points hWin) :=
    continuousOn_const.mul ((continuousOn_const.mul N57_2Fin.arg_contH).sub continuousOn_const)
  have a3 : ContinuousOn (fun z => -chi (dual K) * ea ρ τ z) (points cap) := continuousOn_const.mul ((ea_lift h0 h1 hτ).1.mono cap_sub)
  have e1 : -(sw K x c g) = pullAdd hWin (sm x c) (fun z => chi K * sa x c z) (-g) := by
    have h := N34_5FinDsk.pull_neg (U := hWin) (V := hWin) (h := g) (sm_diff hc) (sm_inj hx hc) (sm_maps hx hc) a1
    rw [h]
    refine congrArg Neg.neg (N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => ?_) g)
    show -chi K * sa x c z = -(chi K * sa x c z)
    ring
  have e2 : centeredOut (dual K) (sw K x c g) = pullAdd hWin (sm x c ∘ Ji) (fun z => chi K * sa x c (Ji z) + chi (dual K) * (2 * z.arg - π)) (-g) := by
    have h := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (sm_diff (x := x) hc) (sm_inj hx hc) (sm_maps hx hc) a1 Ji_diff Ji_inj Ji_map a2 (-g)
    rw [← h, ← e1]; rfl
  rw [e2]
  unfold rd
  rw [ct_eq hτ]
  have h := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := cap) ((sm_diff (x := x) hc).comp Ji_diff Ji_map) ((sm_inj hx hc).comp Ji_inj Ji_map)
    ((sm_maps hx hc).comp Ji_map) ((a1.comp Ji_diff.continuousOn Ji_map).add a2) d1 i1 m1 a3 (-g)
  refine h.trans (N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => ?_) _)
  show chi K * sa x c (Ji (et ρ τ z)) + chi (dual K) * (2 * (et ρ τ z).arg - π) + -chi (dual K) * ea ρ τ z = _
  rw [chi_dual' hK]; unfold ja; ring

/-- **The two arguments.** -/
theorem ang_const (h0 : 0 < ρ) (h1 : ρ < 1) (h : Far p y ρ e b) {d : ℂ → ℝ} (hd : ContinuousOn d (points cap))
    (hd' : ∀ z ∈ points cap, ArgOf (d z) (deriv (opb b e).f ((opb b e).inv (ph y ρ z)))) :
    ∃ q : ℝ, ∀ z ∈ points cap, d z + ja ρ (tp y b.w) (px y e b.w) (pc y e b.w) z = ta y ρ z + q := by
  have hτ := far_gt h0 h1 h
  have hx := h.px_pos h0
  have hc := h.pc_pos h0
  have hz0 := far_im h0 h
  have ht := ta_lift (y := y) h0
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  set j := jj ρ (tp y b.w) (px y e b.w) (pc y e b.w) with hj
  have key : ∀ z ∈ points cap, ArgOf (d z + ja ρ (tp y b.w) (px y e b.w) (pc y e b.w) z) (deriv (ph y ρ) z) := fun z hz => by
    obtain ⟨k1, k2⟩ := jj_arg h0 h1 hτ hx hc hz
    have hD := ph_D (y := y) h0 (cap_im hz)
    have hi := (N24_1Fin.f_inv_D hz0 hD).2
    rw [← jj_eq h0 h1 h hz] at hi
    have k3 := hd' z hz
    rw [← jj_eq h0 h1 h hz] at k3
    have k4 : DifferentiableAt ℂ (opb b e).f (j z) := differentiableAt_of_deriv_ne_zero k3.1
    have k5 : HasDerivAt (fun z => (opb b e).f (j z)) (deriv (opb b e).f (j z) * deriv j z) z := k4.hasDerivAt.comp z k1.hasDerivAt
    have k6 : (fun z => (opb b e).f (j z)) =ᶠ[𝓝 z] ph y ρ := by
      filter_upwards [cap_open.mem_nhds hz] with v hv
      show (opb b e).f (jj ρ (tp y b.w) (px y e b.w) (pc y e b.w) v) = _
      rw [jj_eq h0 h1 h hv]
      exact (N24_1Fin.f_inv_D hz0 (ph_D (y := y) h0 (cap_im hv))).1
    rw [← k6.deriv_eq, k5.deriv]
    exact N4_5X.argOf_mul k3 k2
  have hw : Complex.I / 8 ∈ points cap := by
    rw [cap_pts]
    refine ⟨show (0:ℝ) < (Complex.I / 8).im by rw [show Complex.I / 8 = ((1/8 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul]; simp, ?_⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
  refine ⟨d (Complex.I / 8) + ja ρ (tp y b.w) (px y e b.w) (pc y e b.w) (Complex.I / 8) - ta y ρ (Complex.I / 8), fun z hz => ?_⟩
  have h3 := N4_1Gap.lifts_sub_const cap_conn (hd.add (ja_cont h0 h1 hτ (x := px y e b.w) hc)) (ht.1.mono capH) (fun t ht' => ⟨key t ht', ht.2 t (capH ht')⟩) hz hw
  simp only [Pi.add_apply] at h3
  linarith

/-- An added function in two steps. -/
theorem add_after {U W : Window} {f : ℂ → ℂ} {a a' : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W)) (hm : MapsTo f (points W) (points U))
    (ha : ContinuousOn a (points W)) (ha' : ContinuousOn a' (points W)) (h : Fld U) :
    pullAdd W (fun z => z) a' (pullAdd W f a h) = pullAdd W f (fun z => a z + a' z) h :=
  N4_6FieldCompose.pullAdd_comp hd hi hm ha differentiableOn_id (injOn_id _) (fun _ h => h) ha' h

/-- **The field near `y`.** -/
theorem fldStep : FldStep := by
  intro p hp y ρ e h0 h1 b h f g ⟨d, hd, hd', c, hE⟩
  have hK : 0 < p.K := by linarith [hp.1.1]
  have hτ := far_gt h0 h1 h
  have hx := h.px_pos h0
  have hc := h.pc_pos h0
  have hz0 := far_im h0 h
  obtain ⟨q, hq⟩ := ang_const h0 h1 h hd hd'
  have hπ : ρ ≤ π := by linarith [Real.pi_gt_three]
  have hD : points dWin = D := N46_1Noise.dpts
  have d1 : DifferentiableOn ℂ (ph y ρ) (points cap) := ph_diff.mono capH
  have i1 : InjOn (ph y ρ) (points cap) := (ph_inj h0 hπ).mono capH
  have m1 : MapsTo (ph y ρ) (points cap) (points dWin) := fun z hz => by rw [hD]; exact ph_D h0 (cap_im hz)
  set x := px y e b.w
  set r := pc y e b.w
  set τ := tp y b.w
  set J : ℂ → ℂ := fun z => (opb b e).inv (ph y ρ z) with hJ
  have eJ : EqOn (jj ρ τ x r) J (points cap) := fun z hz => jj_eq h0 h1 h hz
  have d2 : DifferentiableOn ℂ J (points cap) := fun z hz =>
    ((jj_arg h0 h1 hτ hx hc hz).1.differentiableWithinAt).congr (fun v hv => (eJ hv).symm) (eJ hz).symm
  have m2 : MapsTo J (points cap) (points hWin) := fun z hz => (N24_1Fin.f_inv_D hz0 (ph_D (y := y) h0 (cap_im hz))).2
  have i2 : InjOn J (points cap) := fun z hz z' hz' e1 => by
    refine i1 hz hz' ?_
    have h3 := congrArg (opb b e).f e1
    simp only [hJ] at h3
    rwa [(N24_1Fin.f_inv_D hz0 (ph_D (y := y) h0 (cap_im hz))).1, (N24_1Fin.f_inv_D hz0 (ph_D (y := y) h0 (cap_im hz'))).1] at h3
  set S : ℂ → ℝ := fun z => p.circular.strength p.K * (ρ * (mu z).re) + p.b * (ρ * (mu z).im) - chi p.K * d z + c with hS
  set B : ℂ → ℝ := fun z => chi p.K * ja ρ τ x r z + chi p.K * π with hB
  have cmu : ContinuousOn mu (points cap) := mu_cont.mono fun z hz => (cap_im hz).le
  have cS : ContinuousOn S (points cap) := (((continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu))).add
    (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul hd)).add continuousOn_const
  have cB : ContinuousOn B (points cap) := (continuousOn_const.mul (ja_cont h0 h1 hτ hc)).add continuousOn_const
  have cad : ContinuousOn (ad p y ρ 0 0) (points cap) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul ((ta_lift h0).1.mono capH))
  have n1 : pullAdd cap J (fun _ => 0) (-g) = -pullAdd cap J (fun _ => 0) g := by
    have := N34_5FinDsk.pull_neg d2 i2 m2 (continuousOn_const (c := (0:ℝ))) g
    simpa using this
  have n2 : pullAdd cap (ph y ρ) (fun z => -S z) (-f) = -pullAdd cap (ph y ρ) S f := by
    have := N34_5FinDsk.pull_neg d1 i1 m1 cS.neg f
    simp only [Pi.neg_apply, neg_neg] at this
    exact this
  refine ⟨-c + chi p.K * (π + q) - (period (dual p.K) / 2 - p.circular.strength p.K * y), ?_⟩
  have s1 := add_after d2 i2 m2 (continuousOn_const (c := (0:ℝ))) cB (-g)
  have s2 := add_after d1 i1 m1 cS.neg cB (-f)
  rw [rd_jj hK h0 h1 hτ hx hc, N14_1.pullAdd_congrOn (b := fun z => 0 + B z) eJ (fun z _ => (zero_add _).symm), ← s1, n1, hE, ← n2]
  refine s2.trans ?_
  rw [← N28_2P3.pullAdd_const d1 i1 m1 cad]
  refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => ?_) _
  have h4 := hq z hz
  show -S z + B z = _
  simp only [hS, hB, ad, chi_dual' hK]
  push_cast
  linear_combination (chi p.K) * h4

end IGBlueprint.Lib.N72_7Fin.Acn
