import IGBlueprint.Lib.N53_1FinKPas
import IGBlueprint.Lib.N53_1FinSGap

/-!
# Node 53.1, `SideStep`: a half disk on a ray of a mark

`W : World k E E' S` and a mark `u`. `rt_of`: a half disk in the plane with its flat side on a ray of the mark, off this ray, has a point in the right region `Rt` if the
clock runs with this region (`Ori`: increasing on the ray of `E'`, decreasing on the ray of `E`). `lf_of`: the left region, by exchange of the families.
The clock need not be continuous: it is monotone, so it is continuous at some point, and there the lift of the half disk follows the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N29_11Fin (line Alt)
open IGBlueprint.Lib.N31_6Fin (turn exists_turn exp_line)
open IGBlueprint.Lib.N32_1Fin (World pth Lf Rt alt_symm)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N48_4Fin (Str)

/-- A conformal half disk. -/
structure Hfs (Φ : ℂ → ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  cont : ContinuousOn Φ (Hd δ)
  diff : DifferentiableOn ℂ Φ (halfDisk δ)
  inj : InjOn Φ (halfDisk δ)

theorem hd_shift {x r δ : ℝ} (h : |x| + r ≤ δ) {z : ℂ} (hz : z ∈ Hd r) : z + x ∈ Hd δ := by
  refine ⟨?_, by simpa using hz.2⟩
  have h1 := mem_ball_zero_iff.1 hz.1
  have h2 := norm_add_le z (x : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  exact mem_ball_zero_iff.2 (by linarith)

theorem hd_shift' {x r δ : ℝ} (h : |x| + r ≤ δ) {z : ℂ} (hz : z ∈ halfDisk r) : z + x ∈ halfDisk δ := by
  refine ⟨?_, (hd_shift h (hd_sub hz)).1⟩
  have h3 : 0 < z.im := hz.1
  show 0 < (z + (x : ℂ)).im
  simpa using h3

/-- The half disk about another point of the flat side. -/
theorem Hfs.shift {Φ : ℂ → ℂ} {δ : ℝ} (H : Hfs Φ δ) {x r : ℝ} (hr : 0 < r) (h : |x| + r ≤ δ) : Hfs (fun z => Φ (z + x)) r where
  pos := hr
  cont := H.cont.comp (by fun_prop) fun _ hz => hd_shift h hz
  diff := H.diff.comp (by fun_prop) fun _ hz => hd_shift' h hz
  inj z hz w hw e := add_right_cancel (H.inj (hd_shift' h hz) (hd_shift' h hw) e)

theorem near_of' {F : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hFc : ContinuousOn F (Hd δ)) {O : Set ℂ} (hO : IsOpen O) (h : F 0 ∈ O) : ∃ δ₁ > 0, δ₁ ≤ δ ∧ ∀ z ∈ Hd δ₁, F z ∈ O := by
  obtain ⟨r, hr0, h3⟩ := Metric.mem_nhdsWithin_iff.1 ((hFc 0 ⟨mem_ball_self hδ, by simp⟩) (hO.mem_nhds h))
  exact ⟨min r δ, lt_min hr0 hδ, min_le_right _ _, fun z hz => h3 ⟨ball_subset_ball (min_le_left _ _) hz.1, ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩⟩

/-- A monotone clock is continuous at some point. -/
theorem cont_pt {s : Side} {κ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (h : Ori s κ (Ioo (-δ) δ)) : ∃ x ∈ Ioo (-δ) δ, ContinuousAt κ x := by
  have key : ∀ g : ℝ → ℝ, MonotoneOn g (Ioo (-δ) δ) → ∃ x ∈ Ioo (-δ) δ, ContinuousAt g x := fun g hg => by
    by_contra hc
    push Not at hc
    have h1 : Ioo (-δ) δ ⊆ {x | x ∈ Ioo (-δ) δ ∧ ¬ ContinuousWithinAt g (Ioo (-δ) δ) x} := fun x hx =>
      ⟨hx, fun h2 => hc x hx (h2.continuousAt (isOpen_Ioo.mem_nhds hx))⟩
    have h2 := (hg.countable_not_continuousWithinAt).mono h1
    exact (Cardinal.Real.Ioo_countable_iff.1 h2).not_gt (by linarith)
  cases s
  · obtain ⟨x, hx, h1⟩ := key (fun t => -κ t) fun a ha b hb hab => neg_le_neg (StrictAntiOn.antitoneOn h ha hb hab)
    exact ⟨x, hx, h1.neg.congr (.of_forall fun t => neg_neg (κ t))⟩
  · exact key κ (StrictMonoOn.monotoneOn h)

variable {k : ℝ} {E E' : ℂ → PlaneRay} {S : Set ℂ} {u : ℂ} {d : ℤ}

/-- The lines about the right region. -/
def rlo (E' : ℂ → PlaneRay) (u : ℂ) (d : ℤ) : Passage := ⟨univ, line (E' u) (0 + 1 - d), fun _ _ => 0, 0⟩
def rup (E : ℂ → PlaneRay) (u : ℂ) : Passage := ⟨univ, line (E u) (0 + 1), fun _ _ => 0, 0⟩

theorem str_rt (W : World k E E' S) (hu : u ∈ S) (hd : Alt (E u) (E' u) d) : Str (rlo E' u d) (rup E u) := by
  have nE := W.nL _ hu
  have nE' := W.nR _ hu
  have b1 : Below (rlo E' u d).pos (rup E u).pos := by
    have h := (hd (0 + 1 - d)).1
    rw [sub_add_cancel] at h
    exact ⟨h, N29_11Fin.up_sub (N29_11Fin.properLine nE' _) (N29_11Fin.properLine nE _) h⟩
  have b2 : Below (rup E u).pos (deck 1 ∘ (rlo E' u d).pos) := by
    have e1 : deck 1 ∘ (rlo E' u d).pos = line (E' u) (0 + 1 - d + 1) := by funext t; exact (N29_11Fin.line_add (E' u) _ 1 t).symm
    rw [e1]
    have h := (hd (0 + 1 - d)).2
    rw [sub_add_cancel] at h
    exact ⟨h, N29_11Fin.up_sub (N29_11Fin.properLine nE _) (N29_11Fin.properLine nE' _) h⟩
  exact ⟨N29_11Fin.properLine nE' _, N29_11Fin.properLine nE _, b1, b2,
    fun s t hst h => W.noRun hu hu _ (N29_11Fin.properLine nE' _).cont (N29_11Fin.prj_line nE' _ _) _ s t hst h,
    fun s t hst h => W.sw.noRun hu hu _ (N29_11Fin.properLine nE _).cont (N29_11Fin.prj_line nE _ _) _ s t hst h⟩

theorem exp_wl (W : World k E E' S) (hu : u ∈ S) (e : Side) (t : ℝ) : Complex.exp (wl (rlo E' u d) (rup E u) e t) + u = pth (e.select E E') u t := by
  cases e
  · exact exp_line (W.nL _ hu) _ _
  · exact exp_line (W.nR _ hu) _ _

/-- Two logarithms at distance less than 2 are equal. -/
theorem log_near {a b p : ℂ} (h : Complex.exp a = Complex.exp b) (ha : dist a p < 1) (hb : dist b p < 1) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : dist a b < 2 := by linarith [dist_triangle_right a b p]
  rw [dist_eq_norm, hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast] at h1
  have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2] at h1
  have h3 : |(n : ℝ)| < 1 := by
    by_contra hc
    have := Real.pi_gt_three
    nlinarith [not_lt.1 hc, abs_nonneg (n : ℝ)]
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h4]; simp

/-- **The lift of a half disk on a ray**, near some point of the flat side. -/
theorem lift_near (W : World k E E' S) (hu : u ∈ S) (hd : Alt (E u) (E' u) d) (e : Side) {Φ : ℂ → ℂ} {δ : ℝ} {κ : ℝ → ℝ} (H : Hfs Φ δ)
    (hκ : ∀ x : ℝ, |x| < δ → Φ x = pth (e.select E E') u (κ x)) (ho : Ori e κ (Ioo (-δ) δ)) :
    ∃ x r, |x| + r ≤ δ ∧ ∃ Λ, Hfs Λ r ∧ (∀ z ∈ Hd r, Complex.exp (Λ z) + u = Φ (z + x)) ∧
      ∀ y : ℝ, |y| < r → Λ y = wl (rlo E' u d) (rup E u) e (κ (x + y)) := by
  obtain ⟨x, hx, hc⟩ := cont_pt H.pos ho
  have hx' : |x| < δ := abs_lt.2 hx
  have hS := str_rt W hu hd
  have hw : ProperLine (wl (rlo E' u d) (rup E u) e) := by cases e; exacts [hS.lc, hS.la]
  set f := wl (rlo E' u d) (rup E u) e with hf
  set p := f (κ x) with hp
  have hp0 := Complex.exp_ne_zero p
  have G := H.shift (x := x) (r := δ - |x|) (by linarith) (by linarith)
  have h0 : Φ ((0 : ℂ) + x) = Complex.exp p + u := by rw [zero_add, hκ x hx', hp, exp_wl W hu]
  have hq : Continuous fun w : ℂ => (w - u) / Complex.exp p := by fun_prop
  obtain ⟨r₁, hr₁, hr₁', n1⟩ := near_of' G.pos G.cont (Complex.isOpen_slitPlane.preimage hq) (by
    show (Φ ((0 : ℂ) + x) - u) / Complex.exp p ∈ Complex.slitPlane
    rw [h0, add_sub_cancel_right, div_self hp0]; exact Complex.one_mem_slitPlane)
  set Λ : ℂ → ℂ := fun z => p + Complex.log ((Φ (z + x) - u) / Complex.exp p) with hΛ
  have c1 : ContinuousOn Λ (Hd r₁) := continuousOn_const.add
    (ContinuousOn.clog (hq.comp_continuousOn (G.cont.mono (hdsub' hr₁'))) fun z (hz : z ∈ Hd r₁) => n1 z hz)
  have e1 : ∀ z ∈ Hd r₁, Complex.exp (Λ z) + u = Φ (z + x) := fun z hz => by
    have h1 : (Φ (z + x) - u) / Complex.exp p ∈ Complex.slitPlane := n1 z hz
    show Complex.exp (p + Complex.log ((Φ (z + x) - u) / Complex.exp p)) + u = _
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero h1), mul_div_cancel₀ _ hp0, sub_add_cancel]
  have L0 : Λ 0 = p := by
    show p + Complex.log ((Φ ((0 : ℂ) + x) - u) / Complex.exp p) = p
    rw [h0, add_sub_cancel_right, div_self hp0, Complex.log_one, add_zero]
  obtain ⟨r₂, hr₂, hr₂', n2⟩ := near_of' hr₁ c1 (isOpen_ball (x := p) (ε := 1)) (by rw [L0]; exact mem_ball_self one_pos)
  have c2 : ContinuousAt (fun y => f (κ (x + y))) 0 := by
    have : ContinuousAt κ (x + 0) := by rwa [add_zero]
    exact hw.cont.continuousAt.comp (this.comp (f := fun y => x + y) (by fun_prop))
  obtain ⟨r₃, hr₃, n3⟩ := Metric.continuousAt_iff.1 c2 1 one_pos
  refine ⟨x, min r₂ r₃, by linarith [min_le_left r₂ r₃], Λ, ⟨lt_min hr₂ hr₃, c1.mono (hdsub' ((min_le_left _ _).trans hr₂')), ?_, ?_⟩,
    fun z hz => e1 z (hdsub' ((min_le_left _ _).trans hr₂') hz), fun y hy => ?_⟩
  · have hs : halfDisk (min r₂ r₃) ⊆ halfDisk r₁ := hdsub'' ((min_le_left _ _).trans hr₂')
    refine (DifferentiableOn.clog (((G.diff.mono (hs.trans (hdsub'' hr₁'))).sub_const u).div_const _) fun z hz => n1 z (hd_sub (hs hz))).const_add p
  · intro z hz w hw e
    have hs : halfDisk (min r₂ r₃) ⊆ halfDisk r₁ := hdsub'' ((min_le_left _ _).trans hr₂')
    refine G.inj (hdsub'' hr₁' (hs hz)) (hdsub'' hr₁' (hs hw)) ?_
    show Φ (z + x) = Φ (w + x)
    rw [← e1 z (hd_sub (hs hz)), ← e1 w (hd_sub (hs hw)), e]
  · have hy' := hd_real (hy.trans_le (min_le_left _ _))
    refine log_near (p := p) (add_right_cancel (b := u) ?_) (n2 _ hy') ?_
    · rw [e1 _ (hdsub' hr₂' hy'), exp_wl W hu, show (y : ℂ) + (x : ℂ) = ((x + y : ℝ) : ℂ) by push_cast; ring]
      refine hκ _ ((abs_add_le _ _).trans_lt ?_)
      linarith [hy.trans_le (min_le_left _ _)]
    · have := n3 (show dist y 0 < r₃ by rw [Real.dist_eq, sub_zero]; exact hy.trans_le (min_le_right _ _))
      simpa only [add_zero] using this

/-- **A half disk on a ray of a mark whose clock runs with the right region has a point there.** -/
theorem rt_of (W : World k E E' S) (hu : u ∈ S) (hd : Alt (E u) (E' u) d) (e : Side) {Φ : ℂ → ℂ} {δ : ℝ} {κ : ℝ → ℝ} (H : Hfs Φ δ)
    (hκ : ∀ x : ℝ, |x| < δ → Φ x = pth (e.select E E') u (κ x)) (hoff : ∀ z ∈ halfDisk δ, Φ z ∉ range (pth (e.select E E') u)) (ho : Ori e κ (Ioo (-δ) δ)) :
    ∃ z ∈ halfDisk δ, Φ z ∈ Rt E E' d u := by
  obtain ⟨x, r, hxr, Λ, HΛ, e1, e2⟩ := lift_near W hu hd e H hκ ho
  have hS := str_rt W hu hd
  have hw : ProperLine (wl (rlo E' u d) (rup E u) e) := by cases e; exacts [hS.lc, hS.la]
  have hr := HΛ.pos
  obtain ⟨R, hR, hR'⟩ := line_clk hw
  have hi : ∀ y : ℝ, |y| < r → x + y ∈ Ioo (-δ) δ := fun y hy => abs_lt.1 ((abs_add_le _ _).trans_lt (by linarith))
  set g : ℝ → ℝ := fun y => κ (x + y) with hg
  have o1 : Ori e g (Ioo (-r) r) := by
    cases e
    · exact fun a ha b hb hab => ho (hi a (abs_lt.2 ha)) (hi b (abs_lt.2 hb)) (by linarith)
    · exact fun a ha b hb hab => ho (hi a (abs_lt.2 ha)) (hi b (abs_lt.2 hb)) (by linarith)
  have hgi : InjOn g (Ioo (-r) r) := by
    cases e
    exacts [StrictAntiOn.injOn o1, StrictMonoOn.injOn o1]
  have hgc : ContinuousOn g (Ioo (-r) r) := by
    have h1 : ContinuousOn (fun y : ℝ => R (Λ y)) (Ioo (-r) r) := hR.comp (HΛ.cont.comp (by fun_prop) fun y hy => hd_real (abs_lt.2 hy)) fun y hy => ⟨_, (e2 y (abs_lt.2 hy)).symm⟩
    refine h1.congr fun y hy => ?_
    show κ (x + y) = R (Λ y)
    rw [e2 y (abs_lt.2 hy), hR']
  have m0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have m1 : r / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hne : g 0 ≠ g (r / 2) := fun h => by have := hgi m0 m1 h; linarith
  obtain ⟨t, ht, t1, t2⟩ := good_dense hS e (min_lt_max.2 hne)
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Ioo (-r) r, g y = t := by
    obtain ⟨y, h1, h2⟩ := intermediate_value_uIcc (hgc.mono ((convex_Ioo (-r) r).ordConnected.uIcc_subset m0 m1)) (Ioo_subset_Icc_self ht : t ∈ uIcc (g 0) (g (r / 2)))
    exact ⟨y, (convex_Ioo (-r) r).ordConnected.uIcc_subset m0 m1 h1, h2⟩
  have hya : |y| < r := abs_lt.2 hy
  have hrr : |y| + (r - |y|) ≤ r := by linarith
  have G := HΛ.shift (x := y) (r := r - |y|) (by linarith) hrr
  have hsum : ∀ x' : ℝ, |x'| < r - |y| → |y + x'| < r := fun x' hx' => (abs_add_le _ _).trans_lt (by linarith)
  have hb : ∀ x' : ℝ, |x'| < r - |y| → Λ ((x' : ℂ) + y) = wl (rlo E' u d) (rup E u) e (g (y + x')) := fun x' hx' => by
    rw [show (x' : ℂ) + (y : ℂ) = ((y + x' : ℝ) : ℂ) by push_cast; ring]; exact e2 _ (hsum x' hx')
  have hb0 : Λ ((0 : ℂ) + y) = wl (rlo E' u d) (rup E u) e (g y) := by
    have := hb 0 (by rw [abs_zero]; linarith)
    simpa using this
  have ho' : ∀ z ∈ halfDisk (r - |y|), Λ (z + y) ∉ range (wl (rlo E' u d) (rup E u) e) := fun z hz ⟨t, h⟩ => by
    have h4 := hd_shift' hrr hz
    refine hoff _ (hd_shift' hxr h4) ⟨t, ?_⟩
    rw [← exp_wl (d := d) W hu, h]
    exact e1 _ (hd_sub h4)
  obtain ⟨δ', h1, h2, h3⟩ := run_gap (κ := fun x' => g (y + x')) hS G.pos G.cont G.diff G.inj e ho' hb (by show Λ ((0 : ℂ) + y) ∉ _; rw [hb0]; exact t1)
    (by show Λ ((0 : ℂ) + y) ∉ _; rw [hb0]; exact t2) (by
      cases e
      · exact fun a ha b hb hab => o1 (abs_lt.1 (hsum a (abs_lt.2 ha))) (abs_lt.1 (hsum b (abs_lt.2 hb))) (by linarith)
      · exact fun a ha b hb hab => o1 (abs_lt.1 (hsum a (abs_lt.2 ha))) (abs_lt.1 (hsum b (abs_lt.2 hb))) (by linarith))
  have hm := hd_mid h1
  have h4 := hd_shift' hrr (hdsub'' h2 hm)
  exact ⟨_, hd_shift' hxr h4, _, h3 hm, e1 _ (hd_sub h4)⟩

/-- **The left region.** -/
theorem lf_of (W : World k E E' S) (hu : u ∈ S) (hd : Alt (E u) (E' u) d) (e : Side) {Φ : ℂ → ℂ} {δ : ℝ} {κ : ℝ → ℝ} (H : Hfs Φ δ)
    (hκ : ∀ x : ℝ, |x| < δ → Φ x = pth (e.select E E') u (κ x)) (hoff : ∀ z ∈ halfDisk δ, Φ z ∉ range (pth (e.select E E') u)) (ho : Ori (ot e) κ (Ioo (-δ) δ)) :
    ∃ z ∈ halfDisk δ, Φ z ∈ Lf E E' d u := by
  rw [← rt_sw (E := E) (E' := E') (W.nL _ hu) (W.nR _ hu) d]
  have h1 : (ot e).select E' E = e.select E E' := by cases e <;> rfl
  rw [← h1] at hκ hoff
  exact rt_of W.sw hu (alt_symm hd) (ot e) H hκ hoff ho

end IGBlueprint.Lib.N53_1Fin
