import IGBlueprint.Lib.N79_1RulWalCel
import IGBlueprint.Lib.N79_1RulWalSec
import IGBlueprint.Lib.N79_1RulOrdStr
import IGBlueprint.Lib.N78_MuaReg

/-!
# Node 78.1, `pair_agree_boundary`: a line seen from one of its points

`look_up`: from the point `G s` of a proper line there is a continuous argument of `w - G s` on the closed upper side, and at `G t`, `t > s`, it is the secant
argument `logSecants univ G s t`. `look_high`: far up it is the principal argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulWal (sec_cont sec_arg sec_far ray_up ray_down)
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global low low_cont low_arg low_pos)

variable {G : ℝ → ℂ} {s : ℝ}

/-- `A` is the argument of `w - G s` on `W` which continues the secants of `G`. -/
structure Look (G : ℝ → ℂ) (s : ℝ) (W : Set ℂ) (A : ℂ → ℝ) : Prop where
  cont : ContinuousOn A (W \ {G s})
  arg : ∀ w ∈ W \ {G s}, ArgOf (A w) (w - G s)
  sec : ∀ t, s < t → A (G t) = logSecants univ G s t

theorem look_of (hG : ProperLine G) {F : Flattening} (hF : Straight F G) {K W : Set ℂ} {a : ℂ → ℝ} (ha : ∀ w ∈ K, w ≠ 0 → ContinuousWithinAt a K w)
    (ha1 : ∀ w, w ≠ 0 → ArgOf (a w) w) (ha2 : ∀ w : ℂ, w.im = 0 → 0 < w.re → a w = 0) (hW : ∀ w ∈ W, F.F w - F.F (G s) ∈ K) :
    ∃ A : ℂ → ℝ, Look G s W A := by
  have ne : ∀ {w : ℂ}, w ≠ G s → F.F w - F.F (G s) ≠ 0 := fun h => sub_ne_zero.2 fun e => h (F.F.injective e)
  have har : ∀ {w : ℂ}, w ≠ G s → ArgOf (a (F.F w - F.F (G s)) - F.L (G s) w) (w - G s) := fun {w} h => by
    have h1 := argOf_div (ha1 _ (ne h)) (hF.lift.2 (G s) (mem_univ _) w (mem_univ _) (Ne.symm h)).1
    rwa [div_div_cancel₀ (ne h)] at h1
  have hs : ∀ t ∈ Ioi s, G t ≠ G s := fun t ht h => (show s < t from ht).ne' (hG.inj h)
  have hz : ∀ t ∈ Ioi s, a (F.F (G t) - F.F (G s)) = 0 := fun t ht => ha2 _ (by simp [hF.real]) (by simpa using hF.mono (show s < t from ht))
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (S := Ioi s) isPreconnected_Ioi ⟨s + 1, by simp⟩ (f := fun t => logSecants univ G s t)
    (g := fun t => a (F.F (G t) - F.F (G s)) - F.L (G s) (G t)) (B := fun t => G t - G s)
    (sec_cont hG continuousOn_const continuousOn_id fun t ht => ht)
    (((continuousOn_const (c := (0 : ℝ))).congr hz).sub (hF.lift_cont continuousOn_const hG.cont.continuousOn fun t ht => (hs t ht).symm))
    (fun t ht => sec_arg hG ht) fun t ht => har (hs t ht)
  refine ⟨fun w => a (F.F w - F.F (G s)) - F.L (G s) w + fullTurn * n, ?_, fun w hw => ?_, fun t ht => (hn t ht).symm⟩
  · refine ((ContinuousOn.sub (fun w hw => ?_) (hF.lift_cont continuousOn_const continuousOn_id fun w hw => Ne.symm hw.2))).add continuousOn_const
    refine ContinuousWithinAt.comp (g := a) (f := fun w => F.F w - F.F (G s)) (t := K) (ha _ (hW w hw.1) (ne hw.2)) ?_ fun w hw => hW w hw.1
    exact ((F.F.continuous.sub continuous_const).continuousAt).continuousWithinAt
  · obtain ⟨h1, h2⟩ := har hw.2
    refine ⟨h1, h2.trans ?_⟩
    have := N29_1.cis_sub_int_mul (a (F.F w - F.F (G s)) - F.L (G s) w) (-n)
    push_cast at this
    show _ = _ * cis (a (F.F w - F.F (G s)) - F.L (G s) w + fullTurn * (n : ℝ))
    rw [show a (F.F w - F.F (G s)) - F.L (G s) w + fullTurn * (n : ℝ) = a (F.F w - F.F (G s)) - F.L (G s) w - -(n : ℝ) * fullTurn by ring, this]

/-- **From below on the upper side.** -/
theorem look_up (hG : ProperLine G) (s : ℝ) : ∃ A : ℂ → ℝ, Look G s (closure (upSet G)) A := by
  obtain ⟨F, hF⟩ := exists_global hG
  exact look_of hG hF (K := {w | 0 ≤ w.im}) (a := Complex.arg) (fun w _ h0 => N78_Mua.arg_lim h0) (fun w h => argOf_arg h)
    (fun w h h' => Complex.arg_eq_zero_iff.2 ⟨h'.le, h⟩) fun w hw => by
      have := hF.closed_up hw
      simpa [hF.real] using this

/-- **From above on the lower side.** -/
theorem look_down (hG : ProperLine G) (s : ℝ) : ∃ A : ℂ → ℝ, Look G s (closure (downSet G)) A := by
  obtain ⟨F, hF⟩ := exists_global hG
  refine look_of hG hF (K := {w | w.im ≤ 0}) (a := N79_1RulOrd.low) (fun w hw h0 => ?_) (fun w h => low_arg h) (fun w h h' => low_pos h h') fun w hw => ?_
  · refine (low_cont w ⟨hw, h0⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0))
  · have hc : IsClosed {z | (F.F z).im ≤ 0} := isClosed_le (Complex.continuous_im.comp F.F.continuous) continuous_const
    have : (F.F w).im ≤ 0 := closure_minimal (fun w hw => ((hF.down w).2 hw).le) hc hw
    simpa [hF.real] using this

/-- Two continuous arguments which agree at one place of a connected set. -/
theorem look_eq {W : Set ℂ} {A B : ℂ → ℝ} (h : Look G s W A) {V : Set ℂ} (hV : IsPreconnected V) (hVW : V ⊆ W) (hs : G s ∉ V) (hB : ContinuousOn B V)
    (hB' : ∀ w ∈ V, ArgOf (B w) (w - G s)) {w₀ : ℂ} (hw₀ : w₀ ∈ V) (e : A w₀ = B w₀) : ∀ w ∈ V, A w = B w := by
  have sub : V ⊆ W \ {G s} := fun w hw => ⟨hVW hw, fun h => hs (by rw [← show w = G s from h]; exact hw)⟩
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const hV ⟨w₀, hw₀⟩ (h.cont.mono sub) hB (fun w hw => h.arg w (sub hw)) hB'
  have h1 := hn w₀ hw₀
  have h2 : fullTurn * (n : ℝ) = 0 := by linarith
  exact fun w hw => by rw [hn w hw, h2, add_zero]

/-- What is used of a line which runs in a strip and leaves it horizontally. -/
structure Lane (G : ℝ → ℂ) (M h C T₁ : ℝ) : Prop where
  proper : ProperLine G
  late : ∀ t, T₁ ≤ t → G t = ((M + (t - T₁) : ℝ) : ℂ) + (h : ℂ) * Complex.I
  first : ∀ t, M < (G t).re → T₁ < t
  bound : ∀ t, 0 ≤ (G t).re → |(G t).im| ≤ C

theorem arg_cont_half {P : ℂ} {V : Set ℂ} (h : ∀ w ∈ V, w - P ∈ Complex.slitPlane) : ContinuousOn (fun w => (w - P).arg) V := fun w hw =>
  (Complex.continuousAt_arg (h w hw)).comp_continuousWithinAt (f := fun w => w - P) (by fun_prop)

/-- **Far up the argument is the principal one.** -/
theorem look_high {M h C T₁ : ℝ} (hL : Lane G M h C T₁) (hP : 0 ≤ (G s).re) {A : ℂ → ℝ} (hA : Look G s (closure (upSet G)) A) {w : ℂ} (h0 : 0 ≤ w.re)
    (hw : C < w.im) : A w = (w - G s).arg := by
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((sec_far hL.proper s).and (eventually_gt_atTop (max T₁ (T₁ + (G s).re - M)))).exists
  have t1 : T₁ < t := (le_max_left _ _).trans_lt ht3
  have t2 : T₁ + (G s).re - M < t := (le_max_right _ _).trans_lt ht3
  have eG := hL.late t t1.le
  set x : ℝ := M + (t - T₁) with hx
  have xs : (G s).re < x := by rw [hx]; linarith
  have xM : M < x := by rw [hx]; linarith
  have GR : (G t).re = x := by rw [eG]; simp
  have GI : (G t).im = h := by rw [eG]; simp
  have hhC : |h| ≤ C := by rw [← GI]; exact hL.bound t (by rw [GR]; linarith)
  -- the vertical half line over `G t`
  set V : Set ℂ := {w | w.re = x ∧ h ≤ w.im} with hV
  have Vc : IsPreconnected V := by
    have : Convex ℝ V := by
      intro a ha b hb p q hp hq hpq
      refine ⟨?_, ?_⟩
      · simp [ha.1, hb.1, ← add_mul, hpq]
      · have h1 : h ≤ a.im := ha.2
        have h2 : h ≤ b.im := hb.2
        have : (p • a + q • b).im = p * a.im + q * b.im := by simp
        show h ≤ _
        have h3 : h = p * h + q * h := by rw [← add_mul, hpq, one_mul]
        rw [this]; linarith [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hq]
    exact this.isPreconnected
  have only : ∀ r, (G r).re = x → (G r).im = h := fun r hr => by
    have := hL.first r (by rw [hr]; exact xM)
    rw [hL.late r this.le]; simp
  have Vsub : V ⊆ closure (upSet G) := fun w hw => by
    have h1 : ∀ n : ℕ, w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I ∈ upSet G := fun n => ray_up hL.proper fun r hr => by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [only r (hr.trans (by simp [hw.1]))]
      have h2 := hw.2
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith
    have h2 : Tendsto (fun n : ℕ => w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 (w + ((0 : ℝ) : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat |>.mul_const _).const_add w
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact mem_closure_of_tendsto h2 (Eventually.of_forall h1)
  have re1 : ∀ w ∈ V, 0 < (w - G s).re := fun w hw => by rw [Complex.sub_re, hw.1]; linarith
  have ne0 : ∀ {z : ℂ}, z ∈ Complex.slitPlane → z ≠ 0 := fun h => Complex.slitPlane_ne_zero h
  have e1 := look_eq hA Vc Vsub (fun h1 => by have := re1 _ h1; simp at this) (B := fun w => (w - G s).arg) (arg_cont_half fun w hw => Or.inl (re1 w hw))
    (fun w hw => argOf_arg (ne0 (Or.inl (re1 w hw)))) (w₀ := G t) ⟨GR, GI.ge⟩ (by rw [hA.sec t ht1, ht2])
  -- the high part
  set U : Set ℂ := {w | 0 ≤ w.re ∧ C < w.im} with hU
  have Uc : IsPreconnected U := ((convex_halfSpace_re_ge 0).inter (convex_halfSpace_im_gt C)).isPreconnected
  have im1 : ∀ w ∈ U, 0 < (w - G s).im := fun w hw => by
    have := (abs_le.1 (hL.bound s hP)).2
    have h2 := hw.2
    rw [Complex.sub_im]; linarith
  have hC0 : h ≤ C := (abs_le.1 hhC).2
  refine look_eq hA Uc (fun w hw => subset_closure (ray_up hL.proper fun r hr => ?_)) (fun h1 => by have := im1 _ h1; simp at this)
    (B := fun w => (w - G s).arg) (arg_cont_half fun w hw => Or.inr (im1 w hw).ne') (fun w hw => argOf_arg (ne0 (Or.inr (im1 w hw).ne')))
    (w₀ := (x : ℂ) + ((C + 1 : ℝ) : ℂ) * Complex.I) ⟨?_, ?_⟩ (e1 _ ⟨?_, ?_⟩) w ⟨h0, hw⟩
  · exact ((abs_le.1 (hL.bound r (hr ▸ hw.1))).2).trans_lt hw.2
  · simp; linarith
  · simp
  · simp
  · simp; linarith

end IGBlueprint.Lib.N78_Mue
