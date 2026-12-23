import IGBlueprint.Lib.N72_3FinCfgRea

/-!
# Node 72.3, `CfgStep`: the two lines of the later band

`Fl`: the new lower wall, the axis from the foot to the root, then a ray to the right. `Gl`: the new upper wall, then a line slightly higher. Both are proper lines
(`line_f`, `line_g`). `tl`, `tg`: the two tails.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)

def tl (q r : ℝ) : ℂ := ⟨max 0 (r - 1), fullTurn * (q * max 0 (1 - r))⟩
def tg (r : ℝ) : ℂ := ⟨r, min r 1⟩

/-- Two pieces of a line. -/
def gu (c : ℝ) (F G : ℝ → ℂ) (t : ℝ) : ℂ := if t < c then F t else G t

theorem gu_lt {c : ℝ} {F G : ℝ → ℂ} {t : ℝ} (h : t < c) : gu c F G t = F t := ite_eq_left h
theorem gu_ge {c : ℝ} {F G : ℝ → ℂ} {t : ℝ} (h : c ≤ t) : gu c F G t = G t := ite_eq_right (not_lt.2 h)

theorem line_gu {c : ℝ} {F G : ℝ → ℂ} (h1 : ContinuousOn F (Iio c)) (h2 : Tendsto F (𝓝[<] c) (𝓝 (G c))) (h3 : Continuous G) (h4 : InjOn F (Iio c))
    (h5 : InjOn G (Ici c)) (h6 : ∀ x < c, ∀ y ≥ c, F x ≠ G y) (h7 : Tendsto (Complex.re ∘ F) atBot atBot) (h8 : Tendsto (Complex.re ∘ G) atTop atTop) :
    ProperLine (gu c F G) := by
  refine ⟨continuous_iff_continuousAt.2 fun t => ?_, fun x y e => ?_, ?_, ?_⟩
  · rcases lt_trichotomy t c with h | h | h
    · exact (h1.continuousAt (Iio_mem_nhds h)).congr (by filter_upwards [Iio_mem_nhds h] with x hx using (gu_lt hx).symm)
    · subst h
      refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, gu_ge le_rfl]
        exact h2.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (gu_lt hx).symm)
      · rw [ContinuousWithinAt, gu_ge le_rfl]
        exact (h3.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (gu_ge (le_of_lt hx)).symm)
    · exact h3.continuousAt.congr (by filter_upwards [Ioi_mem_nhds h] with x hx using (gu_ge (le_of_lt hx)).symm)
  · rcases lt_or_ge x c with hx | hx <;> rcases lt_or_ge y c with hy | hy
    · rw [gu_lt hx, gu_lt hy] at e; exact h4 hx hy e
    · rw [gu_lt hx, gu_ge hy] at e; exact absurd e (h6 x hx y hy)
    · rw [gu_ge hx, gu_lt hy] at e; exact absurd e.symm (h6 y hy x hx)
    · rw [gu_ge hx, gu_ge hy] at e; exact h5 hx hy e
  · exact h7.congr' (by filter_upwards [eventually_lt_atBot c] with x hx using by rw [comp_apply, comp_apply, gu_lt hx])
  · exact h8.congr' (by filter_upwards [eventually_ge_atTop c] with x hx using by rw [comp_apply, comp_apply, gu_ge hx])

theorem mk_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun t => (⟨f t, g t⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

theorem tl_cont (q : ℝ) : Continuous (tl q) := mk_cont (by fun_prop) (by fun_prop)
theorem tg_cont : Continuous tg := mk_cont (by fun_prop) (by fun_prop)

theorem tl_re (q r : ℝ) : 0 ≤ (tl q r).re := le_max_left _ _
theorem tl_im {q : ℝ} (hq : q < 0) (r : ℝ) : (tl q r).im ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos ft_pos.le (mul_nonpos_of_nonpos_of_nonneg hq.le (le_max_left _ _))
theorem tl_low {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 0) {r : ℝ} (hr : 0 ≤ r) : -fullTurn < (tl q r).im := by
  have h1 : max 0 (1 - r) ≤ 1 := max_le zero_le_one (by linarith)
  have h2 : 0 ≤ max 0 (1 - r) := le_max_left _ _
  show -fullTurn < fullTurn * (q * max 0 (1 - r))
  have : -1 < q * max 0 (1 - r) := by nlinarith [hq.1, hq.2]
  nlinarith [ft_pos]
theorem tl_right {q r : ℝ} (h : 0 < (tl q r).re) : (tl q r).im = 0 := by
  have h1 : 1 < r := by by_contra hn; rw [show (tl q r).re = 0 from max_eq_left (by linarith)] at h; exact h.false
  show fullTurn * (q * max 0 (1 - r)) = 0
  rw [max_eq_left (by linarith : 1 - r ≤ 0)]; ring
theorem tl_axis {q r : ℝ} (hr : r ≤ 1) : tl q r = ax (q * (1 - r)) := by
  apply Complex.ext
  · rw [ax_re]; exact max_eq_left (by linarith)
  · rw [ax_im]; show fullTurn * (q * max 0 (1 - r)) = _; rw [max_eq_right (by linarith)]
theorem tl_zero {q r : ℝ} (hq : q < 0) (h : (tl q r).re = 0) (h' : (tl q r).im = 0) : r = 1 := by
  have h1 : max 0 (r - 1) = 0 := h
  have h2 : r ≤ 1 := by have := le_max_right 0 (r - 1); linarith
  rw [tl_axis h2, ax_im] at h'
  have := (mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left ft_pos.ne')).resolve_left hq.ne
  linarith

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ : ℝ} {q : ℝ}

/-- The two lines. -/
def Fl (a b : Passage) (E : ℂ → ℂ) (y₁ q : ℝ) : ℝ → ℂ := gu y₁ (fun y => Fw b E (a.pos y)) fun t => tl q (t - y₁)
def Gl (b : Passage) (E : ℂ → ℂ) (x₀ : ℝ) : ℝ → ℂ := gu x₀ (fun x => Fw b E (b.pos x)) fun t => tg (t - x₀)

/-- The data with the foot. -/
structure Cy (e : Prop) (a b : Passage) (T : Set Lens) (d : InwardLift) (s : ℝ) (E : ℂ → ℂ) (Y : ℝ → ℂ) (x₀ y₀ y₁ t₁ q : ℝ) : Prop
    extends Cx e a b T d s E Y x₀ y₀ y₁ where
  t1 : s < t₁
  hq : q ∈ Ioo (-1 : ℝ) 0
  Yt : Y t₁ = ax q
  Lt : d.L t₁ = a.pos y₁
  lim : Tendsto (fun y => Fw b E (a.pos y)) (𝓝[<] y₁) (𝓝 (ax q))
  first : ∀ t, ∀ y < y₁, d.L t = a.pos y → t₁ < t

theorem Cx.exists_cy (h : Cx e a b T d s E Y x₀ y₀ y₁) : ∃ t₁ q, Cy e a b T d s E Y x₀ y₀ y₁ t₁ q := by
  obtain ⟨t₁, h1, q, h2, h3, h4, h5, h6⟩ := h.foot
  exact ⟨t₁, q, h, h1, h2, h3, h4, h5, h6⟩

namespace Cx

variable (h : Cx e a b T d s E Y x₀ y₀ y₁)
include h

theorem fw_inj : InjOn (Fw b E) (Nw a b y₁ x₀) := fun u hu v hv e1 => by rw [← (h.fw_spec hu).2, e1, (h.fw_spec hv).2]

/-- A new wall point on the axis is above the root. -/
theorem fw_axis {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) (h1 : (Fw b E u).re = 0) : 0 < (Fw b E u).im := by
  obtain ⟨r, hr⟩ := ax_of h1
  obtain ⟨h2, h3, -⟩ := h.real_nw hu hr
  rw [hr, ax_im]
  have : (1:ℝ) ≤ ⌈r⌉ := by exact_mod_cast h2
  exact mul_pos ft_pos (by linarith [h3.1])

theorem fw_lo {f : ℝ → ℂ} (hf : ProperLine f) {c : ℝ} (h1 : ∀ x < c, f x ∈ Nw a b y₁ x₀) : Tendsto (Complex.re ∘ fun x => Fw b E (f x)) atBot atBot := by
  refine tendsto_atBot.2 fun M => ?_
  obtain ⟨R, hR⟩ := h.high M
  filter_upwards [hf.lo.eventually (eventually_lt_atBot R), eventually_lt_atBot c] with x h2 h3
  obtain ⟨h4, h5⟩ := h.fw_spec (h1 x h3)
  exact (hR _ h4 (by rw [h5]; exact h2)).le

theorem line_g : ProperLine (Gl b E x₀) := by
  refine line_gu (h.fw_cont.comp h.lb.cont.continuousOn fun x hx => h.nwb hx) ?_ (tg_cont.comp (by fun_prop)) (fun x hx y hy e1 => ?_) (fun x _ y _ e1 => ?_)
    (fun x hx y hy e1 => ?_) (h.fw_lo h.lb fun x hx => h.nwb hx) ?_
  · have : tg (x₀ - x₀) = 0 := by rw [sub_self]; exact Complex.ext rfl (min_eq_left zero_le_one)
    rw [this]; exact h.end_b
  · exact h.lb.inj (h.fw_inj (h.nwb hx) (h.nwb hy) e1)
  · have : x - x₀ = y - x₀ := congrArg Complex.re e1
    linarith
  · have h1 : (Fw b E (b.pos x)).re = y - x₀ := congrArg Complex.re e1
    have h2 := (h.fw_spec (h.nwb hx)).1
    have h3 : y - x₀ = 0 := le_antisymm (h1 ▸ h2) (by linarith)
    have h4 := h.fw_axis (h.nwb hx) (h1.trans h3)
    have h5 : (Fw b E (b.pos x)).im = min (y - x₀) 1 := congrArg Complex.im e1
    rw [h5, h3] at h4; simp at h4
  · exact tendsto_atTop_add_const_right _ (-x₀) tendsto_id

end Cx

namespace Cy

variable {t₁ : ℝ} (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

/-- The lower wall does not meet its tail. -/
theorem fw_ne_tl {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) (r : ℝ) : Fw b E u ≠ tl q r := fun e1 => by
  have h1 : (Fw b E u).re = 0 := le_antisymm (h.fw_spec hu).1 (e1 ▸ tl_re q r)
  have h2 := h.fw_axis hu h1
  rw [e1] at h2
  exact absurd h2 (not_lt.2 (tl_im h.hq.2 r))

theorem line_f : ProperLine (Fl a b E y₁ q) := by
  refine line_gu (h.fw_cont.comp h.la.cont.continuousOn fun x hx => h.nwa hx) ?_ ((tl_cont q).comp (by fun_prop)) (fun x hx y hy e1 => ?_) (fun x hx y hy e1 => ?_)
    (fun x hx y _ => h.fw_ne_tl (h.nwa hx) _) (h.fw_lo h.la fun x hx => h.nwa hx) ?_
  · have : tl q (y₁ - y₁) = ax q := by rw [sub_self, tl_axis zero_le_one]; simp
    rw [this]; exact h.lim
  · exact h.la.inj (h.fw_inj (h.nwa hx) (h.nwa hy) e1)
  · have h1 : max 0 (x - y₁ - 1) = max 0 (y - y₁ - 1) := congrArg Complex.re e1
    have h2 : max 0 (1 - (x - y₁)) = max 0 (1 - (y - y₁)) := mul_left_cancel₀ h.hq.2.ne (mul_left_cancel₀ ft_pos.ne' (congrArg Complex.im e1))
    rcases le_total (x - y₁) 1 with h3 | h3 <;> rcases le_total (y - y₁) 1 with h4 | h4
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h2; linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at h2
      rw [max_eq_left (by linarith), max_eq_right (by linarith)] at h1; linarith
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at h2
      rw [max_eq_right (by linarith), max_eq_left (by linarith)] at h1; linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h1; linarith
  · refine tendsto_atTop_mono (fun t => le_max_right 0 (t - y₁ - 1)) ?_
    exact tendsto_atTop_add_const_right _ (-1) (tendsto_atTop_add_const_right _ (-y₁) tendsto_id)

end Cy

end IGBlueprint.Lib.N72_3Fin.Cfg
