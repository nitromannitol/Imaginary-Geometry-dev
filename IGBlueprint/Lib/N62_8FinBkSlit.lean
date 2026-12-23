import IGBlueprint.Lib.N62_8FinBkTurn
import IGBlueprint.Lib.N13_1FinRevExt
import IGBlueprint.Lib.N27_4FinNest
import IGBlueprint.Lib.N29_5FinUnif
import IGBlueprint.Lib.N27_1FinIdx

/-!
# Node 62.8: the two banks of a simple slit

`Slit γ F β A B`: `F` is the chart of the half-plane slit by the simple arc `γ`, `β` the argument of its derivative.
`Slit.exists_bank`: on the side `e` of the tip the boundary runs back along the arc from the tip to the root (`Bank`), and
beyond the root it is real. `Slit.exists_turn`: along one bank the argument of the increments of `F` is the lifted secant of
the arc, up to the turn `π` on the right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin
open QuantumZipper (Hbar)

structure Slit (γ : ℝ → ℂ) (F : ℂ → ℂ) (β : ℂ → ℝ) (A B : ℝ) : Prop where
  ext : N13_1Fin.Ext γ F A B
  plate : Plate F β
  tame : ∀ e, FarTame e F β
  cont : ContinuousOn γ (Icc 0 1)
  inj : InjOn γ (Icc 0 1)
  zero : γ 0 = 0
  up : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < (γ u).im

/-- The bank of the slit on the side `e`: the real point `e.sign * y` is on the arc at the time `T y`. -/
structure Bank (γ : ℝ → ℂ) (F : ℂ → ℂ) (e : Side) (c : ℝ) (T : ℝ → ℝ) : Prop where
  pos : 0 < c
  mem : ∀ y ∈ Icc 0 c, T y ∈ Icc (0 : ℝ) 1 ∧ F ((e.sign * y : ℝ) : ℂ) = γ (T y)
  cont : ContinuousOn T (Icc 0 c)
  anti : StrictAntiOn T (Icc 0 c)
  tip : T 0 = 1
  root : T c = 0
  far : ∀ y > c, (F ((e.sign * y : ℝ) : ℂ)).im = 0 ∧ 0 < e.sign * (F ((e.sign * y : ℝ) : ℂ)).re

/-- The half-plane with one of its two half-lines. -/
def halfSide (e : Side) : Set ℂ := {z | 0 < z.im} ∪ {z | z.im = 0 ∧ 0 < e.sign * z.re}

theorem up_halfSide (e : Side) : QuantumZipper.H ⊆ halfSide e := fun _ hz => Or.inl hz

theorem halfSide_bar (e : Side) : halfSide e ⊆ Hbar := by
  rintro z (hz | hz)
  · exact le_of_lt (show (0 : ℝ) < z.im from hz)
  · exact hz.1.ge

theorem real_halfSide {e : Side} {y : ℝ} (hy : 0 < y) : ((e.sign * y : ℝ) : ℂ) ∈ halfSide e := by
  refine Or.inr ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re, ← mul_assoc, side_sq, one_mul]; exact hy

theorem of_halfSide {e : Side} {z : ℂ} (hz : z ∈ halfSide e) :
    0 < z.im ∨ ∃ y > 0, z = ((e.sign * y : ℝ) : ℂ) := by
  rcases hz with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨e.sign * z.re, h2, ?_⟩
    rw [← mul_assoc, side_sq, one_mul]
    exact Complex.ext (Complex.ofReal_re _).symm (h1.trans (Complex.ofReal_im _).symm)

variable {γ : ℝ → ℂ} {F : ℂ → ℂ} {β : ℂ → ℝ} {A B : ℝ}

/-- Reading the time from the arc. -/
theorem exists_time (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f (Icc 0 c)) (hfi : InjOn f (Icc 0 c)) (h0 : f 0 = γ 1) (h1 : f c = γ 0)
    (hm : ∀ y ∈ Ioo 0 c, f y ∈ γ '' Ioc 0 1) :
    ∃ T : ℝ → ℝ, (∀ y ∈ Icc 0 c, T y ∈ Icc (0 : ℝ) 1 ∧ f y = γ (T y)) ∧ ContinuousOn T (Icc 0 c) ∧
      StrictAntiOn T (Icc 0 c) ∧ T 0 = 1 ∧ T c = 0 := by
  have hmap : ∀ y ∈ Icc 0 c, f y ∈ γ '' Icc 0 1 := fun y hy => by
    rcases hy.1.eq_or_lt with h | h
    · rw [← h, h0]; exact ⟨1, by simp, rfl⟩
    · rcases hy.2.eq_or_lt with h' | h'
      · rw [h', h1]; exact ⟨0, by simp, rfl⟩
      · exact image_mono Ioc_subset_Icc_self (hm y ⟨h, h'⟩)
  let T : ℝ → ℝ := fun y => Function.invFunOn γ (Icc 0 1) (f y)
  have hT : ∀ y ∈ Icc 0 c, T y ∈ Icc (0 : ℝ) 1 ∧ f y = γ (T y) := fun y hy =>
    ⟨Function.invFunOn_mem (hmap y hy), (Function.invFunOn_eq (hmap y hy)).symm⟩
  have hTc : ContinuousOn T (Icc 0 c) :=
    (N29_5Fin.continuousOn_invFunOn isCompact_Icc hγ hi).comp hf hmap
  have hTi : InjOn T (Icc 0 c) := fun x hx y hy h => hfi hx hy (by rw [(hT x hx).2, (hT y hy).2, h])
  have t0 : T 0 = 1 := hi (hT 0 ⟨le_rfl, hc.le⟩).1 (by simp) (by rw [← (hT 0 ⟨le_rfl, hc.le⟩).2, h0])
  have t1 : T c = 0 := hi (hT c ⟨hc.le, le_rfl⟩).1 (by simp) (by rw [← (hT c ⟨hc.le, le_rfl⟩).2, h1])
  exact ⟨T, hT, hTc, hTc.strictAntiOn_of_injOn_Icc hc.le (by rw [t0, t1]; exact zero_le_one) hTi, t0, t1⟩

theorem Slit.exists_bank (S : Slit γ F β A B) (e : Side) : ∃ c T, Bank γ F e c T := by
  have E := S.ext
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ Hbar := real_mem_Hbar
  have hF : ∀ s : ℝ, Continuous fun y : ℝ => F ((s * y : ℝ) : ℂ) := fun s =>
    E.cont.comp_continuous (by fun_prop) fun y => hreal _
  cases e with
  | left =>
    have hc : 0 < -A := neg_pos.2 E.neg
    have hs : Side.left.sign = -1 := rfl
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := exists_time S.cont S.inj hc (f := fun y => F ((Side.left.sign * y : ℝ) : ℂ))
      (hF _).continuousOn (fun x hx y hy h => by
        rw [hs] at h
        have := E.injL (x₁ := -1 * x) (x₂ := -1 * y) ⟨by linarith [hx.2], by linarith [hx.1]⟩
          ⟨by linarith [hy.2], by linarith [hy.1]⟩ h
        linarith) (by simp [E.tip]) (by rw [hs, S.zero, ← E.left]; congr 2; ring)
      (fun y hy => by rw [hs]; exact E.mid _ ⟨by linarith [hy.2], by linarith [hy.1, E.pos]⟩)
    refine ⟨-A, T, hc, h1, h2, h3, h4, h5, fun y hy => ?_⟩
    obtain ⟨h6, h7⟩ := E.low (Side.left.sign * y) (by rw [hs]; linarith)
    exact ⟨h6, by rw [hs] at h7 ⊢; linarith⟩
  | right =>
    have hs : Side.right.sign = 1 := rfl
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := exists_time S.cont S.inj E.pos (f := fun y => F ((Side.right.sign * y : ℝ) : ℂ))
      (hF _).continuousOn (fun x hx y hy h => by
        rw [hs] at h
        have := E.injR (x₁ := 1 * x) (x₂ := 1 * y) ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ h
        linarith) (by simp [E.tip]) (by rw [hs, S.zero, ← E.right]; congr 2; ring)
      (fun y hy => by rw [hs]; exact E.mid _ ⟨by linarith [hy.1, E.neg], by linarith [hy.2]⟩)
    refine ⟨B, T, E.pos, h1, h2, h3, h4, h5, fun y hy => ?_⟩
    obtain ⟨h6, h7⟩ := E.high (Side.right.sign * y) (by rw [hs]; linarith)
    exact ⟨h6, by rw [hs] at h7 ⊢; linarith⟩

variable {e : Side} {c : ℝ} {T : ℝ → ℝ}

theorem Slit.real_off (S : Slit γ F β A B) {z : ℂ} (hz : 0 < z.im) :
    0 < (F z).im ∧ F z ∉ γ '' Icc 0 1 := by
  obtain ⟨h1, h2⟩ := S.ext.bij.mapsTo (show z ∈ H from hz)
  refine ⟨h1, ?_⟩
  rintro ⟨u, hu, he⟩
  rcases hu.1.eq_or_lt with h | h
  · rw [← h, S.zero] at he
    rw [← he] at h1
    exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < (0 : ℂ).im from h1))
  · exact h2 ⟨u, ⟨h, hu.2⟩, he⟩

/-- The chart is injective on the half-plane with one half-line. -/
theorem Slit.inj_side (S : Slit γ F β A B) (b : Bank γ F e c T) : InjOn F (halfSide e) := by
  have hR : ∀ y > 0, F ((e.sign * y : ℝ) : ℂ) ∈ γ '' Icc 0 1 ∨ (F ((e.sign * y : ℝ) : ℂ)).im = 0 := fun y hy => by
    rcases le_or_gt y c with h | h
    · exact Or.inl ⟨_, (b.mem y ⟨hy.le, h⟩).1, (b.mem y ⟨hy.le, h⟩).2.symm⟩
    · exact Or.inr (b.far y h).1
  have hHR : ∀ {z : ℂ}, 0 < z.im → ∀ y > 0, F z ≠ F ((e.sign * y : ℝ) : ℂ) := fun {z} hz y hy h => by
    obtain ⟨h1, h2⟩ := S.real_off hz
    rcases hR y hy with h3 | h3
    · exact h2 (h ▸ h3)
    · rw [h, h3] at h1; exact lt_irrefl _ h1
  have hlt : ∀ y ∈ Ioc 0 c, ∀ y' > c, F ((e.sign * y : ℝ) : ℂ) ≠ F ((e.sign * y' : ℝ) : ℂ) := by
    intro y hy y' hy' h
    obtain ⟨h1, h2⟩ := b.far y' hy'
    obtain ⟨h3, h4⟩ := b.mem y ⟨hy.1.le, hy.2⟩
    rcases h3.1.eq_or_lt with h5 | h5
    · rw [← h, h4, ← h5, S.zero] at h2; simp at h2
    · have := S.up _ ⟨h5, h3.2⟩
      rw [← h4, h, h1] at this
      exact lt_irrefl _ this
  intro z hz w hw h
  rcases of_halfSide hz with h1 | ⟨y, hy, rfl⟩ <;> rcases of_halfSide hw with h2 | ⟨y', hy', rfl⟩
  · exact S.plate.inj h1 h2 h
  · exact absurd h (hHR h1 _ hy')
  · exact absurd h.symm (hHR h2 _ hy)
  · rcases le_or_gt y c with h3 | h3 <;> rcases le_or_gt y' c with h4 | h4
    · have e1 := b.mem y ⟨hy.le, h3⟩
      have e2 := b.mem y' ⟨hy'.le, h4⟩
      have := S.inj e1.1 e2.1 (by rw [← e1.2, ← e2.2, h])
      rw [b.anti.injOn ⟨hy.le, h3⟩ ⟨hy'.le, h4⟩ this]
    · exact absurd h (hlt y ⟨hy, h3⟩ y' h4)
    · exact absurd h.symm (hlt y' ⟨hy', h4⟩ y h3)
    · refine congrArg _ (S.ext.injO _ (b.far y h3).1 (fun h0 => ?_) _ _ rfl h.symm)
      have := (b.far y h3).2
      rw [h0] at this; simp at this

/-- A point over the inner arc is real and not the tip. -/
theorem Slit.over (S : Slit γ F β A B) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {p : ℂ}
    (hp : p ∈ Hbar) (h : F p = γ s) : p.im = 0 ∧ p.re ≠ 0 := by
  have hs' := Ioo_subset_Icc_self hs
  have h0 : p.im = 0 := by
    by_contra h1
    exact (S.real_off (lt_of_le_of_ne (show (0 : ℝ) ≤ p.im from hp) (Ne.symm h1))).2 ⟨s, hs', h.symm⟩
  refine ⟨h0, fun h1 => ?_⟩
  have h2 : p = 0 := Complex.ext h1 h0
  rw [h2, S.ext.tip] at h
  exact hs.2.ne (S.inj (by simp) hs' h).symm

/-- A point over the inner arc on the side `e` is on the bank. -/
theorem Slit.over_bank (S : Slit γ F β A B) (b : Bank γ F e c T) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {p : ℂ}
    (h0 : p.im = 0) (h1 : 0 < e.sign * p.re) (h : F p = γ s) :
    ∃ y ∈ Ioo 0 c, p = ((e.sign * y : ℝ) : ℂ) ∧ T y = s := by
  obtain ⟨y, hy, rfl⟩ := (of_halfSide (e := e) (Or.inr ⟨h0, h1⟩)).resolve_left (by rw [h0]; exact lt_irrefl _)
  have hyc : y ≤ c := by
    by_contra h2
    have h3 := (b.far y (not_le.1 h2)).1
    rw [h] at h3
    exact (S.up s ⟨hs.1, hs.2.le⟩).ne' h3
  have h2 := b.mem y ⟨hy.le, hyc⟩
  have h3 : T y = s := S.inj h2.1 (Ioo_subset_Icc_self hs) (by rw [← h2.2, h])
  refine ⟨y, ⟨hy, lt_of_le_of_ne hyc fun h4 => ?_⟩, rfl, h3⟩
  rw [h4, b.root] at h3
  exact hs.1.ne h3

theorem arg_side (e : Side) {y c : ℝ} (h : y < c) :
    (((e.sign * y : ℝ) : ℂ) - ((e.sign * c : ℝ) : ℂ)).arg = e.select 0 π := by
  rw [← Complex.ofReal_sub]
  cases e with
  | left =>
    rw [Complex.arg_ofReal_of_nonneg (by simp only [Side.sign]; linarith)]; rfl
  | right =>
    rw [Complex.arg_ofReal_of_neg (by simp only [Side.sign]; linarith)]; rfl

/-- **The turn along one bank.** -/
theorem Slit.exists_turn (S : Slit γ F β A B) (b : Bank γ F e c T) {a : ℝ → ℝ → ℝ}
    (ha : liftedSecants (Icc 0 1) γ a) (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, a 0 t = (γ t).arg) :
    ∃ L : ℂ → ℂ → ℝ, PairLift (halfSide e) F L ∧
      (∀ z ∈ QuantumZipper.H, Tendsto (L z) (𝓝[≠] z) (𝓝 (β z))) ∧
      ∀ y ∈ Ioo 0 c, ∀ y' ∈ Ioo 0 c, y < y' →
        L ((e.sign * y' : ℝ) : ℂ) ((e.sign * y : ℝ) : ℂ) = a (T y') (T y) - e.select 0 π := by
  have hHS := up_halfSide e
  have hSH := halfSide_bar e
  have hc0 := b.pos
  have hss : ∀ x : ℝ, e.sign * (e.sign * x) = x := fun x => by rw [← mul_assoc, side_sq, one_mul]
  -- a far point
  obtain ⟨R, hR⟩ := S.tame e (π / 2) (by positivity)
  set y₀ := max R c + 2 with hy₀
  have hyc : c + 2 ≤ y₀ := by rw [hy₀]; linarith [le_max_right R c]
  obtain ⟨t1, t2⟩ := hR y₀ (by rw [hy₀]; linarith [le_max_left R c])
  obtain ⟨ρ₁, hρ₁, t1⟩ := Metric.eventually_nhds_iff.1 t1
  obtain ⟨ρ₂, hρ₂, t2⟩ := Metric.mem_nhdsWithin_iff.1 t2
  set ρ := min 1 (min ρ₁ ρ₂) with hρ
  have hρ0 : 0 < ρ := by positivity
  have r1 : ρ ≤ 1 := min_le_left _ _
  have r2 : ρ ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hnear : ∀ x : ℝ, |x - e.sign * y₀| < ρ → c < e.sign * x := fun x hx => by
    have h1 : |e.sign * x - y₀| < ρ := by
      have : e.sign * x - y₀ = e.sign * (x - e.sign * y₀) := by rw [mul_sub, hss]
      rw [this, side_abs]; exact hx
    linarith [(abs_lt.1 h1).1]
  have hmem : ∀ x : ℝ, |x - e.sign * y₀| < ρ → (x : ℂ) ∈ halfSide e := fun x hx => by
    have := real_halfSide (e := e) (hc0.trans (hnear x hx))
    rwa [hss] at this
  obtain ⟨L, hL, hLd, hLr⟩ := exists_turnS hHS hSH (S.plate.cont.mono hSH) S.plate.hol (S.inj_side b) S.plate.lift
    hρ0 (fun z hz hzb => t2 ⟨ball_subset_ball r3 hzb, hz⟩) hmem (fun x hx => t1 (by
      rw [Real.dist_eq]; exact hx.trans_le r2))
  refine ⟨L, hL, hLd, ?_⟩
  -- the root
  have hFc : F ((e.sign * c : ℝ) : ℂ) = 0 := by rw [(b.mem c ⟨hc0.le, le_rfl⟩).2, b.root, S.zero]
  have hm0 : ∀ y > 0, ((e.sign * y : ℝ) : ℂ) ∈ halfSide e := fun y hy => real_halfSide hy
  have hy₀0 : 0 < y₀ := by linarith
  have hp1 : |e.sign * y₀ - e.sign * y₀| < ρ := by rw [sub_self, abs_zero]; exact hρ0
  have hp2 : |e.sign * y₀ + ρ / 2 - e.sign * y₀| < ρ := by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  have hne : e.sign * y₀ ≠ e.sign * y₀ + ρ / 2 := by linarith
  have hfar := turn_farS hHS hSH (S.plate.cont.mono hSH) (S.inj_side b) (S.plate.maps.mono_left hSH) hL
    (x := e.sign * y₀) (x' := e.sign * y₀ + ρ / 2) (Y := e.sign * c) (hmem _ hp1) (hmem _ hp2) (hm0 c hc0)
    (t1 (by rw [dist_self]; exact hρ₁)) (t1 (by rw [Real.dist_eq]; exact hp2.trans_le r2))
    (by rw [hFc]; rfl) (hLr _ _ hp1 hp2 hne) hne (fun h => by
      have := mul_left_cancel₀ (side_ne e) h; linarith) (by
      obtain ⟨f1, f2⟩ := b.far y₀ (by linarith)
      unfold quot
      rw [hFc, sub_zero, ← Complex.ofReal_sub, ← mul_sub, Complex.div_ofReal_re]
      have h1 : (F ((e.sign * y₀ : ℝ) : ℂ)).re / (e.sign * (y₀ - c)) =
          e.sign * (F ((e.sign * y₀ : ℝ) : ℂ)).re / (y₀ - c) := by
        have h2 : y₀ - c ≠ 0 := by linarith
        have h3 := side_ne e
        field_simp
        rw [sq, side_sq, one_mul]
      rw [h1]
      exact div_pos f2 (by linarith))
  -- from the root along the bank
  intro y hy y' hy' hyy
  have hyI : y ∈ Icc 0 c := Ioo_subset_Icc_self hy
  have hsub : Ioc y c ⊆ Icc 0 c := fun p hp => ⟨hy.1.le.trans hp.1.le, hp.2⟩
  have hneq : ∀ p ∈ Ioc y c, ((e.sign * p : ℝ) : ℂ) ≠ ((e.sign * y : ℝ) : ℂ) := fun p hp h =>
    hp.1.ne' (mul_left_cancel₀ (side_ne e) (Complex.ofReal_injective h))
  have k1 : ContinuousOn (fun p : ℝ => L ((e.sign * p : ℝ) : ℂ) ((e.sign * y : ℝ) : ℂ)) (Ioc y c) :=
    hL.1.comp (f := fun p : ℝ => (((e.sign * p : ℝ) : ℂ), ((e.sign * y : ℝ) : ℂ))) (by fun_prop) fun p hp =>
      ⟨hm0 p (hy.1.trans hp.1), hm0 y hy.1, hneq p hp⟩
  have k2 : ContinuousOn (fun p : ℝ => a (T p) (T y) - e.select 0 π) (Ioc y c) :=
    (ha.1.comp (f := fun p : ℝ => (T p, T y)) ((b.cont.mono hsub).prodMk continuousOn_const) fun p hp =>
      ⟨(b.mem p (hsub hp)).1, (b.mem y hyI).1, b.anti hyI (hsub hp) hp.1⟩).sub continuousOn_const
  have h1 := lift_diff (isPreconnected_Ioc (a := y) (b := c)) k1 k2
    (G := fun p => (F ((e.sign * y : ℝ) : ℂ) - F ((e.sign * p : ℝ) : ℂ)) / (((e.sign * y : ℝ) : ℂ) - ((e.sign * p : ℝ) : ℂ)))
    (fun p hp => (hL.2 _ (hm0 p (hy.1.trans hp.1)) _ (hm0 y hy.1) (hneq p hp)).1)
    (fun p hp => by
      have h2 := ha.2 (T p, T y) ⟨(b.mem p (hsub hp)).1, (b.mem y hyI).1, b.anti hyI (hsub hp) hp.1⟩
      simp only [← (b.mem p (hsub hp)).2, ← (b.mem y hyI).2] at h2
      have h3 := argOf_arg (sub_ne_zero.2 (hneq p hp).symm)
      rw [arg_side e hp.1] at h3
      exact N27_1Fin.argOf_div h2 h3 h3.1) (x := y') (y := c) ⟨hyy, hy'.2.le⟩ ⟨hy.2, le_rfl⟩
  have h2 : L ((e.sign * c : ℝ) : ℂ) ((e.sign * y : ℝ) : ℂ) = (γ (T y)).arg - e.select 0 π := by
    rw [hfar _ (hm0 y hy.1) (hneq c ⟨hy.2, le_rfl⟩).symm, hFc, sub_zero, arg_side e hy.2, (b.mem y hyI).2]
  have h3 : a (T c) (T y) = (γ (T y)).arg := by
    rw [b.root]
    refine h0 _ ⟨?_, (b.mem y hyI).1.2⟩
    have := b.anti hyI ⟨hc0.le, le_rfl⟩ hy.2
    rwa [b.root] at this
  rw [h2, h3, sub_self] at h1
  exact sub_eq_zero.1 h1

end IGBlueprint.Lib.N62_8Fin
