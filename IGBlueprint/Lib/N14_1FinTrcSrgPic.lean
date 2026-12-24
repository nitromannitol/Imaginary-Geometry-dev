import IGBlueprint.Lib.N14_1FinTrcSrgTim
import IGBlueprint.Lib.N14_1FinTrcLfiCst

/-!
# The forward comparison: the left curves of the pictures

`Pic` in `N14_1FinTrcFwdDefs.lean` was written before the region of the exterior part of a left curve was enlarged from `lext` to
`lextS`; `PicS` is the same with `lextS`. **`shortPicS : ShortPicS`**: the left curves of the test are left curves of the pictures.
`left_data`: the constants of both windows, in the form which `ShortPicS` and `Glue` use.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm)

attribute [-instance] curveTopology

local notation "I" => unitInterval
local notation "ot" => N14_1FinTrcInn.oth

/-- The left curves of a picture, with the region `lextS` of the test `Short`. -/
structure PicS (a σ : ℝ) (Γ : Curve) (G : EndBox) (X : Curve) : Prop where
  lft : Lft X
  pass : Pass G (lextS σ a Γ G) X
  rcd : (G.fromW (G.fromV X)).trace ⊆ lrec σ a Γ G

/-- The left curves of the test are left curves of the pictures. -/
def ShortPicS : Prop := Uni fun a _ γ G σ _ n => ∀ x ∈ Short a σ γ G n, Lft x → ∀ e, PicS a σ (turn e (γ e)) (G e) (cen n e x)

/-! ### The picture of a left curve -/

/-- The points of a picture. -/
theorem mem_cenP {n : ℕ} {e : End} {c : Curve} {p : Sph} : p ∈ (cen n e c).trace ↔ ofP n e p ∈ c.trace := by
  rw [N14_1FinTrcInn.cen_eq, seg_trace (pic_ct _ _ _).continuousOn I0 I1, uIcc_of_le zero_le_one, pic_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨tm e t, tm_mem e ht, (ofP_toP n e _).symm⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨tm e t, tm_mem e ht, ?_⟩
    have h1 : tm e (tm e t) = t := by cases e <;> simp [tm]
    show toP n e (c.run (tm e (tm e t))) = p
    rw [h1, show c.run t = _ from h, toP_ofP]

/-- The two ends of a chord in a picture. -/
theorem pic_ends {x : Curve} (hc : x.start = pt 0 ∧ x.finish = pole) (n : ℕ) (e : End) : pic n e x 0 = pt 0 ∧ pic n e x 1 = pole := by
  have h0 := toP_ends n
  have h1 : x.run 0 = pt 0 := hc.1
  have h2 : x.run 1 = pole := hc.2
  rw [pic_eq]
  cases e
  · exact ⟨(congrArg (toP n .bottom) h1).trans h0.1, (congrArg (toP n .bottom) h2).trans h0.2.1⟩
  · refine ⟨?_, ?_⟩
    · show toP n .top (x.run (1 - 0)) = _
      rw [sub_zero, h2]; exact h0.2.2.2
    · show toP n .top (x.run (1 - 1)) = _
      rw [sub_self, h1]; exact h0.2.2.1

theorem pic_injOn {x : Curve} (hs : x.Simple) (n : ℕ) (e : End) : InjOn (pic n e x) I := fun s hs' t ht' he => by
  rw [pic_eq] at he
  have h1 := congrArg (ofP n e) he
  unfold picF at h1
  rw [ofP_toP, ofP_toP] at h1
  have h2 := hs (tm_mem e hs') (tm_mem e ht') h1
  cases e
  · exact h2
  · simp only [tm] at h2; linarith

/-- The reflection at the imaginary axis keeps the positive ray. -/
theorem ofP_ray {n : ℕ} {e : End} {p : Sph} (hp : p ∈ Side.right.physicalRay) : ofP n e p ∈ Side.right.physicalRay := by
  obtain ⟨r, hr, rfl⟩ := hp
  have hr : 0 < r := by have : 0 < Side.right.sign * r := hr; simpa [Side.sign] using this
  have e1 : pt ((r : ℝ) : ℂ) = logPoint ((Real.log r : ℝ) : ℂ) := by
    unfold logPoint; rw [← Complex.ofReal_exp, Real.exp_log hr]
  have e2 : (back n e ((Real.log r : ℝ) : ℂ)).im = 0 := by rw [back_im]; simp
  show ofP n e (pt ((r : ℝ) : ℂ)) ∈ _
  rw [e1, ofP_log]
  refine ⟨Real.exp (back n e ((Real.log r : ℝ) : ℂ)).re, ?_, ?_⟩
  · show 0 < Side.right.sign * _
    simpa [Side.sign] using Real.exp_pos _
  · show pt _ = pt _
    congr 1
    rw [Complex.ofReal_exp]; congr 1
    exact Complex.ext (by simp) (by simp [e2])

theorem lft_cen {x : Curve} (h : Lft x) (n : ℕ) (e : End) : Lft (cen n e x) := by
  have c := (pic_ct n e x).continuousOn (s := I)
  have pe := pic_ends ⟨h.chord.1, h.chord.2.1⟩ n e
  have off := trace_off h.chord h.off
  have e0 := N14_1FinTrcInn.cen_eq n e x
  refine ⟨⟨?_, ?_, fun p hp => ?_⟩, ?_, ?_⟩
  · rw [e0, (seg_ends c I0 I1).1]; exact pe.1
  · rw [e0, (seg_ends c I0 I1).2]; exact pe.2
  · rw [e0, seg_trace c I0 I1, uIcc_of_le zero_le_one, pic_eq] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact toP_closure n e h.chord _ ⟨_, tm_mem e ht, rfl⟩
  · rw [e0, seg_all]; exact simple_ofFun c (pic_injOn h.simple n e)
  · refine disjoint_left.2 fun p hp hp' => ?_
    exact disjoint_left.1 off (mem_cenP.1 (image_mono Ioo_subset_Icc_self hp)) (ofP_ray hp')

/-! ### The constants -/

/-- The facts about the two boxes and the test regions which the curves need. -/
structure Data (a : ℝ) (n : ℕ) (G : End → EndBox) (U : End → Region) : Prop where
  valid : ∀ e, (G e).valid
  area : ∀ e, ∀ p ∈ (G e).area, ¬ high n p
  low5 : ∀ e, ∀ p ∈ U e, low (5 * a) p
  low : ∀ e, ∀ p ∈ U e, low n p
  big : 5 * a ≤ n

theorem left_data {a θ : ℝ} (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < Real.pi / 8) {γ : End → Curve} (hγ : ∀ e, ModelIn a θ (γ e))
    {G : End → EndBox} (hG : ∀ e, Fits a θ (G e) (turn e (γ e))) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
      ∀ n : ℕ, ⌈5 * a⌉₊ ≤ n → Data a n G fun e => lextS σ a (turn e (γ e)) (G e) := by
  have hB : ∀ e, N14_1FinTrcLfi.Bx a θ (G e) := fun e => ⟨ha, h0, h1, (hG e).valid, (hG e).low, (hG e).off⟩
  choose σ hσ hcst using fun e => N14_1FinTrcLfi.consts (hB e) (hγ e) e
  refine ⟨min (σ .bottom) (σ .top), lt_min (hσ _) (hσ _), fun s _ hs n hn => ?_⟩
  have hs' : ∀ e, s ≤ σ e := fun e => by
    cases e
    · exact hs.trans (min_le_left _ _)
    · exact hs.trans (min_le_right _ _)
  have hn : 5 * a ≤ n := Nat.ceil_le.1 hn
  have hUl := fun e => (hcst e s (hs' e)).2.1
  refine ⟨fun e => (hG e).valid, fun e p hp h2 => ?_, hUl, fun e p hp => low_mono hn (hUl e p hp), hn⟩
  exact ((hG e).low hp).1 (high_mono (by linarith) h2)

/-- **The left curves of the test are left curves of the pictures.** -/
theorem shortPicS : ShortPicS := by
  refine ⟨1, le_rfl, fun a ha θ h0 h1 γ hγ G hG => ?_⟩
  obtain ⟨σ₀, hs, h⟩ := left_data ha h0 h1 hγ hG
  refine ⟨σ₀, hs, fun σ hσ hσ' => ⟨0, ⌈5 * a⌉₊, ENNReal.zero_ne_top, fun n hn x hx hL e => ?_⟩⟩
  have d := h σ hσ hσ' n hn
  have hp := fun e => (hx e).1
  obtain ⟨S, T, t⟩ := exists_times (U := fun e => lextS σ a (turn e (γ e)) (G e)) d.valid d.area d.low hL.chord hp
  refine ⟨lft_cen hL n e, hp e, ?_⟩
  exact record_all d.valid t d.low5 (fun p hp => Or.inl (high_mono (by linarith [d.big]) hp)) hp e (hx e).2

end IGBlueprint.Lib.N14_1FinTrc
