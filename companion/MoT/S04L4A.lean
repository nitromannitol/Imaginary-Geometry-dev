import MoT.Anc4Def
import MoT.S04L2A
import MoT.S04L3A

/-!
# L4, part A: paths on the line made of two half-paths; recentering

`two (p, r)` is the path `x ↦ p(x⁺) - r(x⁻)` on the line. With `D` the law of `√v B + d t` and `R` that of `R^{v,d}`, the first-hit chart is the
image of `D ⊗ R` and the last-zero chart the image of `R ⊗ D` (part B).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L4

open Anc

/-- The path on the line made of two half-paths. -/
def two (q : HalfPath × HalfPath) : C(ℝ, ℝ) := ⟨fun x => q.1 x.toNNReal - q.2 (-x).toNNReal, by fun_prop⟩

theorem continuous_two : Continuous two := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (HalfPath × HalfPath) × ℝ => p.1.1 p.2.toNNReal - p.1.2 (-p.2).toNNReal
  fun_prop

/-- The path seen from the time `T`, less `a`. -/
def shR (q : ℝ × ℝ × C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun x => q.2.2 (q.1 + x) - q.2.1, by fun_prop⟩

theorem continuous_shR : Continuous shR := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ × ℝ × C(ℝ, ℝ)) × ℝ => p.1.2.2 (p.1.1 + p.2) - p.1.2.1
  fun_prop

theorem two_nonneg {p r : HalfPath} (hr : r 0 = 0) {x : ℝ} (hx : 0 ≤ x) : two (p, r) x = p x.toNNReal := by
  show p x.toNNReal - r (-x).toNNReal = _
  rw [Real.toNNReal_of_nonpos (neg_nonpos.2 hx), hr, sub_zero]

theorem two_nonpos {p r : HalfPath} (hp : p 0 = 0) {x : ℝ} (hx : x ≤ 0) : two (p, r) x = -r (-x).toNNReal := by
  show p x.toNNReal - r (-x).toNNReal = _
  rw [Real.toNNReal_of_nonpos hx, hp, zero_sub]

theorem two_coe {p r : HalfPath} (hr : r 0 = 0) (t : ℝ≥0) : two (p, r) t = p t := by
  exact (two_nonneg hr (NNReal.coe_nonneg t)).trans (by rw [Real.toNNReal_coe])

theorem two_neg_coe {p r : HalfPath} (hp : p 0 = 0) (t : ℝ≥0) : two (p, r) (-(t : ℝ)) = -r t := by
  exact (two_nonpos hp (neg_nonpos.2 (NNReal.coe_nonneg t))).trans (by rw [neg_neg, Real.toNNReal_coe])

/-- Two paths on the line are equal if they agree at all `t` and `-t`. -/
theorem ext_two {f g : C(ℝ, ℝ)} (h1 : ∀ t : ℝ≥0, f t = g t) (h2 : ∀ t : ℝ≥0, f (-(t : ℝ)) = g (-(t : ℝ))) : f = g := by
  ext x
  rcases le_total 0 x with hx | hx
  · simpa [Real.coe_toNNReal x hx] using h1 x.toNNReal
  · simpa [Real.coe_toNNReal (-x) (neg_nonneg.2 hx)] using h2 (-x).toNNReal

/-! ## The halves of a path -/

/-- The right half, and the left half with the sign changed. -/
def halves (f : C(ℝ, ℝ)) : HalfPath × HalfPath := (⟨fun t => f t, by fun_prop⟩, ⟨fun t => -f (-(t : ℝ)), by fun_prop⟩)

theorem measurable_halves : Measurable halves := by
  have h1 : Measurable fun f : C(ℝ, ℝ) => (halves f).1 :=
    ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (t : ℝ)
  have h2 : Measurable fun f : C(ℝ, ℝ) => (halves f).2 :=
    ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval (-(t : ℝ))).neg
  exact h1.prodMk h2

theorem halves_two {p r : HalfPath} (hp : p 0 = 0) (hr : r 0 = 0) : halves (two (p, r)) = (p, r) := by
  refine Prod.ext ?_ ?_
  · ext t; exact two_coe hr t
  · ext t; show -two (p, r) (-(t : ℝ)) = r t; rw [two_neg_coe hp, neg_neg]

/-! ## The first hit of a level -/

/-- The first hit of `a`, as a measurable function of the path: on the left half it is the last visit of `-f(-·)` to `-a`. -/
def tau (a : ℝ) (f : C(ℝ, ℝ)) : ℝ :=
  if a < 0 then -(Lev.lastVisit (halves f).2 (-a) : ℝ) else (QuantumZipper.Williams.hitLevel (halves f).1 a : ℝ)

theorem measurable_tau (a : ℝ) : Measurable (tau a) := by
  unfold tau
  split_ifs
  · exact (measurable_coe_nnreal_real.comp ((S04L2.measurable_lastVisit (-a)).comp (measurable_snd.comp measurable_halves))).neg
  · have h : Measurable fun w : HalfPath => QuantumZipper.Williams.hitLevel w a :=
      QuantumZipper.Williams.measurable_hitLevel_gen (f := fun (w : HalfPath) t => w t) (fun w => w.continuous) S04L2.measurable_evalP a
    exact measurable_coe_nnreal_real.comp (h.comp (measurable_fst.comp measurable_halves))

/-- What holds almost surely for the two halves of the first-hit chart. -/
structure Gd (p r : HalfPath) : Prop where
  p0 : p 0 = 0
  r0 : r 0 = 0
  pos : ∀ u : ℝ≥0, 0 < u → 0 < r u
  top : Tendsto (fun u => r u) atTop atTop
  hit : ∀ a : ℝ, 0 ≤ a → ∃ t, p t = a

variable {p r : HalfPath}

theorem Gd.good (h : Gd p r) : S04L3.Good r := ⟨h.r0, h.top⟩

/-- The first hit of `a` exists and is `tau a`. -/
theorem Gd.isLeast (h : Gd p r) (a : ℝ) : IsLeast {x | two (p, r) x = a} (tau a (two (p, r))) := by
  unfold tau
  rw [halves_two h.p0 h.r0]
  have hneg : ∀ x : ℝ, x < 0 → two (p, r) x = -r (-x).toNNReal ∧ two (p, r) x < 0 := fun x hx => by
    have := h.pos (-x).toNNReal (Real.toNNReal_pos.2 (neg_pos.2 hx))
    rw [two_nonpos h.p0 hx.le]; exact ⟨rfl, by linarith⟩
  split_ifs with ha
  · dsimp only
    have hne : {t | r t = -a}.Nonempty := by
      obtain ⟨t, -, ht⟩ := h.good.visit (s := 0) (a := -a) (by rw [h.r0]; linarith)
      exact ⟨t, ht⟩
    constructor
    · show two (p, r) (-_) = a
      rw [two_neg_coe h.p0, h.good.apply_lastVisit hne, neg_neg]
    · intro x hx
      have hx : two (p, r) x = a := hx
      rcases le_total 0 x with h0 | h0
      · exact (neg_nonpos.2 (NNReal.coe_nonneg _)).trans h0
      · rw [two_nonpos h.p0 h0] at hx
        have h1 : (-x).toNNReal ≤ Lev.lastVisit r (-a) := le_csSup (h.good.bdd (-a)) (by show r _ = -a; linarith)
        have h2 := NNReal.coe_le_coe.2 h1
        rw [Real.coe_toNNReal _ (neg_nonneg.2 h0)] at h2
        linarith
  · dsimp only
    have ha := not_lt.1 ha
    constructor
    · show two (p, r) _ = a
      rw [two_coe h.r0]
      exact QuantumZipper.Williams.hitLevel_mem p.continuous (h.hit a ha)
    · intro x hx
      have hx : two (p, r) x = a := hx
      rcases lt_or_ge x 0 with h0 | h0
      · exact absurd ha (not_le.2 (hx ▸ (hneg x h0).2))
      · rw [two_nonneg h.r0 h0] at hx
        have h1 : QuantumZipper.Williams.hitLevel p a ≤ x.toNNReal := csInf_le (OrderBot.bddBelow _) hx
        have h2 := NNReal.coe_le_coe.2 h1
        rwa [Real.coe_toNNReal _ h0] at h2

theorem Gd.firstTime (h : Gd p r) (a : ℝ) : firstTime (two (p, r)) a = tau a (two (p, r)) := (h.isLeast a).csInf_eq

theorem Gd.tau_zero (h : Gd p r) : tau 0 (two (p, r)) = 0 := by
  have h1 := h.isLeast 0
  refine le_antisymm (h1.2 ?_) ?_
  · show two (p, r) 0 = 0
    have := two_coe (p := p) h.r0 0
    rw [NNReal.coe_zero, h.p0] at this; exact this
  · unfold tau; rw [ite_eq_right (lt_irrefl _)]; exact NNReal.coe_nonneg _

/-- The recentering at the first hit of `a`. -/
def rec (a : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := shR (tau a f, a, f)

theorem measurable_rec (a : ℝ) : Measurable (rec a) :=
  continuous_shR.measurable.comp ((measurable_tau a).prodMk (measurable_const.prodMk measurable_id))

/-- **The two recenterings are inverse**: after the recentering at `-a` the first hit of `a` is the old first zero. -/
theorem rec_rec {a : ℝ} {p' r' : HalfPath} (h : Gd p r) (h' : Gd p' r') (e : rec (-a) (two (p, r)) = two (p', r')) :
    rec a (rec (-a) (two (p, r))) = two (p, r) := by
  set f := two (p, r) with hf
  have h1 : IsLeast {x | rec (-a) f x = a} (tau a (rec (-a) f)) := by rw [e]; exact h'.isLeast a
  have h0 := h.isLeast 0
  rw [h.tau_zero] at h0
  have hs : ∀ x, rec (-a) f x = a ↔ f (tau (-a) f + x) = 0 := fun x => by
    show f (tau (-a) f + x) - -a = a ↔ _
    constructor <;> intro h <;> linarith
  have h2 : IsLeast {x | rec (-a) f x = a} (-tau (-a) f) := by
    refine ⟨(hs _).2 (by rw [add_neg_cancel]; exact h0.1), fun x hx => ?_⟩
    have := h0.2 ((hs x).1 hx)
    linarith
  have h3 : tau a (rec (-a) f) = -tau (-a) f := h1.unique h2
  ext x
  show f (tau (-a) f + (tau a (rec (-a) f) + x)) - -a - a = f x
  rw [h3, add_neg_cancel_left]; ring

/-! ## The last zero -/

/-- The last zero of the first-hit chart is that of its right half. -/
theorem Gd.isGreatest (h : Gd p r) (hp : S04L3.Good p) : IsGreatest {x | two (p, r) x = 0} (Lev.lastVisit p 0 : ℝ) := by
  constructor
  · show two (p, r) _ = 0
    rw [two_coe h.r0, hp.apply_zero]
  · intro x hx
    have hx : two (p, r) x = 0 := hx
    rcases le_total 0 x with h0 | h0
    · rw [two_nonneg h.r0 h0] at hx
      have h2 := NNReal.coe_le_coe.2 (le_csSup (hp.bdd 0) hx : x.toNNReal ≤ Lev.lastVisit p 0)
      rwa [Real.coe_toNNReal _ h0] at h2
    · exact h0.trans (NNReal.coe_nonneg _)

end MoT.S04L4
