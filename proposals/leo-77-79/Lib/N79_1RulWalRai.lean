import IGBlueprint.Lib.N79_1RulWalFin
import IGBlueprint.Lib.N79_1RulWalSec

/-!
# `WallStep` (step 1b of 79.1): one wall against the held line

The wall runs along `Gh`: the line `f` with the new beginning at height `H` at time `s₀`, continued along the right edge (`Fin`).
`R` is the same line as `f` in another parametrization `φ`. `Bank.rail_sec`: common points of `Gh` and `R` come in the same order
and have the same secants. `Bank.base_sec`, `Bank.edge_sec`: the secants on the two straight pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_5Fin N79_1RulHld

structure Rep (f R : ℝ → ℂ) (φ : ℝ → ℝ) : Prop where
  proper : ProperLine R
  eq : ∀ t, R t = f (φ t)
  cont : Continuous φ
  mono : StrictMono φ
  zero : φ 0 = 0
  one : φ 1 = 1

theorem exists_rep {f R : ℝ → ℂ} (hf : ProperLine f) (hR : ProperLine R) (hr : range R ⊆ range f) (h0 : R 0 = f 0) (h1 : R 1 = f 1) :
    ∃ φ, Rep f R φ := by
  have inv : ∀ t, Function.invFun f (f t) = t := Function.leftInverse_invFun hf.inj
  have heq : ∀ t, R t = f (Function.invFun f (R t)) := fun t => (Function.invFun_eq (hr ⟨t, rfl⟩)).symm
  have hc : Continuous fun t => Function.invFun f (R t) := (continuousOn_time hf).comp_continuous hR.cont fun t => hr ⟨t, rfl⟩
  have hi : Function.Injective fun t => Function.invFun f (R t) := fun s t e => hR.inj (by
    rw [heq s, heq t]; exact congrArg f e)
  have z : Function.invFun f (R 0) = 0 := by rw [h0, inv]
  have o : Function.invFun f (R 1) = 1 := by rw [h1, inv]
  refine ⟨_, hR, heq, hc, (hc.strictMono_of_inj hi).resolve_right fun ha => ?_, z, o⟩
  have := ha (zero_lt_one' ℝ)
  simp only [z, o] at this
  linarith

/-- One wall. `H` is the height of the beginning, `M` the edge, `Y` the height of `f` on the edge and `h` the height of the exit. -/
structure Bank (f R Gh : ℝ → ℂ) (φ : ℝ → ℝ) (e s₀ H T₁ M Y h : ℝ) : Prop where
  D : Dev f e s₀ H
  joint : ∀ s, (f s).re = 0 → (f s).im ∈ uIcc (f s₀).im H → s = s₀
  S : Side1 (dev f s₀ H) (2 - s₀) M Y
  X : Fin (dev f s₀ H) Gh (2 - s₀) T₁ M Y h
  rep : Rep f R φ
  s1 : s₀ < 1
  re : ∀ t < 1, (f t).re < M

namespace Bank
variable {f R Gh : ℝ → ℂ} {φ : ℝ → ℝ} {e s₀ H T₁ M Y h : ℝ} (B : Bank f R Gh φ e s₀ H T₁ M Y h)
include B

theorem early {u : ℝ} (hu : u ≤ 2 - s₀) : Gh u = dev f s₀ H u := B.X.early u hu

theorem mid {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Gh u = ((H + u * ((f s₀).im - H) : ℝ) : ℂ) * Complex.I := by
  rw [B.early (by linarith [B.s1]), dev_mid h0 h1]

theorem right {u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 2 - s₀) : Gh u = f (s₀ + (u - 1)) := by
  rw [B.early h2, dev_right B.D.re0 h1]

/-- Where the wall meets the open rail. -/
theorem rail_pos {u s : ℝ} (hu : 0 ≤ u) (hs : s < 1) (e : Gh u = R s) : 1 ≤ u ∧ u < 2 - s₀ ∧ φ s = s₀ + (u - 1) := by
  have hφ : φ s < 1 := by rw [← B.rep.one]; exact B.rep.mono hs
  rw [B.rep.eq] at e
  have h2 : u < 2 - s₀ := by
    by_contra hc
    have h3 := B.X.re_ge (not_lt.1 hc)
    rw [e] at h3; linarith [B.re _ hφ]
  rcases le_total u 1 with h1 | h1
  · have h3 : φ s = s₀ := by
      refine B.joint _ (by rw [← e, B.mid hu h1]; simp) ?_
      rw [← e, B.mid hu h1]; simpa using mid_uIcc hu h1
    have h4 : u = 1 := by
      refine B.X.proper.inj ?_
      rw [e, h3, B.right le_rfl (by linarith [B.s1])]; simp
    subst h4; exact ⟨le_rfl, h2, by rw [h3]; ring⟩
  · refine ⟨h1, h2, B.D.proper.inj ?_⟩
    rw [← e, B.right h1 h2.le]

/-- **The secants of the wall are those of the held line.** -/
theorem rail_sec {u v s t : ℝ} (hu : 0 ≤ u) (huv : u < v) (hs : s < 1) (ht : t < 1) (e : Gh u = R s) (e' : Gh v = R t) :
    s < t ∧ logSecants univ R s t = logSecants univ Gh u v := by
  obtain ⟨a1, a2, a3⟩ := B.rail_pos hu hs e
  obtain ⟨b1, b2, b3⟩ := B.rail_pos (hu.trans huv.le) ht e'
  have hst : s < t := B.rep.mono.lt_iff_lt.1 (by rw [a3, b3]; linarith)
  refine ⟨hst, (sec_meet B.X.proper B.rep.proper huv hst e e' fun r hr q hq he => ?_).symm⟩
  have h1 : φ t ≤ φ q := B.rep.mono.monotone hq
  rw [B.rep.eq, B.early (by linarith)] at he
  rcases le_total r 1 with h2 | h2
  · exact B.D.tail_ne (by linarith) h2 he.symm
  · rw [dev_right B.D.re0 h2] at he
    have := B.D.proper.inj he
    linarith

/-- Between the base and the edge the wall runs along the open rail. -/
theorem rail_open {u : ℝ} (h1 : 1 < u) (h2 : u < 2 - s₀) : (Gh u).re < M ∧ ∃ s ∈ Ioo (0:ℝ) 1, Gh u = R s := by
  have h3 : s₀ + (u - 1) < 1 := by linarith
  rw [B.right h1.le h2.le]
  refine ⟨B.re _ h3, ?_⟩
  obtain ⟨s, hs, e⟩ := intermediate_value_Ioo (zero_le_one' ℝ) B.rep.cont.continuousOn (show s₀ + (u - 1) ∈ Ioo (φ 0) (φ 1) by
    rw [B.rep.zero, B.rep.one]; exact ⟨by linarith [B.D.s0], h3⟩)
  exact ⟨s, hs, by rw [B.rep.eq, e]⟩

omit B in
theorem arg_I {y : ℝ} (hy : 0 < y) : ((y : ℂ) * Complex.I).arg = π/2 := by
  rw [Complex.arg_real_mul _ hy, Complex.arg_I]

omit B in
theorem arg_neg_I {y : ℝ} (hy : y < 0) : ((y : ℂ) * Complex.I).arg = -(π/2) := by
  have : (y : ℂ) * Complex.I = ((-y : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
  rw [this, Complex.arg_real_mul _ (by linarith), Complex.arg_neg_I]

theorem base_arg {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    logSecants univ Gh u v = ((((v - u) * ((f s₀).im - H) : ℝ) : ℂ) * Complex.I).arg := by
  rw [sec_half B.X.proper huv fun r hr => ?_]
  · rw [B.mid hu (huv.le.trans hv), B.mid (hu.trans huv.le) hv]; congr 1; push_cast; ring
  · have h1 : (Gh r).re ≤ 0 := by rw [B.early (by linarith [B.s1])]; exact dev_re (by linarith)
    rw [Complex.sub_re, B.mid (hu.trans huv.le) hv]; simpa using h1

theorem base_down {u v : ℝ} (hH : (f s₀).im < H) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : logSecants univ Gh u v = -(π/2) := by
  rw [B.base_arg hu huv hv, arg_neg_I (mul_neg_of_pos_of_neg (by linarith) (by linarith))]

theorem base_up {u v : ℝ} (hH : H < (f s₀).im) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : logSecants univ Gh u v = π/2 := by
  rw [B.base_arg hu huv hv, arg_I (mul_pos (by linarith) (by linarith))]

theorem edge_arg {u v : ℝ} (hu : 2 - s₀ ≤ u) (huv : u < v) (hv : v ≤ T₁) :
    logSecants univ Gh u v = ((((Gh v).im - (Gh u).im : ℝ) : ℂ) * Complex.I).arg := by
  have h1 := B.X.re u ⟨hu, huv.le.trans hv⟩
  have h2 := B.X.re v ⟨hu.trans huv.le, hv⟩
  rw [sec_late B.X.proper huv fun r hr => ?_]
  · congr 1; apply Complex.ext <;> simp [h1, h2]
  · rw [Complex.sub_re, h1]; linarith [B.X.re_ge (hu.trans (huv.le.trans hr))]

theorem edge_up {u v : ℝ} (hY : Y ≤ h) (hu : 2 - s₀ ≤ u) (huv : u < v) (hv : v ≤ T₁) : logSecants univ Gh u v = π/2 := by
  have := B.X.dir u ⟨hu, huv.le.trans hv⟩ v ⟨hu.trans huv.le, hv⟩ huv
  rw [B.edge_arg hu huv hv, arg_I (pos_of_mul_pos_left this (by linarith))]

theorem edge_down {u v : ℝ} (hY : h ≤ Y) (hu : 2 - s₀ ≤ u) (huv : u < v) (hv : v ≤ T₁) : logSecants univ Gh u v = -(π/2) := by
  have := B.X.dir u ⟨hu, huv.le.trans hv⟩ v ⟨hu.trans huv.le, hv⟩ huv
  rw [B.edge_arg hu huv hv, arg_neg_I (by nlinarith)]

end Bank

end IGBlueprint.Lib.N79_1RulWal
