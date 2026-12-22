import IGBlueprint.Lib.N27_1FinBkA
import IGBlueprint.Lib.N27_3K4Tip
import IGBlueprint.Lib.N29_7FinChart
import IGBlueprint.Arrivals

/-!
# Node 27.1: an isolated visit in a straightening

`Str e T s F L δ ε`: the homeomorphism `F` straightens the ray `e` at the time `s`, and in the ball of radius
`ε` the past up to `T` is only the straight arc. `exists_str`: this holds at every isolated visit.
`slit_ext`: for a time `t` shortly after `s` the whole ball without the arc up to `t` lies in the exterior of
the past up to `t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (Psi Vis)

variable {e : PlaneRay} {T s : ℝ} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {δ ε : ℝ}

/-- A straightening at an isolated visit. -/
structure Str (e : PlaneRay) (T s : ℝ) (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ) (δ ε : ℝ) : Prop where
  lift : PairLift univ F L
  zero : F (e.η s) = 0
  dpos : 0 < δ
  le : s + δ ≤ T
  mono : StrictMonoOn (fun t => (F (e.η t)).re) (Icc (s - δ) (s + δ))
  flat : ∀ t ∈ Icc (s - δ) (s + δ), (F (e.η t)).im = 0
  epos : 0 < ε
  cover : ∀ x ∈ Ioo (-ε) ε, ∃ t ∈ Ioo (s - δ) (s + δ), F (e.η t) = (x : ℂ)
  away : ∀ t ≤ T, F (e.η t) ∈ ball (0 : ℂ) ε → t ∈ Ioo (s - δ) (s + δ)
  seed : F 0 ∉ ball (0 : ℂ) ε

theorem Str.shrink (h : Str e T s F L δ ε) {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' ≤ ε) : Str e T s F L δ ε' :=
  { h with
    epos := h0
    cover := fun x hx => h.cover x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    away := fun t ht hb => h.away t ht (ball_subset_ball h1 hb)
    seed := fun hb => h.seed (ball_subset_ball h1 hb) }

/-- **Every isolated visit has a straightening of this kind.** -/
theorem exists_str (he : N29_7Fin.Fine e) (hsT : s < T) (hl : PairLift univ F L) (h0 : F (e.η s) = 0)
    {N : Set ℝ} (hN : N ∈ 𝓝 s) (hm : StrictMonoOn (fun t => (F (e.η t)).re) N) (hf : ∀ t ∈ N, (F (e.η t)).im = 0)
    (hiso : ∀ M ∈ 𝓝 s, e.η s ∉ closure (e.η '' (Iic T \ M))) : ∃ δ ε, Str e T s F L δ ε := by
  have hηc : Continuous e.η := by
    have : e.η = fun t => cexp (e.tipLog t) := funext fun t => (he.exp t).symm
    rw [this]; exact Complex.continuous_exp.comp he.cont
  obtain ⟨d, hd, hdN⟩ := Metric.mem_nhds_iff.1 hN
  set δ := min (d / 2) (T - s) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hIN : Icc (s - δ) (s + δ) ⊆ N := fun t ht => hdN (by
    have := min_le_left (d / 2) (T - s)
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hm' := hm.mono hIN
  have hs1 : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hlo : (F (e.η (s - δ))).re < 0 := by
    have := hm' ⟨le_rfl, by linarith⟩ hs1 (show s - δ < s by linarith)
    simpa [h0] using this
  have hhi : 0 < (F (e.η (s + δ))).re := by
    have := hm' hs1 ⟨by linarith, le_rfl⟩ (show s < s + δ by linarith)
    simpa [h0] using this
  have h1 := hiso _ (Ioo_mem_nhds (show s - δ < s by linarith) (show s < s + δ by linarith))
  have h2 : (F.symm ⁻¹' closure (e.η '' (Iic T \ Ioo (s - δ) (s + δ))))ᶜ ∈ 𝓝 (0 : ℂ) :=
    (isClosed_closure.preimage F.symm.continuous).isOpen_compl.mem_nhds fun hh => h1 (by
      have h3 : F.symm 0 = e.η s := by rw [← h0]; simp
      rwa [mem_preimage, h3] at hh)
  obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhds_iff.1 h2
  have hF0 : F 0 ≠ 0 := fun h => he.ne s (F.injective (h0.trans h.symm))
  set ε := min (min ε₁ ‖F 0‖) (min (-(F (e.η (s - δ))).re) (F (e.η (s + δ))).re) with hεd
  have hε : 0 < ε := lt_min (lt_min hε₁ (norm_pos_iff.2 hF0)) (lt_min (by linarith) hhi)
  refine ⟨δ, ε, hl, h0, hδ0, by linarith [min_le_right (d / 2) (T - s)], hm', fun t ht => hf t (hIN ht), hε, ?_, ?_, ?_⟩
  · intro x hx
    have e1 : ε ≤ -(F (e.η (s - δ))).re := (min_le_right _ _).trans (min_le_left _ _)
    have e2 : ε ≤ (F (e.η (s + δ))).re := (min_le_right _ _).trans (min_le_right _ _)
    have hc : ContinuousOn (fun t => (F (e.η t)).re) (Icc (s - δ) (s + δ)) :=
      (Complex.continuous_re.comp (F.continuous.comp hηc)).continuousOn
    obtain ⟨t, ht, htx⟩ := intermediate_value_Ioo (show s - δ ≤ s + δ by linarith) hc
      (show x ∈ Ioo _ _ from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ⟨t, ht, Complex.ext (by simpa using htx) (by simpa using hf t (hIN (Ioo_subset_Icc_self ht)))⟩
  · intro t ht hbt
    by_contra hn
    exact hb (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hbt)
      (by rw [mem_preimage, F.symm_apply_apply]; exact subset_closure ⟨t, ⟨ht, hn⟩, rfl⟩)
  · rw [mem_ball_zero_iff, not_lt]
    exact (min_le_left _ _).trans (min_le_right _ _)

/-- The ball without the closed slit up to `b` is connected. -/
theorem slit_ball {b : ℝ} (hb : b < ε) (h0 : 0 < ε) :
    IsPreconnected {w : ℂ | w ∈ ball (0 : ℂ) ε ∧ ¬ (w.im = 0 ∧ w.re ≤ b)} := by
  have c1 : Convex ℝ (ball (0 : ℂ) ε ∩ {w | 0 < w.im}) := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have c2 : Convex ℝ (ball (0 : ℂ) ε ∩ {w | w.im < 0}) := (convex_ball _ _).inter (convex_halfSpace_im_lt 0)
  have c3 : Convex ℝ (ball (0 : ℂ) ε ∩ {w | b < w.re}) := (convex_ball _ _).inter (convex_halfSpace_re_gt b)
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hb h0)
  have hxb : b < x := (le_max_left _ _).trans_lt hx1
  have hx0 : 0 < x := (le_max_right _ _).trans_lt hx1
  have hp : ∀ σ : ℝ, |σ| = 1 → (⟨x, σ * ((ε - x) / 2)⟩ : ℂ) ∈ ball (0 : ℂ) ε := fun σ hσ => by
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    show |x| + |σ * ((ε - x) / 2)| < ε
    rw [abs_mul, hσ, abs_of_pos hx0, abs_of_pos (by linarith)]
    linarith
  have h1 := hp 1 (by simp)
  have h2 := hp (-1) (by simp)
  have m1 : (⟨x, 1 * ((ε - x) / 2)⟩ : ℂ) ∈ ball (0 : ℂ) ε ∩ {w | 0 < w.im} :=
    ⟨h1, by show 0 < 1 * ((ε - x) / 2); linarith⟩
  have m2 : (⟨x, 1 * ((ε - x) / 2)⟩ : ℂ) ∈ ball (0 : ℂ) ε ∩ {w | b < w.re} := ⟨h1, hxb⟩
  have m3 : (⟨x, -1 * ((ε - x) / 2)⟩ : ℂ) ∈ ball (0 : ℂ) ε ∩ {w | b < w.re} := ⟨h2, hxb⟩
  have m4 : (⟨x, -1 * ((ε - x) / 2)⟩ : ℂ) ∈ ball (0 : ℂ) ε ∩ {w | w.im < 0} :=
    ⟨h2, by show -1 * ((ε - x) / 2) < 0; linarith⟩
  have u1 := IsPreconnected.union _ m1 m2 c1.isPreconnected c3.isPreconnected
  have u2 := IsPreconnected.union _ (mem_union_right _ m3) m4 u1 c2.isPreconnected
  have he : {w : ℂ | w ∈ ball (0 : ℂ) ε ∧ ¬ (w.im = 0 ∧ w.re ≤ b)} =
      ball (0 : ℂ) ε ∩ {w | 0 < w.im} ∪ ball (0 : ℂ) ε ∩ {w | b < w.re} ∪ ball (0 : ℂ) ε ∩ {w | w.im < 0} := by
    apply Set.ext
    intro w
    constructor
    · intro hw
      rcases lt_trichotomy w.im 0 with h' | h' | h'
      · exact mem_union_right _ ⟨hw.1, h'⟩
      · exact mem_union_left _ (mem_union_right _ ⟨hw.1, not_le.1 fun hh => hw.2 ⟨h', hh⟩⟩)
      · exact mem_union_left _ (mem_union_left _ ⟨hw.1, h'⟩)
    · intro hw
      rcases hw with hw | hw
      · rcases hw with hw | hw
        · exact ⟨hw.1, fun h' => (show 0 < w.im from hw.2).ne' h'.1⟩
        · exact ⟨hw.1, fun h' => absurd h'.2 (not_le.2 hw.2)⟩
      · exact ⟨hw.1, fun h' => (show w.im < 0 from hw.2).ne h'.1⟩
  rw [he]
  exact u2

namespace Str

variable (h : Str e T s F L δ ε)
include h

/-- A time in the arc is read from the real coordinate. -/
theorem time_lt {t t' : ℝ} (ht : t ∈ Icc (s - δ) (s + δ)) (ht' : t' ∈ Icc (s - δ) (s + δ)) :
    (F (e.η t)).re < (F (e.η t')).re ↔ t < t' := h.mono.lt_iff_lt ht ht'

/-- In the ball the past up to a time `t` of the arc is the slit up to `F (e.η t)`. -/
theorem trace_iff {t : ℝ} (ht : t ∈ Icc (s - δ) (s + δ)) {w : ℂ} (hw : F w ∈ ball (0 : ℂ) ε) :
    w ∈ e.trace t ↔ (F w).im = 0 ∧ (F w).re ≤ (F (e.η t)).re := by
  constructor
  · intro hwt
    rcases mem_insert_iff.1 hwt with rfl | ⟨r, hr, rfl⟩
    · exact (h.seed hw).elim
    · have h1 := Ioo_subset_Icc_self (h.away r ((show r ≤ t from hr).trans (ht.2.trans h.le)) hw)
      exact ⟨h.flat r h1, h.mono.monotoneOn h1 ht hr⟩
  · rintro ⟨h1, h2⟩
    have h3 : |(F w).re| < ε := (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hw)
    obtain ⟨r, hr, hrw⟩ := h.cover _ (abs_lt.1 h3)
    have h4 : e.η r = w := F.injective (hrw.trans (Complex.ext (by simp) (by simp [h1])))
    refine Or.inr ⟨r, ?_, h4⟩
    rw [mem_Iic, ← not_lt, ← h.time_lt ht (Ioo_subset_Icc_self hr), h4, not_lt]
    exact h2

/-- **The slit ball lies in the exterior.** -/
theorem slit_ext (he : N29_7Fin.Fine e) {t : ℝ} (ht : t ∈ Ioo (s - δ) (s + δ)) (hb : F (e.η t) ∈ ball (0 : ℂ) ε)
    {w : ℂ} (hw : F w ∈ ball (0 : ℂ) ε) (hn : ¬ ((F w).im = 0 ∧ (F w).re ≤ (F (e.η t)).re)) :
    w ∈ e.exterior t := by
  have ht' := Ioo_subset_Icc_self ht
  have hbr : (F (e.η t)).re < ε :=
    (le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hb))
  set S := F.symm '' {w : ℂ | w ∈ ball (0 : ℂ) ε ∧ ¬ (w.im = 0 ∧ w.re ≤ (F (e.η t)).re)}
  have hS : IsPreconnected S := (slit_ball hbr h.epos).image _ F.symm.continuous.continuousOn
  have hmem : ∀ w, w ∈ S ↔ F w ∈ ball (0 : ℂ) ε ∧ ¬ ((F w).im = 0 ∧ (F w).re ≤ (F (e.η t)).re) := fun w => by
    constructor
    · rintro ⟨v, hv, rfl⟩; simpa using hv
    · intro hv; exact ⟨F w, hv, F.symm_apply_apply w⟩
  have hd : ∀ w ∈ S, w ∉ e.trace t := fun w hw hwt =>
    ((hmem w).1 hw).2 ((h.trace_iff ht' ((hmem w).1 hw).1).1 hwt)
  -- a point of the exterior near the tip
  have hv := N29_7Fin.vis_tip he.gen he.ne t
  have hc := N29_7Fin.Psi_cont he.gen hv
  have hlim : Tendsto (fun y => cexp (Psi e t y)) (𝓝[H] ((-e.U t : ℝ) : ℂ)) (𝓝 (e.η t)) := by
    have h1 : cexp (Psi e t ((-e.U t : ℝ) : ℂ)) = e.η t := by rw [N29_7Fin.Psi_tip, he.exp]
    rw [← h1]
    exact (Complex.continuous_exp.continuousAt.tendsto.comp hc).mono_left
      (nhdsWithin_mono _ fun y (hy : 0 < y.im) => hy.le)
  have hU : F ⁻¹' ball (0 : ℂ) ε ∈ 𝓝 (e.η t) := (isOpen_ball.preimage F.continuous).mem_nhds hb
  have := N29_7Fin.nhds_H_neBot (y := ((-e.U t : ℝ) : ℂ)) (by simp)
  obtain ⟨y, hy1, hy2⟩ := ((hlim.eventually hU).and self_mem_nhdsWithin).exists
  have hye := (N29_8Fin.ext_Psi he.gen t hy2).1
  have hyS : cexp (Psi e t y) ∈ S := (hmem _).2 ⟨hy1, fun hh =>
    N24_3Fin.Hull.ext_disjoint hye ((h.trace_iff ht' hy1).2 hh)⟩
  exact N27_3K4.sub_ext hS hd hyS hye ((hmem w).2 ⟨hw, hn⟩)

end Str

end IGBlueprint.Lib.N27_1Fin
