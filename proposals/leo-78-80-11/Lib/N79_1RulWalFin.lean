import IGBlueprint.Lib.N79_1RulWalCel
import IGBlueprint.Lib.N79_1RulWalRay

/-!
# `WallStep` (step 1b of 79.1): a line which goes on along the right edge

`Fin F Fh T T' M Y h`: `Fh` is `F` up to time `T`, then it runs on the edge `re = M` from height `Y` to height `h`, then it goes to the right.
With both lines continued to the exit of the last disk, this disk has the form of all other disks. `Cel.wall`: the data `Wall` for a chart of
a component, for the continued lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_5Fin N79_1RulHld

variable {F K Fh Kh : ℝ → ℂ} {T T' T₁ T₁' h₀ M Y Y' h h' : ℝ} {U : Set ℂ}

structure Fin (F Fh : ℝ → ℂ) (T T' M Y h : ℝ) : Prop where
  proper : ProperLine Fh
  early : ∀ t ≤ T, Fh t = F t
  le : T ≤ T'
  re : ∀ t ∈ Icc T T', (Fh t).re = M
  im : ∀ t ∈ Icc T T', (Fh t).im ∈ uIcc Y h
  cov : ∀ y ∈ uIcc Y h, ∃ t ∈ Icc T T', Fh t = (M : ℂ) + (y : ℂ) * Complex.I
  dir : ∀ s ∈ Icc T T', ∀ t ∈ Icc T T', s < t → 0 < ((Fh t).im - (Fh s).im) * (h - Y)
  late : ∀ t, T' ≤ t → Fh t = ((M + (t - T') : ℝ) : ℂ) + (h : ℂ) * Complex.I

theorem exists_fin (hF : Side1 F T M Y) (h : ℝ) : ∃ Fh T', Fin F Fh T T' M Y h := by
  have hT : F T = (M : ℂ) + (Y : ℂ) * Complex.I := by rw [hF.right T le_rfl]; simp
  by_cases hY : h = Y
  · subst hY
    refine ⟨F, T, hF.proper, fun _ _ => rfl, le_rfl, ?_, ?_, ?_, ?_, hF.right⟩
    · rintro t ⟨h1, h2⟩; rw [le_antisymm h2 h1, hT]; simp
    · rintro t ⟨h1, h2⟩; rw [le_antisymm h2 h1, hT]; simp
    · intro y hy; rw [uIcc_self] at hy; rw [mem_singleton_iff.1 hy]; exact ⟨T, ⟨le_rfl, le_rfl⟩, hT⟩
    · rintro s ⟨h1, -⟩ t ⟨-, h2⟩ h3; linarith
  have hd : h - Y ≠ 0 := sub_ne_zero.2 hY
  let G : ℝ → ℂ := fun t => if t ≤ T then F t else if t ≤ T + 1 then (M : ℂ) + ((Y + (t - T) * (h - Y) : ℝ) : ℂ) * Complex.I
    else ((M + (t - (T + 1)) : ℝ) : ℂ) + (h : ℂ) * Complex.I
  have g1 : ∀ t ≤ T, G t = F t := fun t ht => if_pos ht
  have g2 : ∀ t ∈ Icc T (T+1), G t = (M : ℂ) + ((Y + (t - T) * (h - Y) : ℝ) : ℂ) * Complex.I := fun t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, g1 T le_rfl, hT]; simp
    · show (if t ≤ T then _ else _) = _
      rw [if_neg (not_le.2 h1), if_pos ht.2]
  have g3 : ∀ t, T + 1 ≤ t → G t = ((M + (t - (T + 1)) : ℝ) : ℂ) + (h : ℂ) * Complex.I := fun t ht => by
    rcases ht.eq_or_lt with h1 | h1
    · rw [← h1, g2 (T+1) ⟨by linarith, le_rfl⟩]; push_cast; ring
    · show (if t ≤ T then _ else _) = _
      rw [if_neg (by linarith), if_neg (not_le.2 h1)]
  have hc : Continuous G := by
    refine Continuous.if_le hF.proper.cont (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_) continuous_id
      continuous_const ?_
    · rintro x rfl; push_cast; ring
    · rintro x rfl; rw [if_pos (by linarith), hT]; simp
  have r1 : ∀ t < T, (G t).re < M := fun t ht => by rw [g1 t ht.le]; exact hF.re t ht
  have r2 : ∀ t ∈ Icc T (T+1), (G t).re = M ∧ (G t).im = Y + (t - T) * (h - Y) := fun t ht => by rw [g2 t ht]; simp
  have r3 : ∀ t, T + 1 < t → M < (G t).re := fun t ht => by rw [g3 t ht.le]; simp; linarith
  have hi : Function.Injective G := by
    have key : ∀ s t, s < t → G s ≠ G t := by
      intro s t hst e
      have er := congrArg Complex.re e
      have ei := congrArg Complex.im e
      rcases le_or_gt t T with h1 | h1
      · rw [g1 t h1, g1 s (hst.le.trans h1)] at e; exact hst.ne (hF.proper.inj e)
      rcases lt_or_ge s T with h2 | h2
      · have := r1 s h2
        rcases le_or_gt t (T+1) with h3 | h3
        · rw [er, (r2 t ⟨h1.le, h3⟩).1] at this; exact lt_irrefl _ this
        · linarith [r3 t h3]
      rcases le_or_gt t (T+1) with h3 | h3
      · rw [(r2 t ⟨h1.le, h3⟩).2, (r2 s ⟨h2, hst.le.trans h3⟩).2] at ei
        have := mul_right_cancel₀ hd (by linarith : (s - T) * (h - Y) = (t - T) * (h - Y))
        linarith
      rcases le_or_gt s (T+1) with h4 | h4
      · have := r3 t h3; rw [← er, (r2 s ⟨h2, h4⟩).1] at this; exact lt_irrefl _ this
      · rw [g3 s h4.le, g3 t h3.le] at er; simp at er; linarith
    intro s t e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact key s t h1 e
    · exact key t s h1 e.symm
  refine ⟨G, T + 1, ⟨hc, hi, ?_, ?_⟩, g1, by linarith, fun t ht => (r2 t ht).1, fun t ht => ?_, fun y hy => ?_, fun s hs t ht hst => ?_, g3⟩
  · refine hF.proper.lo.congr' ?_
    filter_upwards [eventually_le_atBot T] with t ht
    show (F t).re = (G t).re; rw [g1 t ht]
  · have : Tendsto (fun t : ℝ => M + (t - (T + 1))) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (T+1)] with t ht
    show _ = (G t).re; rw [g3 t ht]; simp
  · rw [(r2 t ht).2, uIcc_comm]
    have := mid_uIcc (H := Y) (h := h) (t := t - T) (by linarith [ht.1]) (by linarith [ht.2])
    exact this
  · rw [uIcc_comm] at hy
    obtain ⟨t, ht, e⟩ := uIcc_mid hY hy
    refine ⟨T + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [g2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_left, e]
  · rw [(r2 s hs).2, (r2 t ht).2]
    have : (Y + (t - T) * (h - Y) - (Y + (s - T) * (h - Y))) * (h - Y) = (t - s) * ((h - Y) * (h - Y)) := by ring
    rw [this]; exact mul_pos (sub_pos.2 hst) (mul_self_pos.2 hd)

namespace Fin
variable (X : Fin F Fh T T₁ M Y h)
include X

theorem re_ge {t : ℝ} (ht : T ≤ t) : M ≤ (Fh t).re := by
  rcases le_total t T₁ with h1 | h1
  · exact (X.re t ⟨ht, h1⟩).ge
  · rw [X.late t h1]; simp; linarith

theorem re_gt {t : ℝ} (ht : T₁ < t) : M < (Fh t).re := by rw [X.late t ht.le]; simp; linarith

theorem last : Fh T₁ = (M : ℂ) + (h : ℂ) * Complex.I := by rw [X.late T₁ le_rfl]; simp

theorem triv (e : h = Y) : Fh = F ∧ T₁ = T ∨ ¬ Side1 F T M Y := by
  by_cases hF : Side1 F T M Y
  · left
    have h1 : T₁ = T := by
      by_contra hne
      have := X.dir T ⟨le_rfl, X.le⟩ T₁ ⟨X.le, le_rfl⟩ (lt_of_le_of_ne X.le (Ne.symm hne))
      rw [e, sub_self, mul_zero] at this; exact lt_irrefl _ this
    refine ⟨funext fun t => ?_, h1⟩
    rcases le_total t T with h2 | h2
    · exact X.early t h2
    · rw [X.late t (h1 ▸ h2), hF.right t h2, h1, e]
  · exact Or.inr hF

/-- A range point left of the edge is a point of the old line. -/
theorem mem_old {w : ℂ} (hw : w ∈ range Fh) (hM : w.re < M) : ∃ t < T, F t = w ∧ Fh t = w := by
  obtain ⟨t, rfl⟩ := hw
  have h1 : t < T := by by_contra h2; linarith [X.re_ge (not_lt.1 h2)]
  exact ⟨t, h1, (X.early t h1.le).symm, rfl⟩

theorem mem_edge (hF : Side1 F T M Y) {w : ℂ} (hw : w ∈ range Fh) (hM : w.re = M) : w.im ∈ uIcc Y h := by
  obtain ⟨t, rfl⟩ := hw
  rcases lt_or_ge t T with h1 | h1
  · rw [X.early t h1.le] at hM; exact absurd hM (hF.re t h1).ne
  · refine X.im t ⟨h1, ?_⟩
    by_contra h2; linarith [X.re_gt (not_le.1 h2)]

theorem of_old (hF : Side1 F T M Y) {w : ℂ} (hw : w ∈ range F) (hM : w.re ≤ M) : w ∈ range Fh := by
  obtain ⟨t, rfl⟩ := hw
  refine ⟨t, X.early t ?_⟩
  by_contra h1
  have := hF.re_right (not_le.1 h1).le
  linarith [not_le.1 h1]

/-- **A set above the old line which reaches the end of the new piece is above the new line.** -/
theorem up (hF : Side1 F T M Y) (hle : Y ≤ h) (hU : IsPreconnected U) (hs : ∀ z ∈ U, z.re < M) (hup : U ⊆ upSet F)
    (hq : (M : ℂ) + (h : ℂ) * Complex.I ∈ closure U ∨ h = Y) : U ⊆ upSet Fh := by
  by_cases hY : h = Y
  · rcases X.triv hY with ⟨e, -⟩ | h1
    · rw [e]; exact hup
    · exact absurd hF h1
  have hlt : Y < h := lt_of_le_of_ne hle (Ne.symm hY)
  have hq := hq.resolve_right hY
  -- near the edge the old line is near its end
  have hcT : ContinuousAt (Complex.im ∘ F) T := (Complex.continuous_im.comp hF.proper.cont).continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcT ((h - Y)/2) (by linarith)
  have hFT : (F T).im = Y := by rw [hF.right T le_rfl]; simp
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ t < T, M - ε < (F t).re → (F t).im < (Y + h)/2 := by
    obtain ⟨m, hm⟩ := eventually_atBot.1 (hF.proper.lo.eventually (eventually_lt_atBot (M - 1)))
    have hcomp := isCompact_Icc (a := m) (b := T - δ)
    rcases (Icc m (T - δ)).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun t ht h1 => ?_⟩
      have h2 : m < t := by by_contra h2; have := hm t (not_lt.1 h2); have : (F t).re < M - 1 := this; linarith
      have h3 : T - δ < m := by by_contra h3; exact he.subset (⟨le_rfl, not_lt.1 h3⟩ : m ∈ Icc m (T - δ))
      have h4 := hδ' (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      simp only [Function.comp, Real.dist_eq, hFT, abs_lt] at h4
      linarith [h4.2]
    · obtain ⟨s, hs, hmax⟩ := hcomp.exists_isMaxOn hne (Complex.continuous_re.comp hF.proper.cont).continuousOn
      have hsM := hF.re s (by linarith [hs.2])
      refine ⟨min 1 (M - (F s).re), lt_min one_pos (sub_pos.2 hsM), fun t ht h1 => ?_⟩
      have h2 : m < t := by
        by_contra h2; have h3 : (F t).re < M - 1 := hm t (not_lt.1 h2)
        linarith [min_le_left (1:ℝ) (M - (F s).re)]
      have h3 : T - δ < t := by
        by_contra h3
        have h4 : (F t).re ≤ (F s).re := hmax ⟨h2.le, not_lt.1 h3⟩
        linarith [min_le_right (1:ℝ) (M - (F s).re)]
      have h4 := hδ' (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      simp only [Function.comp, Real.dist_eq, hFT, abs_lt] at h4
      linarith [h4.2]
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff_nhds.1 hq ({z : ℂ | M - ε < z.re} ∩ {z : ℂ | (Y + h)/2 < z.im})
    (((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
      ⟨by simpa using hε, by simp; linarith⟩)
  refine stay_up X.proper hU (fun w hw => ?_) hzU (ray_up X.proper fun t ht => ?_)
  · intro h1
    obtain ⟨t, -, h2, -⟩ := X.mem_old h1 (hs w hw)
    exact (range_notMem_sides hF.proper t).1 (h2 ▸ hup hw)
  · have h1 : t < T := by by_contra h2; have := X.re_ge (not_lt.1 h2); rw [ht] at this; linarith [hs z hzU]
    rw [X.early t h1.le] at ht ⊢
    have h3 : M - ε < z.re := hz.1
    exact (hε' t h1 (by rw [ht]; exact h3)).trans hz.2

end Fin

end IGBlueprint.Lib.N79_1RulWal
