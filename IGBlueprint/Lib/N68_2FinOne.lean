import IGBlueprint.Lib.N68_2FinDsc
import IGBlueprint.Lib.N31_7FinWind
import InteractingSLE.Foundations.OrientationWinding

/-!
# Node 68.2: one visit

The index of a band is 0 or 1 (`Band`). At a generic point of the frontier all passages have the same colour and the same direction, so the index of the band
jumps by the number of the passages. So there is one passage only (`one_visit`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib

variable {γ : Side → ℝ → ℂ} {τ : Side → ℝ} {u z : ℂ} {D : Set ℂ} {f : Flattening} {s : Side} {R : ℝ}

/-- The index of the band of two paths is 0 or 1. -/
def Band (γ : Side → ℝ → ℂ) : Prop := ∀ z, (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, γ s t ≠ z) → ∀ a : Side → ℝ → ℝ, (∀ s, Lft (γ s) z 0 1 (a s)) →
  a .right 1 - a .right 0 - (a .left 1 - a .left 0) = 0 ∨ a .right 1 - a .right 0 - (a .left 1 - a .left 0) = fullTurn

theorem exists_lft {x : ℝ → ℂ} {v : ℂ} (hx : ContinuousOn x (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, x t ≠ v) : ∃ A, Lft x v 0 1 A := by
  obtain ⟨L, h1, h2⟩ := InteractingSLE.Orientation.exists_lift hx h
  exact ⟨fun t => (L t).im, Complex.continuous_im.comp_continuousOn h1, fun t ht => N31_7Fin.argOf_im (h2 t ht)⟩

/-- Away from the visits the path is far in the chart. -/
theorem far_off {x : ℝ → ℂ} {a b : ℝ} (hz : f.F z = 0) (hx : ContinuousOn x (Icc a b)) {U : Set ℝ} (hU : ∀ t ∈ Icc a b, x t = z → U ∈ 𝓝 t) :
    ∃ r > 0, ∀ t ∈ Icc a b, ‖f.F (x t)‖ < r → t ∈ U := by
  have hK : IsCompact ((fun t => f.F (x t)) '' (Icc a b \ interior U)) :=
    (isCompact_Icc.diff isOpen_interior).image_of_continuousOn (f.F.continuous.comp_continuousOn (hx.mono sdiff_subset))
  have h0 : (0 : ℂ) ∉ (fun t => f.F (x t)) '' (Icc a b \ interior U) := by
    rintro ⟨t, ⟨ht, h1⟩, e⟩
    exact h1 (mem_interior_iff_mem_nhds.2 (hU t ht (f.F.injective (e.trans hz.symm))))
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h0
  refine ⟨r, hr, fun t ht h2 => ?_⟩
  by_contra h3
  exact h1 (mem_ball_zero_iff.2 h2) ⟨t, ⟨ht, fun h => h3 (interior_subset h)⟩, rfl⟩

theorem crs_only {x : ℝ → ℂ} {t : ℝ} (_hz : f.F z = 0) (h : Crs x f t) (ht : x t = z) : ∀ᶠ r in 𝓝 t, x r = z → r = t := by
  obtain ⟨N, hN, hm, -⟩ := h
  filter_upwards [hN] with r hr e
  exact hm.injOn hr (mem_of_mem_nhds hN) (by simp only [e, ht])

/-- The visits are finite in number. -/
theorem visits_finite {x : ℝ → ℂ} {a b : ℝ} (hz : f.F z = 0) (hx : ContinuousOn x (Icc a b)) (h : ∀ t ∈ Icc a b, x t = z → Crs x f t) :
    {t | t ∈ Icc a b ∧ x t = z}.Finite := by
  have h1 : ∀ t ∈ Icc a b, {r | r ∈ Icc a b → x r = z → r = t} ∈ 𝓝[Icc a b] t := fun t ht => by
    by_cases e : x t = z
    · filter_upwards [nhdsWithin_le_nhds (crs_only hz (h t ht e) e)] with r hr _ using hr
    · filter_upwards [(hx t ht).eventually (isOpen_ne.mem_nhds e)] with r hr _ h2 using absurd h2 hr
  obtain ⟨T, -, hT⟩ := isCompact_Icc.elim_nhdsWithin_subcover _ h1
  refine T.finite_toSet.subset fun r hr => ?_
  obtain ⟨t, ht, h2⟩ := mem_iUnion₂.1 (hT hr.1)
  rw [h2 hr.1 hr.2]; exact ht

theorem side_pt (f : Flattening) {r : ℝ} (hr : 0 < r) : ∃ v w, ‖f.F v‖ < r ∧ ‖f.F w‖ < r ∧ 0 < (f.F v).im ∧ (f.F w).im < 0 := by
  refine ⟨f.F.symm ((r / 2 : ℝ) * Complex.I), f.F.symm (-((r / 2 : ℝ) * Complex.I)), ?_, ?_, ?_, ?_⟩ <;> rw [f.F.apply_symm_apply]
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  · rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  · simpa using hr
  · simpa using hr

/-- **One visit.** -/
theorem one_visit (h : Two γ u) (hB : Band γ) (d : Dsc γ u D f s z R) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (e : γ s t = z) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e' : γ s t' = z) : t = t' := by
  have hzR := d.room z (by rw [d.base, norm_zero]; exact d.pos)
  have hfin := visits_finite d.base (h.cont s) fun r hr hr' => (d.runs s r hr hr').2
  set T := hfin.toFinset with hT
  have mT : ∀ r, r ∈ T ↔ r ∈ Icc (0 : ℝ) 1 ∧ γ s r = z := fun r => by rw [hT, hfin.mem_toFinset]; rfl
  have j1 : Jmp (γ s) f 0 1 T.card := jmp_count d.base d.lift _ 1 T rfl (h.cont s) zero_le_one mT fun r hr => by
    obtain ⟨h1, h2⟩ := (mT r).1 hr
    exact ⟨h.ne_end h1 (h2 ▸ hzR.1) (h2 ▸ hzR.2), (d.runs s r h1 h2).2⟩
  have hopp : s.opp ≠ s := by cases s <;> simp [Side.opp]
  have j2 : Jmp (γ s.opp) f 0 1 0 := jmp_zero d.base (h.cont _) zero_le_one fun r hr hr' => hopp (d.runs _ r hr hr').1
  have hpi := Real.pi_pos
  obtain ⟨R₁, r1, k1⟩ := j1 1 one_pos
  obtain ⟨R₂, r2, k2⟩ := j2 1 one_pos
  have hoff : ∀ s', ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, ‖f.F (γ s' t)‖ < r → (f.F (γ s' t)).im = 0 := fun s' =>
    far_off (U := {t | (f.F (γ s' t)).im = 0}) d.base (h.cont s') fun r hr hr' => by
      obtain ⟨N, hN, -, h1⟩ := (d.runs s' r hr hr').2
      exact Filter.mem_of_superset hN h1
  choose ρ hρ hoff using hoff
  obtain ⟨v, w, v1, w1, v2, w2⟩ := side_pt f (lt_min (lt_min r1 r2) (lt_min (hρ .left) (hρ .right)))
  have hne : ∀ p, ‖f.F p‖ < min (min R₁ R₂) (min (ρ .left) (ρ .right)) → (f.F p).im ≠ 0 → ∀ s', ∀ t ∈ Icc (0 : ℝ) 1, γ s' t ≠ p := fun p hp hi s' t ht e => by
    have hp' : ‖f.F p‖ < ρ s' := hp.trans_le ((min_le_right _ _).trans (by cases s'; exacts [min_le_left _ _, min_le_right _ _]))
    exact hi (by rw [← e]; exact hoff s' t ht (by rw [e]; exact hp'))
  choose A hA using fun s' => exists_lft (h.cont s') (hne v v1 v2.ne' s')
  choose B hB' using fun s' => exists_lft (h.cont s') (hne w w1 w2.ne s')
  have q1 := k1 v w (v1.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (w1.trans_le ((min_le_left _ _).trans (min_le_left _ _))) v2 w2 _ _ (hA s) (hB' s)
  have q2 := k2 v w (v1.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (w1.trans_le ((min_le_left _ _).trans (min_le_right _ _))) v2 w2 _ _ (hA _) (hB' _)
  have b1 := hB v (hne v v1 v2.ne') A hA
  have b2 := hB w (hne w w1 w2.ne) B hB'
  have hcard : T.card ≤ 1 := by
    by_contra hc
    have h2 : (2 : ℝ) ≤ T.card := by exact_mod_cast (by omega : 2 ≤ T.card)
    have h3 : 2 * fullTurn ≤ T.card * fullTurn := mul_le_mul_of_nonneg_right h2 (by unfold fullTurn; positivity)
    have h4 : (6 : ℝ) < fullTurn := by unfold fullTurn; linarith [Real.pi_gt_three]
    rw [abs_lt] at q1 q2
    rw [Nat.cast_zero, zero_mul] at q2
    cases s <;> simp only [Side.opp] at q1 q2 <;> rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> linarith [q1.1, q1.2, q2.1, q2.2]
  exact Finset.card_le_one.1 hcard t ((mT t).2 ⟨ht, e⟩) t' ((mT t').2 ⟨ht', e'⟩)

end IGBlueprint.Lib.N68_2Fin
