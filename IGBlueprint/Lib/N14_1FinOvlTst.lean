import IGBlueprint.Lib.N14_1FinOvlPar
import IGBlueprint.Lib.N14_1FinTrnCov
import IGBlueprint.Lib.N10_9FinDet
import IGBlueprint.Lib.N10_9FinWn
import IGBlueprint.Lib.N77_3FinFirstBar

/-!
# Node 14.1, the overlap: the curves close to a graph pass the right test

`tst`: if `p = θ` at the levels of the two windows, all chords close to the graph of `p` pass the right test at both ends.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {p : ℝ → ℝ}

/-- The time of a level. -/
def tm (s : ℝ) : unitInterval :=
  ⟨Real.exp s / (1 + Real.exp s), by have := Real.exp_pos s; positivity, by
    have := Real.exp_pos s; exact (div_le_one (by linarith)).2 (by linarith)⟩

theorem tm_mem (s : ℝ) : 0 < (tm s : ℝ) ∧ (tm s : ℝ) < 1 := by
  have := Real.exp_pos s
  exact ⟨by show 0 < Real.exp s / (1 + Real.exp s); positivity, (div_lt_one (by linarith)).2 (by linarith)⟩

theorem lv_tm (s : ℝ) : lv (tm s) = s := by
  have h := Real.exp_pos s
  have h1 : (1 : ℝ) - Real.exp s / (1 + Real.exp s) = 1 / (1 + Real.exp s) := by field_simp; ring
  show Real.log (Real.exp s / (1 + Real.exp s) / (1 - Real.exp s / (1 + Real.exp s))) = s
  rw [h1, div_div_div_cancel_right₀ (by linarith : (1 + Real.exp s) ≠ 0), div_one, Real.log_exp]

/-- **The graph as a raw curve.** -/
theorem par_gph (hp : Continuous p) : Par (graw hp) tm p where
  cont := by
    refine Continuous.subtype_mk ?_ _
    exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun s => by have := Real.exp_pos s; linarith
  mono := fun s t h => by
    show Real.exp s / (1 + Real.exp s) < Real.exp t / (1 + Real.exp t)
    have h1 := Real.exp_pos s
    have h2 := Real.exp_pos t
    have h3 := Real.exp_lt_exp.2 h
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  all := fun x => by
    rcases gfun_cases x.2 with h | h | ⟨h1, h2⟩
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr ⟨lv x, Subtype.ext (lv_inj (tm_mem _).1 (tm_mem _).2 h1 h2 (lv_tm _))⟩)
  pts := fun s => by
    show gfun p (tm s) = _
    rw [gfun_log (tm_mem s).1 (tm_mem s).2, lv_tm]
  zero := gfun_zero
  one := gfun_one

/-- The moved graph. -/
theorem par_move (hp : Continuous p) (h : ℝ) : ∃ G : RawCurve, moveHeight h (gph p) = Curve.ofRaw G ∧
    Par G (fun s => tm (s + h)) (fun s => p (s + h)) := by
  have P := par_gph hp
  have hd : Continuous (dilation (Real.exp (-h))) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  refine ⟨N17_2Chart.comp (dilation (Real.exp (-h))) (graw hp) hd.continuousOn fun _ => mem_univ _, ?_, ?_⟩
  · show (gph p).map _ = _
    rw [gph_eq hp]
    exact N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hd.continuousOn
  · refine ⟨P.cont.comp (continuous_id.add continuous_const), fun s t h1 => P.mono (by linarith), fun x => ?_, fun s => ?_, ?_, ?_⟩
    · rcases P.all x with h1 | h1 | ⟨s, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨s - h, by show tm (s - h + h) = x; rw [sub_add_cancel]; exact h1⟩)
    · show dilation (Real.exp (-h)) (graw hp (tm (s + h))) = _
      rw [P.pts, N10_9Fin.dil_log]
      congr 1
      apply Complex.ext <;> simp
    · show dilation (Real.exp (-h)) (graw hp 0) = _
      rw [P.zero]; exact congrArg pt (mul_zero _)
    · show dilation (Real.exp (-h)) (graw hp 1) = _
      rw [P.one]; rfl

/-- One window. -/
theorem win_near {a θ ρ : ℝ} {n : ℕ} (hp : Ang p) (ha : 0 < a) (hρ : 0 < ρ) (ht : ∀ t, n - 9 * a / 4 ≤ |t| → p t = θ) (e : End) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Curve, halfChord y → (gph p).fd y < ε →
      Win (2 * a) ρ (lev n e) (N14_1FinTst.radial a θ) y := by
  set h := lev n e with hh
  have habs : |h| = n := by
    rw [hh]; unfold lev
    cases e <;> simp [End.sign]
  have hd : Continuous (dilation (Real.exp (-h))) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  obtain ⟨G, eG, PG⟩ := par_move hp.cont h
  obtain ⟨ε₁, h1, H1⟩ := par_arc PG ha (θ := θ) (fun s hs => ht _ (by
    have h2 := abs_sub_abs_le_abs_sub h (-s)
    rw [abs_neg, sub_neg_eq_add, habs, add_comm h s] at h2
    linarith)) hρ
  obtain ⟨δ₁, d1, D1⟩ := N77_3Fin.Sup.map_near (f := dilation (Real.exp (-h))) hd.continuousOn (a := gph p) (gph_mid hp).1.2.2 h1
  have hA : 0 < 2 * a / 32 := by linarith
  obtain ⟨ε₂, h2, H2⟩ := par_noReturn (par_gph hp.cont) (h + 29 * (2 * a) / 32) hA
  obtain ⟨ε₃, h3, H3⟩ := par_noReturn (par_gph hp.cont) (h - 29 * (2 * a) / 32) hA
  refine ⟨min δ₁ (min ε₂ ε₃), lt_min d1 (lt_min h2 h3), fun y hy hfd => ⟨?_, ?_, ?_⟩⟩
  · refine H1 _ ⟨?_, ?_, ?_⟩ ?_
    · show (y.map _).start = _
      rw [N6_4Fin.start_map_on hy.2.2 hd.continuousOn, hy.1]; exact congrArg pt (mul_zero _)
    · show (y.map _).finish = _
      rw [N6_4Fin.finish_map_on hy.2.2 hd.continuousOn, hy.2.1]; rfl
    · show (y.map _).trace ⊆ _
      rw [N6_4Fin.trace_map_on N6_4Fin.cpt_half hy.2.2 hd.continuousOn]
      rintro _ ⟨q, hq, rfl⟩
      exact N10_9Fin.dl_half (hy.2.2 hq)
    · rw [← eG]
      exact D1 y hy.2.2 (hfd.trans_le (min_le_left _ _))
  · exact H2 y (by rw [← gph_eq hp.cont]; exact hfd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · exact H3 y (by rw [← gph_eq hp.cont]; exact hfd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

/-- **The right test.** -/
theorem tst : Tst := by
  intro a θ ρ n p ha hρ hp ht
  obtain ⟨ε₁, h1, H1⟩ := win_near hp ha hρ ht .top
  obtain ⟨ε₂, h2, H2⟩ := win_near hp ha hρ ht .bottom
  refine ⟨min ε₁ ε₂, lt_min h1 h2, fun y hy hfd e => ?_⟩
  cases e
  · exact H2 y hy (hfd.trans_le (min_le_right _ _))
  · exact H1 y hy (hfd.trans_le (min_le_left _ _))

end IGBlueprint.Lib.N14_1FinOvl
