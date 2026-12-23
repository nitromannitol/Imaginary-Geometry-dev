import IGBlueprint.Lib.N63_6FinSmp
import IGBlueprint.Lib.N63_6FinIncl
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 63.6: the chords to the far corner

`interStep`: the step `InterStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.StrongMarkov (cl cl_mem segment_eq_part)

variable {k r s : ℝ} {φ θ φ' θ' : ℂ → ℂ} {w w' : Word} {a a' : Stage} {f f' g : HField} {V : Set (Word × (Curve × HField))}
  {τ : ℝ≥0} {x : ℝ}

/-- The first parts of the image of a curve are the images of the first parts. -/
theorem run_prefix (c : Curve) {F : SphereMap} (hF : Continuous F) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ t' ∈ Icc (0:ℝ) 1, (c.map F).run '' Icc 0 t = F '' (c.run '' Icc 0 t') := by
  have hc : ContinuousOn c.run (Icc 0 1) := N1_2.continuousOn_run c
  have hG : ContinuousOn (F ∘ c.run) (Icc 0 1) := hF.comp_continuousOn hc
  have e : c.map F = Curve.ofFun (F ∘ c.run) := by
    conv_lhs => rw [← N1_2.ofFun_run (N4_3Rep.hasRep c)]
    exact N47_2Fin.map_ofFun hc hF.continuousOn
  obtain ⟨κ, K⟩ := N62_7Fin.exists_clocked hG
  obtain ⟨t', ht', rfl⟩ := K.surj ht
  refine ⟨t', ht', ?_⟩
  rw [e]
  ext p; constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := K.surj ⟨hy.1, hy.2.trans ht.2⟩
    rcases le_total u t' with h | h
    · exact ⟨_, ⟨u, ⟨hu.1, h⟩, rfl⟩, (K.run u hu).symm⟩
    · have h1 : κ u = κ t' := le_antisymm hy.2 (K.mono ht' hu h)
      exact ⟨_, ⟨t', ⟨ht'.1, le_rfl⟩, rfl⟩, by rw [h1, K.run t' ht']; rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans ht'.2⟩
    exact ⟨κ u, ⟨(K.maps hu1).1, K.mono hu1 ht' hu.2⟩, K.run u hu1⟩

/-- A landing beyond the far corner is a landing in the sense of the restarts. -/
theorem Land.landing (L : Land r w a τ x) (G : Good k V w r a g) : a.landingEnd w .right (w.cum .right |x|) τ := by
  have hx : 0 < x := L.pos.trans L.far
  refine ⟨by rw [L.life]; exact ENNReal.coe_lt_top, L.record, fun h => ?_, by rw [L.place, ofReal_re], ?_⟩
  · rw [L.place, ofReal_re] at h
    exact G.mark x hx h ((path_time L.reg L.life).2 ⟨τ, L.place⟩)
  · have h1 : ∀ᶠ u in 𝓝 τ, r < (a.η u).re := by
      have h2 : Tendsto (fun u => (a.η u).re) (𝓝 τ) (𝓝 x) := by
        have h3 : (a.η τ).re = x := by rw [L.place, ofReal_re]
        rw [← h3]; exact (continuous_re.comp L.reg.cont).tendsto τ
      exact h2.eventually (eventually_gt_nhds L.far)
    obtain ⟨l, u, hlu, h2⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, L.time⟩ ⟨τ+1, lt_add_one _⟩).1 h1
    exact ⟨l, hlu.1, fun q hq h3 => absurd (L.first q hq.2 h3) (not_lt.2 (h2 ⟨hq.1, hq.2.trans hlu.2⟩ : r < (a.η q).re).le)⟩

/-- The first landing beyond the far corner. -/
theorem first_land (hr : 0 < r) (G : Good k V w r a g) {e : ℝ≥0} (h : ∃ u ≤ e, (a.η u).im = 0 ∧ r ≤ (a.η u).re) :
    ∃ τ ≤ e, ∃ x, Land r w a τ x := by
  have hc := G.reg.cont
  let C : Set ℝ≥0 := {u | u ≤ e ∧ (a.η u).im = 0 ∧ r ≤ (a.η u).re}
  have hC : IsClosed C := by
    have h1 : C = Iic e ∩ ({u | (a.η u).im = 0} ∩ {u | r ≤ (a.η u).re}) := rfl
    rw [h1]
    exact isClosed_Iic.inter ((isClosed_eq (continuous_im.comp hc) continuous_const).inter
      (isClosed_le continuous_const (continuous_re.comp hc)))
  have hm : sInf C ∈ C := hC.csInf_mem (by obtain ⟨u, h1, h2⟩ := h; exact ⟨u, h1, h2⟩) (OrderBot.bddBelow _)
  obtain ⟨h1, h2, h3⟩ := hm
  have e1 : a.η (sInf C) = (((a.η (sInf C)).re:ℝ):ℂ) := Complex.ext rfl (by simp [h2])
  refine ⟨sInf C, h1, (a.η (sInf C)).re, hr, G.reg, G.life, ?_, e1, ?_, fun q hq h4 => ?_⟩
  · refine lt_of_le_of_ne zero_le fun h4 => ?_
    rw [← h4, G.reg.gen.1.1] at h3
    simp at h3; linarith
  · refine lt_of_le_of_ne h3 fun h4 => G.far ((path_time G.reg G.life).2 ⟨sInf C, ?_⟩)
    rw [e1, ← h4]
  · by_contra h5
    exact absurd (csInf_le (OrderBot.bddBelow C) (show q ∈ C from ⟨hq.le.trans h1, h4, not_lt.1 h5⟩)) (not_le.2 hq)

/-- **Every point of the first path in the window corresponds to a point of the second path.** -/
theorem corr (hk : 0 < k) (T : Two k r s φ θ φ' θ' w w' a a' f f' V) (G : Good k V w r a (targetField k (-r) f))
    (G' : Good k V w' s a' (targetField k (-s) f')) {e : ℝ≥0} (h : ∀ u ≤ e, tm r (a.η u) ∈ φ '' ball 0 1) :
    ∃ v ∈ ball (0:ℂ) 1, φ v = tm r (a.η e) ∧ ∃ t', φ' v = tm s (a'.η t') := by
  by_cases hL : ∃ u ≤ e, (a.η u).im = 0 ∧ r ≤ (a.η u).re
  · obtain ⟨τ, hτ, x, L⟩ := first_land T.rpos G hL
    obtain ⟨τ', x', L', hS⟩ := T.land L fun u hu => h u (hu.trans hτ)
    obtain ⟨b, R⟩ := G.rest _ _ _ (L.landing G)
    obtain ⟨b', R'⟩ := G'.rest _ _ _ (L'.landing G')
    have P : Pair k r s φ θ φ' θ' w w' a a' f f' V τ τ' x x' := ⟨T, L, L', hS⟩
    obtain ⟨v, hv, -, h1, h2⟩ := P.after hk R R' e
    exact ⟨v, hv, h1, h2⟩
  · push Not at hL
    obtain ⟨t', hS, -⟩ := T.piece hL h
    obtain ⟨v, hv, -, h1, u', -, h2⟩ := hS.fwd e le_rfl
    exact ⟨v, hv, h1.symm, u', h2.symm⟩

theorem interStep (hMk : MarkStep) : InterStep := by
  intro k hk
  obtain ⟨V, hV, hVf, hVu⟩ := hMk k hk
  obtain ⟨U, hU, hUf, hUg⟩ := exists_samples hk hV hVf
  refine ⟨U, hU, hUf, ?_⟩
  rintro ⟨⟨w, r⟩, c, g⟩ hp ⟨⟨w', s⟩, c', g'⟩ hq f f' φ θ φ' θ' S S' hr hs hg hg' hcor hfld hhgt ρ hρ
  obtain ⟨a, rfl, G⟩ := hUg _ hp
  obtain ⟨a', rfl, G'⟩ := hUg _ hq
  simp only at hr hs hg hg' hcor hhgt G G' ⊢
  subst hg hg'
  have T : Two k r s φ θ φ' θ' w w' a a' f f' V :=
    ⟨hr, hs, S, S', G.reg, G'.reg, G.life, G'.life, hcor, hfld, hhgt, hVu, G.mem, G'.mem⟩
  obtain ⟨c, hc, hφ, hφ'⟩ := hcor
  have hcb : ((c:ℝ):ℂ) ∈ ball (0:ℂ) 1 := real_ball ⟨hc.1, hc.2.trans one_pos⟩
  have top : (0:ℝ≥0∞) < ⊤ := ENNReal.zero_lt_top
  have F := G.reg.path_facts (by rw [G.life]; exact top) G.life
  have F' := G'.reg.path_facts (by rw [G'.life]; exact top) G'.life
  have tc : ∀ {q : ℝ}, 0 < q → Continuous (targetMap (-q)) := fun h => N33_1Fin.continuous_targetMap (neg_ne_zero.2 h.ne')
  have ti : ∀ {q : ℝ}, 0 < q → Function.Injective (targetMap (-q)) := fun h => (N33_1FinBd.mob_target (neg_ne_zero.2 h.ne')).bij.injective
  have simp1 : ∀ {q : ℝ} {b : Stage} {v : Word}, 0 < q → b.path.Simple → b.path.start = pt 0 →
      (b.path.map (targetMap (-q))).Simple ∧ (b.path.map (targetMap (-q))).start = pt 0 := fun {q b v} hq h1 h2 =>
    ⟨N62_4.mapped_simple_on_trace h1 (tc hq).continuousOn (ti hq).injOn,
      by rw [(N59_2.map_endpoints (tc hq).continuousOn).1, h2, target_tm (by exact_mod_cast hq.ne)]; simp [tm]⟩
  have X1 := simp1 (v := w) hr F.2.2.2.1 F.1
  have Y1 := simp1 (v := w') hs F'.2.2.2.1 F'.1
  have trY : (a'.path.map (targetMap (-s))).trace = targetMap (-s) '' a'.path.trace :=
    N4_1.trace_map_compact isCompact_univ (subset_univ _) (tc hs).continuousOn
  refine follow_of_sub S.hol.continuousOn S.inj S.zero S'.hol.continuousOn S'.inj S'.zero X1.1 Y1.1 X1.2 Y1.2 hρ.2 ?_
  intro t ht hsub u hu hut
  obtain ⟨t', ht', he⟩ := run_prefix a.path (tc hr) ht
  rw [he] at hsub hut
  have hub := hd_ball hρ.2 hu
  rw [trY]
  -- a point of the first path in the window
  have key : ∀ y ∈ Ico (0:ℝ) 1, y ≤ t' → ∀ z ∈ hd ρ, targetMap (-r) (a.path.run y) = pt (φ z) →
      pt (φ' z) ∈ targetMap (-s) '' a'.path.trace := by
    intro y hy hyt z hz hyz
    obtain ⟨e, -, he1, he2⟩ := N4_6LandingDensity.exists_alive_time_of_run G.reg.gen G.reg.fr.1 G.reg.zero
      (by rw [G.life]; exact top) hy
    have hne : ∀ u, a.η u ≠ r := fun u h => G.far ((path_time G.reg G.life).2 ⟨u, h⟩)
    have hne' : ∀ u, a'.η u ≠ s := fun u h => G'.far ((path_time G'.reg G'.life).2 ⟨u, h⟩)
    have hin : ∀ u ≤ e, tm r (a.η u) ∈ φ '' ball 0 1 := by
      intro u hu
      have h1 := (seg_trace G.reg e).2 ⟨u, hu, rfl⟩
      rw [segment_eq_part G.reg.gen G.life e, he1, N15_1.trace_part _ le_rfl hy.1 hy.2.le] at h1
      obtain ⟨y', hy', h2⟩ := h1
      obtain ⟨z', hz', h3⟩ := hsub ⟨_, ⟨y', ⟨hy'.1, hy'.2.trans hyt⟩, rfl⟩, rfl⟩
      rw [h2, target_tm (hne u)] at h3
      exact ⟨z', hd_ball hρ.2 hz', OnePoint.coe_injective h3⟩
    obtain ⟨v, hv, h1, u', h2⟩ := corr hk.1 T G G' hin
    rw [he2, target_tm (hne e)] at hyz
    have h3 : φ v = φ z := h1.trans (OnePoint.coe_injective hyz)
    rw [← S.inj hv (hd_ball hρ.2 hz) h3, h2, ← target_tm (hne' u')]
    exact ⟨_, (path_time G'.reg G'.life).2 ⟨u', rfl⟩, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyu⟩ := hut
  rcases (hy.2.trans ht'.2).lt_or_eq with h1 | h1
  · exact key y ⟨hy.1, h1⟩ hy.2 u hu hyu
  · rw [h1, show a.path.run 1 = pole from F.2.1] at hyu
    have h2 : φ c = φ u := by
      rw [hφ]; exact OnePoint.coe_injective hyu
    rw [← S.inj hcb hub h2, hφ']
    exact ⟨pole, ⟨1, ⟨zero_le_one, le_rfl⟩, F'.2.1⟩, rfl⟩

end IGBlueprint.Lib.N63_6Fin
