import IGBlueprint.Lib.N14_1FinOvlGph
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N9_4FinCnjA

/-!
# Node 14.1, the overlap: the ends of a filled left curve

`ends`: far out, a left curve with the standard ends has the same points as the axis. `wall_gap`: over a compact interval of levels a
left curve has a positive angle from the right wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {b c z : Curve} {K O : Set Sph} {a θ : ℝ} {n : ℕ}

theorem ang_axis : Ang fun _ => π / 2 :=
  ⟨continuous_const, fun _ => by positivity, fun _ => by linarith [Real.pi_pos]⟩

theorem axis_eq : N14_1FinTst.axis = gph fun _ => π / 2 := by
  refine N17_2Chart.ofFun_congr fun u => ?_
  unfold gfun
  split_ifs
  · congr 2
    have := Complex.exp_pi_div_two_mul_I
    push_cast; rw [this]
  · rfl

theorem axis_trace {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ π) : logPoint ζ ∈ N14_1FinTst.axis.trace ↔ ζ.im = π / 2 := by
  rw [axis_eq, gph_trace ang_axis.cont]
  constructor
  · rintro ((h | h) | ⟨t, h⟩)
    · exact absurd h log_ne.1
    · exact absurd h log_ne.2
    · have h2 := congrArg N9_3Fin.lg h
      simp only at h2
      rw [N9_3Fin.lg_logPoint ⟨(ang_axis.pos t).le, (ang_axis.lt t).le⟩, N9_3Fin.lg_logPoint ⟨h0, h1⟩] at h2
      rw [← h2]
  · intro h
    exact Or.inr ⟨ζ.re, by show logPoint ⟨ζ.re, π / 2⟩ = _; rw [← h]⟩

/-- **Curves with the same beginning have the same points near the start.** -/
theorem same_start (h : c.through K = b.through K) (hK : IsClosed K) (hs : c.Simple) (h0 : c.start ∉ K) :
    ∃ O : Set Sph, IsOpen O ∧ c.start ∈ O ∧ ∀ x ∈ O, x ∈ c.trace → x ∈ b.trace := by
  set T := c.firstTime K with hT
  have hT0 : 0 ≤ T := N2_9.firstTime_nonneg c K
  have hT1 : T ≤ 1 := N2_9.firstTime_le_one c K
  have hTp : 0 < T := by
    refine lt_of_le_of_ne hT0 fun e => ?_
    by_cases hd : Disjoint c.trace K
    · have : T = 1 := N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace c u) hu
      linarith
    · have h1 := N4_6ClosedHit.first_hits hK hd
      rw [← hT, ← e] at h1
      exact h0 h1
  refine ⟨(c.run '' Icc T 1)ᶜ, (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨t, ht, e⟩
    have := hs ⟨hT0.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ e
    linarith [ht.1]
  · rintro x hx ⟨t, ht, rfl⟩
    have h1 : c.run t ∈ (c.through K).trace := by
      rw [N6_3Fin.trace_through]
      refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
      by_contra h2
      exact hx ⟨t, ⟨(not_le.1 h2).le, ht.2⟩, rfl⟩
    rw [h, N6_3Fin.trace_through] at h1
    exact image_mono (Icc_subset_Icc_right (N2_9.firstTime_le_one b K)) h1

/-- The points of a neighbourhood of the origin. -/
theorem nhd_zero (hO : IsOpen O) (h : pt 0 ∈ O) : ∃ M : ℝ, ∀ ζ : ℂ, ζ.re ≤ -M → logPoint ζ ∈ O := by
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (hO.preimage (OnePoint.continuous_coe (X := ℂ))) 0 h
  refine ⟨-Real.log (r / 2), fun ζ hζ => h1 ?_⟩
  rw [neg_neg] at hζ
  rw [mem_ball_zero_iff, Complex.norm_exp]
  calc Real.exp ζ.re ≤ Real.exp (Real.log (r / 2)) := Real.exp_le_exp.2 hζ
    _ = r / 2 := Real.exp_log (by linarith)
    _ < r := by linarith

/-- The points of a neighbourhood of infinity. -/
theorem nhd_pole (hO : IsOpen O) (h : pole ∈ O) : ∃ M : ℝ, ∀ ζ : ℂ, M ≤ ζ.re → logPoint ζ ∈ O := by
  obtain ⟨A, hA, h1⟩ := mem_comap.1 (N9_3Fin.tendsto_pt_pole_norm (hO.mem_nhds h))
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 hA
  refine ⟨Real.log (max R 1), fun ζ hζ => h1 (show ‖Complex.exp ζ‖ ∈ A from hR _ ?_)⟩
  rw [Complex.norm_exp]
  calc R ≤ max R 1 := le_max_left _ _
    _ = Real.exp (Real.log (max R 1)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp ζ.re := Real.exp_le_exp.2 hζ

/-- **Far out a filled left curve is the axis.** -/
theorem ends (hz : Filled a θ n z) : ∃ M : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ π → M ≤ |ζ.re| → (logPoint ζ ∈ z.trace ↔ ζ.im = π / 2) := by
  have hax := gph_mid ang_axis
  rw [← axis_eq] at hax
  have e := hz.ends
  have e1 : z.through (atLevel (-(n + 5 * a))) = N14_1FinTst.axis.through (atLevel (-(n + 5 * a))) := congrArg Prod.fst e
  have e2 : z.rev.through (atLevel (n + 5 * a)) = N14_1FinTst.axis.rev.through (atLevel (n + 5 * a)) := congrArg Prod.snd e
  have n0 : ∀ ℓ, pt 0 ∉ atLevel ℓ := fun ℓ h => h.2 (Or.inl rfl)
  have n1 : ∀ ℓ, pole ∉ atLevel ℓ := fun ℓ h => h.1 (Or.inl rfl)
  have hc := fun ℓ => N14_1.isClosed_atLevel ℓ
  have s1 : z.start = pt 0 := hz.left.chord.1
  have s2 : N14_1FinTst.axis.start = pt 0 := hax.1.1
  have s3 : z.rev.start = pole := (N6_3.start_rev z).trans hz.left.chord.2.1
  have s4 : N14_1FinTst.axis.rev.start = pole := (N6_3.start_rev N14_1FinTst.axis).trans hax.1.2.1
  obtain ⟨O₁, o1, p1, q1⟩ := same_start e1 (hc _) hz.left.simple (by rw [s1]; exact n0 _)
  obtain ⟨O₂, o2, p2, q2⟩ := same_start e1.symm (hc _) hax.2.1 (by rw [s2]; exact n0 _)
  obtain ⟨O₃, o3, p3, q3⟩ := same_start e2 (hc _) (N14_1.simple_rev hz.left.simple) (by rw [s3]; exact n1 _)
  obtain ⟨O₄, o4, p4, q4⟩ := same_start e2.symm (hc _) (N14_1.simple_rev hax.2.1) (by rw [s4]; exact n1 _)
  rw [N14_1.trace_rev_eq, N14_1.trace_rev_eq] at q3 q4
  obtain ⟨M₁, m1⟩ := nhd_zero (o1.inter o2) ⟨s1 ▸ p1, s2 ▸ p2⟩
  obtain ⟨M₂, m2⟩ := nhd_pole (o3.inter o4) ⟨s3 ▸ p3, s4 ▸ p4⟩
  refine ⟨max 0 (max M₁ M₂), fun ζ h0 h1 h2 => ?_⟩
  rw [← axis_trace h0 h1]
  have h3 : M₁ ≤ |ζ.re| := ((le_max_left _ _).trans (le_max_right _ _)).trans h2
  have h4 : M₂ ≤ |ζ.re| := ((le_max_right _ _).trans (le_max_right _ _)).trans h2
  rcases le_total 0 ζ.re with h5 | h5
  · rw [abs_of_nonneg h5] at h4
    have := m2 ζ h4
    exact ⟨q3 _ this.1, q4 _ this.2⟩
  · rw [abs_of_nonpos h5] at h3
    have := m1 ζ (by linarith)
    exact ⟨q1 _ this.1, q2 _ this.2⟩

/-- **The angle from the right wall.** -/
theorem wall_gap (hz : Lft z) (M : ℝ) : ∃ α > 0, ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ α → |ζ.re| ≤ M → logPoint ζ ∉ z.trace := by
  set S : Set (ℝ × ℝ) := (Icc (-M) M ×ˢ Icc 0 1) ∩ (fun x : ℝ × ℝ => logPoint ⟨x.1, x.2⟩) ⁻¹' z.trace with hS
  have hc : Continuous fun x : ℝ × ℝ => logPoint ⟨x.1, x.2⟩ := by
    refine N14_1FinTst.continuous_logPoint.comp ?_
    have h1 : (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) = fun x : ℝ × ℝ => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [h1]
    exact (Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hK : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right ((N37_3.isCompact_trace z).isClosed.preimage hc)
  have off : ∀ ζ : ℂ, ζ.im = 0 → logPoint ζ ∉ z.trace := fun ζ h0 h1 => by
    rcases N9_3Fin.trace_split z h1 with h2 | h2 | h2
    · exact disjoint_left.1 hz.off h2 (N9_3Fin.logPoint_bank (s := .right) h0)
    · rw [hz.chord.1] at h2; exact log_ne.1 h2
    · rw [hz.chord.2.1] at h2; exact log_ne.2 h2
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun ζ h0 h1 h2 h3 => ?_⟩
    have : (ζ.re, ζ.im) ∈ S := ⟨⟨abs_le.1 h2, h0, h1⟩, h3⟩
    rw [h] at this; exact this
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn h continuous_snd.continuousOn
    have hx0 : 0 < x.2 := lt_of_le_of_ne hx.1.2.1 fun e => off ⟨x.1, x.2⟩ e.symm hx.2
    refine ⟨min 1 (x.2 / 2), lt_min one_pos (by linarith), fun ζ h0 h1 h2 h3 => ?_⟩
    have h4 : (ζ.re, ζ.im) ∈ S := ⟨⟨abs_le.1 h2, h0, h1.trans (min_le_left _ _)⟩, h3⟩
    have h5 : x.2 ≤ ζ.im := hm h4
    linarith [h1.trans (min_le_right _ _)]

end IGBlueprint.Lib.N14_1FinOvl
