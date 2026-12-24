import IGBlueprint.Lib.N80_5FinMlfGrz
import IGBlueprint.Lib.N80_5FinMlfTxt
import IGBlueprint.Lib.N80_5FinMlfOut
import IGBlueprint.Lib.N80_5FinBnk
import IGBlueprint.Lib.N79_1CmnOutLim
import IGBlueprint.Lib.N27_5BankCross

/-!
# Node 80.5, `MeanLimitF`: the mean outside a cut at the two edges of the strip

* `cut_map`: the strip map of a marked cut.
* `left_bdd`: outside the cut minus the prescription of the ray is bounded near each point of the left edge, also at the two marks.
* `left_near`: near the left edge the strip map is in each neighbourhood of the stub. `right_far`: near the right edge it leaves each compact subset of the region.
* `disk_edge`, `right_lim`, `right_bdd`: at the right edge the mean of the cut and the disk mean have the same values.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped Real ENNReal

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5FinBnk
open IGBlueprint.Lib.N79_2 (strip isOpen_strip neBot_left)
open IGBlueprint.Lib.N79_1PosSta (E map_facts)
open IGBlueprint.Lib.N79_1Cmn (outChart phys)

variable {J : AnnularCut} {e : PlaneRay}

theorem cut_map (hJ : J.marked) : StripMap J.modulus (E J) (points J.window) where
  pos := hJ.2.2.2.1
  dE := (map_facts hJ).1
  inj := (map_facts hJ).2.1
  per _ := N79_2.logMap_periodic _ _ _
  im := (N79_1Cmn.phys_props hJ).2.2

theorem strip_im (y : ℝ) (a : ℂ) (ha : a.im = y) : Tendsto (fun w : ℂ => w.im) (𝓝[strip J.modulus] a) (𝓝 y) := by
  rw [← ha]; exact (continuous_im.tendsto a).mono_left nhdsWithin_le_nhds

theorem lim_bdd {X : Type*} {l : Filter X} {f : X → ℝ} {a : ℝ} (h : Tendsto f l (𝓝 a)) : ∃ C, ∀ᶠ x in l, |f x| ≤ C :=
  ⟨|a| + 1, (h.abs.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩

/-- **The difference is bounded near the stub.** -/
theorem left_bdd {p : PairParameters} (hp : p.good) (hJ : J.marked) (hg : e.geometricTo J.time) (hs : J.stub = e.prefixTo J.time) (c y : ℝ) :
    ∃ C, ∀ᶠ w in 𝓝[strip J.modulus] ((y : ℂ) * I), |cutMean p c J (E J w) - e.extMean (p.seed c) J.time (E J w)| ≤ C := by
  obtain ⟨L, α, S⟩ := stub_data hJ hg hs
  obtain ⟨n, hn⟩ := heights hJ S
  have hnim : ∀ w ∈ strip J.modulus, (J.diskLift w).im + (rM J.outer (J.diskLog w)).im = -(L w).im + (qL e J.time (E J w)).im + n * (2 * π) := fun w hw => by
    have := congrArg Complex.im (hn w hw); simpa [tau] using this
  obtain ⟨C₁, h1⟩ := (N79_1PosSta.mean_spec p hJ).2.2.1
  set a := CircleWord.reciprocal (-e.U J.time) (-(e.U J.time + e.X J.time)) (p.seed c).ρ with ha
  obtain ⟨C₂, h2⟩ := IGBlueprint.Lib.N27_5.abs_harmonic_le a p.q (p.seed c).C
  have t3 := N80_5FinBnk.turns hJ S y
  have t4 : Tendsto (fun w : ℂ => w.im) (𝓝[strip J.modulus] ((y : ℂ) * I)) (𝓝 y) := strip_im y _ (by simp)
  have t6 := (continuous_im.tendsto _).comp (S.lim y)
  have t7 := (continuous_re.tendsto _).comp (S.lim y)
  have t5 := ((((t4.const_mul (-AnnularCut.γ p)).sub (t6.const_mul (AnnularCut.γ p))).add (t3.const_mul (chi p.q))).sub (t7.const_mul c)).add_const (p.r * n + π * chi p.q)
  obtain ⟨C₃, hb⟩ := lim_bdd t5
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin] with w hbw hw
  obtain ⟨-, r1, r2⟩ := read_E hJ hw
  have p1 := N79_1PosSta.read_mean p hJ hw
  have p2 := hnim w hw
  have p3 : Real.log ‖E J w‖ = -(L w).re + (qL e J.time (E J w)).re + J.time := by
    have h1 := congrArg Complex.re (hn w hw)
    have hu : J.diskLog w ≠ 0 := by rw [← (N78_Member.diskLift_spec J hJ).2.1 w hw]; exact exp_ne_zero _
    have h2 : exp (J.diskLift w + rM J.outer (J.diskLog w)) = E J w := by
      rw [exp_add, (N78_Member.diskLift_spec J hJ).2.1 w hw, (diskLogs hJ.1).el _ r1 hu, r2]; field_simp
    have h3 : Real.log ‖E J w‖ = (J.diskLift w + rM J.outer (J.diskLog w)).re := by rw [← h2, norm_exp, Real.log_exp]
    rw [h3, h1]; simp [tau]
  have p4 : J.physicalMean p (E J w) = J.regularMean p w - AnnularCut.γ p * w.im + AnnularCut.γ p * (J.diskLift w).im + chi p.q * J.diskTurn w := by
    linarith [show J.physicalMean p (E J w) - AnnularCut.γ p * (J.diskLift w).im - chi p.q * J.diskTurn w = J.regularMean p w - AnnularCut.γ p * w.im from p1]
  have p5 : twist p J.outer (E J w) = (AnnularCut.γ p - chi p.q) * (rM J.outer (J.diskLog w)).im + chi p.q * (dM J.outer (J.diskLog w)).im := rfl
  have hsr := seed_r hp c
  have p6 : e.extMean (p.seed c) J.time (E J w) = a.harmonic p.q (p.seed c).C (e.jCoord J.time (E J w)) +
        ((chi p.q + AnnularCut.γ p) * (qL e J.time (E J w)).im - chi p.q * (dL e J.time (E J w)).im + c * (qL e J.time (E J w)).re + c * J.time - π * chi p.q) := by
    have h1 : (p.seed c).a = chi p.q + AnnularCut.γ p := by
      show 2 * chi p.q + ((p.seed c).r / fullTurn - chi p.q) = _
      rw [hsr]; unfold AnnularCut.γ; ring
    rw [← h1]; rfl
  have p7 : cutMean p c J (E J w) = J.physicalMean p (E J w) + c * Real.log ‖E J w‖ + twist p J.outer (E J w) := rfl
  have hγ : p.r = AnnularCut.γ p * (2 * π) := by unfold AnnularCut.γ fullTurn; field_simp
  have key : cutMean p c J (E J w) - e.extMean (p.seed c) J.time (E J w) = J.regularMean p w - a.harmonic p.q (p.seed c).C (e.jCoord J.time (E J w)) +
      (-AnnularCut.γ p * w.im - AnnularCut.γ p * (L w).im + chi p.q * (J.diskTurn w + ((dM J.outer (J.diskLog w)).im - (rM J.outer (J.diskLog w)).im) +
      ((dL e J.time (E J w)).im - (qL e J.time (E J w)).im)) - c * (L w).re + (p.r * n + π * chi p.q)) := by
    rw [p7, p4, p5, p6, p3]
    linear_combination -(n : ℝ) * hγ + AnnularCut.γ p * p2
  rw [key]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (h1 w hw) (h2 _))) hbw)

/-- **Near the left edge the strip map is near the stub.** -/
theorem left_near (hJ : J.marked) (he : e.generated) (hs : J.stub = e.prefixTo J.time) {N : Set ℂ} (hN : IsOpen N) (hKN : e.trace J.time ⊆ N) (y : ℝ) :
    ∀ᶠ w in 𝓝[strip J.modulus] ((y : ℂ) * I), E J w ∈ N := by
  obtain ⟨L, α, S⟩ := stub_data hJ (he J.time) hs
  have hKc : IsCompact (e.trace J.time) := N28_1Fin.isCompact_trace he _
  have hDo : IsOpen (e.domain J.time) := (N24_5Ray.atTip_of_generated he J.time).1.1.1.2.1.1
  have hj := (N21_3.differentiableOn_jCoord S.chart).continuousOn
  -- the points far from the stub are read inside a smaller disk
  obtain ⟨R, hR⟩ : ∃ R, ∀ z ∉ closedBall (0 : ℂ) R, ‖e.jCoord J.time z‖ < 1 / 2 := by
    have h1 := (N21_3.tendsto_jCoord S.chart).norm.eventually_lt_const (show ‖(0 : ℂ)‖ < 1 / 2 by simp)
    obtain ⟨R, hR⟩ := (hasBasis_cocompact.eventually_iff.1 h1).imp fun _ h => h
    obtain ⟨r, hr⟩ := hR.1.isBounded.subset_closedBall 0
    exact ⟨r, fun z hz => hR.2 fun h => hz (hr h)⟩
  have hband : IsCompact (closedBall (0 : ℂ) R ∩ e.exterior J.time ∩ Nᶜ) := by
    have h : closedBall (0 : ℂ) R ∩ e.exterior J.time ∩ Nᶜ = closedBall (0 : ℂ) R ∩ (Nᶜ ∩ (e.outside J.time \ e.exterior J.time)ᶜ) := by
      ext z
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, fun h => h.2 h2⟩
      · rintro ⟨h1, h3, h4⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        by_contra h5
        exact h4 ⟨fun h => h3 (hKN h), h5⟩
    rw [h]
    exact (isCompact_closedBall 0 R).inter_right (hN.isClosed_compl.inter (open_rest hKc.isClosed hDo).isClosed_compl)
  obtain ⟨ρ, hρ, hρ1⟩ : ∃ ρ < 1, ∀ z ∈ closedBall (0 : ℂ) R ∩ e.exterior J.time ∩ Nᶜ, ‖e.jCoord J.time z‖ ≤ ρ := by
    rcases (closedBall (0 : ℂ) R ∩ e.exterior J.time ∩ Nᶜ).eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, by rw [h]; simp⟩
    · obtain ⟨z, hz, hmax⟩ := hband.exists_isMaxOn h (hj.norm.mono fun z hz => hz.1.2)
      exact ⟨_, mem_ball_zero_iff.1 (N21_3.jCoord_mem S.chart hz.1.2).1, fun x hx => hmax hx⟩
  have h1 : Tendsto (fun w => ‖e.jCoord J.time (E J w)‖) (𝓝[strip J.modulus] ((y : ℂ) * I)) (𝓝 1) := by
    have := ((continuous_exp.tendsto _).comp (S.lim y)).norm
    rw [norm_exp_ofReal_mul_I] at this
    exact this.congr' (eventually_nhdsWithin_of_forall fun w hw => congrArg norm (S.eL w hw))
  filter_upwards [h1.eventually_const_lt (max_lt hρ (by norm_num : (1 / 2 : ℝ) < 1)), self_mem_nhdsWithin] with w h2 hw
  by_contra h3
  by_cases h4 : E J w ∈ closedBall (0 : ℂ) R
  · exact absurd (hρ1 _ ⟨⟨h4, S.ext w hw⟩, h3⟩) (not_le.2 ((le_max_left _ _).trans_lt h2))
  · exact absurd (hR _ h4) (not_lt.2 ((le_max_right _ _).trans h2.le))

/-- **Near the right edge the strip map leaves the compact subsets of the region.** -/
theorem right_far (hJ : J.marked) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ pt ⁻¹' J.outer.region) (y : ℝ) :
    ∀ᶠ w in 𝓝[strip J.modulus] ((J.modulus : ℂ) + y * I), E J w ∉ C := by
  obtain ⟨-, -, -, -, a5, a6⟩ := N80_5FinFix.chart_facts hJ.1
  have h1 : Tendsto (fun w => ‖J.diskLog w‖) (𝓝[strip J.modulus] ((J.modulus : ℂ) + y * I)) (𝓝 1) := by
    have := (N79_1Cmn.Out.diskLog_edge hJ y).norm
    rwa [N79_1Cmn.Out.norm_cis] at this
  obtain ⟨ρ, hρ, hρ1⟩ : ∃ ρ < 1, ∀ z ∈ C, ‖outChart J.outer z‖ ≤ ρ := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, by rw [h]; simp⟩
    · obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn h (a6.continuousOn.norm.mono hCU)
      exact ⟨_, mem_ball_zero_iff.1 (a5 z (hCU hz)).1, fun x hx => hmax hx⟩
  filter_upwards [h1.eventually_const_lt hρ] with w h2 h3
  exact absurd (hρ1 _ h3) (not_le.2 h2)

end IGBlueprint.Lib.N80_5FinMlf
