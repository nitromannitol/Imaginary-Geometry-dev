import IGBlueprint.Lib.PrintedP4K5Germ
import IGBlueprint.Lib.N29_11OneSwitch
import IGBlueprint.Lib.N29_11FinSide
import IGBlueprint.Lib.N29_11LiftRules
import IGBlueprint.Lib.N28_2P7Real

/-!
A passage along a boundary line, seen in logarithmic coordinates from its start, and another passage
which obeys the interaction rule with it at every common point: each crosses the other at most once.
No probability here.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_11
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin

/-- A proper line in logarithmic coordinates from `x` which follows the passage `B`: every time of
`B` is a parameter of the line, and the line has no other points inside the strip. -/
structure LogLineOf (B : Passage) (x : ℝ) (f : ℝ → ℂ) (β : ℝ → ℝ) : Prop where
  proper : ProperLine f
  times : B.I = Ioo 0 1
  inj : InjOn B.pos (Ioo 0 1)
  mono : StrictMonoOn β (Ioo 0 1)
  cont : ContinuousOn β (Ioo 0 1)
  pos : ∀ u ∈ Ioo (0 : ℝ) 1, B.pos u = Complex.exp (f (β u)) + x
  im : ∀ u ∈ Ioo (0 : ℝ) 1, (f (β u)).im ∈ Icc 0 π
  strip : ∀ σ, (f σ).im ∈ Ioo 0 π → ∃ u ∈ Ioo (0 : ℝ) 1, β u = σ

/-! ### The logarithm on the closed upper half-plane -/

private theorem continuousOn_log_upper :
    ContinuousOn Complex.log ({z : ℂ | 0 ≤ z.im} ∩ {0}ᶜ) := by
  rintro z ⟨hz, hz0 : z ≠ 0⟩
  by_cases h : z ∈ Complex.slitPlane
  · exact (continuousAt_clog h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at h
    have hre : z.re < 0 := by
      rcases h.1.lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (Complex.ext h1 h.2) hz0
    exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre h.2).mono inter_subset_left

private theorem log_im_upper {z : ℂ} (hz : 0 ≤ z.im) : (Complex.log z).im ∈ Icc 0 π := by
  rw [Complex.log_im]
  exact ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩

private theorem exp_eq_of_strip {a b : ℂ} (ha : a.im ∈ Ioo 0 π) (hb : b.im ∈ Icc 0 π)
    (h : Complex.exp a = Complex.exp b) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : a.im = b.im + n * (2 * π) := by
    rw [hn]
    simp
  have hπ := Real.pi_pos
  have h2 : (n : ℝ) < 1 := by
    by_contra hc
    have : 2 * π ≤ n * (2 * π) := le_mul_of_one_le_left (by positivity) (not_lt.1 hc)
    linarith [ha.2, hb.1]
  have h3 : (-1 : ℝ) < n := by
    by_contra hc
    have : (n : ℝ) * (2 * π) ≤ -1 * (2 * π) :=
      mul_le_mul_of_nonneg_right (not_lt.1 hc) (by positivity)
    linarith [ha.1, hb.2]
  have h4 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast h2
    have a2 : -1 < n := by exact_mod_cast h3
    omega
  rw [hn, h4]
  simp

/-! ### The line -/

/-- A simple boundary line, with its end on the real line or at infinity, is a proper line in
logarithmic coordinates from its start. -/
theorem logLine_of_path {B : Passage} {x : ℝ} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {ρ : ℝ → ℝ≥0}
    (h : N28_2P7.Path B x Γ ζ ρ) (hinj : InjOn Γ {t | (t : ℝ≥0∞) ≤ ζ}) :
    ∃ f β, LogLineOf B x f β := by
  have R := h.ride
  have hρ0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ρ u := fun u hu =>
    R.zero ▸ R.mono ⟨le_rfl, one_pos⟩ (Ioo_subset_Ico_self hu) hu.1
  have hζ0 : (0 : ℝ≥0∞) < ζ := by
    have := R.lt 0 ⟨le_rfl, one_pos⟩
    rwa [R.zero] at this
  set L := ζ.toNNReal with hL
  have hLζ : ζ ≠ ⊤ → (L : ℝ≥0∞) = ζ := fun h1 => ENNReal.coe_toNNReal h1
  -- the clock stopped at the end of the line
  set c : ℝ → ℝ≥0 := fun t => if ζ = ⊤ then t.toNNReal else min t.toNNReal L with hc
  set xtra : ℝ → ℝ := fun t => if ζ = ⊤ then 0 else max (t - L) 0 with hxtra
  set ε : ℝ := if (Γ L - x).re < 0 then 1 else -1 with hε
  set g : ℝ → ℂ := fun t => Complex.log (Γ (c t) - x) + xtra t * (1 + ε * Complex.I) with hg
  set f : ℝ → ℂ := fun σ => g (Real.exp σ) with hf
  have hcζ : ∀ t, (c t : ℝ≥0∞) ≤ ζ := by
    intro t
    by_cases h1 : ζ = ⊤
    · rw [h1]; exact le_top
    · simp only [hc, if_neg h1]
      exact (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans (hLζ h1).le
  have hcpos : ∀ t, 0 < t → 0 < c t := by
    intro t ht
    have h0 : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
    by_cases h1 : ζ = ⊤
    · simpa only [hc, if_pos h1] using h0
    · have : 0 < L := ENNReal.toNNReal_pos hζ0.ne' h1
      simpa only [hc, if_neg h1] using lt_min h0 this
  have hne : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ ζ → Γ t - x ≠ 0 := by
    intro t ht htζ h0
    rw [sub_eq_zero, ← h.start] at h0
    exact ht.ne' (hinj htζ (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ ζ from zero_le) h0)
  have hup : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → 0 ≤ (Γ t - x).im := fun t ht => by
    simpa using h.up t ht
  have hccont : Continuous c := by
    by_cases h1 : ζ = ⊤
    · simp only [hc, if_pos h1]; exact continuous_real_toNNReal
    · simp only [hc, if_neg h1]; exact continuous_real_toNNReal.min continuous_const
  have hocont : Continuous xtra := by
    by_cases h1 : ζ = ⊤
    · simp only [hxtra, if_pos h1]; exact continuous_const
    · simp only [hxtra, if_neg h1]; fun_prop
  have hgcont : ContinuousOn g (Ioi 0) := by
    refine ContinuousOn.add ?_ (Continuous.continuousOn (by fun_prop))
    refine continuousOn_log_upper.comp ?_ fun t ht =>
      ⟨hup _ (hcζ t), hne _ (hcpos t ht) (hcζ t)⟩
    exact (h.reg.1.comp hccont.continuousOn fun t _ => hcζ t).sub continuousOn_const
  -- the part of the line before its end, and the added part
  have hbefore : ∀ t : ℝ, 0 < t → (ζ = ⊤ ∨ t ≤ L) →
      c t = t.toNNReal ∧ xtra t = 0 := by
    intro t ht h1
    by_cases h2 : ζ = ⊤
    · exact ⟨by simp only [hc, if_pos h2], by simp only [hxtra, if_pos h2]⟩
    · have h3 := h1.resolve_left h2
      refine ⟨?_, ?_⟩
      · simp only [hc, if_neg h2]
        exact min_eq_left (Real.toNNReal_le_iff_le_coe.2 h3)
      · simp only [hxtra, if_neg h2]
        exact max_eq_right (by linarith)
  have hafter : ∀ t : ℝ, ¬ (ζ = ⊤ ∨ t ≤ L) →
      ζ ≠ ⊤ ∧ c t = L ∧ xtra t = t - L ∧ 0 < t - L := by
    intro t h1
    rw [not_or, not_le] at h1
    have h3 : (L : ℝ) < t := h1.2
    refine ⟨h1.1, ?_, ?_, by linarith⟩
    · simp only [hc, if_neg h1.1]
      refine min_eq_right ?_
      have := Real.toNNReal_le_toNNReal h3.le
      rwa [Real.toNNReal_coe] at this
    · simp only [hxtra, if_neg h1.1]
      exact max_eq_left (by linarith)
  have himlog : ∀ t : ℝ, (Complex.log (Γ (c t) - x)).im ∈ Icc 0 π := fun t =>
    log_im_upper (hup _ (hcζ t))
  have hend : ζ ≠ ⊤ → ((Γ L - x).re < 0 → (Complex.log (Γ L - x)).im = π) ∧
      (¬ (Γ L - x).re < 0 → (Complex.log (Γ L - x)).im = 0) := by
    intro h1
    have h2 : (Γ L - x).im = 0 := by simpa using h.fin h1
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · rw [Complex.log_im]; exact Complex.arg_eq_pi_iff.2 ⟨h3, h2⟩
    · rw [Complex.log_im]; exact Complex.arg_eq_zero_iff.2 ⟨not_lt.1 h3, h2⟩
  have hout : ∀ t : ℝ, ¬ (ζ = ⊤ ∨ t ≤ L) → (g t).im ∉ Icc 0 π := by
    intro t h1 h2
    obtain ⟨h3, h4, h5, h6⟩ := hafter t h1
    have h7 : (g t).im = (Complex.log (Γ L - x)).im + (t - L) * ε := by
      simp [hg, h4, h5]
    rw [h7] at h2
    by_cases h8 : (Γ L - x).re < 0
    · rw [(hend h3).1 h8, hε, if_pos h8] at h2
      linarith [h2.2]
    · rw [(hend h3).2 h8, hε, if_neg h8] at h2
      linarith [h2.1]
  have hval : ∀ t : ℝ, 0 < t → (ζ = ⊤ ∨ t ≤ L) → g t = Complex.log (Γ t.toNNReal - x) := by
    intro t ht h1
    obtain ⟨h2, h3⟩ := hbefore t ht h1
    simp [hg, h2, h3]
  have hle : ∀ t : ℝ, (ζ = ⊤ ∨ t ≤ L) → (t.toNNReal : ℝ≥0∞) ≤ ζ := by
    intro t h1
    rcases eq_or_ne ζ ⊤ with h2 | h2
    · rw [h2]; exact le_top
    · rw [← hLζ h2]
      exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (h1.resolve_left h2))
  have hginj : InjOn g (Ioi 0) := by
    intro s (hs : 0 < s) t (ht : 0 < t) hst
    by_cases h1 : ζ = ⊤ ∨ s ≤ L <;> by_cases h2 : ζ = ⊤ ∨ t ≤ L
    · rw [hval s hs h1, hval t ht h2] at hst
      have a := hne _ (Real.toNNReal_pos.2 hs) (hle s h1)
      have b := hne _ (Real.toNNReal_pos.2 ht) (hle t h2)
      have h3 := congrArg Complex.exp hst
      rw [Complex.exp_log a, Complex.exp_log b] at h3
      have h4 := hinj (hle s h1) (hle t h2) (sub_left_injective h3)
      have h5 := congrArg NNReal.toReal h4
      rwa [Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ ht.le] at h5
    · refine absurd ?_ (hout t h2)
      rw [← hst, hval s hs h1]
      exact log_im_upper (hup _ (hle s h1))
    · refine absurd ?_ (hout s h1)
      rw [hst, hval t ht h2]
      exact log_im_upper (hup _ (hle t h2))
    · obtain ⟨-, a1, a2, -⟩ := hafter s h1
      obtain ⟨-, b1, b2, -⟩ := hafter t h2
      have h3 := congrArg Complex.re hst
      simp [hg, a1, a2, b1, b2] at h3
      linarith
  have hfcont : Continuous f :=
    hgcont.comp_continuous Real.continuous_exp fun σ => Real.exp_pos σ
  have hfinj : Function.Injective f := fun a b hab =>
    Real.exp_injective (hginj (Real.exp_pos a) (Real.exp_pos b) hab)
  have hlo : Tendsto (Complex.re ∘ f) atBot atBot := by
    have h1 : Tendsto (fun σ => ‖Γ (Real.exp σ).toNNReal - x‖) atBot (𝓝[>] 0) := by
      have h2 : ∀ᶠ σ in atBot, ζ = ⊤ ∨ Real.exp σ ≤ L := by
        rcases eq_or_ne ζ ⊤ with h3 | h3
        · exact Eventually.of_forall fun _ => Or.inl h3
        · have : 0 < (L : ℝ) := by exact_mod_cast ENNReal.toNNReal_pos hζ0.ne' h3
          exact (Real.tendsto_exp_atBot.eventually (eventually_le_nhds this)).mono
            fun _ h => Or.inr h
      refine tendsto_nhdsWithin_iff.2 ⟨?_, h2.mono fun σ h3 => ?_⟩
      · have h4 : Tendsto (fun σ => (Real.exp σ).toNNReal) atBot
            (𝓝[{t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, h2.mono fun σ h => hle _ h⟩
          have := (continuous_real_toNNReal.tendsto 0).comp Real.tendsto_exp_atBot
          rwa [Real.toNNReal_zero] at this
        have h5 := (h.reg.1 0 (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ ζ from zero_le)).tendsto.comp h4
        have h6 := (h5.sub_const (x : ℂ)).norm
        rw [h.start, sub_self, norm_zero] at h6
        exact h6
      · exact norm_pos_iff.2 (hne _ (Real.toNNReal_pos.2 (Real.exp_pos σ)) (hle _ h3))
    have h7 := Real.tendsto_log_nhdsGT_zero.comp h1
    refine h7.congr' ?_
    have h8 : ∀ᶠ σ in atBot, ζ = ⊤ ∨ Real.exp σ ≤ L := by
      rcases eq_or_ne ζ ⊤ with h3 | h3
      · exact Eventually.of_forall fun _ => Or.inl h3
      · have : 0 < (L : ℝ) := by exact_mod_cast ENNReal.toNNReal_pos hζ0.ne' h3
        exact (Real.tendsto_exp_atBot.eventually (eventually_le_nhds this)).mono
          fun _ h => Or.inr h
    filter_upwards [h8] with σ h9
    simp only [Function.comp_apply, hf, hval _ (Real.exp_pos σ) h9, Complex.log_re]
  have hhi : Tendsto (Complex.re ∘ f) atTop atTop := by
    rcases eq_or_ne ζ ⊤ with h1 | h1
    · have h2 : Tendsto Γ atTop (cocompact ℂ) := by
        have h3 : Tendsto Γ atTop (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 OnePoint.infty)) :=
          tendsto_comap_iff.2 (h.reg.2 h1)
        rwa [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact] at h3
      have h4 : Tendsto (fun σ => ‖Γ (Real.exp σ).toNNReal - x‖) atTop atTop := by
        have h5 := tendsto_norm_cocompact_atTop.comp
          (h2.comp (tendsto_real_toNNReal_atTop.comp Real.tendsto_exp_atTop))
        refine tendsto_atTop_mono (fun σ => ?_) (tendsto_atTop_add_const_right _ (-‖(x : ℂ)‖) h5)
        have h6 := norm_sub_norm_le (Γ (Real.exp σ).toNNReal) (x : ℂ)
        simpa [sub_eq_add_neg] using h6
      refine (Real.tendsto_log_atTop.comp h4).congr fun σ => ?_
      simp only [Function.comp_apply, hf, hval _ (Real.exp_pos σ) (Or.inl h1), Complex.log_re]
    · have h2 : ∀ᶠ σ in atTop, (L : ℝ) < Real.exp σ :=
        Real.tendsto_exp_atTop.eventually (eventually_gt_atTop _)
      have h3 : Tendsto (fun σ => (Complex.log (Γ L - x)).re + (Real.exp σ - L)) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ Real.tendsto_exp_atTop)
      refine h3.congr' (h2.mono fun σ h4 => ?_)
      have h5 : ¬ (ζ = ⊤ ∨ Real.exp σ ≤ L) := not_or.2 ⟨h1, not_le.2 h4⟩
      obtain ⟨-, a1, a2, -⟩ := hafter _ h5
      have h6 : f σ = Complex.log (Γ L - x) + ((Real.exp σ - L : ℝ) : ℂ) * (1 + ε * Complex.I) := by
        simp only [hf, hg, a1, a2]
      rw [Function.comp_apply, h6]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  -- the times of the passage
  set β : ℝ → ℝ := fun u => Real.log (ρ u) with hβ
  have hβexp : ∀ u ∈ Ioo (0 : ℝ) 1, Real.exp (β u) = ρ u := fun u hu =>
    Real.exp_log (by exact_mod_cast hρ0 u hu)
  have hbu : ∀ u ∈ Ioo (0 : ℝ) 1, ζ = ⊤ ∨ Real.exp (β u) ≤ L := by
    intro u hu
    rcases eq_or_ne ζ ⊤ with h1 | h1
    · exact Or.inl h1
    · have h2 := R.lt u (Ioo_subset_Ico_self hu)
      rw [← hLζ h1, ENNReal.coe_lt_coe] at h2
      exact Or.inr (by rw [hβexp u hu]; exact_mod_cast h2.le)
  have hfβ : ∀ u ∈ Ioo (0 : ℝ) 1, f (β u) = Complex.log (Γ (ρ u) - x) := by
    intro u hu
    simp only [hf, hval _ (Real.exp_pos _) (hbu u hu), hβexp u hu, Real.toNNReal_coe]
  have hBpos : ∀ u ∈ Ioo (0 : ℝ) 1, B.pos u = Complex.exp (f (β u)) + x := by
    intro u hu
    have h1 := R.lt u (Ioo_subset_Ico_self hu)
    rw [hfβ u hu, Complex.exp_log (hne _ (hρ0 u hu) h1.le), sub_add_cancel]
    exact R.pos u (Ioo_subset_Ico_self hu)
  refine ⟨f, β, ⟨hfcont, hfinj, hlo, hhi⟩, R.I, ?_, ?_, ?_, hBpos, ?_, ?_⟩
  · intro u hu v hv huv
    have a := Ioo_subset_Ico_self hu
    have b := Ioo_subset_Ico_self hv
    rw [R.pos u a, R.pos v b] at huv
    exact R.mono.injOn a b (R.inj (R.lt u a) (R.lt v b) huv)
  · intro u hu v hv huv
    refine Real.log_lt_log (by exact_mod_cast hρ0 u hu) ?_
    exact_mod_cast R.mono (Ioo_subset_Ico_self hu) (Ioo_subset_Ico_self hv) huv
  · refine ContinuousOn.log ?_ fun u hu => by exact_mod_cast (hρ0 u hu).ne'
    exact NNReal.continuous_coe.comp_continuousOn (R.cont.mono Ioo_subset_Ico_self)
  · intro u hu
    rw [hfβ u hu]
    exact log_im_upper (hup _ (R.lt u (Ioo_subset_Ico_self hu)).le)
  · intro σ hσ
    have h1 : ζ = ⊤ ∨ Real.exp σ ≤ L := by
      by_contra h2
      exact hout _ h2 (Ioo_subset_Icc_self hσ)
    have h2 : ((Real.exp σ).toNNReal : ℝ≥0∞) < ζ := by
      rcases eq_or_ne ζ ⊤ with h3 | h3
      · rw [h3]; exact ENNReal.coe_lt_top
      refine (hle _ h1).lt_of_ne fun h4 => ?_
      have h5 : (Real.exp σ).toNNReal = L := ENNReal.coe_injective (h4.trans (hLζ h3).symm)
      have h6 : f σ = Complex.log (Γ L - x) := by
        simp only [hf, hval _ (Real.exp_pos σ) h1, h5]
      rw [h6] at hσ
      by_cases h7 : (Γ L - x).re < 0
      · rw [(hend h3).1 h7] at hσ
        exact lt_irrefl _ hσ.2
      · rw [(hend h3).2 h7] at hσ
        exact lt_irrefl _ hσ.1
    obtain ⟨u, hu, hρu⟩ := R.surj _ h2
    have hu0 : 0 < u := by
      refine lt_of_le_of_ne hu.1 fun h3 => ?_
      rw [← h3, R.zero] at hρu
      exact (Real.toNNReal_pos.2 (Real.exp_pos σ)).ne hρu
    refine ⟨u, ⟨hu0, hu.2⟩, ?_⟩
    simp only [hβ, hρu, Real.coe_toNNReal _ (Real.exp_pos σ).le, Real.log_exp]

/-! ### The rule against the line -/

/-- The rule of the passage along the line with another passage, at one common point. -/
def OutRule (k : ℝ) (B A : Passage) (u s : ℝ) : Prop :=
  (B.sameIn A u s → B.matchedOut A k u s) ∧ (¬ B.sameIn A u s → B.rule A k u s)

section

variable {A B : Passage} {x k : ℝ} {f q : ℝ → ℂ} {β h : ℝ → ℝ}

/-- The data of a path: the passage `A`, read in logarithmic coordinates from `x` on a stretch of
its times. -/
structure LogPathOf (A : Passage) (x : ℝ) (q : ℝ → ℂ) (h : ℝ → ℝ) : Prop where
  path : IsPath A
  cont : Continuous q
  mono : StrictMono h
  hcont : Continuous h
  mem : ∀ r, h r ∈ A.I
  pos : ∀ r, A.pos (h r) = Complex.exp (q r) + x
  im : ∀ r, (q r).im ∈ Ioo 0 π

private theorem germ_line (hB : LogLineOf B x f β) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Germ B.pos (prj x f) u (β u) := by
  obtain ⟨ε, hε, hN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ioo_mem_nhds hu.1 hu.2)
  rw [Real.closedBall_eq_Icc] at hN
  exact ⟨ε, hε, β, rfl, hB.cont.mono hN, hB.mono.mono hN, fun r hr => (hB.pos r (hN hr)).symm⟩

private theorem germ_path (hA : LogPathOf A x q h) (t : ℝ) : Germ (prj x q) A.pos t (h t) :=
  ⟨1, one_pos, h, rfl, hA.hcont.continuousOn, hA.mono.strictMonoOn _, fun r _ => hA.pos r⟩

/-- A point of the path on the line is a common point of the two passages. -/
private theorem common (hB : LogLineOf B x f β) (hA : LogPathOf A x q h) {t : ℝ}
    (ht : q t ∈ range f) : ∃ u ∈ Ioo (0 : ℝ) 1, q t = f (β u) ∧ B.pos u = A.pos (h t) := by
  obtain ⟨σ, hσ⟩ := ht
  obtain ⟨u, hu, rfl⟩ := hB.strip σ (hσ ▸ hA.im t)
  exact ⟨u, hu, hσ.symm, by rw [hB.pos u hu, hA.pos, hσ]⟩

private theorem mem_of_common (hB : LogLineOf B x f β) (hA : LogPathOf A x q h) {r u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (he : B.pos u = A.pos (h r)) : q r ∈ range f := by
  refine ⟨β u, (exp_eq_of_strip (hA.im r) (hB.im u hu) ?_).symm⟩
  rw [hB.pos u hu, hA.pos] at he
  exact (add_right_cancel he).symm

private theorem pathB (hB : LogLineOf B x f β) (hP : IsPath B) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ∈ B.I ∧ B.localArc u := by
  have : u ∈ B.I := hB.times ▸ hu
  exact ⟨this, hP.arc u this⟩

/-- A path which arrives along the line leaves along it. -/
theorem persists_of_rule (hB : LogLineOf B x f β) (hP : IsPath B) (hA : LogPathOf A x q h)
    (hr : ∀ u ∈ B.I, ∀ s ∈ A.I, B.pos u = A.pos s → OutRule k B A u s) : Persists f q := by
  intro t ht
  have hqt : q t ∈ range f :=
    (isClosed_range_line hB.proper).mem_of_tendsto
      (hA.cont.continuousAt.continuousWithinAt (s := Iio t)) ht
  obtain ⟨u, hu, hqu, hpos⟩ := common hB hA hqt
  obtain ⟨huI, hBu⟩ := pathB hB hP hu
  have R := hr u huI (h t) (hA.mem t) hpos
  by_cases hsame : B.sameIn A u (h t)
  · obtain ⟨w, hw, σ, hσ, T⟩ := (matchedOut_iff hP hA.path huI (hA.mem t)).1 (R.1 hsame)
    set w' := min w ((u + 1) / 2) with hw'
    have h1 : u < w' := lt_min hw (by linarith [hu.2])
    have h2 : w' ≤ w := min_le_left _ _
    have h3 : w' < 1 := (min_le_right _ _).trans_lt (by linarith [hu.2])
    have hmono : σ u < σ w' := T.mono ⟨le_rfl, hw.le⟩ ⟨h1.le, h2⟩ h1
    have hr' : ∀ᶠ r in 𝓝[>] t, h r ∈ Ioo (h t) (σ w') := by
      have h4 : ∀ᶠ r in 𝓝[>] t, h r < σ w' :=
        nhdsWithin_le_nhds (hA.hcont.continuousAt.eventually (eventually_lt_nhds (hσ ▸ hmono)))
      filter_upwards [h4, self_mem_nhdsWithin] with r a b
      exact ⟨hA.mono b, a⟩
    refine hr'.mono fun r hr1 => ?_
    have h5 : h r ∈ Icc (σ u) (σ w') := hσ ▸ Ioo_subset_Icc_self hr1
    obtain ⟨v, hv, hvr⟩ := intermediate_value_Icc h1.le (T.cont.mono (Icc_subset_Icc_right h2)) h5
    refine mem_of_common hB hA (u := v) ⟨hu.1.trans_le hv.1, hv.2.trans_lt h3⟩ ?_
    rw [← T.pos v ⟨hv.1, hv.2.trans h2⟩, hvr]
  · exfalso
    obtain ⟨⟨e, d, -, g, hg, hfrom, -⟩, -, -⟩ := R.2 hsame
    have G := germ_path hA t
    have GB := Germ.symm (germ_line hB hu)
    have hg' : g.straight (pass (prj x f)) (β u) := GB.straight hg
    obtain ⟨-, -, N, hN, -, hflat⟩ := hg'
    have h1 : ∃ᶠ r in 𝓝[<] t, 0 < -e.sign * (g.F (prj x q r)).im :=
      Germ.tendsto_left (Germ.symm G) (p := fun w => 0 < -e.sign * (g.F w).im) hfrom.2
    have h2 : ∀ᶠ r in 𝓝[<] t, q r ∈ f '' N :=
      eventually_mem_image hB.proper hA.cont hqu.symm nhdsWithin_le_nhds ht hN
    obtain ⟨r, h3, σ, hσ, h4⟩ := (h1.and_eventually h2).exists
    have h5 : (g.F (prj x q r)).im = 0 := by
      have : prj x q r = prj x f σ := by simp only [prj, h4]
      rw [this]
      exact hflat σ hσ
    rw [h5, mul_zero] at h3
    exact lt_irrefl _ h3

/-- At a switch across the line the two offsets fix the direction. -/
theorem offset_of_rule (hk : flowing k) (hB : LogLineOf B x f β) (hP : IsPath B)
    (hA : LogPathOf A x q h)
    (hr : ∀ u ∈ B.I, ∀ s ∈ A.I, B.pos u = A.pos s → OutRule k B A u s) {t : ℝ} (e : Side)
    (hsw : Switches q (sd1 f e) (sd1 f e.opp) t) :
    ∃ m : ℤ, e.sign * (A.offset - B.offset + m * period k) ∈ Ioo (-(period k / 2)) 0 := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hB.proper.sides
  have hpair := (pair_sd f e).props hB.proper
  have hqt : q t ∈ range f := by
    have h1 : q t ∈ closure (sd1 f e) :=
      mem_closure_of_frequently_of_tendsto hsw.1 (hA.cont.continuousAt.continuousWithinAt
        (s := Iio t))
    have h2 : q t ∈ closure (sd1 f e.opp) :=
      mem_closure_of_frequently_of_tendsto hsw.2 (hA.cont.continuousAt.continuousWithinAt
        (s := Ioi t))
    by_contra hn
    have hmem : q t ∈ sd1 f e ∪ sd1 f e.opp := hpair.2.2.2.symm ▸ hn
    rcases hmem with hm | hm
    · exact (hpair.2.2.1.closure_right hpair.1).le_bot ⟨hm, h2⟩
    · exact (hpair.2.2.1.closure_left hpair.2.1).le_bot ⟨h1, hm⟩
  obtain ⟨u, hu, hqu, hpos⟩ := common hB hA hqt
  obtain ⟨huI, hBu⟩ := pathB hB hP hu
  have R := hr u huI (h t) (hA.mem t) hpos
  have hsame : ¬ B.sameIn A u (h t) := by
    intro hc
    obtain ⟨w, hw, σ, hσ, T⟩ := (sameIn_iff hP hA.path huI (hA.mem t)).1 hc
    set w' := min w (-(u / 2)) with hw'
    have h1 : -u < w' := lt_min hw (by linarith [hu.1])
    have h2 : w' ≤ w := min_le_left _ _
    have h3 : w' < 0 := (min_le_right _ _).trans_lt (by linarith [hu.1])
    have hmono : σ (-u) < σ w' := T.mono ⟨le_rfl, hw.le⟩ ⟨h1.le, h2⟩ h1
    have hr' : ∀ᶠ r in 𝓝[<] t, -(h r) ∈ Ioo (-(h t)) (σ w') := by
      have h4 : ∀ᶠ r in 𝓝[<] t, -(h r) < σ w' :=
        nhdsWithin_le_nhds (hA.hcont.neg.continuousAt.eventually
          (eventually_lt_nhds (show -(h t) < σ w' from hσ ▸ hmono)))
      filter_upwards [h4, self_mem_nhdsWithin] with r a b
      exact ⟨neg_lt_neg (hA.mono b), a⟩
    have hon : ∀ᶠ r in 𝓝[<] t, q r ∈ range f := by
      refine hr'.mono fun r hr1 => ?_
      have h5 : -(h r) ∈ Icc (σ (-u)) (σ w') := hσ ▸ Ioo_subset_Icc_self hr1
      obtain ⟨v, hv, hvr⟩ := intermediate_value_Icc h1.le (T.cont.mono (Icc_subset_Icc_right h2)) h5
      refine mem_of_common hB hA (u := -v) ⟨by linarith [hv.2], by linarith [hv.1, hu.2]⟩ ?_
      have h6 := T.pos v ⟨hv.1, hv.2.trans h2⟩
      simp only [neg] at h6
      rw [hvr, neg_neg] at h6
      exact h6.symm
    obtain ⟨r, h1', h2'⟩ := (hsw.1.and_eventually hon).exists
    have : q r ∈ (range f)ᶜ := hpair.2.2.2 ▸ Or.inl h1'
    exact this h2'
  obtain ⟨⟨e', d', hsig'⟩, hall, hcr⟩ := R.2 hsame
  obtain ⟨-, g, hg, -, -⟩ := id hsig'
  have G := germ_path hA t
  have GB := Germ.symm (germ_line hB hu)
  have hg' : g.straight (pass (prj x f)) (β u) := GB.straight hg
  have hsq : g.switched e (pass (prj x q)) t :=
    (switched_iff hB.proper hA.cont hqu.symm hg' e).2 hsw
  have hcross : B.crossesAt A u (h t) e :=
    ⟨⟨hBu, hA.path.arc _ (hA.mem t), hpos⟩, g, hg, switched_germ G hsq⟩
  obtain ⟨d, hsig, hΔ⟩ := hcr e hcross
  obtain ⟨i, hi⟩ := (hall e d hsig).2.1
  have hhalf : -π * chi k = -(period k / 2) := by
    unfold period
    ring
  refine ⟨i, ?_⟩
  rw [← hi, ← hhalf]
  exact hΔ

/-- The path changes side across the line at most once. -/
theorem swap_subsingleton (hk : flowing k) (hB : LogLineOf B x f β) (hP : IsPath B)
    (hA : LogPathOf A x q h)
    (hr : ∀ u ∈ B.I, ∀ s ∈ A.I, B.pos u = A.pos s → OutRule k B A u s) :
    Persists f q ∧ {t | Swap f q t}.Subsingleton := by
  have hper := persists_of_rule hB hP hA hr
  refine ⟨hper, oneSwitch hB.proper hA.cont hper ?_⟩
  have hPos := period_pos' hk
  by_cases hup : ∀ t, ¬ Switches q (upSet f) (downSet f) t
  · exact Or.inl hup
  refine Or.inr fun t2 h2 => ?_
  obtain ⟨t1, h1⟩ := not_forall_not.1 hup
  obtain ⟨m1, hm1⟩ := offset_of_rule hk hB hP hA hr (t := t1) .left h1
  obtain ⟨m2, hm2⟩ := offset_of_rule hk hB hP hA hr (t := t2) .right h2
  simp only [Side.sign, mem_Ioo] at hm1 hm2
  have h3 : (0 : ℝ) < ((m1 - m2 : ℤ) : ℝ) * period k := by
    push_cast
    nlinarith [hm1.1, hm1.2, hm2.1, hm2.2]
  have h4 : ((m1 - m2 : ℤ) : ℝ) * period k < 1 * period k := by
    push_cast
    nlinarith [hm1.1, hm1.2, hm2.1, hm2.2]
  have h5 : (0 : ℤ) < m1 - m2 := by
    exact_mod_cast (pos_of_mul_pos_left h3 hPos.le)
  have h6 : m1 - m2 < 1 := by
    exact_mod_cast (lt_of_mul_lt_mul_right h4 hPos.le)
  omega

end

/-! ### A stretch of the path -/

/-- Every finite stretch of times of a passage which stays in the half-plane is inside one path. -/
private theorem exists_logPath {A : Passage} {x : ℝ} (hA : IsPath A)
    (hH : ∀ s ∈ A.I, A.pos s ∈ H) {lo hi : ℝ} (hlo : lo ∈ A.I) (hhi : hi ∈ A.I) (hlt : lo < hi) :
    ∃ q h, LogPathOf A x q h ∧ ∀ s ∈ Ioo lo hi, ∃ t, h t = s := by
  set h : ℝ → ℝ := fun t => lo + (hi - lo) * (Real.exp t / (1 + Real.exp t)) with hh
  have h1 : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t => by positivity
  have h01 : ∀ t : ℝ, Real.exp t / (1 + Real.exp t) ∈ Ioo (0 : ℝ) 1 := fun t =>
    ⟨div_pos (Real.exp_pos t) (h1 t), (div_lt_one (h1 t)).2 (by linarith)⟩
  have hmem : ∀ t, h t ∈ A.I := by
    intro t
    refine hA.ord.out hlo hhi ⟨?_, ?_⟩
    · have := mul_pos (sub_pos.2 hlt) (h01 t).1
      simp only [hh]; linarith
    · have := mul_lt_mul_of_pos_left (h01 t).2 (sub_pos.2 hlt)
      simp only [hh]; linarith
  have hmono : StrictMono h := by
    intro a b hab
    have h2 : Real.exp a / (1 + Real.exp a) < Real.exp b / (1 + Real.exp b) := by
      rw [div_lt_div_iff₀ (h1 a) (h1 b)]
      nlinarith [Real.exp_lt_exp.2 hab]
    have := mul_lt_mul_of_pos_left h2 (sub_pos.2 hlt)
    simp only [hh]; linarith
  have hcont : Continuous h := by
    refine continuous_const.add (continuous_const.mul ?_)
    exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun t => (h1 t).ne'
  set q : ℝ → ℂ := fun t => Complex.log (A.pos (h t) - x) with hq
  have hup : ∀ t, 0 < (A.pos (h t) - x).im := fun t => by
    have h3 := hH _ (hmem t)
    change 0 < (A.pos (h t)).im at h3
    simpa using h3
  have hne : ∀ t, A.pos (h t) - x ≠ 0 := fun t h0 => by
    have := hup t
    rw [h0, Complex.zero_im] at this
    exact lt_irrefl _ this
  have hqc : Continuous q :=
    ((hA.cont.comp_continuous hcont hmem).sub continuous_const).clog fun t =>
      Or.inr (hup t).ne'
  refine ⟨q, h, ⟨hA, hqc, hmono, hcont, hmem, fun t => ?_, fun t => ?_⟩, fun s hs => ?_⟩
  · rw [hq]
    simp only [Complex.exp_log (hne t), sub_add_cancel]
  · rw [hq]
    simp only [Complex.log_im]
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (hup t).le) fun h0 => ?_,
      lt_of_le_of_ne (Complex.arg_le_pi _) fun h0 => ?_⟩
    · exact (hup t).ne' (Complex.arg_eq_zero_iff.1 h0.symm).2
    · exact (hup t).ne' (Complex.arg_eq_pi_iff.1 h0).2
  · have a : 0 < s - lo := sub_pos.2 hs.1
    have b : 0 < hi - s := sub_pos.2 hs.2
    refine ⟨Real.log ((s - lo) / (hi - s)), ?_⟩
    have c : hi - lo ≠ 0 := (sub_pos.2 hlt).ne'
    simp only [hh, Real.exp_log (div_pos a b)]
    have d : 1 + (s - lo) / (hi - s) = (hi - lo) / (hi - s) := by
      rw [eq_div_iff b.ne', add_mul, div_mul_cancel₀ _ b.ne']
      ring
    rw [d, div_div_div_cancel_right₀ b.ne']
    field_simp
    ring

/-- A passage in the half-plane has room on both sides of any two of its times. -/
private theorem exists_window {A : Passage} (hA : IsPath A) {s₁ s₂ : ℝ} (h1 : s₁ ∈ A.I)
    (h2 : s₂ ∈ A.I) :
    ∃ lo ∈ A.I, ∃ hi ∈ A.I, lo < hi ∧ s₁ ∈ Ioo lo hi ∧ s₂ ∈ Ioo lo hi := by
  obtain ⟨d1, hd1, hs1, -⟩ := hA.arc s₁ h1
  obtain ⟨d2, hd2, hs2, -⟩ := hA.arc s₂ h2
  have a1 : s₁ - d1 ∈ A.I := hs1 ⟨le_rfl, by linarith⟩
  have b1 : s₁ + d1 ∈ A.I := hs1 ⟨by linarith, le_rfl⟩
  have a2 : s₂ - d2 ∈ A.I := hs2 ⟨le_rfl, by linarith⟩
  have b2 : s₂ + d2 ∈ A.I := hs2 ⟨by linarith, le_rfl⟩
  have m1 := min_le_left (s₁ - d1) (s₂ - d2)
  have m2 := min_le_right (s₁ - d1) (s₂ - d2)
  have n1 := le_max_left (s₁ + d1) (s₂ + d2)
  have n2 := le_max_right (s₁ + d1) (s₂ + d2)
  refine ⟨min (s₁ - d1) (s₂ - d2), ?_, max (s₁ + d1) (s₂ + d2), ?_, by linarith,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rcases min_choice (s₁ - d1) (s₂ - d2) with h | h <;> rw [h] <;> assumption
  · rcases max_choice (s₁ + d1) (s₂ + d2) with h | h <;> rw [h] <;> assumption

/-! ### Visits to the two sides force a change of side in between -/

private theorem switch_between {f q : ℝ → ℂ} (hf : ProperLine f) (hq : Continuous q)
    (hp : Persists f q) {S T : Set ℂ} (hST : SidePair f S T) {a b : ℝ} (hab : a < b)
    (ha : q a ∈ S) (hb : q b ∈ T) : ∃ t ∈ Icc a b, Switches q S T t := by
  obtain ⟨hS, hT, hdis, hcov⟩ := hST.props hf
  set c : ℝ → ℝ := fun t => max a (min b t) with hc
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hmid : ∀ t ∈ Icc a b, c t = t := fun t ht => by
    simp only [hc, min_eq_right ht.2, max_eq_right ht.1]
  have hlow : ∀ t ≤ a, c t = a := fun t ht => by
    simp only [hc, min_eq_right (ht.trans hab.le), max_eq_left ht]
  have hhigh : ∀ t, b ≤ t → c t = b := fun t ht => by
    simp only [hc, min_eq_left ht, max_eq_right hab.le]
  have hoff : q a ∉ range f := by
    have : q a ∈ (range f)ᶜ := hcov ▸ Or.inl ha
    exact this
  have hp' : Persists f (q ∘ c) := by
    intro t ht
    rcases le_or_gt t a with h1 | h1
    · obtain ⟨r, h2, h3⟩ := (ht.and self_mem_nhdsWithin).exists
      rw [Function.comp_apply, hlow r ((le_of_lt h3).trans h1)] at h2
      exact absurd h2 hoff
    rcases lt_or_ge t b with h2 | h2
    · have e : ∀ᶠ r in 𝓝 t, c r = r := by
        filter_upwards [Ioo_mem_nhds h1 h2] with r hr
        exact hmid r (Ioo_subset_Icc_self hr)
      have h3 : ∀ᶠ r in 𝓝[<] t, q r ∈ range f := by
        filter_upwards [ht, nhdsWithin_le_nhds e] with r h4 h5
        rwa [Function.comp_apply, h5] at h4
      filter_upwards [hp t h3, nhdsWithin_le_nhds e] with r h4 h5
      rwa [Function.comp_apply, h5]
    · have h3 : q b ∈ range f := by
        obtain ⟨r, h4, h5⟩ :=
          (ht.and (Ioo_mem_nhdsLT h1)).exists
        have hrange := isClosed_range_line hf
        rcases lt_or_eq_of_le h2 with h6 | h6
        · have : ∀ᶠ r in 𝓝[<] t, q b ∈ range f := by
            filter_upwards [ht, Ioo_mem_nhdsLT h6] with r a1 a2
            rwa [Function.comp_apply, hhigh r a2.1.le] at a1
          exact this.exists.choose_spec
        · subst h6
          refine hrange.mem_of_tendsto (hq.continuousAt.continuousWithinAt (s := Iio b)) ?_
          filter_upwards [ht, Ioo_mem_nhdsLT h1] with r a1 a2
          rwa [Function.comp_apply, hmid r ⟨a2.1.le, a2.2.le⟩] at a1
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [Function.comp_apply, hhigh r (h2.trans (le_of_lt hr))]
      exact h3
  have hu : (q ∘ c) a ∈ S := by rwa [Function.comp_apply, hlow a le_rfl]
  have hv : (q ∘ c) b ∈ T := by rwa [Function.comp_apply, hhigh b le_rfl]
  obtain ⟨t, h1, h2⟩ := exists_switch_of_persists hf (hq.comp hcc) hp' hST hab hu hv
  have hta : a < t := by
    by_contra h3
    obtain ⟨r, h4, h5⟩ := (h2.and_eventually self_mem_nhdsWithin).exists
    obtain ⟨r', h6, h7⟩ := (h1.and_eventually self_mem_nhdsWithin).exists
    rw [Function.comp_apply, hlow r' ((le_of_lt h7).trans (not_lt.1 h3))] at h6
    -- before the start the path is in `S`, so after `t` it is still near the start
    have h8 : ∀ᶠ r in 𝓝[>] t, q (c r) ∈ S := by
      rcases lt_or_eq_of_le (not_lt.1 h3) with a1 | a1
      · filter_upwards [Ioo_mem_nhdsGT a1] with r a2
        rwa [hlow r a2.2.le]
      · have a3 : ContinuousAt (q ∘ c) t := (hq.comp hcc).continuousAt
        refine nhdsWithin_le_nhds (a3.preimage_mem_nhds (hS.mem_nhds ?_))
        rw [Function.comp_apply, a1, hlow a le_rfl]
        exact ha
    obtain ⟨r'', a4, a5⟩ := (h2.and_eventually h8).exists
    exact hdis.le_bot ⟨a5, a4⟩
  have htb : t < b := by
    by_contra h3
    have h3' := not_lt.1 h3
    have h8 : ∀ᶠ r in 𝓝[<] t, q (c r) ∈ T := by
      rcases lt_or_eq_of_le h3' with a1 | a1
      · filter_upwards [Ioo_mem_nhdsLT a1] with r a2
        rwa [hhigh r a2.1.le]
      · have a3 : ContinuousAt (q ∘ c) t := (hq.comp hcc).continuousAt
        refine nhdsWithin_le_nhds (a3.preimage_mem_nhds (hT.mem_nhds ?_))
        rw [Function.comp_apply, ← a1, hhigh b le_rfl]
        exact hb
    obtain ⟨r, a4, a5⟩ := (h1.and_eventually h8).exists
    exact hdis.le_bot ⟨a4, a5⟩
  have e : ∀ᶠ r in 𝓝 t, c r = r := by
    filter_upwards [Ioo_mem_nhds hta htb] with r hr
    exact hmid r (Ioo_subset_Icc_self hr)
  refine ⟨t, ⟨hta.le, htb.le⟩, ?_, ?_⟩
  · refine (h1.and_eventually (nhdsWithin_le_nhds e)).mono fun r hr => ?_
    have := hr.1
    rwa [Function.comp_apply, hr.2] at this
  · refine (h2.and_eventually (nhdsWithin_le_nhds e)).mono fun r hr => ?_
    have := hr.1
    rwa [Function.comp_apply, hr.2] at this

/-! ### At most one crossing in each order -/

/-- **A passage in the half-plane and a boundary line which obey the rule at every common point
cross at most once, in both orders.** -/
theorem crossPairs_subsingleton {A B : Passage} {x k : ℝ} {f : ℝ → ℂ} {β : ℝ → ℝ}
    (hk : flowing k) (hB : LogLineOf B x f β) (hP : IsPath B) (hA : IsPath A)
    (hH : ∀ s ∈ A.I, A.pos s ∈ H)
    (hr : ∀ u ∈ B.I, ∀ s ∈ A.I, B.pos u = A.pos s → OutRule k B A u s) :
    (A.crossPairs B).Subsingleton ∧ (B.crossPairs A).Subsingleton := by
  have mem : ∀ {a : Passage} {s : ℝ}, a.localArc s → s ∈ a.I := by
    rintro a s ⟨d, hd, hsub, -⟩
    exact hsub ⟨by linarith, by linarith⟩
  have huI : ∀ {u : ℝ}, B.localArc u → u ∈ Ioo (0 : ℝ) 1 := fun h => hB.times ▸ mem h
  refine ⟨?_, ?_⟩
  · rintro ⟨s₁, u₁⟩ h₁ ⟨s₂, u₂⟩ h₂
    obtain ⟨e₁, p₁, F₁, hF₁, hsw₁⟩ := h₁
    obtain ⟨e₂, p₂, F₂, hF₂, hsw₂⟩ := h₂
    have a1 := mem p₁.1
    have a2 := mem p₂.1
    obtain ⟨lo, hlo, hi, hhi, hlt, m1, m2⟩ := exists_window hA a1 a2
    obtain ⟨q, h, hq, hsur⟩ := exists_logPath (x := x) hA hH hlo hhi hlt
    obtain ⟨hper, hsub⟩ := swap_subsingleton hk hB hP hq hr
    -- a crossing of the line by the path forces a change of side at that very time
    have key : ∀ s u, (s, u) ∈ A.crossPairs B → s ∈ Ioo lo hi → ∀ t, h t = s → Swap f q t := by
      intro s u hsu hs t ht
      obtain ⟨e, p, F, hF, hsw⟩ := id hsu
      have hu := huI p.2.1
      have G := germ_path hq t
      have GB := Germ.symm (germ_line hB hu)
      have hpos : B.pos u = A.pos (h t) := by rw [ht]; exact p.2.2.symm
      obtain ⟨σ, hσ⟩ := mem_of_common hB hq hu hpos
      have hqu : q t = f (β u) := by
        have h1 := hq.pos t
        rw [← hpos, hB.pos u hu] at h1
        exact (exp_eq_of_strip (hq.im t) (hB.im u hu) (add_right_cancel h1).symm)
      obtain ⟨g, hg⟩ := N27_1.exists_flattening (a := B) (s := u) p.2.1
      have hg' : g.straight (pass (prj x f)) (β u) := GB.straight hg
      obtain ⟨W, hW, hside⟩ := N29_1.oriented_projected_sides
        (a := (⟨univ, f, fun _ _ => 0, 0⟩ : Passage)) (z := (x : ℂ)) hB.proper hg'
      have hn : ∀ᶠ r in 𝓝 t, q r ∈ W := hq.cont.continuousAt.preimage_mem_nhds (hqu ▸ hW)
      have hvis : ∀ e' : Side, ∃ᶠ r in 𝓝 t, 0 < -e'.sign * (g.F (prj x q r)).im := by
        intro e'
        have h1 : ∃ᶠ w in 𝓝 (h t), 0 < -e'.sign * (g.F (A.pos w)).im := by
          rw [ht]
          exact both_sides_of_crossPairs (a := A) (b := B) (q := (s, u)) hsu hg e'
        have h0 : ¬ 0 < -e'.sign * (g.F (A.pos (h t))).im := by
          rw [← hpos, hg.2.1, Complex.zero_im, mul_zero]
          exact lt_irrefl _
        rw [← nhdsNE_sup_pure, frequently_sup, ← nhdsLT_sup_nhdsGT, frequently_sup] at h1
        rcases h1 with (h1 | h1) | h1
        · exact (Germ.tendsto_left (Germ.symm G)
            (p := fun w => 0 < -e'.sign * (g.F w).im) h1).filter_mono nhdsWithin_le_nhds
        · exact (Germ.tendsto_right (Germ.symm G)
            (p := fun w => 0 < -e'.sign * (g.F w).im) h1).filter_mono nhdsWithin_le_nhds
        · exact absurd h1 (by rw [Filter.Frequently, eventually_pure, not_not]; exact h0)
      -- both sides are visited arbitrarily near `t`, so a change of side is arbitrarily near
      have hnear : ∀ ε > 0, ∃ t' ∈ Icc (t - ε) (t + ε), Swap f q t' := by
        intro ε hε
        have hI : ∀ᶠ r in 𝓝 t, r ∈ Ioo (t - ε) (t + ε) :=
          Ioo_mem_nhds (by linarith) (by linarith)
        obtain ⟨a, ha, haW, haI⟩ := ((hvis .left).and_eventually (hn.and hI)).exists
        obtain ⟨b, hb, hbW, hbI⟩ := ((hvis .right).and_eventually (hn.and hI)).exists
        have haS : q a ∈ downSet f ∨ q a ∈ upSet f := by
          simp only [Side.sign] at ha
          rcases lt_trichotomy (g.F (prj x q a)).im 0 with c | c | c
          · exact Or.inl ((hside _ haW).2.1 c)
          · rw [c] at ha; simp at ha
          · exact Or.inr ((hside _ haW).1.1 c)
        obtain ⟨S, T, hST, haS', hbT⟩ : ∃ S T : Set ℂ, SidePair f S T ∧ q a ∈ S ∧ q b ∈ T := by
          simp only [Side.sign] at ha hb
          rcases lt_trichotomy (g.F (prj x q a)).im 0 with c | c | c
          · have d : 0 < (g.F (prj x q b)).im := by
              rcases lt_trichotomy (g.F (prj x q b)).im 0 with d | d | d
              · exfalso; nlinarith
              · exfalso; rw [d] at hb; simp at hb
              · exact d
            exact ⟨downSet f, upSet f, Or.inr ⟨rfl, rfl⟩, (hside _ haW).2.1 c, (hside _ hbW).1.1 d⟩
          · exfalso; rw [c] at ha; simp at ha
          · have d : (g.F (prj x q b)).im < 0 := by
              rcases lt_trichotomy (g.F (prj x q b)).im 0 with d | d | d
              · exact d
              · exfalso; rw [d] at hb; simp at hb
              · exfalso; nlinarith
            exact ⟨upSet f, downSet f, Or.inl ⟨rfl, rfl⟩, (hside _ haW).1.1 c, (hside _ hbW).2.1 d⟩
        have hdis := (hST.props hB.proper).2.2.1
        have hab : a ≠ b := fun hab => hdis.le_bot ⟨haS', hab ▸ hbT⟩
        have swap_of : ∀ {S T : Set ℂ}, SidePair f S T → ∀ {t' : ℝ}, Switches q S T t' →
            Swap f q t' := by
          rintro S T (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t' h
          · exact Or.inl h
          · exact Or.inr h
        rcases lt_or_gt_of_ne hab with c | c
        · obtain ⟨t', m, hs'⟩ := switch_between hB.proper hq.cont hper hST c haS' hbT
          exact ⟨t', ⟨haI.1.le.trans m.1, m.2.trans hbI.2.le⟩, swap_of hST hs'⟩
        · have hST' : SidePair f T S := by
            rcases hST with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
            · exact Or.inl ⟨h2, h1⟩
          obtain ⟨t', m, hs'⟩ := switch_between hB.proper hq.cont hper hST' c hbT haS'
          exact ⟨t', ⟨hbI.1.le.trans m.1, m.2.trans haI.2.le⟩, swap_of hST' hs'⟩
      obtain ⟨t', -, hs'⟩ := hnear 1 one_pos
      have : t' = t := by
        by_contra hne
        have hd : 0 < |t' - t| / 2 := by
          have := abs_pos.2 (sub_ne_zero.2 hne)
          linarith
        obtain ⟨t'', m, hs''⟩ := hnear _ hd
        have e : t'' = t' := hsub hs'' hs'
        rw [e] at m
        have : |t' - t| ≤ |t' - t| / 2 := abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩
        linarith
      exact this ▸ hs'
    obtain ⟨t₁, ht₁⟩ := hsur s₁ m1
    obtain ⟨t₂, ht₂⟩ := hsur s₂ m2
    have h₁' : (s₁, u₁) ∈ A.crossPairs B := ⟨e₁, p₁, F₁, hF₁, hsw₁⟩
    have h₂' : (s₂, u₂) ∈ A.crossPairs B := ⟨e₂, p₂, F₂, hF₂, hsw₂⟩
    have e : t₁ = t₂ := hsub (key s₁ u₁ h₁' m1 t₁ ht₁) (key s₂ u₂ h₂' m2 t₂ ht₂)
    have es : s₁ = s₂ := by rw [← ht₁, ← ht₂, e]
    have eu : u₁ = u₂ := hB.inj (huI p₁.2.1) (huI p₂.2.1)
      (by rw [← p₁.2.2, ← p₂.2.2, es])
    rw [es, eu]
  · rintro ⟨u₁, s₁⟩ h₁ ⟨u₂, s₂⟩ h₂
    obtain ⟨e₁, p₁, F₁, hF₁, hsw₁⟩ := h₁
    obtain ⟨e₂, p₂, F₂, hF₂, hsw₂⟩ := h₂
    have a1 := mem p₁.2.1
    have a2 := mem p₂.2.1
    obtain ⟨lo, hlo, hi, hhi, hlt, m1, m2⟩ := exists_window hA a1 a2
    obtain ⟨q, h, hq, hsur⟩ := exists_logPath (x := x) hA hH hlo hhi hlt
    obtain ⟨-, hsub⟩ := swap_subsingleton hk hB hP hq hr
    have key : ∀ (u s : ℝ) (e : Side) (F : Flattening), B.pairedAt A u s → F.straight B u →
        F.switched e A s → ∀ t, h t = s → Swap f q t := by
      intro u s e F p hF hsw t ht
      have hu := huI p.1
      have G := germ_path hq t
      have GB := Germ.symm (germ_line hB hu)
      have hpos : B.pos u = A.pos (h t) := by rw [ht]; exact p.2.2
      have hqu : q t = f (β u) := by
        have h1 := hq.pos t
        rw [← hpos, hB.pos u hu] at h1
        exact (exp_eq_of_strip (hq.im t) (hB.im u hu) (add_right_cancel h1).symm)
      have hF' : F.straight (pass (prj x f)) (β u) := GB.straight hF
      have hsw' : F.switched e (pass (prj x q)) t :=
        switched_germ (Germ.symm G) (by rw [ht]; exact hsw)
      have := (switched_iff hB.proper hq.cont hqu.symm hF' e).1 hsw'
      cases e
      · exact Or.inl this
      · exact Or.inr this
    obtain ⟨t₁, ht₁⟩ := hsur s₁ m1
    obtain ⟨t₂, ht₂⟩ := hsur s₂ m2
    have e : t₁ = t₂ := hsub (key u₁ s₁ e₁ F₁ p₁ hF₁ hsw₁ t₁ ht₁)
      (key u₂ s₂ e₂ F₂ p₂ hF₂ hsw₂ t₂ ht₂)
    have es : s₁ = s₂ := by rw [← ht₁, ← ht₂, e]
    have eu : u₁ = u₂ := hB.inj (huI p₁.1) (huI p₂.1) (by rw [p₁.2.2, p₂.2.2, es])
    rw [es, eu]

end IGBlueprint.PrintedIV
