import IGBlueprint.Lib.PrintedP4OSLine
import IGBlueprint.Lib.PrintedP4OSLineHyp
import IGBlueprint.Lib.PrintedP4OSArcs
import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.N7_4FinYCD
import IGBlueprint.Lib.N27_3FinSamp
import IGBlueprint.Lib.N27_4FinClock
import IGBlueprint.Lib.N28_2P7Real
import IGBlueprint.Lib.N62_6FinBal

/-!
# The arcs of the boundary lines

One arc for each line, taken up to its time, and any two of these arcs are apart.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedRays

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint.Lib.N30_1Fin
  IGBlueprint.PrintedIV.OneSidedCore
open IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

/-- **The arc of a simple path up to the time `s`**, read through a clock `τ` of the passage `Y`. -/
private lemma line_arc_of_clock {Y : ℝ → ℂ} {η : ℝ≥0 → ℂ} {ζ s : ℝ≥0∞} {τ : ℝ → ℝ≥0} {z0 : ℂ}
    (hreg : N5_2.Regular η ζ) (hinj : InjOn η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ})
    (hm : StrictMonoOn τ (Ico 0 1)) (hτc : ContinuousOn τ (Ico 0 1)) (h0 : τ 0 = 0)
    (hlt : ∀ u ∈ Ico (0 : ℝ) 1, (τ u : ℝ≥0∞) < ζ)
    (hsurj : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ u ∈ Ico (0 : ℝ) 1, τ u = t)
    (hpos : ∀ u ∈ Ico (0 : ℝ) 1, Y u = η (τ u)) (hs0 : 0 < s) (hsζ : s ≤ ζ)
    (hz : z0 ∉ closure (η '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})) :
    ∃ (c : ℝ) (β : ℝ → ℂ), LineData Y z0 c β ∧
      (∀ u ∈ Ioo 0 c, Y u ∈ η '' {t : ℝ≥0 | (t : ℝ≥0∞) < s}) ∧
      (fun w => (w - z0)⁻¹) '' closure (η '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s}) ⊆ β '' Icc 0 1 ∧
      β '' Icc 0 1 ⊆ insert 0 ((fun w => (w - z0)⁻¹) ''
        closure (η '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})) := by
  set E : Set ℝ≥0 := {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s} with hE
  set M : ℂ → ℂ := fun w => (w - z0)⁻¹ with hM
  have hMi : Function.Injective M := fun u v e => sub_left_inj.1 (inv_injective e)
  have hEζ : E ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} := fun t (ht : (t : ℝ≥0∞) ≤ s) => ht.trans hsζ
  -- the clock of the passage stopped at `s`
  obtain ⟨c, hc0, hc1, hbef, htop⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      (∀ u ∈ Ico (0 : ℝ) c, (τ u : ℝ≥0∞) < s) ∧
      (c = 1 ∨ c < 1 ∧ (τ c : ℝ≥0∞) = s) := by
    rcases hsζ.lt_or_eq with h | h
    · have hst : s ≠ ⊤ := ne_top_of_lt h
      have hsc : (s.toNNReal : ℝ≥0∞) = s := ENNReal.coe_toNNReal hst
      obtain ⟨c, hc, hτ⟩ := hsurj s.toNNReal (by rwa [hsc])
      have hτs : (τ c : ℝ≥0∞) = s := by rw [hτ, hsc]
      refine ⟨c, hc.1.lt_of_ne fun e => ?_, hc.2.le, fun u hu => ?_, Or.inr ⟨hc.2, hτs⟩⟩
      · rw [← e, h0, ENNReal.coe_zero] at hτs
        exact hs0.ne hτs
      · rw [← hτs, ENNReal.coe_lt_coe]
        exact hm ⟨hu.1, hu.2.trans hc.2⟩ hc hu.2
    · exact ⟨1, one_pos, le_rfl, fun u hu => h ▸ hlt u hu, Or.inl rfl⟩
  have hcI : ∀ r ∈ Ioo (0 : ℝ) 1, c * r ∈ Ioo (0 : ℝ) c := fun r hr =>
    ⟨mul_pos hc0 hr.1, mul_lt_of_lt_one_right hc0 hr.2⟩
  have hcI' : ∀ r ∈ Ioo (0 : ℝ) 1, c * r ∈ Ico (0 : ℝ) 1 := fun r hr =>
    ⟨(hcI r hr).1.le, (hcI r hr).2.trans_le hc1⟩
  set g : ℝ → ℝ := fun r => (τ (c * r) : ℝ) with hg
  have hgc : ContinuousOn g (Ioo 0 1) :=
    NNReal.continuous_coe.comp_continuousOn (hτc.comp (continuous_const_mul c).continuousOn hcI')
  have hgm : StrictMonoOn g (Ioo 0 1) := fun a ha b hb hab =>
    NNReal.coe_lt_coe.2 (hm (hcI' a ha) (hcI' b hb) (mul_lt_mul_of_pos_left hab hc0))
  have hgs : ∀ r ∈ Ioo (0 : ℝ) 1, (τ (c * r) : ℝ≥0∞) < s := fun r hr =>
    hbef _ ⟨(hcI r hr).1.le, (hcI r hr).2⟩
  have hg0 : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < τ (c * r) := fun r hr => by
    have := hm ⟨le_rfl, one_pos⟩ (hcI' r hr) (hcI r hr).1
    rwa [h0] at this
  -- every positive time before `s` is a time of the passage before `c`
  have hon : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < s → ∃ r ∈ Ioo (0 : ℝ) 1, τ (c * r) = t := by
    intro t ht0 hts
    obtain ⟨u, hu, rfl⟩ := hsurj t (hts.trans_le hsζ)
    have hu0 : 0 < u := hu.1.lt_of_ne fun e => by
      rw [← e, h0] at ht0
      exact lt_irrefl _ ht0
    have huc : u < c := by
      rcases htop with h | ⟨h, hτ⟩
      · rw [h]
        exact hu.2
      · rw [← hτ, ENNReal.coe_lt_coe] at hts
        by_contra hn
        exact absurd (hm.monotoneOn ⟨hc0.le, h⟩ hu (not_lt.1 hn)) (not_le.2 hts)
    exact ⟨u / c, ⟨div_pos hu0 hc0, (div_lt_one hc0).2 huc⟩, by rw [mul_div_cancel₀ _ hc0.ne']⟩
  have hlate : Tendsto (fun r => (τ (c * r) : ℝ≥0∞)) (𝓝[<] 1) (𝓝 s) := by
    have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨t, hat, hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
      obtain ⟨r, hr, e⟩ := hon t (ENNReal.coe_pos.1 (zero_le.trans_lt hat)) hts
      filter_upwards [Ioo_mem_nhdsLT hr.2] with q hq
      have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hq.1, hq.2⟩
      refine hat.trans (e ▸ ENNReal.coe_lt_coe.2 ?_)
      exact hm (hcI' r hr) (hcI' q hq') (mul_lt_mul_of_pos_left hq.1 hc0)
    · filter_upwards [hI] with q hq
      exact (hgs q hq).trans ha
  -- the path, continued to all real times
  set T : ℝ → ℝ≥0 := fun t => if s = ⊤ then t.toNNReal else min t.toNNReal s.toNNReal with hT
  have hTE : ∀ t, T t ∈ E := fun t => by
    show (T t : ℝ≥0∞) ≤ s
    by_cases h : s = ⊤
    · rw [h]
      exact le_top
    · simp only [hT, ite_eq_right h]
      exact (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans (ENNReal.coe_toNNReal h).le
  have hTc : Continuous T := by
    by_cases h : s = ⊤
    · simp only [hT, ite_eq_left h]
      exact continuous_real_toNNReal
    · simp only [hT, ite_eq_right h]
      exact continuous_real_toNNReal.min continuous_const
  have hTid : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ s → T t = t := fun t ht => by
    by_cases h : s = ⊤
    · simp only [hT, ite_eq_left h, Real.toNNReal_coe]
    · simp only [hT, ite_eq_right h, Real.toNNReal_coe]
      exact min_eq_left (ENNReal.coe_le_coe.1 (ht.trans (ENNReal.coe_toNNReal h).ge))
  have hne : ∀ t ∈ E, η t ≠ z0 := fun t ht e => hz (subset_closure ⟨t, ht, e⟩)
  set x : ℝ → ℂ := fun t => M (η (T t)) with hx
  have hxc : Continuous x := by
    have h1 : Continuous fun t => η (T t) := hreg.1.comp_continuous hTc fun t => hEζ (hTE t)
    exact (h1.sub continuous_const).inv₀ fun t => sub_ne_zero.2 (hne _ (hTE t))
  have hxg : ∀ r ∈ Ioo (0 : ℝ) 1, x (g r) = M (η (τ (c * r))) := fun r hr => by
    simp only [hx, hg, hTid _ (hgs r hr).le]
  have himg : ∀ p ∈ x '' (g '' Ioo 0 1), ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < s ∧ M (η t) = p := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, hg0 r hr, hgs r hr, (hxg r hr).symm⟩
  -- the two ends
  have hzero : (0 : ℝ≥0) ∈ E := by
    show ((0 : ℝ≥0) : ℝ≥0∞) ≤ s
    rw [ENNReal.coe_zero]
    exact zero_le
  have hc0l : Tendsto (x ∘ g) (𝓝[>] 0) (𝓝 (M (η 0))) := by
    have h1 : Tendsto (fun r => τ (c * r)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto τ (𝓝[Ico 0 1] 0) (𝓝 (τ 0)) := hτc 0 ⟨le_rfl, one_pos⟩
      rw [h0] at h2
      refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with r hr
        exact hcI' r hr
    have h3 : Tendsto x (𝓝 0) (𝓝 (M (η 0))) := by
      have : x 0 = M (η 0) := by
        have := hTid 0 hzero
        rw [NNReal.coe_zero] at this
        simp only [hx, this]
      exact this ▸ hxc.tendsto 0
    exact h3.comp ((NNReal.continuous_coe.tendsto' 0 0 NNReal.coe_zero).comp h1)
  set c1 : ℂ := if s = ⊤ then 0 else M (η s.toNNReal) with hc1d
  have hc1l : Tendsto (x ∘ g) (𝓝[<] 1) (𝓝 c1) := by
    by_cases h : s = ⊤
    · have hζ : ζ = ⊤ := top_le_iff.1 (h ▸ hsζ)
      have h1 : Tendsto (fun r => τ (c * r)) (𝓝[<] 1) atTop := by
        refine tendsto_atTop.2 fun a => ?_
        have := (tendsto_order.1 hlate).1 a (h ▸ ENNReal.coe_lt_top)
        exact this.mono fun r hr => (ENNReal.coe_lt_coe.1 hr).le
      have h2 : Tendsto (fun t => ‖η t‖) atTop atTop := ExtYu.tendsto_norm_atTop_of_pole (hreg.2 hζ)
      have h3 : Tendsto (fun t => M (η t)) atTop (𝓝 0) := by
        refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
        refine tendsto_atTop_mono (fun t => norm_sub_norm_le _ z0) ?_
        exact tendsto_atTop_add_const_right _ (-‖z0‖) h2
      rw [hc1d, ite_eq_left h]
      refine (h3.comp h1).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with r hr
      exact (hxg r hr).symm
    · have hsc : (s.toNNReal : ℝ≥0∞) = s := ENNReal.coe_toNNReal h
      have h1 : Tendsto (fun r => τ (c * r)) (𝓝[<] 1) (𝓝 s.toNNReal) :=
        ENNReal.tendsto_coe.1 (hsc.symm ▸ hlate)
      have h3 : Tendsto x (𝓝 (s.toNNReal : ℝ)) (𝓝 c1) := by
        have : x s.toNNReal = c1 := by
          simp only [hc1d, ite_eq_right h, hx, hTid _ hsc.le]
        exact this ▸ hxc.tendsto _
      exact h3.comp ((NNReal.continuous_coe.tendsto _).comp h1)
  -- the arc
  have hix : InjOn x (g '' Ioo 0 1) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hxg a ha, hxg b hb] at e
    have := hinj (hEζ (hgs a ha).le) (hEζ (hgs b hb).le) (hMi e)
    simp only [hg, this]
  have hsE : s ≠ ⊤ → s.toNNReal ∈ E := fun h => (ENNReal.coe_toNNReal h).le
  have h01 : M (η 0) ≠ c1 := by
    rw [hc1d]
    split_ifs with h
    · exact inv_ne_zero (sub_ne_zero.2 (hne 0 hzero))
    · intro e
      have h1 := hinj (hEζ hzero) (hEζ (hsE h)) (hMi e)
      rw [← ENNReal.coe_toNNReal h, ← h1, ENNReal.coe_zero] at hs0
      exact lt_irrefl _ hs0
  have hn0 : M (η 0) ∉ x '' (g '' Ioo 0 1) := fun hp => by
    obtain ⟨t, ht0, hts, e⟩ := himg _ hp
    exact ht0.ne' (hinj (hEζ hts.le) (hEζ hzero) (hMi e))
  have hn1 : c1 ∉ x '' (g '' Ioo 0 1) := fun hp => by
    obtain ⟨t, -, hts, e⟩ := himg _ hp
    by_cases h : s = ⊤
    · rw [hc1d, ite_eq_left h] at e
      exact inv_ne_zero (sub_ne_zero.2 (hne t hts.le)) e
    · rw [hc1d, ite_eq_right h] at e
      have h1 := hinj (hEζ hts.le) (hEζ (hsE h)) (hMi e)
      rw [h1, ENNReal.coe_toNNReal h] at hts
      exact lt_irrefl _ hts
  obtain ⟨β, A, hβ⟩ := arcOf_of_limits hgc hgm hxc hc0l hc1l hix h01 hn0 hn1
  have hread : ∀ r ∈ Ioo (0 : ℝ) 1, β r = (Y (c * r) - z0)⁻¹ := fun r hr => by
    rw [A.read r hr, hxg r hr, hpos _ (hcI' r hr)]
  have hYc : ContinuousOn Y (Ioo 0 1) :=
    (hreg.1.comp (hτc.mono Ioo_subset_Ico_self) fun u hu =>
      (hlt u (Ioo_subset_Ico_self hu)).le).congr
      fun u hu => hpos u (Ioo_subset_Ico_self hu)
  have hloc : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ᶠ w in 𝓝 (β ρ), w ∈ M '' (Y '' Ioo 0 1) → w ∈ β '' Icc 0 1 := by
    intro ρ hρ
    have hback : ∀ u ∈ Ioo (0 : ℝ) c, M (Y u) ∈ β '' Icc 0 1 := fun u hu => by
      have hq : u / c ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hu.1 hc0, (div_lt_one hc0).2 hu.2⟩
      refine ⟨u / c, Ioo_subset_Icc_self hq, ?_⟩
      rw [hread _ hq, mul_div_cancel₀ _ hc0.ne']
    rcases htop with h | ⟨h, hτ⟩
    · refine Eventually.of_forall fun w hw => ?_
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hw
      exact hback u (h.symm ▸ hu)
    · have hst : s ≠ ⊤ := hτ ▸ ENNReal.coe_ne_top
      set F := η '' {t | τ c ≤ t ∧ (t : ℝ≥0∞) ≤ ζ} with hF
      have hFc : IsClosed F := N28_2P7.closed_late hreg _
      have hbρ : β ρ = M (η (τ (c * ρ))) := by rw [A.read ρ hρ, hxg ρ hρ]
      have hβ0 : β ρ ≠ 0 := by
        rw [hbρ]
        exact inv_ne_zero (sub_ne_zero.2 (hne _ (hgs ρ hρ).le))
      have hnF : η (τ (c * ρ)) ∉ F := by
        rintro ⟨t, ht, e⟩
        have h1 := hinj ht.2 (hEζ (hgs ρ hρ).le) e
        have h2 := hgs ρ hρ
        rw [← h1, ← hτ, ENNReal.coe_lt_coe] at h2
        exact absurd ht.1 (not_le.2 h2)
      have hback' : ContinuousAt (fun w : ℂ => z0 + w⁻¹) (β ρ) :=
        continuousAt_const.add (continuousAt_inv₀ hβ0)
      have hval : z0 + (β ρ)⁻¹ = η (τ (c * ρ)) := by
        rw [hbρ]
        simp only [hM, inv_inv, add_sub_cancel]
      have hev : ∀ᶠ w in 𝓝 (β ρ), z0 + w⁻¹ ∈ Fᶜ :=
        hback'.eventually_mem (hFc.isOpen_compl.mem_nhds (hval.symm ▸ hnF))
      filter_upwards [hev] with w hw hwY
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hwY
      have hY : z0 + (M (Y u))⁻¹ = Y u := by simp only [hM, inv_inv, add_sub_cancel]
      rw [hY, hpos u (Ioo_subset_Ico_self hu)] at hw
      refine hback u ⟨hu.1, ?_⟩
      by_contra hn
      exact hw ⟨τ u, ⟨hm.monotoneOn ⟨hc0.le, h⟩ (Ioo_subset_Ico_self hu) (not_lt.1 hn),
        (hlt u (Ioo_subset_Ico_self hu)).le⟩, rfl⟩
  have hcl : closure (η '' E) = η '' E := by
    refine IsClosed.closure_eq ?_
    by_cases h : s = ⊤
    · have hζ : ζ = ⊤ := top_le_iff.1 (h ▸ hsζ)
      have e : E = {t : ℝ≥0 | 0 ≤ t ∧ (t : ℝ≥0∞) ≤ ζ} := by
        ext t
        simp [hE, h, hζ]
      rw [e]
      exact N28_2P7.closed_late hreg 0
    · have e : E = Icc 0 s.toNNReal := by
        ext t
        refine ⟨fun ht => ⟨zero_le, ENNReal.coe_le_coe.1 (le_trans ht (ENNReal.coe_toNNReal h).ge)⟩,
          fun ht => (ENNReal.coe_le_coe.2 ht.2).trans (ENNReal.coe_toNNReal h).le⟩
      have h1 : ContinuousOn η (Icc 0 s.toNNReal) := hreg.1.mono (e ▸ hEζ)
      rw [e]
      exact (isCompact_Icc.image_of_continuousOn h1).isClosed
  refine ⟨c, β, ⟨hc0, hc1, ⟨A.cont, A.inj, A.low, A.high, (continuous_const_mul c).continuousOn,
    fun a _ b _ hab => mul_lt_mul_of_pos_left hab hc0, hread⟩, hYc, hloc⟩, fun u hu => ?_, ?_, ?_⟩
  · have huI : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans_le hc1⟩
    exact ⟨τ u, hbef u ⟨hu.1.le, hu.2⟩, (hpos u huI).symm⟩
  · rw [hcl, hβ]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · exact Or.inl rfl
    rcases (show (t : ℝ≥0∞) ≤ s from ht).lt_or_eq with h | h
    · obtain ⟨r, hr, rfl⟩ := hon t (pos_iff_ne_zero.2 ht0) h
      exact Or.inr (Or.inr ⟨g r, mem_image_of_mem g hr, hxg r hr⟩)
    · have hst : s ≠ ⊤ := h ▸ ENNReal.coe_ne_top
      refine Or.inr (Or.inl ?_)
      rw [hc1d, ite_eq_right hst, ← h, ENNReal.toNNReal_coe]
  · rw [hcl, hβ]
    rintro p (rfl | rfl | hp)
    · exact Or.inr ⟨_, ⟨0, hzero, rfl⟩, rfl⟩
    · by_cases h : s = ⊤
      · exact Or.inl (by rw [hc1d, ite_eq_left h])
      · refine Or.inr ?_
        rw [hc1d, ite_eq_right h]
        exact ⟨_, ⟨_, hsE h, rfl⟩, rfl⟩
    · obtain ⟨t, -, hts, rfl⟩ := himg p hp
      exact Or.inr ⟨_, ⟨t, hts.le, rfl⟩, rfl⟩

/-- **The arc of each line.**  A line up to the time `s` is a point, or is covered by one arc
in the chart
    at `z₀`. -/
theorem ae_line_arcs {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p : ℕ}
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) :
    ∀ᵐ ω ∂P, ∀ z0 ∈ H, ∀ i, ∀ s : ℝ≥0∞, s ≤ ζ i ω →
      z0 ∉ closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s}) →
      let Y := (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos
      let K := (fun w => (w - z0)⁻¹) '' closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})
      (closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})).Subsingleton ∨
        ∃ (c : ℝ) (β : ℝ → ℂ), LineData Y z0 c β ∧
          (∀ u ∈ Ioo 0 c, Y u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < s} ∧ 0 ≤ (Y u).im) ∧
          K ⊆ β '' Icc 0 1 ∧ β '' Icc 0 1 ⊆ insert 0 K := by
  have one : ∀ i, ∀ᵐ ω ∂P, ∀ z0 ∈ H, ∀ s : ℝ≥0∞, s ≤ ζ i ω →
      z0 ∉ closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s}) →
      let Y := (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos
      let K := (fun w => (w - z0)⁻¹) '' closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})
      (closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})).Subsingleton ∨
        ∃ (c : ℝ) (β : ℝ → ℂ), LineData Y z0 c β ∧
          (∀ u ∈ Ioo 0 c, Y u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < s} ∧ 0 ≤ (Y u).im) ∧
          K ⊆ β '' Icc 0 1 ∧ β '' Icc 0 1 ⊆ insert 0 K := by
    intro i
    -- a path which is stopped at its start, or a time `0`, gives one point
    have point : ∀ (γ : ℝ≥0 → ℂ) (s : ℝ≥0∞), s = 0 →
        (closure (γ '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})).Subsingleton := fun γ s hs => by
      have : (γ '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s}).Subsingleton := by
        refine Set.Subsingleton.image (fun u hu v hv => ?_) γ
        rw [hs] at hu hv
        have hu' : (u : ℝ≥0∞) = 0 := le_antisymm hu zero_le
        have hv' : (v : ℝ≥0∞) = 0 := le_antisymm hv zero_le
        exact_mod_cast hu'.trans hv'.symm
      rcases this.eq_empty_or_singleton with e | ⟨p, e⟩
      · rw [e, closure_empty]
        exact subsingleton_empty
      · rw [e, closure_singleton]
        exact subsingleton_singleton
    obtain ⟨h', X, -, -, -, -, hlawX, hae⟩ := N5_2Fin.flow_stage hk.1 (hη i)
    by_cases hw : (b.word k (x i) (φ i)).ready
    · have hinj := N7_4Fin.ae_inj_ord (k := k) ⟨hk.1, hk.2.le⟩ hw
      rw [← hlawX.2] at hinj
      filter_upwards [hae, ae_of_ae_map hlawX.1 hinj, N5_2.ae_continuousOn (hη i),
        N5_2.ae_transient hk.1 hw.1 (hη i),
        N5_2Fin.ae_line hk hb hh (A := fun ω => completedTrace (η i ω) (ζ i ω)) (hη i)
          (Eventually.of_forall fun _ => rfl) hw]
        with ω h1 h2 h3 h4 h5 z0 hz0 s hs hz
      obtain ⟨-, hg, hlife, hηX, -⟩ := h1
      obtain ⟨X', -, -, -, hl, hlζ, -⟩ := h5
      have hreg : N5_2.Regular (η i ω) (ζ i ω) := ⟨h3, h4⟩
      have hI : InjOn (η i ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ i ω} := by
        intro a (ha : (a : ℝ≥0∞) ≤ ζ i ω) c (hc : (c : ℝ≥0∞) ≤ ζ i ω) e
        refine h2 (show (a : ℝ≥0∞) ≤ (X ω).life from hlife.symm ▸ ha)
          (show (c : ℝ≥0∞) ≤ (X ω).life from hlife.symm ▸ hc) ?_
        rw [hηX a ha, hηX c hc, e]
      have h00 : η i ω 0 = x i := by
        have h6 := hηX 0 (by simp)
        obtain ⟨⟨h7, -, -⟩, -⟩ := hg
        have h8 : (X ω).η 0 = 0 := by simpa using h7
        rw [h8] at h6
        exact sub_eq_zero.1 h6.symm
      have him : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ i ω → 0 ≤ (η i ω t).im := fun t ht => by
        have h6 := hg.2.1 t (ht.trans_eq hlife.symm)
        rw [hηX t ht] at h6
        simpa using h6
      obtain ⟨τ, R⟩ := N27_4Fin.rides_ct hreg (hI.mono fun t (ht : (t : ℝ≥0∞) < ζ i ω) => ht.le)
        (hlζ ▸ hl) (by rw [h00]; simp) (fun t ht => him t ht.le) k (φ i)
      intro Y K
      rcases eq_or_ne s 0 with hs0 | hs0
      · exact Or.inl (point _ _ hs0)
      obtain ⟨c, β, B, hY, hK1, hK2⟩ := line_arc_of_clock (Y := Y) (z0 := z0) hreg hI
        R.mono R.cont R.zero R.lt
        R.surj R.pos (pos_iff_ne_zero.2 hs0) hs hz
      refine Or.inr ⟨c, β, B, fun u hu => ⟨hY u hu, ?_⟩, hK1, hK2⟩
      obtain ⟨t, ht, e⟩ := hY u hu
      rw [← e]
      exact him t (ht.le.trans hs)
    · filter_upwards [hae] with ω h1 z0 hz0 s hs hz
      obtain ⟨-, -, hlife, -, β, hpath⟩ := h1
      have hζ : ζ i ω = 0 := by
        by_contra hne
        have ht : (((0 : ℝ≥0) : ℝ≥0∞)) < (X ω).life := by
          rw [ENNReal.coe_zero, hlife]
          exact pos_iff_ne_zero.2 hne
        obtain ⟨hw0, hl, hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn, -⟩ := id hpath
        refine hw ⟨N5_2.word_ordered b k (x i) (φ i), ?_⟩
        have h2 := hn 0 ht
        simp only [hw0, hl, hr] at h2
        exact h2
      exact Or.inl (point _ _ (le_antisymm (hs.trans_eq hζ) zero_le))
  filter_upwards [ae_all_iff.2 one] with ω h1 z0 hz0 i s hs hz
  exact h1 i z0 hz0 s hs hz

/-- **Two arcs of lines are apart.** -/
theorem ae_apart_lines (hLP : LinePairFinite) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {p : ℕ} (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ)
    (hgap : ∀ i i', NarrowGap (x i) (x i') (φ i) (φ i'))
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) :
    ∀ᵐ ω ∂P, ∀ z0 ∈ H, ∀ i j, ∀ (c c' : ℝ) (β β' : ℝ → ℂ),
      let Y := (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos
      let Y' := (boundaryPassage k (φ j) (completedTrace (η j ω) (ζ j ω))).pos
      LineData Y z0 c β → LineData Y' z0 c' β' → (∀ u ∈ Ioo 0 c, Y u ≠ z0) → Apart β β' := by
  have line : ∀ i, BoundaryLine k b (x i) (φ i) P h (fun ω => completedTrace (η i ω) (ζ i ω)) :=
    fun i =>
    ⟨((N27_3Fin.measurable_line hk b (x i) (φ i)).comp_aemeasurable hlaw.1).congr
      (N62_6Fin.line_eq_of hk.1 (d := b) (hη i)), η i, ζ i, hη i, EventuallyEq.refl _ _⟩
  have pair : ∀ i j, ∀ᵐ ω ∂P,
      let u := (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos
      let v := (boundaryPassage k (φ j) (completedTrace (η j ω) (ζ j ω))).pos
      (frontier (interior {s | s ∈ Ioo (0 : ℝ) 1 ∧ u s ∈ v '' Ioo (0 : ℝ) 1})).Finite ∧
        {p : ℂ | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, u s = p ∧ v t = p ∧
          ¬∃ F : ℂ ≃ₜ ℂ, Flat F v t ∧ NoSwitch (fun r => (F (u r)).im) s}.Finite := fun i j =>
    hLP k (x i) (x j) (φ i) (φ j) b hk hb (hgap i j) Ω P h hh _ _ (line i) (line j)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (pair i)] with ω h1 z0 hz0 i j c c' β β'
  intro Y Y' B B' hne
  obtain ⟨hfr, hBad⟩ := h1 i j
  have hsub : Ioo (0 : ℝ) c ⊆ Ioo 0 1 := Ioo_subset_Ioo_right B.le
  have hfr' : (frontier (interior (Ioo (0 : ℝ) c ∩ Y ⁻¹' (Y' '' Ioo 0 1)))).Finite := by
    have e : Ioo (0 : ℝ) c ∩ Y ⁻¹' (Y' '' Ioo 0 1) =
        Ioo (0 : ℝ) c ∩ {s | s ∈ Ioo (0 : ℝ) 1 ∧ Y s ∈ Y' '' Ioo (0 : ℝ) 1} := by
      ext s
      exact ⟨fun hs => ⟨hs.1, hsub hs.1, hs.2⟩, fun hs => ⟨hs.1, hs.2.2⟩⟩
    rw [e, interior_inter, isOpen_Ioo.interior_eq]
    refine (Finite.union (Set.toFinite {(0 : ℝ), c}) hfr).subset
      ((frontier_inter_subset _ _).trans ?_)
    rw [frontier_Ioo B.pos]
    exact union_subset_union inter_subset_left inter_subset_right
  refine apart_line isOpen_Ioo (B.cont.mono hsub) (fun r hr => ?_) B.arc B' hne hfr' hBad
    fun r hr u hu e hnb => Or.inr ?_
  · exact ⟨mul_pos B.pos hr.1, mul_lt_of_lt_one_right B.pos hr.2⟩
  · by_contra hF
    exact hnb ⟨r, hsub hr, u, hu, rfl, e.symm, hF⟩

end IGBlueprint.PrintedIV.OneSidedRays
