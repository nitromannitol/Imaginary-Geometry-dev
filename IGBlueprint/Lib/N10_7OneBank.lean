import IGBlueprint.Lib.N10_7Band
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N9_3_WeakStrip
import IGBlueprint.Lib.StageLaw

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal Real

/-! The one-bank test of node 10.7. A region of the strip is bounded off by
points where a chart is high, one bank of it is high, and both ends are
excluded. If the trace has uniform disk bounds at the low points of the other
bank, it is exponentially unlikely to enter the part of the region lying a
margin `D` below the high level. -/

namespace IGBlueprint.Lib.N10_7OneBank

open IGBlueprint IGBlueprint.Lib.N10_7Band

theorem closure_Sopen : closure Sopen = Sclosed := by
  change closure (Complex.im ⁻¹' Ioo (0 : ℝ) π) = Complex.im ⁻¹' Icc (0 : ℝ) π
  rw [Complex.closure_preimage_im, closure_Ioo Real.pi_pos.ne]

theorem isClosed_Sclosed : IsClosed Sclosed :=
  (isClosed_Icc (a := (0 : ℝ)) (b := π)).preimage Complex.continuous_im

theorem convex_Sopen : Convex ℝ Sopen := by
  change Convex ℝ (Complex.imCLM ⁻¹' Ioo (0 : ℝ) π)
  exact (convex_Ioo (0 : ℝ) π).linear_preimage Complex.imCLM.toLinearMap

/-- A point of the closure of the region which is also a limit of points outside
it is a limit of high points. -/
theorem edge_high {F : ℂ → ℂ} {V : Set ℂ} {m : ℝ} (hcont : ContinuousOn F Sclosed)
    (hVo : IsOpen V) (hV : V ⊆ Sopen)
    (hroute : ∀ z ∈ closure V, z ∈ Sopen → z ∉ V → m ≤ (F z).re)
    {p : ℂ} (hp : p ∈ closure V) (hp' : p ∈ closure (Sclosed \ closure V)) :
    m ≤ (F p).re := by
  have hSO : Sopen ⊆ Sclosed := fun z hz => ⟨hz.1.le, hz.2.le⟩
  set H : Set ℂ := Sclosed ∩ (fun z => (F z).re) ⁻¹' Ici m with hH
  have hHc : IsClosed H :=
    (Complex.continuous_re.comp_continuousOn hcont).preimage_isClosed_of_isClosed
      isClosed_Sclosed isClosed_Ici
  have hpH : p ∈ closure H := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set U := Metric.ball p ε ∩ Sopen with hU
    have hUp : IsPreconnected U := ((convex_ball p ε).inter convex_Sopen).isPreconnected
    have h1 : (U ∩ V).Nonempty := by
      obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hp (Metric.ball p ε) Metric.isOpen_ball
        (Metric.mem_ball_self hε)
      exact ⟨v, ⟨hv1, hV hv2⟩, hv2⟩
    have h2 : (U ∩ (closure V)ᶜ).Nonempty := by
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hp' (Metric.ball p ε) Metric.isOpen_ball
        (Metric.mem_ball_self hε)
      have hq3 : q ∈ closure Sopen := by rw [closure_Sopen]; exact hq2.1
      obtain ⟨r, hr1, hr2⟩ := mem_closure_iff.1 hq3 (Metric.ball p ε ∩ (closure V)ᶜ)
        (Metric.isOpen_ball.inter isClosed_closure.isOpen_compl) ⟨hq1, hq2.2⟩
      exact ⟨r, ⟨hr1.1, hr2⟩, hr1.2⟩
    by_contra hcon
    push Not at hcon
    have hsub : U ⊆ V ∪ (closure V)ᶜ := by
      intro r hr
      by_contra hrn
      rw [mem_union, mem_compl_iff, not_or, not_not] at hrn
      have hrH : r ∈ H := ⟨hSO hr.2, hroute r hrn.2 hr.2 hrn.1⟩
      have h3 := hcon r hrH
      have h4 : dist p r < ε := by rw [dist_comm]; exact hr.1
      exact absurd h4 (not_lt.2 h3)
    obtain ⟨r, -, hr1, hr2⟩ :=
      hUp V (closure V)ᶜ hVo isClosed_closure.isOpen_compl hsub h1 h2
    exact hr2 (subset_closure hr1)
  rw [hHc.closure_eq] at hpH
  exact hpH.2

/-- Every low point of the region is joined, inside the low part of its closure,
to the other bank: follow the vertical line through its image until the first
exit. -/
theorem join_bank {F : ℂ → ℂ} {V : Set ℂ} {t : Side} {m b B : ℝ}
    (hF : DifferentiableOn ℂ F Sopen) (hinj : InjOn F Sopen) (hmaps : MapsTo F Sopen Sopen)
    (hcont : ContinuousOn F Sclosed) (hVo : IsOpen V) (hV : V ⊆ Sopen)
    (hroute : ∀ z ∈ closure V, z ∈ Sopen → z ∉ V → m ≤ (F z).re)
    (hbank : ∀ z ∈ closure V, z.im = bankCoord t.opp → m ≤ (F z).re)
    (hB : ∀ z ∈ closure V, B < |z.re| → m ≤ (F z).re) (hb : b < m)
    {z : ℂ} (hz : z ∈ V) (hzb : (F z).re ≤ b) :
    ∃ y ∈ closure V ∩ {w | (F w).re ≤ b}, y.im = bankCoord t ∧
      y ∈ connectedComponentIn (closure V ∩ {w | (F w).re ≤ b}) z := by
  have hSO : Sopen ⊆ Sclosed := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hclV : closure V ⊆ Sclosed := by
    rw [← closure_Sopen]; exact closure_mono hV
  have hopen : ∀ s ⊆ Sopen, IsOpen s → IsOpen (F '' s) := by
    rcases (hF.analyticOnNhd N9_3.isOpen_Sopen).is_constant_or_isOpen convex_Sopen.isPreconnected
      with ⟨c, hc⟩ | h
    · exfalso
      have hπ := Real.pi_gt_three
      have h1 : (I : ℂ) ∈ Sopen := by
        refine ⟨?_, ?_⟩ <;> simp <;> linarith
      have h2 : (2 * I : ℂ) ∈ Sopen := by
        refine ⟨?_, ?_⟩ <;> simp <;> linarith
      have h3 := hinj h1 h2 ((hc _ h1).trans (hc _ h2).symm)
      have h4 := congrArg Complex.im h3
      simp at h4
    · exact h
  set G := Function.invFunOn F V with hG
  have hGV : ∀ y ∈ F '' V, G y ∈ V ∧ F (G y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hGF : ∀ v ∈ V, G (F v) = v := fun v hv =>
    have h := hGV (F v) (mem_image_of_mem F hv)
    hinj (hV h.1) (hV hv) h.2
  have hFVo : IsOpen (F '' V) := hopen V hV hVo
  have hGc : ContinuousOn G (F '' V) := by
    refine (continuousOn_open_iff hFVo).2 fun O hO => ?_
    have h : F '' V ∩ G ⁻¹' O = F '' (V ∩ O) := by
      ext y
      constructor
      · rintro ⟨hy, hyO⟩
        exact ⟨G y, ⟨(hGV y hy).1, hyO⟩, (hGV y hy).2⟩
      · rintro ⟨v, ⟨hv, hvO⟩, rfl⟩
        refine ⟨mem_image_of_mem F hv, ?_⟩
        rw [mem_preimage, hGF v hv]; exact hvO
    rw [h]
    exact hopen _ (inter_subset_left.trans hV) (hVo.inter hO)
  set e : ℝ → ℂ := fun s => F z + (s : ℂ) * I with he
  have hec : Continuous e := by rw [he]; fun_prop
  have here : ∀ s, (e s).re = (F z).re := fun s => by simp [he]
  have heim : ∀ s, (e s).im = (F z).im + s := fun s => by simp [he]
  have he0 : e 0 = F z := by simp [he]
  set J : Set ℝ := {τ | 0 ≤ τ ∧ ∀ s ∈ Icc (0 : ℝ) τ, e s ∈ F '' V} with hJ
  have h0J : (0 : ℝ) ∈ J := by
    refine ⟨le_rfl, fun s hs => ?_⟩
    have : s = 0 := le_antisymm hs.2 hs.1
    rw [this, he0]; exact mem_image_of_mem F hz
  have hJb : BddAbove J := by
    refine ⟨π, fun τ hτ => ?_⟩
    obtain ⟨v, hv, hve⟩ := hτ.2 τ ⟨hτ.1, le_rfl⟩
    have h1 := (hmaps (hV hv)).2
    rw [hve, heim] at h1
    have h2 := (hmaps (hV hz)).1
    linarith
  set τ := sSup J with hτ
  have hτ0 : 0 ≤ τ := le_csSup hJb h0J
  have hbelow : ∀ s ∈ Ico (0 : ℝ) τ, e s ∈ F '' V := by
    intro s hs
    obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup ⟨0, h0J⟩ hs.2
    exact hu.2 s ⟨hs.1, hsu.le⟩
  have hexit : e τ ∉ F '' V := by
    intro hmem
    have hnh : e ⁻¹' (F '' V) ∈ 𝓝 τ := (hFVo.preimage hec).mem_nhds hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnh
    have hin : τ + δ / 2 ∈ J := by
      refine ⟨by linarith, fun s hs => ?_⟩
      rcases lt_or_ge s τ with h | h
      · exact hbelow s ⟨hs.1, h⟩
      · have : s ∈ Metric.ball τ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [hs.2]
        exact hball this
    have := le_csSup hJb hin
    linarith
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exact absurd (show e τ ∈ F '' V by rw [← h, he0]; exact mem_image_of_mem F hz) hexit
  set s : ℕ → ℝ := fun n => τ - τ / ((n : ℝ) + 2) with hs
  have hsmem : ∀ n, s n ∈ Ico (0 : ℝ) τ := fun n => by
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : τ / ((n : ℝ) + 2) ≤ τ :=
      div_le_self hτ0 (by linarith [n.cast_nonneg (α := ℝ)])
    have h4 : 0 < τ / ((n : ℝ) + 2) := div_pos hτpos h2
    simp only [hs]
    exact ⟨by linarith, by linarith⟩
  have hslim : Tendsto s atTop (𝓝 τ) := by
    have h1 : Tendsto (fun n : ℕ => τ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [hs, sub_zero] using tendsto_const_nhds.sub h1
  set x : ℕ → ℂ := fun n => G (e (s n)) with hx
  have hxV : ∀ n, x n ∈ V ∧ F (x n) = e (s n) := fun n => hGV _ (hbelow _ (hsmem n))
  set Q : Set ℂ := closure V ∩ (Icc (-B) B ×ℂ Icc (0 : ℝ) π) with hQ
  have hQc : IsCompact Q :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_left isClosed_closure
  have hxQ : ∀ n, x n ∈ Q := by
    intro n
    have h1 := (hxV n).1
    have h2 : |(x n).re| ≤ B := by
      by_contra hcon
      have := hB _ (subset_closure h1) (not_le.1 hcon)
      rw [(hxV n).2, here] at this
      linarith
    exact ⟨subset_closure h1, abs_le.1 h2, hclV (subset_closure h1)⟩
  obtain ⟨p, hpQ, φ, hφ, hlim⟩ := hQc.tendsto_subseq hxQ
  have hpV : p ∈ closure V := hpQ.1
  have hFp : F p = e τ := by
    have h1 : Tendsto (fun n => F (x (φ n))) atTop (𝓝 (F p)) :=
      (hcont p (hclV hpV)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun n => hclV (subset_closure (hxV _).1)⟩)
    have h2 : Tendsto (fun n => F (x (φ n))) atTop (𝓝 (e τ)) := by
      have h3 := (hec.tendsto τ).comp (hslim.comp hφ.tendsto_atTop)
      exact h3.congr fun n => ((hxV (φ n)).2).symm
    exact tendsto_nhds_unique h1 h2
  have hpre : (F p).re = (F z).re := by rw [hFp, here]
  have hpnV : p ∉ V := fun h => hexit (hFp ▸ mem_image_of_mem F h)
  have hpnS : p ∉ Sopen := fun h => by
    have := hroute p hpV h hpnV
    rw [hpre] at this
    linarith
  have hpim : p.im = bankCoord t := by
    have h1 := hclV hpV
    have h2 : p.im = 0 ∨ p.im = π := by
      rcases h1.1.lt_or_eq with h | h
      · rcases h1.2.lt_or_eq with h' | h'
        · exact absurd ⟨h, h'⟩ hpnS
        · exact Or.inr h'
      · exact Or.inl h.symm
    have h3 : p.im ≠ bankCoord t.opp := fun h => by
      have := hbank p hpV h
      rw [hpre] at this
      linarith
    cases t
    · change p.im = π
      change p.im ≠ 0 at h3
      exact h2.resolve_left h3
    · change p.im = 0
      change p.im ≠ π at h3
      exact h2.resolve_right h3
  set Γ : Set ℂ := (fun u => G (e u)) '' Ico (0 : ℝ) τ with hΓ
  have hΓc : IsPreconnected Γ := by
    refine isPreconnected_Ico.image _ (hGc.comp hec.continuousOn ?_)
    exact fun u hu => hbelow u hu
  have hpΓ : p ∈ closure Γ :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨_, hsmem _, rfl⟩)
  have hΓ' : IsPreconnected (insert p Γ) :=
    hΓc.subset_closure (subset_insert _ _) (insert_subset hpΓ subset_closure)
  have hsub : insert p Γ ⊆ closure V ∩ {w | (F w).re ≤ b} := by
    refine insert_subset ⟨hpV, hpre.le.trans hzb⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have h := hGV _ (hbelow u hu)
    refine ⟨subset_closure h.1, ?_⟩
    change (F (G (e u))).re ≤ b
    rw [h.2, here]; exact hzb
  have hzΓ : z ∈ insert p Γ := by
    refine mem_insert_of_mem _ ⟨0, ⟨le_rfl, hτpos⟩, ?_⟩
    change G (e 0) = z
    rw [he0, hGF z hz]
  exact ⟨p, hsub (mem_insert _ _), hpim,
    hΓ'.subset_connectedComponentIn hzΓ hsub (mem_insert _ _)⟩

/-- The cutoff of the one-bank test is a legal strip function with energy at
most `9π / D`. -/
theorem cutoff {F : ℂ → ℂ} {V : Set ℂ} {h D : ℝ} (hD : 0 < D)
    (hF : DifferentiableOn ℂ F Sopen) (hinj : InjOn F Sopen) (hmaps : MapsTo F Sopen Sopen)
    (hcont : ContinuousOn F Sclosed) (hVo : IsOpen V) (hV : V ⊆ Sopen)
    (hroute : ∀ z ∈ closure V, z ∈ Sopen → z ∉ V → h + D ≤ (F z).re) :
    ∃ f : ℂ → ℝ, ContinuousOn f Sclosed ∧
      (∀ z ∈ closure V, (F z).re ≤ h + D / 4 → f z = 1) ∧
      (∀ z, z ∈ closure V → h + D / 2 ≤ (F z).re → f z = 0) ∧
      (∀ z, z ∉ closure V → f z = 0) ∧ CutoffEnergy SWin f (9 * π / D) := by
  classical
  have hSO : Sopen ⊆ Sclosed := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hclV : closure V ⊆ Sclosed := by
    rw [← closure_Sopen]; exact closure_mono hV
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℝ, g = fun z => N10_7Band.smooth ((h + D / 2 - (F z).re) * (4 / D)) :=
    ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℝ, f = fun z => if z ∈ closure V then g z else 0 := ⟨_, rfl⟩
  have h4D : (0 : ℝ) < 4 / D := by positivity
  have hg0 : ∀ z, h + D / 2 ≤ (F z).re → g z = 0 := fun z hz => by
    rw [hg]
    exact smooth_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) h4D.le)
  have hg1 : ∀ z, (F z).re ≤ h + D / 4 → g z = 1 := fun z hz => by
    rw [hg]
    refine smooth_of_one_le ?_
    rw [mul_div_assoc', le_div_iff₀ hD]; linarith
  have hfV : ∀ z ∈ closure V, f z = g z := fun z hz => by rw [hf]; exact if_pos hz
  have hfn : ∀ z, z ∉ closure V → f z = 0 := fun z hz => by rw [hf]; exact if_neg hz
  have hgc : ContinuousOn g Sclosed := by
    rw [hg]
    exact continuous_smooth.comp_continuousOn
      ((continuousOn_const.sub (Complex.continuous_re.comp_continuousOn hcont)).mul
        continuousOn_const)
  have hfc : ContinuousOn f Sclosed := by
    have h1 : ContinuousOn f (closure V) := (hgc.mono hclV).congr hfV
    have h2 : ContinuousOn f (closure (Sclosed \ closure V)) := by
      refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz => ?_
      by_cases hzV : z ∈ closure V
      · have := edge_high hcont hVo hV hroute hzV hz
        rw [hfV z hzV]; exact hg0 z (by linarith)
      · exact hfn z hzV
    refine (h1.union_of_isClosed h2 isClosed_closure isClosed_closure).mono fun z hz => ?_
    by_cases hzV : z ∈ closure V
    · exact Or.inl hzV
    · exact Or.inr (subset_closure ⟨hz, hzV⟩)
  refine ⟨f, hfc, fun z hz hzr => (hfV z hz).trans (hg1 z hzr),
    fun z hz hzr => (hfV z hz).trans (hg0 z hzr), hfn, ?_⟩
  -- the derivative of the cutoff
  set W : Set ℂ := V ∩ (fun z => (F z).re) ⁻¹' Ioo (h + D / 4) (h + D / 2) with hW
  have hFc : ContinuousOn F Sopen := hF.continuousOn
  have hWo : IsOpen W :=
    (Complex.continuous_re.comp_continuousOn (hFc.mono hV)).isOpen_inter_preimage hVo isOpen_Ioo
  have hWS : W ⊆ Sopen := inter_subset_left.trans hV
  have hgd : ∀ z ∈ Sopen, HasFDerivAt g
      (sd ((h + D / 2 - (F z).re) * (4 / D)) •
        ((4 / D) • -(Complex.reCLM.comp (deriv F z • (1 : ℂ →L[ℝ] ℂ))))) z := by
    intro z hz
    have h1 : HasFDerivAt F (deriv F z • (1 : ℂ →L[ℝ] ℂ)) z :=
      (hF.differentiableAt (N9_3.isOpen_Sopen.mem_nhds hz)).hasDerivAt.complexToReal_fderiv
    have h2 := Complex.reCLM.hasFDerivAt.comp z h1
    have h3 := (h2.const_sub (h + D / 2)).mul_const (4 / D)
    have h4 := (hasDerivAt_smooth ((h + D / 2 - (F z).re) * (4 / D))).comp_hasFDerivAt z h3
    rw [hg]
    exact h4
  have hfz : ∀ z, (∀ᶠ y in 𝓝 z, h + D / 2 ≤ (F y).re ∨ y ∉ closure V) →
      f =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    refine hz.mono fun y hy => ?_
    by_cases hyV : y ∈ closure V
    · rcases hy with hy | hy
      · exact (hfV y hyV).trans (hg0 y hy)
      · exact absurd hyV hy
    · exact hfn y hyV
  have hcase : ∀ z ∈ Sopen, (z ∈ V ∧ f =ᶠ[𝓝 z] g) ∨ (z ∉ V ∧ f =ᶠ[𝓝 z] fun _ => 0) := by
    intro z hz
    by_cases hzV : z ∈ V
    · refine Or.inl ⟨hzV, ?_⟩
      filter_upwards [hVo.mem_nhds hzV] with y hy
      exact hfV y (subset_closure hy)
    refine Or.inr ⟨hzV, hfz z ?_⟩
    by_cases hzc : z ∈ closure V
    · have h1 := hroute z hzc hz hzV
      have h2 : ContinuousAt (fun y => (F y).re) z :=
        Complex.continuous_re.continuousAt.comp
          (hFc.continuousAt (N9_3.isOpen_Sopen.mem_nhds hz))
      filter_upwards [h2.eventually_const_lt (u := h + D / 2) (by linarith)] with y hy
      exact Or.inl hy.le
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzc] with y hy
      exact Or.inr hy
  have hfdiff : DifferentiableOn ℝ f Sopen := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases hcase z hz with ⟨-, he⟩ | ⟨-, he⟩
    · exact (hgd z hz).differentiableAt.congr_of_eventuallyEq he
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq he
  have hgC : ContDiffOn ℝ 1 g Sopen := by
    have hs1 : ContDiff ℝ 1 N10_7Band.smooth := by
      refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_smooth t).differentiableAt, ?_⟩
      have : deriv N10_7Band.smooth = sd := funext fun t => (hasDerivAt_smooth t).deriv
      rw [this]; exact continuous_sd
    rw [hg]
    refine hs1.comp_contDiffOn ?_
    have h1 : ContDiffOn ℝ 1 F Sopen := (hF.contDiffOn N9_3.isOpen_Sopen).restrict_scalars ℝ
    exact (contDiffOn_const.sub (Complex.reCLM.contDiff.comp_contDiffOn h1)).mul contDiffOn_const
  have hfC : ContDiffOn ℝ 1 f Sopen := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    rcases hcase z hz with ⟨-, he⟩ | ⟨-, he⟩
    · exact (hgC.contDiffAt (N9_3.isOpen_Sopen.mem_nhds hz)).congr_of_eventuallyEq he
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he
  set M : ℂ → ℝ := W.indicator fun z => 36 / D ^ 2 * ‖deriv F z‖ ^ 2 with hM
  have hsum : ∀ z ∈ Sopen, (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z I) ^ 2 ≤ M z := by
    intro z hz
    have hM0 : 0 ≤ M z := indicator_nonneg (fun y _ => by positivity) z
    rcases hcase z hz with ⟨hzV, he⟩ | ⟨-, he⟩
    swap
    · rw [he.fderiv_eq]; simpa using hM0
    rw [he.fderiv_eq, (hgd z hz).fderiv]
    set t := (h + D / 2 - (F z).re) * (4 / D) with ht
    have hval : (sd t • ((4 / D) • -(Complex.reCLM.comp (deriv F z • (1 : ℂ →L[ℝ] ℂ)))) :
          ℂ →L[ℝ] ℝ) 1 ^ 2 +
        (sd t • ((4 / D) • -(Complex.reCLM.comp (deriv F z • (1 : ℂ →L[ℝ] ℂ)))) :
          ℂ →L[ℝ] ℝ) I ^ 2 = sd t ^ 2 * (16 / D ^ 2) * ‖deriv F z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    rw [hval]
    by_cases hzW : z ∈ W
    · rw [hM, indicator_of_mem hzW]
      have h1 : sd t ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ (sd_nonneg t) (sd_le t) 2
      have h2 : sd t ^ 2 * (16 / D ^ 2) ≤ 36 / D ^ 2 := by
        refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
        ring
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    · have h1 : sd t = 0 := by
        refine sd_eq_zero ?_
        by_contra hcon
        push Not at hcon
        refine hzW ⟨hzV, ?_, ?_⟩
        · have h2 := hcon.2
          rw [ht, mul_div_assoc', div_lt_one hD] at h2
          change h + D / 4 < (F z).re
          linarith
        · have h2 := hcon.1
          have h3 := pos_of_mul_pos_left h2 h4D.le
          change (F z).re < h + D / 2
          linarith
      rw [h1]
      simpa using hM0
  -- the area formula
  have hfd : ∀ z ∈ W, HasFDerivWithinAt F (fderiv ℝ F z) W z := fun z hz =>
    ((hF.differentiableAt (N9_3.isOpen_Sopen.mem_nhds (hWS hz))).restrictScalars
      ℝ).hasFDerivAt.hasFDerivWithinAt
  have harea : ∫⁻ z in W, ENNReal.ofReal (‖deriv F z‖ ^ 2) ≤ ENNReal.ofReal (D / 4 * π) := by
    have h1 := lintegral_abs_det_fderiv_eq_addHaar_image volume hWo.measurableSet hfd
      (hinj.mono hWS)
    have h2 : ∫⁻ z in W, ENNReal.ofReal (‖deriv F z‖ ^ 2)
        = ∫⁻ z in W, ENNReal.ofReal |(fderiv ℝ F z).det| := by
      refine setLIntegral_congr_fun hWo.measurableSet fun z hz => ?_
      rw [QuantumZipper.abs_det_fderiv_eq_normSq
        (hF.differentiableAt (N9_3.isOpen_Sopen.mem_nhds (hWS hz)))]
    rw [h2, h1]
    have h3 : F '' W ⊆ {w : ℂ | w.re ∈ Icc (h + D / 4) (h + D / 2) ∧ w.im ∈ Icc (0 : ℝ) π} := by
      rintro _ ⟨z, hz, rfl⟩
      have h4 := hmaps (hWS hz)
      exact ⟨⟨hz.2.1.le, hz.2.2.le⟩, h4.1.le, h4.2.le⟩
    refine (measure_mono h3).trans_eq ?_
    rw [volume_rect measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hmeas : Measurable fun z => ‖deriv F z‖ ^ 2 := (measurable_deriv F).norm.pow_const 2
  have hint : IntegrableOn (fun z => ‖deriv F z‖ ^ 2) W := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact harea.trans_lt ENNReal.ofReal_lt_top
  have hintle : ∫ z in W, ‖deriv F z‖ ^ 2 ≤ D / 4 * π := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) harea
  have hMint : IntegrableOn M Sopen := by
    rw [hM, IntegrableOn, integrable_indicator_iff hWo.measurableSet, IntegrableOn,
      Measure.restrict_restrict_of_subset hWS]
    exact hint.const_mul _
  have hMle : ∫ z in Sopen, M z ≤ 9 * π / D := by
    rw [hM, setIntegral_indicator hWo.measurableSet, inter_eq_self_of_subset_right hWS,
      integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hintle (by positivity)).trans_eq ?_
    field_simp
    ring
  have hcw : ∀ w : ℂ, ContinuousOn (fun z => (fderiv ℝ f z w) ^ 2) Sopen := fun w =>
    ((hfC.continuousOn_fderiv_of_isOpen N9_3.isOpen_Sopen le_rfl).clm_apply continuousOn_const).pow 2
  have hi : ∀ w : ℂ, (∀ z ∈ Sopen, (fderiv ℝ f z w) ^ 2 ≤ M z) →
      IntegrableOn (fun z => (fderiv ℝ f z w) ^ 2) Sopen := fun w hw => by
    refine Integrable.mono' hMint ((hcw w).aestronglyMeasurable N9_3.isOpen_Sopen.measurableSet) ?_
    refine (ae_restrict_iff' N9_3.isOpen_Sopen.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hw z hz
  have hi1 := hi 1 fun z hz =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans (hsum z hz)
  have hiI := hi I fun z hz =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hsum z hz)
  refine ⟨_, _, N9_3.WeakStrip hfC 1 hi1, N9_3.WeakStrip hfC I hiI, ?_⟩
  rw [N9_3.points_SWin]
  refine le_trans ?_ hMle
  exact setIntegral_mono_on (hi1.add hiI) hMint N9_3.isOpen_Sopen.measurableSet hsum

/-- **The one-bank test.** -/
theorem one_bank (C a : ℝ) (hC : 0 < C) (ha : 0 < a) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (k : ℝ) (w : Word), ordinary k → w.ready →
    ∀ (F : ℂ → ℂ) (V : Set ℂ) (t : Side) (h D : ℝ),
      DifferentiableOn ℂ F Sopen → InjOn F Sopen → MapsTo F Sopen Sopen →
      ContinuousOn F Sclosed → IsOpen V → V ⊆ Sopen →
      (∀ z ∈ closure V, z ∈ Sopen → z ∉ V → h + D ≤ (F z).re) →
      (∀ z ∈ closure V, z.im = bankCoord t.opp → h + D ≤ (F z).re) →
      (∃ B : ℝ, ∀ z ∈ closure V, B < |z.re| → h + D ≤ (F z).re) →
      (∀ x ∈ closure V, x.im = bankCoord t → (F x).re ≤ h + D / 2 →
        ∀ ρ ∈ Ioo (0 : ℝ) 1,
          (chordal k w).real {γ | enters γ (Metric.ball x ρ)} ≤ C * ρ ^ a) →
      (chordal k w).real {γ | enters γ {z ∈ closure V | (F z).re ≤ h}}
        ≤ K * Real.exp (-c * D) := by
  obtain ⟨C₀, hC₀, hext⟩ := Lib.N10_2Ext.exists_ext
  obtain ⟨K, c, hK, hc, H⟩ := Lib.N10_2.n10_2_of_ext hC₀ hext C a hC ha
  have hπ := Real.pi_pos
  refine ⟨max K (Real.exp c), c / (9 * π), lt_max_of_lt_left hK, by positivity, ?_⟩
  intro k w hk hw F V t h D hF hinj hmaps hcont hVo hV hroute hbank ⟨B, hB⟩ hdisk
  haveI : IsProbabilityMeasure (chordal k w) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  rcases lt_or_ge D (9 * π) with hD | hD
  · refine measureReal_le_one.trans ?_
    have h1 : c / (9 * π) * D ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hD.le hc.le
    calc (1 : ℝ) = Real.exp c * Real.exp (-c) := by rw [← Real.exp_add]; simp
      _ ≤ max K (Real.exp c) * Real.exp (-(c / (9 * π)) * D) :=
        mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (by rw [neg_mul]; linarith))
          (Real.exp_pos _).le (le_max_of_le_left hK.le)
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  obtain ⟨f, hfc, hf1, hf0, hfn, hfe⟩ :=
    cutoff hD0 hF hinj hmaps hcont hVo hV hroute
  have hclV : closure V ⊆ Sclosed := by
    rw [← closure_Sopen]; exact closure_mono hV
  set A : Set ℂ := closure V ∩ {z | (F z).re ≤ h + D / 4} with hA
  have hAc : IsClosed A := by
    have h1 := (Complex.continuous_re.comp_continuousOn (hcont.mono hclV)).preimage_isClosed_of_isClosed
      isClosed_closure (isClosed_Iic (a := h + D / 4))
    exact h1
  set R : StripTest := ⟨A, univ, f, 9 * π / D, t⟩ with hR
  have hvalid : R.valid := by
    refine ⟨isOpen_univ, inter_subset_left.trans hclV, hAc, hfc,
      fun z hz => hf1 z hz.1 hz.2, ?_, fun z _ hz => absurd (mem_univ z) hz, ⟨B, ?_⟩, ?_,
      (by positivity : (0 : ℝ) ≤ 9 * π / D), hfe⟩
    · intro z _ hz
      by_cases hzV : z ∈ closure V
      · have := hbank z hzV hz
        exact hf0 z hzV (by linarith)
      · exact hfn z hzV
    · intro z _ hz
      by_cases hzV : z ∈ closure V
      · have := hB z hzV hz
        exact hf0 z hzV (by linarith)
      · exact hfn z hzV
    · intro z hz
      change z ∈ A at hz
      change ∃ y ∈ A, y.im = bankCoord t ∧ y ∈ connectedComponentIn A z
      by_cases hzV : z ∈ V
      · exact join_bank (m := h + D) (B := B) hF hinj hmaps hcont hVo hV hroute hbank hB
          (by linarith) hzV hz.2
      have hz1 : z.im = bankCoord t := by
        have h1 := hclV hz.1
        have h2 : (F z).re ≤ h + D / 4 := hz.2
        have h3 : z ∉ Sopen := fun hzS => by
          have := hroute z hz.1 hzS hzV
          linarith
        have h4 : z.im = 0 ∨ z.im = π := by
          rcases h1.1.lt_or_eq with h5 | h5
          · rcases h1.2.lt_or_eq with h6 | h6
            · exact absurd ⟨h5, h6⟩ h3
            · exact Or.inr h6
          · exact Or.inl h5.symm
        have h7 : z.im ≠ bankCoord t.opp := fun h8 => by
          have := hbank z hz.1 h8
          linarith
        cases t
        · change z.im = π
          change z.im ≠ 0 at h7
          exact h4.resolve_left h7
        · change z.im = 0
          change z.im ≠ π at h7
          exact h4.resolve_right h7
      exact ⟨z, hz, hz1, mem_connectedComponentIn hz⟩
  have hdisks : R.disks (chordal k w) C a := by
    intro x hx hxim ρ hρ
    have h1 : (F x).re ≤ h + D / 4 := hx.2
    exact hdisk x hx.1 hxim (by linarith) ρ hρ
  have hE1 : 9 * π / D ≤ 1 := (div_le_one hD0).2 hD
  have h2 := (H k w hk hw (ι := Unit) (fun _ => R) (9 * π / D) (by positivity) hE1
    (fun _ => ⟨hvalid, hdisks⟩) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun F' => by
      have h3 : F'.card ≤ 1 := Finset.card_le_univ F'
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_of_le_one_left ?_ (by exact_mod_cast h3)
      change (0 : ℝ) ≤ 9 * π / D
      positivity)).2 (by positivity)
  have hsub : {γ : Curve | enters γ {z ∈ closure V | (F z).re ≤ h}}
      ⊆ {γ | ∃ _ : Unit, enters γ R.area} := by
    rintro γ ⟨z, hz1, hz2, hz3⟩
    exact ⟨(), z, hz1, hz2, show (F z).re ≤ h + D / 4 by linarith⟩
  refine (measureReal_mono hsub).trans (h2.trans ?_)
  refine mul_le_mul (le_max_left _ _) (le_of_eq (congrArg _ ?_)) (Real.exp_pos _).le
    (le_max_of_le_left hK.le)
  field_simp

end IGBlueprint.Lib.N10_7OneBank
