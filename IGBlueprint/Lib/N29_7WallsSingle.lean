import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N27_5BankRay
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_1Z
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N27_1PrefixPath

/-! Times at which a ray is visited only once are open and dense, and at such a time the
old line is isolated. -/

set_option autoImplicit false

open Set Filter Topology Metric Complex
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5

/-- The point of time `s` is visited at no other time before `t`. -/
def Single (e : PlaneRay) (t s : ℝ) : Prop := ∀ u ≤ t, e.η u = e.η s → u = s

theorem continuous_eta {e : PlaneRay} (h : N27_5.GoodRay e) : Continuous e.η := by
  have he : e.η = fun u => Complex.exp (e.tipLog u) := funext fun u => (h.exp_tip u).symm
  rw [he]
  exact Complex.continuous_exp.comp h.cont_tip

theorem eta_ne {e : PlaneRay} (h : N27_5.GoodRay e) (s : ℝ) : e.η s ≠ 0 := h.log.ne s

/-- Early times are too close to the origin to revisit a compact piece of the ray. -/
theorem exists_early_bound {e : PlaneRay} (h : N27_5.GoodRay e) (α β : ℝ) :
    ∃ M : ℝ, ∀ s ∈ Icc α β, ∀ u, e.η u = e.η s → M ≤ u := by
  rcases (Icc α β).eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun s hs => by simp [he] at hs⟩
  obtain ⟨s₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne (continuous_eta h).norm.continuousOn
  have hpos : 0 < ‖e.η s₀‖ := norm_pos_iff.2 (eta_ne h s₀)
  have h0 : Tendsto e.η atBot (𝓝 0) := (h.generated 0).1
  obtain ⟨M, hM⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h0 _ hpos)
  refine ⟨M, fun s hs u hu => ?_⟩
  by_contra hlt
  have h1 := hM u (not_le.1 hlt).le
  rw [dist_zero_right, hu] at h1
  exact absurd h1 (not_lt.2 (hmin hs))

theorem isClosed_partner {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {C : Set ℝ} (hC : IsCompact C) (α β : ℝ) :
    IsClosed {s ∈ Icc α β | ∃ u ∈ C, f u = g s} := by
  have he : {s ∈ Icc α β | ∃ u ∈ C, f u = g s}
      = Prod.fst '' ((Icc α β ×ˢ C) ∩ {x : ℝ × ℝ | f x.2 = g x.1}) := by
    ext s
    constructor
    · rintro ⟨hs, u, hu, hfu⟩
      exact ⟨(s, u), ⟨⟨hs, hu⟩, hfu⟩, rfl⟩
    · rintro ⟨⟨s', u⟩, ⟨⟨hs, hu⟩, hfu⟩, rfl⟩
      exact ⟨hs, u, hu, hfu⟩
  rw [he]
  exact (((isCompact_Icc.prod hC).inter_right
    (isClosed_eq (hf.comp continuous_snd) (hg.comp continuous_fst))).image
      continuous_fst).isClosed

theorem exists_injOn_eta {e : PlaneRay} (h : N27_5.GoodRay e) (s : ℝ) :
    ∃ δ > 0, InjOn e.η (Icc (s - δ) (s + δ)) := by
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 h.cont_tip.continuousAt 1 one_pos
  refine ⟨δ / 2, by positivity, fun x hx y hy hxy => ?_⟩
  have hmem : ∀ z ∈ Icc (s - δ / 2) (s + δ / 2), e.tipLog z ∈ ball (e.tipLog s) 1 := by
    intro z hz
    refine hb ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  refine h.inj_tip (N29_1.exp_injOn_ball _ (hmem x hx) (hmem y hy) ?_)
  rw [h.exp_tip, h.exp_tip, hxy]

theorem eventually_single {e : PlaneRay} (h : N27_5.GoodRay e) {t s : ℝ} (hst : s < t)
    (hs : Single e t s) : ∀ᶠ s' in 𝓝 s, Single e t s' := by
  obtain ⟨δ, hδ, hinj⟩ := exists_injOn_eta h s
  obtain ⟨M, hM⟩ := exists_early_bound h (s - δ) (s + δ)
  set C : Set ℝ := Icc M (s - δ) ∪ Icc (s + δ) t with hC
  have hCc : IsCompact C := isCompact_Icc.union isCompact_Icc
  have hF := isClosed_partner (continuous_eta h) (continuous_eta h) hCc (s - δ) (s + δ)
  have hsF : s ∉ {s' ∈ Icc (s - δ) (s + δ) | ∃ u ∈ C, e.η u = e.η s'} := by
    rintro ⟨_, u, hu, he⟩
    have hut : u ≤ t := by
      rcases hu with hu | hu
      · linarith [hu.2]
      · exact hu.2
    have := hs u hut he
    rcases hu with hu | hu
    · linarith [hu.2]
    · linarith [hu.1]
  have hnear : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo (s - δ) (s + δ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hF.isOpen_compl.mem_nhds hsF, hnear] with s' h1 h2
  intro u hut he
  by_contra hne
  have hs' : s' ∈ Icc (s - δ) (s + δ) := Ioo_subset_Icc_self h2
  have huM := hM s' hs' u he
  refine h1 ⟨hs', u, ?_, he⟩
  by_cases h3 : u ≤ s - δ
  · exact Or.inl ⟨huM, h3⟩
  by_cases h4 : s + δ ≤ u
  · exact Or.inr ⟨h4, hut⟩
  exact absurd (hinj ⟨(not_le.1 h3).le, (not_le.1 h4).le⟩ hs' he) hne

theorem trace_eq_of_subset {e : PlaneRay} {r r' : ℝ} (hr : r ≤ r')
    (hsub : e.η '' Icc r r' ⊆ e.η '' Iic r) : e.trace r' = e.trace r := by
  unfold PlaneRay.trace
  congr 1
  refine Subset.antisymm ?_ (image_mono (Iic_subset_Iic.2 hr))
  rintro _ ⟨u, hu, rfl⟩
  rcases le_or_gt u r with h1 | h1
  · exact ⟨u, h1, rfl⟩
  · exact hsub ⟨u, ⟨h1.le, hu⟩, rfl⟩

/-- The ray cannot retrace a whole time interval, since capacity increases strictly. -/
theorem exists_single {e : PlaneRay} (h : N27_5.GoodRay e) {t α β : ℝ} (hαβ : α < β) (hβ : β ≤ t) :
    ∃ s ∈ Ioo α β, Single e t s := by
  obtain ⟨M, hM⟩ := exists_early_bound h α β
  let w : ℤ → ℂ := fun k => (k : ℂ) * (2 * π * I)
  let F : ℤ → Set ℝ := fun k =>
    {s ∈ Icc α β | ∃ u ∈ Icc M t, k ≠ 0 ∧ e.tipLog u = e.tipLog s + w k}
  have hcl : ∀ (C : Set ℝ), IsCompact C → ∀ (k : ℤ) (a b : ℝ),
      IsClosed {s ∈ Icc a b | ∃ u ∈ C, e.tipLog u = e.tipLog s + w k} := fun C hC k a b =>
    isClosed_partner h.cont_tip (h.cont_tip.add continuous_const) hC a b
  have hFc : ∀ k, IsClosed (F k) := by
    intro k
    by_cases hk : k = 0
    · have : F k = ∅ := by
        refine eq_empty_of_forall_notMem fun s hs => ?_
        obtain ⟨_, u, _, h1, _⟩ := hs
        exact h1 hk
      rw [this]
      exact isClosed_empty
    · have : F k = {s ∈ Icc α β | ∃ u ∈ Icc M t, e.tipLog u = e.tipLog s + w k} := by
        ext s
        simp [F, hk]
      rw [this]
      exact hcl _ isCompact_Icc k α β
  have hdense : ∀ k, Dense (F k)ᶜ := by
    intro k
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra hne
    obtain ⟨s₁, hs₁⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 isOpen_interior s₁ hs₁
    set a := s₁ with ha
    set b := s₁ + ρ / 2 with hbdef
    have hab : a < b := by
      rw [ha, hbdef]
      linarith
    have hsub : Icc a b ⊆ F k := by
      intro s hs
      refine interior_subset (hb ?_)
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hk : k ≠ 0 := by
      obtain ⟨_, u, _, h1, _⟩ := hsub (left_mem_Icc.2 hab.le)
      exact h1
    have hch : ∀ s, ∃ u, s ∈ Icc a b → u ∈ Icc M t ∧ e.tipLog u = e.tipLog s + w k := by
      intro s
      by_cases hs : s ∈ Icc a b
      · obtain ⟨_, u, hu, _, he⟩ := hsub hs
        exact ⟨u, fun _ => ⟨hu, he⟩⟩
      · exact ⟨0, fun h1 => absurd h1 hs⟩
    choose φ hφ using hch
    have hφc : ContinuousOn φ (Icc a b) := by
      rw [continuousOn_iff_isClosed]
      intro T hT
      refine ⟨{s ∈ Icc a b | ∃ u ∈ T ∩ Icc M t, e.tipLog u = e.tipLog s + w k},
        hcl _ (isCompact_Icc.inter_left hT) k a b, ?_⟩
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h2, φ s, ⟨h1, (hφ s h2).1⟩, (hφ s h2).2⟩, h2⟩
      · rintro ⟨⟨_, u, hu, he⟩, h2⟩
        have : u = φ s := h.inj_tip (he.trans (hφ s h2).2.symm)
        exact ⟨show φ s ∈ T from this ▸ hu.1, h2⟩
    have hφinj : InjOn φ (Icc a b) := by
      intro x hx y hy hxy
      have h1 := (hφ x hx).2
      rw [hxy, (hφ y hy).2] at h1
      exact (h.inj_tip (add_right_cancel h1)).symm
    have hw0 : w k ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hk) Complex.two_pi_I_ne_zero
    have hφne : ∀ s ∈ Icc a b, φ s ≠ s := by
      intro s hs he
      have h1 := (hφ s hs).2
      rw [he] at h1
      exact hw0 (left_eq_add.1 h1)
    have hη : ∀ s ∈ Icc a b, e.η (φ s) = e.η s := by
      intro s hs
      rw [← h.exp_tip, ← h.exp_tip, (hφ s hs).2, Complex.exp_add]
      have : Complex.exp (w k) = 1 := Complex.exp_int_mul_two_pi_mul_I k
      rw [this, mul_one]
    have haab : a ∈ Icc a b := left_mem_Icc.2 hab.le
    set δ := |φ a - a| with hδdef
    have hδ : 0 < δ := abs_pos.2 (sub_ne_zero.2 (hφne a haab))
    obtain ⟨ε, hε, hε'⟩ := Metric.continuousWithinAt_iff.1 (hφc a haab) (δ / 3) (by positivity)
    set c := min b (a + min (ε / 2) (δ / 4)) with hcdef
    have hm : 0 < min (ε / 2) (δ / 4) := lt_min (by positivity) (by positivity)
    have hac : a < c := lt_min hab (by linarith)
    have hcb : c ≤ b := min_le_left _ _
    have hcε : c ≤ a + ε / 2 := (min_le_right _ _).trans (by linarith [min_le_left (ε / 2) (δ / 4)])
    have hcδ : c ≤ a + δ / 4 := (min_le_right _ _).trans (by linarith [min_le_right (ε / 2) (δ / 4)])
    have hsubc : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
    have hnear : ∀ s ∈ Icc a c, |φ s - φ a| < δ / 3 := by
      intro s hs
      have h1 : dist s a < ε := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      have h2 := hε' (hsubc hs) h1
      rwa [Real.dist_eq] at h2
    have hcc : c ∈ Icc a c := right_mem_Icc.2 hac.le
    have haac : a ∈ Icc a c := left_mem_Icc.2 hac.le
    rcases le_or_gt a (φ a) with hcase | hcase
    · have hδe : δ = φ a - a := by rw [hδdef, abs_of_nonneg (sub_nonneg.2 hcase)]
      have hfar : ∀ s ∈ Icc a c, c < φ s := by
        intro s hs
        have h1 := (abs_lt.1 (hnear s hs)).1
        linarith
      set m₁ := min (φ a) (φ c) with hm₁
      set m₂ := max (φ a) (φ c) with hm₂
      have hm12 : m₁ < m₂ :=
        min_lt_max.2 fun he => hac.ne (hφinj (hsubc haac) (hsubc hcc) he)
      have hcm : c < m₁ := lt_min (hfar a haac) (hfar c hcc)
      have hm2t : m₂ ≤ t :=
        max_le (hφ a haab).1.2 (hφ c (hsubc hcc)).1.2
      have htr : e.trace m₂ = e.trace m₁ := by
        refine trace_eq_of_subset hm12.le ?_
        rintro _ ⟨u, hu, rfl⟩
        have hivt : uIcc (φ a) (φ c) ⊆ φ '' uIcc a c :=
          intermediate_value_uIcc (by rw [uIcc_of_le hac.le]; exact hφc.mono hsubc)
        obtain ⟨s, hs, he⟩ := hivt (show u ∈ uIcc (φ a) (φ c) from hu)
        rw [uIcc_of_le hac.le] at hs
        refine ⟨s, ?_, ?_⟩
        · exact hs.2.trans hcm.le
        · rw [← he, hη s (hsubc hs)]
      exact hm12.ne' (N27_1.PrefixPath.time_eq_of_trace_eq h.generated h.generated htr)
    · have hδe : δ = a - φ a := by
        rw [hδdef, abs_of_neg (sub_neg.2 hcase), neg_sub]
      have htr : e.trace c = e.trace a := by
        refine trace_eq_of_subset hac.le ?_
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨φ s, ?_, hη s (hsubc hs)⟩
        have h1 := (abs_lt.1 (hnear s hs)).2
        exact (show φ s ≤ a by linarith)
      exact hac.ne' (N27_1.PrefixPath.time_eq_of_trace_eq h.generated h.generated htr)
  have hD : Dense (⋂ k, (F k)ᶜ) :=
    dense_iInter_of_isOpen (fun k => (hFc k).isOpen_compl) hdense
  obtain ⟨s, hsF, hsI⟩ := hD.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hαβ) |>.imp
    fun s hs => (⟨hs.2, hs.1⟩ : s ∈ ⋂ k, (F k)ᶜ ∧ s ∈ Ioo α β)
  refine ⟨s, hsI, fun u hut he => ?_⟩
  have he' : Complex.exp (e.tipLog u) = Complex.exp (e.tipLog s) := by
    rw [h.exp_tip, h.exp_tip, he]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he'
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    exact h.inj_tip hk
  have huM := hM s (Ioo_subset_Icc_self hsI) u he
  exact absurd ⟨Ioo_subset_Icc_self hsI, u, ⟨huM, hut⟩, hk0, hk⟩ (mem_iInter.1 hsF k)

/-- At a time visited once the old line is isolated in its past. -/
theorem isolated_single {e : PlaneRay} (h : N27_5.GoodRay e) (i : ℤ) {t s : ℝ} (hst : s < t)
    (hs : Single e t s) : (oldLine (e.addIndex i) t).isolatedIn (Iic t) s := by
  have hpos : (oldLine (e.addIndex i) t).pos = e.η := funext (h.oldLine_pos i t)
  refine ⟨?_, hst.le, fun N hN hmem => ?_⟩
  · set a : Passage := ⟨univ, e.tipLog, logSecants univ e.tipLog, 0⟩ with ha
    have harc : (a.project 0).localArc s :=
      N29_1.project_localArc_of_logSecants (a := a) rfl (properLine_tipLog h.log h.cont_tip) rfl 0 s
    obtain ⟨d, hd, _, hc, hinj, hsc, hsa⟩ := harc
    have hapos : (a.project 0).pos = e.η := by
      funext u
      show Complex.exp (e.tipLog u) + 0 = e.η u
      rw [add_zero, h.exp_tip]
    rw [hapos] at hc hinj hsa
    set d' := min d ((t - s) / 2) with hd'
    have hd'0 : 0 < d' := lt_min hd (by linarith)
    have hsub : Icc (s - d') (s + d') ⊆ Icc (s - d) (s + d) :=
      Icc_subset_Icc (by linarith [min_le_left d ((t - s) / 2)])
        (by linarith [min_le_left d ((t - s) / 2)])
    have hle : ∀ u ∈ Icc (s - d') (s + d'), u ≤ t := fun u hu => by
      have := min_le_right d ((t - s) / 2)
      linarith [hu.2]
    have hsec : secantDomain (Icc (s - d') (s + d')) ⊆ secantDomain (Icc (s - d) (s + d)) :=
      fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩
    have harg : ∀ q ∈ secantDomain (Icc (s - d') (s + d')),
        (oldLine (e.addIndex i) t).arg q.1 q.2 = (a.project 0).arg q.1 q.2 + i * (2 * π) := by
      intro q hq
      exact h.oldLine_arg i hq.2.2 (hle _ hq.2.1)
    refine ⟨d', hd'0, fun u hu => hle u hu, ?_, ?_, ?_, fun q hq => ?_⟩
    · rw [hpos]; exact hc.mono hsub
    · rw [hpos]; exact hinj.mono hsub
    · exact ((hsc.mono hsec).add continuousOn_const).congr fun q hq => harg q hq
    · rw [harg q hq, hpos]
      exact (argOf_add_int_mul i).2 (hsa q (hsec hq))
  · rw [hpos] at hmem
    obtain ⟨M, hM⟩ := exists_early_bound h s s
    have h0 : Tendsto e.η atBot (𝓝 0) := (h.generated 0).1
    have hη0 : 0 < ‖e.η s‖ := norm_pos_iff.2 (eta_ne h s)
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ u ≤ t₀, ‖e.η u‖ ≤ ‖e.η s‖ / 2 := by
      have := Metric.tendsto_nhds.1 h0 (‖e.η s‖ / 2) (by positivity)
      obtain ⟨t₀, h₀⟩ := eventually_atBot.1 this
      exact ⟨t₀, fun u hu => by simpa [dist_zero_right] using (h₀ u hu).le⟩
    have hsub : e.η '' (Iic t \ N)
        ⊆ closedBall (0:ℂ) (‖e.η s‖ / 2) ∪ e.η '' (Icc t₀ t \ interior N) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases le_or_gt u t₀ with h4 | h4
      · exact Or.inl (by rw [mem_closedBall, dist_zero_right]; exact ht₀ u h4)
      · exact Or.inr ⟨u, ⟨⟨h4.le, hu.1⟩, fun hi => hu.2 (interior_subset hi)⟩, rfl⟩
    have hcl2 : IsClosed (e.η '' (Icc t₀ t \ interior N)) :=
      ((isCompact_Icc.diff isOpen_interior).image (continuous_eta h)).isClosed
    rcases closure_minimal hsub (isClosed_closedBall.union hcl2) hmem with h4 | ⟨u, hu, he⟩
    · rw [mem_closedBall, dist_zero_right] at h4
      linarith
    · have := hs u hu.1.2 he
      exact hu.2 (this ▸ mem_interior_iff_mem_nhds.2 hN)

end IGBlueprint.Lib.N29_7
