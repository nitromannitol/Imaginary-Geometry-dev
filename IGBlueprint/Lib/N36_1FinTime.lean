import IGBlueprint.Lib.N36_1FinDefs

/-!
# Node 36.1: times and sides of a small cap

`Follow`: a passage and a gate line with the same visits through a chart, on a closed interval of times.
`exists_follow`: it exists near the contact. `far`: the earlier visits stay away. `flank_short`: a flank of a small cap
is traversed in a short time. `cap_side`: a cap off the receiver lies on the side of one of its boundary points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_1Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N27_3Fin
open N6_3Nest (cdisk isCompact_cdisk halfDisk_sub_cdisk cdisk_sub_closure)

/-- The passage `a` and the gate line `v` have the same visits on `[l, r]`. -/
structure Follow (k : ℝ) (C : GateChart) (a v : Passage) (τ : ℝ → ℝ) (l r : ℝ) : Prop where
  sub : Icc l r ⊆ a.I
  cont : ContinuousOn τ (Icc l r)
  mono : StrictMonoOn τ (Icc l r)
  maps : MapsTo τ (Icc l r) (Ioo 0 1)
  cap : ∀ q ∈ Icc l r, v.pos (τ q) ∈ points C.cap
  pos : ∀ q ∈ Icc l r, C.map (v.pos (τ q)) = a.pos q
  arg : ∀ q ∈ Icc l r, ∀ q' ∈ Icc l r, q < q' → a.offset + chi k * a.arg q q' =
    v.offset + chi k * (v.arg (τ q) (τ q') + C.turn (v.pos (τ q)) (v.pos (τ q')))

variable {k : ℝ} {C : GateChart} {a v : Passage} {τ : ℝ → ℝ} {l r s u : ℝ}

theorem exists_follow (h : C.carries k a s v u) (hv : v.I = Ioo 0 1) :
    ∃ τ : ℝ → ℝ, τ s = u ∧ ContinuousAt τ s ∧ ∀ N ∈ 𝓝 s, ∃ l r, l < s ∧ s < r ∧ Icc l r ⊆ N ∧ Follow k C a v τ l r := by
  obtain ⟨-, I, hI, hIa, τ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨τ, h1, h4.continuousAt hI, fun N hN => ?_⟩
  obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN hI)
  rw [Real.closedBall_eq_Icc] at hsub
  have hs : Icc (s - d) (s + d) ⊆ I := fun q hq => (hsub hq).2
  exact ⟨s - d, s + d, by linarith, by linarith, fun q hq => (hsub hq).1, hs.trans hIa, h4.mono hs, h3.mono hs,
    fun q hq => hv ▸ h2 (hs hq), fun q hq => (h5 q (hs hq)).1, fun q hq => (h5 q (hs hq)).2,
    fun q hq q' hq' hqq => h6 q (hs hq) q' (hs hq') hqq⟩

namespace Follow

theorem lift (h : Follow k C a v τ l r) (hlr : l ≤ r) {y : ℝ} (hy : y ∈ Icc (τ l) (τ r)) :
    ∃ q ∈ Icc l r, τ q = y := intermediate_value_Icc hlr h.cont hy

theorem tend (h : Follow k C a v τ l r) (hs : s ∈ Ioo l r) : Tendsto τ (𝓝 s) (𝓝 (τ s)) :=
  (h.cont.continuousAt (Icc_mem_nhds hs.1 hs.2)).tendsto

theorem tend_gt (h : Follow k C a v τ l r) (hs : s ∈ Ioo l r) : Tendsto τ (𝓝[>] s) (𝓝[>] (τ s)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.tend hs).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs.2] with q hq
  exact h.mono (Ioo_subset_Icc_self hs) ⟨hs.1.le.trans hq.1.le, hq.2.le⟩ hq.1

theorem tend_lt (h : Follow k C a v τ l r) (hs : s ∈ Ioo l r) : Tendsto τ (𝓝[<] s) (𝓝[<] (τ s)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.tend hs).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hs.1] with q hq
  exact h.mono ⟨hq.1.le, hq.2.le.trans hs.2.le⟩ (Ioo_subset_Icc_self hs) hq.2

end Follow

/-- The visits before a fresh one stay away from it. -/
theorem far (h : a.fresh s) (hl : l < s) : ∃ ρ > 0, ∀ q ∈ a.I, q ≤ l → ρ ≤ dist (a.pos q) (a.pos s) := by
  have h1 := h.2.2 (Ioi l) (Ioi_mem_nhds hl)
  obtain ⟨ρ, hρ, h2⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ h1
  refine ⟨ρ, hρ, fun q hq hql => not_lt.1 fun h3 => h2 (mem_ball.2 h3) (subset_closure ⟨q, ⟨⟨hq, ?_⟩, ?_⟩, rfl⟩)⟩
  · exact hql.trans hl.le
  · exact fun h4 => absurd h4 (not_lt.2 hql)

/-- The gate line is away from the contact until `p` and at `p'`. -/
theorem gate_far {x p p' : ℝ} (hv : GoodLine v x) (hp : p < u) (hu : u ∈ Ioo (0 : ℝ) 1) (hp' : p' ∈ Ioo u 1) :
    ∃ ε > 0, (∀ q ∈ Icc 0 p, ε ≤ dist (v.pos q) (v.pos u)) ∧ ε ≤ dist (v.pos p') (v.pos u) := by
  have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have h1 : IsClosed (v.pos '' Icc 0 p) := (isCompact_Icc.image_of_continuousOn
    (hv.cont.mono fun q hq => ⟨hq.1, hq.2.trans_lt (hp.trans hu.2)⟩)).isClosed
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1.isOpen_compl (v.pos u) fun ⟨q, hq, h3⟩ =>
    absurd (hv.inj ⟨hq.1, hq.2.trans_lt (hp.trans hu.2)⟩ hu' h3) (hq.2.trans_lt hp).ne
  have h3 : 0 < dist (v.pos p') (v.pos u) := dist_pos.2 fun h4 =>
    absurd (hv.inj ⟨hu.1.le.trans hp'.1.le, hp'.2⟩ hu' h4) hp'.1.ne'
  exact ⟨min ε (dist (v.pos p') (v.pos u)), lt_min hε h3, fun q hq => (min_le_left _ _).trans
    (not_lt.1 fun h5 => h2 (mem_ball.2 h5) ⟨q, hq, rfl⟩), min_le_right _ _⟩

theorem real_mem_cap {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) : (x : ℂ) ∈ closure (halfDisk 2) :=
  cdisk_sub_closure two_pos ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx⟩

theorem zero_mem_cap : (0 : ℂ) ∈ closure (halfDisk 2) := by
  simpa using real_mem_cap (x := 0) ⟨by norm_num, by norm_num⟩

/-- A flank of a cap which misses the visit `p'` ends before `p'`. -/
theorem flank_short {x p' o w : ℝ} {f : ℂ → ℂ} {e : Side} (hv : GoodLine v x)
    (hf : ContinuousOn f (closure (halfDisk 2))) (h0 : f 0 = v.pos o) (ho : 0 < o) (hw : w < 1) (hop : o < p')
    (hp1 : p' < 1) (hsub : f '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆ v.pos '' Ioc o w)
    (hp : v.pos p' ∉ f '' closure (halfDisk 2)) :
    f '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆ v.pos '' Ioo o p' := by
  rintro _ ⟨_, ⟨y, ⟨hy, hy2⟩, rfl⟩, rfl⟩
  obtain ⟨q, hq, hqy⟩ := hsub ⟨_, ⟨y, ⟨hy, hy2⟩, rfl⟩, rfl⟩
  refine ⟨q, ⟨hq.1, ?_⟩, hqy⟩
  by_contra! hcon
  -- the segment from the corner to the point
  set Q : Set ℂ := (fun c : ℝ => f ((c * y : ℝ) : ℂ)) '' Icc 0 1 with hQ
  have hmem : ∀ c ∈ Icc (0 : ℝ) 1, c * y ∈ Icc (-2 : ℝ) 2 := fun c hc => by
    have := abs_le.2 hy2
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_nonneg hc.1]
    nlinarith [abs_nonneg y, hc.1, hc.2]
  have hQc : IsPreconnected Q := isPreconnected_Icc.image _
    (hf.comp (by fun_prop) fun c hc => real_mem_cap (hmem c hc))
  have hQs : ∀ z ∈ Q, ∃ m ∈ Icc o w, v.pos m = z := by
    rintro _ ⟨c, hc, rfl⟩
    rcases hc.1.eq_or_lt with rfl | hc0
    · exact ⟨o, ⟨le_rfl, hq.1.le.trans hq.2⟩, by simp [h0]⟩
    · have h9 : 0 < e.sign * y := hy
      have h10 := mul_pos hc0 h9
      have h11 : c * y ∈ e.ray := by
        show 0 < e.sign * (c * y)
        linarith [show c * (e.sign * y) = e.sign * (c * y) by ring]
      obtain ⟨m, hm, hm'⟩ := hsub ⟨_, ⟨c * y, ⟨h11, hmem c hc⟩, rfl⟩, rfl⟩
      exact ⟨m, ⟨hm.1.le, hm.2⟩, hm'⟩
  have hpw : p' ≤ w := hcon.trans hq.2
  have cl : ∀ m n, o ≤ m → n ≤ w → IsClosed (v.pos '' Icc m n) := fun m n hm hn =>
    (isCompact_Icc.image_of_continuousOn (hv.cont.mono fun i hi =>
      ⟨ho.le.trans (hm.trans hi.1), hi.2.trans_lt (hn.trans_lt hw)⟩)).isClosed
  obtain ⟨z, hzQ, ⟨m, hm, hmz⟩, n, hn, hnz⟩ := isPreconnected_closed_iff.1 hQc _ _ (cl o p' le_rfl hpw) (cl p' w hop.le le_rfl)
    (fun z hz => by
      obtain ⟨m, hm, rfl⟩ := hQs z hz
      rcases le_total m p' with h | h
      exacts [Or.inl ⟨m, ⟨hm.1, h⟩, rfl⟩, Or.inr ⟨m, ⟨h, hm.2⟩, rfl⟩])
    ⟨v.pos o, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0]⟩, o, ⟨le_rfl, hop.le⟩, rfl⟩
    ⟨v.pos q, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hqy]⟩, q, ⟨hcon, hq.2⟩, rfl⟩
  have h5 : m = n := hv.inj ⟨ho.le.trans hm.1, hm.2.trans_lt hp1⟩
    ⟨(ho.trans hop).le.trans hn.1, hn.2.trans_lt hw⟩ (hmz.trans hnz.symm)
  have h6 : m = p' := le_antisymm hm.2 (h5 ▸ hn.1)
  obtain ⟨c, hc, hcz⟩ := hzQ
  exact hp ⟨_, real_mem_cap (hmem c hc), by rw [← h6, hmz]; exact hcz⟩

/-- Points near a visit where a straightening is real are visits. -/
theorem side_disc {F : Flattening} (hF : F.straight a s) : ∃ N ∈ 𝓝 s, ∀ l r, l < s → s < r → Icc l r ⊆ N →
    ContinuousOn a.pos (Icc l r) →
    ∃ ρ > 0, ∀ z, dist z (a.pos s) < ρ → (F.F z).im = 0 → z ∈ a.pos '' Icc l r := by
  obtain ⟨-, h0, N, hN, h1, h2⟩ := hF
  refine ⟨N, hN, fun l r hl hr hsub hc => ?_⟩
  have m0 := hsub ⟨hl.le, hr.le⟩
  have e0 : (F.F (a.pos s)).re = 0 := by rw [h0]; rfl
  have m1 : (F.F (a.pos l)).re < 0 := e0 ▸ h1 (hsub ⟨le_rfl, (hl.trans hr).le⟩) m0 hl
  have m2 : 0 < (F.F (a.pos r)).re := e0 ▸ h1 m0 (hsub ⟨(hl.trans hr).le, le_rfl⟩) hr
  have hcF : Continuous fun z => (F.F z).re := Complex.continuous_re.comp F.F.continuous
  have h3 : ∀ᶠ z in 𝓝 (a.pos s), (F.F z).re ∈ Ioo (F.F (a.pos l)).re (F.F (a.pos r)).re :=
    hcF.continuousAt.eventually (Ioo_mem_nhds (e0.symm ▸ m1 : (F.F (a.pos l)).re < (F.F (a.pos s)).re)
      (e0.symm ▸ m2 : (F.F (a.pos s)).re < (F.F (a.pos r)).re))
  obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨ρ, hρ, fun z hz him => ?_⟩
  obtain ⟨q, hq, hqz⟩ := intermediate_value_Icc (hl.trans hr).le (hcF.comp_continuousOn hc)
    (Ioo_subset_Icc_self (h4 hz))
  exact ⟨q, hq, F.F.injective (Complex.ext hqz (by rw [h2 q (hsub hq), him]))⟩

/-- **The side of a cap.** -/
theorem cap_side {F : ℂ ≃ₜ ℂ} {g : ℂ → ℂ} {c : ℝ} (hg : ContinuousOn g (closure (halfDisk 2)))
    (hne : ∀ z ∈ halfDisk 2, (F (g z)).im ≠ 0) (hc : c ≠ 0) {ζ : ℂ} (hζ : ζ ∈ closure (halfDisk 2))
    (hpos : 0 < c * (F (g ζ)).im) : ∀ z ∈ halfDisk 2, 0 < c * (F (g z)).im := by
  have hG : ContinuousOn (fun z => c * (F (g z)).im) (closure (halfDisk 2)) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (F.continuous.comp_continuousOn hg))
  obtain ⟨z₀, hz₀, h0⟩ : ∃ z ∈ halfDisk 2, 0 < c * (F (g z)).im := by
    have h1 : ∀ᶠ z in 𝓝[halfDisk 2] ζ, 0 < c * (F (g z)).im :=
      ((hG ζ hζ).mono_left (nhdsWithin_mono ζ subset_closure)).eventually (lt_mem_nhds hpos)
    have : (𝓝[halfDisk 2] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ
    obtain ⟨z, hz, hz'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨z, hz', hz⟩
  intro z hz
  by_contra! hcon
  have hconv : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  obtain ⟨w, hw, hw0⟩ := hconv.isPreconnected.intermediate_value hz hz₀ (hG.mono subset_closure) ⟨hcon, h0.le⟩
  exact hne w hw ((mul_eq_zero.1 hw0).resolve_left hc)

end IGBlueprint.Lib.N36_1Fin
