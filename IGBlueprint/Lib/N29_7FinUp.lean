import IGBlueprint.Lib.N29_7FinEnds

/-! A calibrated turn carries the argument of the middle line without an additional turn. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

attribute [local irreducible] pkArg

variable {e : PlaneRay} {l : Lens} {F : ℂ → ℂ} {τ σ : ℝ → ℝ} {T : ℂ → ℂ → ℝ} {P Q : ℂ} {m : ℝ}

/-- The limit at the pair of ends, as a hypothesis. -/
def LimAt (F : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (m : ℝ) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∃ R > r, ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, ‖z‖ < r → R < ‖w‖ →
    |Mf F T (z, w) - m| < ε

theorem Rect.close {f : ℝ → ℂ} {q M : ℝ} {K : ℝ × ℝ → ℝ} (hK : Rect f q M K) {s₀ s₁ : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ < q)
    (h2 : M < s₁) (h3 : s₁ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 q, ∀ t ∈ Icc M 1, |s - s₀| < δ → |t - s₁| < δ → |K (s, t) - K (s₀, s₁)| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hK.cont (s₀, s₁) ⟨⟨h0, h1.le⟩, ⟨h2.le, h3⟩⟩) ε hε
  refine ⟨δ, hδ, fun s hs t ht hs' ht' => ?_⟩
  have := h (x := (s, t)) ⟨hs, ht⟩ (by rw [Prod.dist_eq]; exact max_lt hs' ht')
  rwa [Real.dist_eq] at this

/-- **The secant argument of the first line between the ends of a lens.** -/
theorem wall_value (C : Cellmap e F τ σ T) (hcal : ∀ u v : ℝ, 0 < u → u < v → T u v = arc e (τ u) (τ v))
    {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (hs₁ : s₁ ≤ 1)
    (hE : EndsAt F (lineArc e.tipLog s₀) (lineArc e.tipLog s₁)) (hm : LimAt F T m)
    {q M : ℝ} (h0 : 0 < q) (hqM : q < M) (h1 : M < 1) (hq : s₀ < q) (hM : M < s₁) {K : ℝ × ℝ → ℝ}
    (hK : Rect e.tipLog q M K) : K (s₀, s₁) = m := by
  have hf := C.fine.line
  have hs₀I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀, (hq.trans (hqM.trans h1)).le⟩
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨(h0.trans (hqM.trans hM)).le, hs₁⟩
  choose T' hT1 hT2 using fun x : ℝ => N29_5Fin.exists_lt (τ x)
  have harc : ∀ x > 0, lineArc e.tipLog (T' x) = pk (F x) := fun x hx => by
    rw [lineArc_mid (hT1 x), hT2, C.wall.right x hx]
  have hS : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ closure H \ {0} := fun x hx => ⟨ofReal_clH x, by simpa using hx.ne'⟩
  have hl0 : Tendsto T' (𝓝[>] 0) (𝓝 s₀) := by
    refine time_tendsto hf hs₀I (Eventually.of_forall fun x => Ioo_subset_Icc_self (hT1 x)) ?_
    have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[closure H \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx using hS x hx
    refine (hE.start.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (harc x hx).symm
  have hl1 : Tendsto T' atTop (𝓝 s₁) := by
    refine time_tendsto hf hs₁I (Eventually.of_forall fun x => Ioo_subset_Icc_self (hT1 x)) ?_
    have h2 : Tendsto (fun x : ℝ => (x : ℂ)) atTop (comap norm atTop ⊓ 𝓟 (closure H \ {0})) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
      · refine tendsto_abs_atTop_atTop.congr fun x => ?_
        simp
      · filter_upwards [eventually_gt_atTop 0] with x hx using hS x hx
    refine (hE.finish.comp h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using (harc x hx).symm
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨r, hr, R, hR, h2⟩ := hm (ε / 2) (by linarith)
  obtain ⟨δ, hδ, h3⟩ := hK.close hs₀ hq hM hs₁ (half_pos hε)
  obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := ((((Metric.tendsto_nhds.1 hl0 δ hδ).and (hl0.eventually (Iic_mem_nhds hq))).and
    (Ioo_mem_nhdsGT hr)).and self_mem_nhdsWithin).exists
  obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ := ((((Metric.tendsto_nhds.1 hl1 δ hδ).and (hl1.eventually (Ici_mem_nhds hM))).and
    (eventually_gt_atTop R)).and (eventually_gt_atTop 0)).exists
  have hx0 : 0 < x := hx4
  have hy0 : 0 < y := hy4
  have hxy : x < y := hx3.2.trans (hR.trans hy3)
  have h4 := h3 (T' x) ⟨(hT1 x).1.le, hx2⟩ (T' y) ⟨hy2, (hT1 y).2.le⟩ hx1 hy1
  have h5 := h2 x (hS x hx0) y (hS y hy0) (by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx3.2)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]; exact hy3)
  have h6 : K (T' x, T' y) = Mf F T (x, y) := by
    rw [hK.inner hf h0 hqM h1 (T' x) ⟨(hT1 x).1, hx2⟩ (T' y) ⟨hy2, (hT1 y).2⟩, hT2, hT2]
    unfold Mf
    have h7 : (1 - (x : ℂ) / (y : ℂ)).arg = 0 := by
      rw [← ofReal_div, ← ofReal_one, ← ofReal_sub]
      exact Complex.arg_ofReal_of_nonneg (sub_nonneg.2 ((div_lt_one hy0).2 hxy).le)
    simp only [h7, Complex.arg_ofReal_of_nonneg hy0.le, add_zero]
    rw [hcal x y hx0 hxy, C.wall.right x hx0, C.wall.right y hy0]
    rfl
  rw [h6] at h4
  rw [Real.dist_eq]
  have h8 := abs_sub_le m (Mf F T (x, y)) (K (s₀, s₁))
  rw [abs_sub_comm m (Mf F T (x, y)), abs_sub_comm m (K (s₀, s₁))] at h8
  linarith

/-- The argument of the middle line, up to full turns. -/
theorem trav_arg {b : Passage} (hb : ProperLine b.pos) (hF : l.liftMap = F) (hT : PairLift (closure H \ {0}) F T)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ 1) {χ : ℝ → ℝ} {ρ : ℝ → ℂ} (h : Trav l b t₀ t₁ χ ρ) {A : ℝ → ℝ → ℝ}
    (hA : liftedSecants (Ico 0 1) ρ A) :
    ∃ n : ℤ, ∀ u v : ℝ, 0 < u → u < v → v < 1 →
      logSecants univ b.pos (lt (χ u)) (lt (χ v)) = A u v + T (ρ u) (ρ v) + n * (2 * π) := by
  subst hF
  have hg := (logSecants_spec hb).1
  set g := logSecants univ b.pos
  set D : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1} with hD
  have hDc : IsPreconnected D := by
    have h1 : Convex ℝ {p : ℝ × ℝ | 0 < p.1} := convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0
    have h2 : Convex ℝ {p : ℝ × ℝ | p.2 < 1} := convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 1
    have h3 : Convex ℝ {p : ℝ × ℝ | (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) p < 0} :=
      convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0
    have h4 : D = {p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) p < 0} ∩
        {p : ℝ × ℝ | p.2 < 1}) := by
      ext p; simp [hD, sub_neg]
    rw [h4]; exact (h1.inter (h3.inter h2)).isPreconnected
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hD1 : ∀ p ∈ D, p.1 ∈ Ioo (0 : ℝ) 1 := fun p hp => ⟨hp.1, hp.2.1.trans hp.2.2⟩
  have hD2 : ∀ p ∈ D, p.2 ∈ Ioo (0 : ℝ) 1 := fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2⟩
  have hχ : ∀ u ∈ Ioo (0 : ℝ) 1, χ u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨ht₀.trans_lt (h.zero ▸ h.mono m0 (Ioo_subset_Icc_self hu) hu.1),
      (h.one ▸ h.mono (Ioo_subset_Icc_self hu) m1 hu.2).trans_le ht₁⟩
  have hlt : ∀ p ∈ D, lt (χ p.1) < lt (χ p.2) := fun p hp =>
    lt_strictMono (hχ _ (hD1 p hp)) (hχ _ (hD2 p hp))
      (h.mono (Ioo_subset_Icc_self (hD1 p hp)) (Ioo_subset_Icc_self (hD2 p hp)) hp.2.1)
  have hρne : ∀ p ∈ D, ρ p.1 ≠ ρ p.2 := fun p hp he => by
    have := (h.lift _ (hD1 p hp)).symm.trans ((congrArg l.liftMap he).trans (h.lift _ (hD2 p hp)))
    exact (hlt p hp).ne (hb.inj this)
  have hcl : ContinuousOn (fun u => lt (χ u)) (Ioo 0 1) :=
    continuousOn_lt.comp (h.cont.mono Ioo_subset_Icc_self) hχ
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => g (lt (χ p.1)) (lt (χ p.2))) D :=
    ContinuousOn.comp (g := Function.uncurry g) (t := secantDomain univ) hg.1
      ((hcl.comp continuousOn_fst hD1).prodMk (hcl.comp continuousOn_snd hD2))
      fun p hp => ⟨mem_univ _, mem_univ _, hlt p hp⟩
  have hDA : D ⊆ secantDomain (Ico 0 1) := fun p hp =>
    ⟨Ioo_subset_Ico_self (hD1 p hp), Ioo_subset_Ico_self (hD2 p hp), hp.2.1⟩
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) D := hA.1.mono hDA
  have hcρ : ContinuousOn ρ (Ioo 0 1) := h.path.mono Ioo_subset_Ico_self
  have hc3 : ContinuousOn (fun p : ℝ × ℝ => T (ρ p.1) (ρ p.2)) D :=
    ContinuousOn.comp (g := Function.uncurry T) hT.1 ((hcρ.comp continuousOn_fst hD1).prodMk (hcρ.comp continuousOn_snd hD2))
      fun p hp => ⟨h.mem _ (hD1 p hp), h.mem _ (hD2 p hp), hρne p hp⟩
  obtain ⟨n, hn⟩ := arg_const hDc hc1 (hc2.add hc3) (z := fun p => b.pos (lt (χ p.2)) - b.pos (lt (χ p.1)))
    (fun p hp => hg.2 (lt (χ p.1), lt (χ p.2)) ⟨mem_univ _, mem_univ _, hlt p hp⟩) (fun p hp => by
      have h1 := N27_3Fin.argOf_mul (hA.2 p (hDA hp)) (hT.2 _ (h.mem _ (hD1 p hp)) _ (h.mem _ (hD2 p hp)) (hρne p hp)).1
      rwa [mul_div_cancel₀ _ (sub_ne_zero.2 (hρne p hp).symm), h.lift _ (hD1 p hp), h.lift _ (hD2 p hp)] at h1)
  exact ⟨n, fun u v hu huv hv => hn (u, v) ⟨hu, huv, hv⟩⟩

/-- **The middle line has no additional turn** if its argument between the ends has the right value. -/
theorem trav_value {b : Passage} (hb : ProperLine b.pos) (hF : l.liftMap = F) (hT : PairLift (closure H \ {0}) F T)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ 1) {χ : ℝ → ℝ} {ρ : ℝ → ℂ} (h : Trav l b t₀ t₁ χ ρ) {A : ℝ → ℝ → ℝ}
    (hA : liftedSecants (Ico 0 1) ρ A) (hA0 : ∀ t ∈ Ioo (0 : ℝ) 1, A 0 t = (ρ t - ρ 0).arg) (hm : LimAt F T m)
    {q M : ℝ} (h0 : 0 < q) (hqM : q < M) (h1 : M < 1) (hq : t₀ < q) (hM : M < t₁) {K : ℝ × ℝ → ℝ}
    (hK : Rect b.pos q M K) (hKm : K (t₀, t₁) = m) :
    ∀ u v : ℝ, 0 < u → u < v → v < 1 → logSecants univ b.pos (lt (χ u)) (lt (χ v)) = A u v + T (ρ u) (ρ v) := by
  obtain ⟨n, hn⟩ := trav_arg hb hF hT ht₀ ht₁ h hA
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hχ : ∀ u ∈ Ioo (0 : ℝ) 1, χ u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨ht₀.trans_lt (h.zero ▸ h.mono m0 (Ioo_subset_Icc_self hu) hu.1),
      (h.one ▸ h.mono (Ioo_subset_Icc_self hu) m1 hu.2).trans_le ht₁⟩
  obtain ⟨r, hr, R, hR, h2⟩ := hm 1 one_pos
  obtain ⟨δ, hδ, h3⟩ := hK.close ht₀ hq hM ht₁ one_pos
  have hc0 : Tendsto χ (𝓝[>] 0) (𝓝 t₀) := by
    rw [← h.zero]
    refine (h.cont 0 m0).mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ))]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hc1 : Tendsto χ (𝓝[<] 1) (𝓝 t₁) := by
    rw [← h.one]
    refine (h.cont 1 m1).mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one (α := ℝ))]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hρ0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    rw [← h.start]
    refine (h.path 0 ⟨le_rfl, one_pos⟩).mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ))]
    exact nhdsWithin_mono _ Ioo_subset_Ico_self
  obtain ⟨v, ⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩ := ((((Metric.tendsto_nhds.1 hc1 δ hδ).and (hc1.eventually (Ici_mem_nhds hM))).and
    (h.far.eventually (eventually_gt_atTop R))).and (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
  have hρv := h.mem v hv4
  -- the secant from the start, for early points
  have hstart : ∀ᶠ u in 𝓝[>] (0 : ℝ), A u v = (ρ v).arg + (1 - ρ u / ρ v).arg := by
    have e1 : Tendsto (fun u => A u v) (𝓝[>] 0) (𝓝 (ρ v).arg) := by
      have h4 : A 0 v = (ρ v).arg := by rw [hA0 v hv4, h.start, sub_zero]
      rw [← h4]
      have h5 : ContinuousWithinAt (fun u => A u v) (Ico 0 v) 0 := by
        have h6 : ContinuousOn (fun u : ℝ => Function.uncurry A (u, v)) (Ico 0 v) :=
          hA.1.comp (by fun_prop) fun u hu => ⟨⟨hu.1, hu.2.trans hv4.2⟩, ⟨hv4.1.le, hv4.2⟩, hu.2⟩
        exact h6 0 ⟨le_rfl, hv4.1⟩
      refine h5.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT hv4.1]
      exact nhdsWithin_mono _ Ioo_subset_Ico_self
    have e2 : Tendsto (fun u => (ρ v).arg + (1 - ρ u / ρ v).arg) (𝓝[>] 0) (𝓝 (ρ v).arg) := by
      have h4 : Tendsto (fun u => 1 - ρ u / ρ v) (𝓝[>] 0) (𝓝 1) := by
        have := (hρ0.div_const (ρ v)).const_sub 1
        simpa using this
      have h5 := (Complex.continuousAt_arg (x := 1) (Or.inl (by simp))).tendsto.comp h4
      rw [Complex.arg_one] at h5
      simpa using h5.const_add (ρ v).arg
    have e3 := Metric.tendsto_nhds.1 (e1.sub e2) (2 * π) (by positivity)
    have e4 : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖ρ u‖ < ‖ρ v‖ := by
      have := hρ0.norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds (norm_pos_iff.2 hρv.2))
    filter_upwards [e3, e4, Ioo_mem_nhdsGT hv4.1] with u hu1 hu2 hu3
    have hu4 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu3.1, hu3.2.trans hv4.2⟩
    have h5 := hA.2 (u, v) ⟨Ioo_subset_Ico_self hu4, Ioo_subset_Ico_self hv4, hu3.2⟩
    have h6 := quot_arg (p := (ρ u, ρ v)) ⟨h.mem u hu4, hρv, hu2⟩
    obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff h5 h6
    refine eq_of_near_turn (j := j) (by simp only [fullTurn] at hj; linarith) ?_
    rw [sub_self, dist_zero_right, Real.norm_eq_abs] at hu1
    exact hu1
  obtain ⟨u, ⟨⟨⟨hu1, hu2⟩, hu3⟩, hu4⟩, hu5⟩ := (((((Metric.tendsto_nhds.1 hc0 δ hδ).and (hc0.eventually (Iic_mem_nhds hq))).and
    (hρ0.eventually (Metric.ball_mem_nhds 0 hr))).and hstart).and (Ioo_mem_nhdsGT hv4.1)).exists
  have hu6 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu5.1, hu5.2.trans hv4.2⟩
  rw [dist_zero_right] at hu3
  have h4 := h3 (χ u) ⟨(hχ u hu6).1.le, hu2⟩ (χ v) ⟨hv2, (hχ v hv4).2.le⟩ hu1 hv1
  have h5 := h2 _ (h.mem u hu6) _ hρv hu3 hv3
  have h6 : K (χ u, χ v) = Mf F T (ρ u, ρ v) + n * (2 * π) := by
    rw [hK.inner hb h0 hqM h1 (χ u) ⟨(hχ u hu6).1, hu2⟩ (χ v) ⟨hv2, (hχ v hv4).2⟩, hn u v hu5.1 hu5.2 hv4.2, hu4,
      ← h.lift u hu6, ← h.lift v hv4, hF]
    unfold Mf; ring
  have h7 : (n : ℝ) * (2 * π) = 0 := by
    have h8 : (0 : ℝ) = 0 + (-n : ℤ) * (2 * π) + n * (2 * π) := by push_cast; ring
    rw [h6, hKm] at h4
    have h9 : |(n : ℝ) * (2 * π)| < 2 * π := by
      have h10 := abs_add_le (Mf F T (ρ u, ρ v) + n * (2 * π) - m) (-(Mf F T (ρ u, ρ v) - m))
      rw [abs_neg] at h10
      have h11 : Mf F T (ρ u, ρ v) + n * (2 * π) - m + -(Mf F T (ρ u, ρ v) - m) = n * (2 * π) := by ring
      rw [h11] at h10
      have := Real.pi_gt_three
      linarith
    have := eq_of_near_turn (x := (n : ℝ) * (2 * π)) (y := 0) (j := n) (by ring) (by rwa [sub_zero])
    exact this
  intro x y hx hxy hy
  rw [hn x y hx hxy hy, h7, add_zero]

/-- No arc of the line of a fine ray lies on its translate. -/
theorem no_share (hf : Fine e) (x y : ℝ) (hxy : x < y) :
    ¬ e.tipLog '' Icc x y ⊆ range (deck 1 ∘ e.tipLog) := by
  intro h
  refine N29_1.no_runAlong_deck hf.gen hf.line hf.exp (j := -1) (by norm_num) hxy ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨t, ht⟩ := h (mem_image_of_mem _ hs)
  refine ⟨t, ?_⟩
  rw [Function.comp_apply, ← ht]
  simp only [deck, Function.comp_apply]; push_cast; ring

/-- **A calibrated lens is upright for the middle line.** -/
theorem upright_middle {e₂ : PlaneRay} (hf : Fine e) (hf₂ : Fine e₂) (p : Seed) (θ φ : ℝ)
    (hP : logPartition (sheets p θ e.sequence 0) (sheets p φ e₂.sequence 0) (sheets p θ e.sequence 1))
    (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1))
    (hcal : l.calibrated (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) :
    l.upright (sheets p φ e₂.sequence 0) (sheets p φ e₂.sequence 0).packedLine := by
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap hf p θ hl
  have hc := (calibrated_iff hf p θ C rfl rfl).1 hcal
  have a2 := sheet_zero hf p θ
  have c2 := (sheet_line hf p θ 1).2.1
  have b2 := sheet_zero hf₂ p φ
  have b3 := (sheet_line hf₂ p φ 0).2.2
  set a := sheets p θ e.sequence 0
  set c := sheets p θ e.sequence 1
  set b := sheets p φ e₂.sequence 0
  have ha : ProperLine a.pos := a2 ▸ hf.line
  have hb : ProperLine b.pos := b2 ▸ hf₂.line
  have hca : c.pos = deck 1 ∘ a.pos := by rw [a2, c2]
  have hgap : InjOn cexp (Gap a.pos (deck 1 ∘ a.pos)) := by
    have h1 := hP.2.2.2.1.injOn
    have h2 : a.gapRegion c = Gap a.pos (deck 1 ∘ a.pos) := by rw [← hca]; rfl
    rwa [h2] at h1
  have hac : Below a.pos c.pos := hca ▸ below_of_inj ha hgap
  have hns : ∀ x y : ℝ, x < y → ¬ a.pos '' Icc x y ⊆ range c.pos := by rw [hca, a2]; exact no_share hf
  obtain ⟨s₀, s₁, t₀', t₁', hcell, hen, hex, hroom⟩ := cell_of_incident ha hca hac hl
  obtain ⟨t₀, ht₀, t₁, ht₁, ht, e₀, e₁, hen', hex', hback⟩ := middle_times hb hP hl hen hex (entry_ne_exit hl.1)
  have hcr := (hP.2.2.2.2.2.1 l hl).2.1
  have hin : ∀ t ∈ Icc t₀ t₁, pt (lineArc b.pos t) ∈ closure l.room := by
    intro t ht'
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hen', hex', (between_eq hb ht₀ ht₁ ht).1]; exact ⟨_, ⟨t, ht', rfl⟩, rfl⟩
    rw [hcr] at h1; exact h1.2
  obtain ⟨χ, hχ⟩ := exists_trav hl.1 hb ht₀ ht₁ ht hen' hex' hin
  set ρ : ℝ → ℂ := value ∘ (l.traversal b.packedLine).run with hρ
  have hends := exists_ends hl.1 hL hen hex
  have hPQ : lineArc a.pos s₀ ≠ lineArc a.pos s₁ := fun h =>
    hcell.slt.ne (lineArc_injOn ha hcell.s0I hcell.s1I h)
  obtain ⟨m, hm⟩ := exists_limit_ends C.turn C.cont C.inj hends hPQ
  -- the two secant arguments between the ends agree
  obtain ⟨q, hq1, hq2⟩ := exists_between hcell.slt
  obtain ⟨M, hM1, hM2⟩ := exists_between hq2
  have hq0 : 0 < q := hcell.s0.trans_lt hq1
  have hM' : M < 1 := hM2.trans_le hcell.s1
  obtain ⟨K, hK⟩ := exists_rect ha hq0 hM1 hM'
  have v1 : K (s₀, s₁) = m := by
    rw [a2] at hK hends
    exact wall_value C hc.right hcell.s0 hcell.s1 hends hm hq0 hM1 hM' hq1 hM2 hK
  obtain ⟨q', hq1', hq2'⟩ := exists_between ht
  obtain ⟨M', hM1', hM2'⟩ := exists_between hq2'
  have hq0' : 0 < q' := ht₀.1.trans_lt hq1'
  have hM'' : M' < 1 := hM2'.trans_le ht₁.2
  obtain ⟨K', hK'⟩ := exists_rect hb hq0' hM1' hM''
  have v2 : K' (t₀, t₁) = m := by
    rw [hK'.turn hb hq0' hM1' hM'' ⟨ht₀.1, hq1'.le⟩ ⟨hM2'.le, ht₁.2⟩, e₁,
      ← turn_entry ha hca hac hb hP hns hl ⟨t₀', t₁', hcell⟩ hex ht₀ ht₁ ht e₀ e₁,
      ← hK.turn ha hq0 hM1 hM' ⟨hcell.s0, hq1.le⟩ ⟨hM2.le, hcell.s1⟩, v1]
  -- the secants of the traversal
  have hρi : InjOn ρ (Ico 0 1) := by
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hχI : ∀ u ∈ Ioo (0 : ℝ) 1, χ u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨ht₀.1.trans_lt (hχ.zero ▸ hχ.mono m0 (Ioo_subset_Icc_self hu) hu.1),
        (hχ.one ▸ hχ.mono (Ioo_subset_Icc_self hu) m1 hu.2).trans_le ht₁.2⟩
    have h0 : ∀ u ∈ Ico (0 : ℝ) 1, ρ u = 0 → u = 0 := fun u hu h => by
      by_contra hne
      exact (hχ.mem u ⟨lt_of_le_of_ne hu.1 (Ne.symm hne), hu.2⟩).2 h
    intro u hu v hv he
    rcases hu.1.eq_or_lt with h | h
    · subst h; rw [hχ.start] at he; exact (h0 v hv he.symm).symm
    rcases hv.1.eq_or_lt with h' | h'
    · subst h'; rw [hχ.start] at he; exact h0 u hu he
    have h1 := (hχ.lift u ⟨h, hu.2⟩).symm.trans ((congrArg l.liftMap he).trans (hχ.lift v ⟨h', hv.2⟩))
    exact hχ.mono.injOn (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv)
      (lt_strictMono.injOn (hχI u ⟨h, hu.2⟩) (hχI v ⟨h', hv.2⟩) (hb.inj h1))
  have hspec := Classical.epsilon_spec (N27_4Fin.exists_secants hχ.path hρi fun t ht => by
    rw [hχ.start, sub_zero]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hχ.start]; simp
    · exact mem_clH.1 (hχ.mem t ⟨h, ht.2⟩).1)
  have main := trav_value hb rfl C.turn ht₀.1 ht₁.2 hχ hspec.1 hspec.2 hm hq0' hM1' hM'' hq1' hM2' hK' v2
  intro u hu v hv huv s _ t _ _ hs hst
  have hu : u ∈ Ioo (0 : ℝ) 1 := hu
  have hv : v ∈ Ioo (0 : ℝ) 1 := hv
  have h1 : s = lt (χ u) := hb.inj (hs.trans (hχ.lift u hu))
  have h2 : t = lt (χ v) := hb.inj (hst.trans (hχ.lift v hv))
  have h3 := main u v hu.1 huv hv.2
  rw [← h1, ← h2] at h3
  rw [b3]
  have h4 : arc e₂ s t = logSecants univ b.pos s t := by rw [b2]; rfl
  rw [h4, h3]
  rfl

end IGBlueprint.Lib.N29_7Fin
