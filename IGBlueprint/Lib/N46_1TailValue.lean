import IGBlueprint.Lib.N46_1TailRead
import IGBlueprint.Lib.N46_1SampleMeas
import IGBlueprint.Lib.N46_1ArmStart
import IGBlueprint.Lib.N46_1WallPos
import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.N27_1LiveSecants

/-! # The value of an arm on its far tail, read from countably many samples

`tail_value` is piece E of the sub-root `SheetRoot` of 46.1, with its definitions written out. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Real Complex Metric MeasureTheory

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_3 IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N46_2Fin (slit_spec slit_real contAt_value pt_mem_closure pt_val)
open QuantumZipper (H)

/-! ## The size along an arm (as in `N46_1SampleMeas`) -/

private theorem size_zero (a : OffRay) (ha : Continuous a.u) : a.size 0 = 0 := by
  have h := size_scale a ha one_pos (0 : unitInterval)
  rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, clock_zero] at h
  exact h

private theorem size_on (a : OffRay) (ha : Continuous a.u) {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    a.size t = Curve.clock (armRaw a ha T) (projIcc 0 1 zero_le_one (t / T)) := by
  have h1 : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  rw [← size_scale a ha hT, projIcc_of_mem zero_le_one h1]
  show a.size t = a.size (T * (t / T))
  rw [mul_div_cancel₀ t hT.ne']

private theorem size_mono (a : OffRay) (ha : Continuous a.u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    a.size s ≤ a.size t := by
  have hT : (0 : ℝ) < t + 1 := by linarith
  rw [size_on a ha hT ⟨hs, by linarith⟩, size_on a ha hT ⟨hs.trans hst, by linarith⟩]
  exact clock_mono _ (monotone_projIcc zero_le_one (div_le_div_of_nonneg_right hst hT.le))

private theorem size_cont (a : OffRay) (ha : Continuous a.u) {T : ℝ} (hT : 0 < T) :
    ContinuousOn a.size (Icc 0 T) := by
  refine ContinuousOn.congr (f := fun t => Curve.clock (armRaw a ha T)
    (projIcc 0 1 zero_le_one (t / T))) ?_ fun t ht => size_on a ha hT ht
  exact ((continuous_clock _).comp
    (continuous_projIcc.comp (continuous_id.div_const T))).continuousOn

private theorem size_hit (a : OffRay) (ha : Continuous a.u) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : q ≤ a.size r) : ∃ t ∈ Icc 0 r, a.size t = q := by
  rcases hr.lt_or_eq with hr' | hr'
  · exact intermediate_value_Icc hr (size_cont a ha hr') ⟨by rwa [size_zero a ha], h⟩
  · refine ⟨0, ⟨le_rfl, hr⟩, le_antisymm (by rwa [size_zero a ha]) ?_⟩
    rw [size_zero a ha, ← size_zero a ha, hr']
    exact h

/-! ## The samples near the end -/

theorem clock_le_one (p : RawCurve) (t : unitInterval) : Curve.clock p t ≤ 1 := by
  have hdn : Summable dn := by
    have : Summable fun n : ℕ => (1 / 2 : ℝ) * (1 / 2) ^ n := summable_geometric_two.mul_left _
    refine this.congr fun n => ?_
    unfold dn; rw [pow_succ']
  have h1 : ∑' n, dn n = 1 := by
    have e : (fun n => dn n) = fun n : ℕ => (1 / 2 : ℝ) * (1 / 2) ^ n := by
      funext n; unfold dn; rw [pow_succ']
    rw [e, tsum_mul_left, tsum_geometric_two]; norm_num
  rw [clock_eq]
  exact ((summable_term p t).tsum_le_tsum (term_le p t) hdn).trans h1.le

private theorem size_lt_later (a : OffRay) (ha : Continuous a.u)
    (hfar : ∀ t, ∃ t' ≥ t, a.u t' ≠ a.u t) {t : ℝ} (ht : 0 ≤ t) :
    ∃ t' ≥ t, a.size t < a.size t' := by
  obtain ⟨t', htt, hne⟩ := hfar t
  have hlt : t < t' := lt_of_le_of_ne htt fun h => hne (by rw [h])
  have ht' : 0 < t' := ht.trans_lt hlt
  refine ⟨t', htt, lt_of_le_of_ne (size_mono a ha ht htt) fun h => hne ?_⟩
  have hs : t / t' ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht ht'.le, (div_le_one ht').2 htt⟩
  have e1 : t' * (t / t') = t := mul_div_cancel₀ _ ht'.ne'
  have h1 := size_scale a ha ht' ⟨t / t', hs⟩
  change a.size (t' * (t / t')) = Curve.clock (armRaw a ha t') ⟨t / t', hs⟩ at h1
  rw [e1, h, size_eq a ha] at h1
  have h2 := eq_of_clock_eq (armRaw a ha t') (show (⟨t / t', hs⟩ : unitInterval) ≤ 1 from hs.2)
    h1.symm
  change pt (a.u (t' * (t / t'))) = pt (a.u (t' * 1)) at h2
  rw [e1, mul_one] at h2
  exact (OnePoint.coe_injective h2).symm

theorem nearEnd_sample (a : OffRay) (ha : Continuous a.u)
    (hfar : ∀ t, ∃ t' ≥ t, a.u t' ≠ a.u t) (g : Curve) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∃ T, M < T ∧ nearEnd g N a.sample = a.liftedPart T := by
  classical
  have hsize0 : ∀ t, 0 ≤ a.size t := fun t => by
    rw [size_eq a ha]; exact clock_nonneg _ _
  have hsize1 : ∀ t, a.size t ≤ 1 := fun t => by
    rw [size_eq a ha]; exact clock_le_one _ _
  have hmem : ∀ q : ℚ, a.sample q ≠ none → ∃ t : ℝ, 0 ≤ t ∧ a.size t = q := by
    intro q hq
    unfold OffRay.sample at hq
    split_ifs at hq with h
    · exact h
    · exact absurd rfl hq
  set f : ℚ → ℝ := fun q => if a.sample q ≠ none then (q : ℝ) else 0 with hf
  have hbdd : BddAbove (range f) := by
    refine ⟨1, ?_⟩
    rintro x ⟨q, rfl⟩
    simp only [hf]
    split_ifs with h
    · obtain ⟨t, -, ht⟩ := hmem q h
      exact ht ▸ hsize1 t
    · exact zero_le_one
  have hL : sizeSup a.sample = ⨆ q, f q := rfl
  have hL0 : 0 ≤ ⨆ q, f q := by
    refine le_trans ?_ (le_ciSup hbdd 0)
    simp only [hf, Rat.cast_zero]
    split_ifs <;> exact le_rfl
  have hle : ∀ t, 0 ≤ t → a.size t ≤ ⨆ q, f q := by
    intro t ht
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq0 : (0 : ℝ) ≤ q := hL0.trans hq1.le
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht fun h => ?_
      rw [← h, size_zero a ha] at hq2
      exact absurd (hq0.trans_lt hq2) (lt_irrefl _)
    have hq : a.sample q ≠ none := by
      have hex : ∃ s : ℝ, 0 ≤ s ∧ a.size s = q := size_hit a ha hq0 ht hq2.le |>.imp
        fun s hs => ⟨hs.1.1, hs.2⟩
      unfold OffRay.sample
      rw [if_pos hex]
      exact Option.some_ne_none _
    have := le_ciSup hbdd q
    simp only [hf, if_pos hq] at this
    exact absurd (hq1.trans_le this) (lt_irrefl _)
  obtain ⟨t', ht', hlt⟩ := size_lt_later a ha hfar hM
  have hML : a.size M < ⨆ q, f q := hlt.trans_le (hle t' (hM.trans ht'))
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (sub_pos.2 hML)] with N hN
  have hex : ∃ j : ℕ, a.sample (ratEnum j) ≠ none
      ∧ sizeSup a.sample - 1 / ((N : ℝ) + 1) < (ratEnum j : ℝ) := by
    have h1 : (⨆ q, f q) - 1 / ((N : ℝ) + 1) < ⨆ q, f q := by
      have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith
    obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup h1
    have hq' : a.sample q ≠ none := by
      intro h
      simp only [hf, h, ne_eq, not_true_eq_false, if_false] at hq hN hML
      linarith [hsize0 M]
    have e : ratEnum ((Denumerable.eqv ℚ) q) = q := (Denumerable.eqv ℚ).symm_apply_apply q
    refine ⟨(Denumerable.eqv ℚ) q, by rw [e]; exact hq', ?_⟩
    rw [e, hL]
    simpa only [hf, if_pos hq'] using hq
  have hex' : ∃ j : ℕ, (a.sample (ratEnum j) ≠ none
        ∧ sizeSup a.sample - 1 / ((N : ℝ) + 1) < (ratEnum j : ℝ))
      ∨ ∀ k : ℕ, ¬(a.sample (ratEnum k) ≠ none
        ∧ sizeSup a.sample - 1 / ((N : ℝ) + 1) < (ratEnum k : ℝ)) :=
    hex.imp fun _ h => Or.inl h
  unfold nearEnd
  rw [dif_pos hex']
  set k := Nat.find hex' with hk
  have hPk : a.sample (ratEnum k) ≠ none
      ∧ sizeSup a.sample - 1 / ((N : ℝ) + 1) < (ratEnum k : ℝ) := by
    rcases Nat.find_spec hex' with h | h
    · exact h
    · obtain ⟨j, hj⟩ := hex
      exact absurd hj (h j)
  obtain ⟨hne, hqbig⟩ := hPk
  obtain ⟨t₀, ht₀0, ht₀⟩ := hmem _ hne
  set S : Set ℝ := {t | 0 ≤ t ∧ a.size t = (ratEnum k : ℝ)} with hS
  have hsample : a.sample (ratEnum k) = some (a.liftedPart (sInf S)) := by
    unfold OffRay.sample
    rw [if_pos ⟨t₀, ht₀0, ht₀⟩]
  have hT : (0 : ℝ) < t₀ + 1 := by linarith
  have hcpt : IsCompact (Icc 0 (t₀ + 1) ∩ a.size ⁻¹' {(ratEnum k : ℝ)}) :=
    isCompact_Icc.of_isClosed_subset
      ((size_cont a ha hT).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨s, hs, hmin⟩ := hcpt.exists_isLeast ⟨t₀, ⟨ht₀0, by linarith⟩, ht₀⟩
  have hsS : IsLeast S s := by
    refine ⟨⟨hs.1.1, hs.2⟩, fun t ht => ?_⟩
    rcases le_or_gt t (t₀ + 1) with h | h
    · exact hmin ⟨⟨ht.1, h⟩, ht.2⟩
    · exact hs.1.2.trans h.le
  refine ⟨sInf S, ?_, by rw [hsample]; rfl⟩
  rw [hsS.csInf_eq]
  by_contra hsM
  rw [not_lt] at hsM
  have h1 : (ratEnum k : ℝ) ≤ a.size M := by
    rw [← show a.size s = (ratEnum k : ℝ) from hs.2]
    exact size_mono a ha hs.1.1 hsM
  rw [hL] at hqbig
  linarith

/-! ## The argument of a secant far along a line -/

private theorem secant_far {pos : ℝ → ℂ} (hpc : Continuous pos)
    (hbot : Tendsto (fun t => (pos t).re) atBot atBot)
    (htop : Tendsto (fun t => (pos t).re) atTop atTop)
    {θ : ℝ → ℝ → ℝ} (hθ : liftedSecants univ pos θ)
    (hθ0 : ∀ t, ∀ᶠ s in atBot, θ s t = (pos t - pos s).arg) (t₀ : ℝ) :
    ∀ᶠ x in atTop, t₀ < x ∧ θ t₀ x = (pos x - pos t₀).arg := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ s ≤ t₀, (pos s).re ≤ B := by
    obtain ⟨c, hc⟩ := eventually_atBot.1 (hbot.eventually_le_atBot 0)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := c) (b := t₀)).bddAbove_image
      (Complex.continuous_re.comp hpc).continuousOn
    refine ⟨max B 0, fun s hs => ?_⟩
    rcases le_total s c with h | h
    · exact (hc s h).trans (le_max_right _ _)
    · exact (hB ⟨s, ⟨h, hs⟩, rfl⟩).trans (le_max_left _ _)
  filter_upwards [eventually_gt_atTop t₀, htop.eventually_gt_atTop B] with x hx hxB
  refine ⟨hx, ?_⟩
  have hdom : ∀ s ≤ t₀, (s, x) ∈ secantDomain (univ : Set ℝ) := fun s hs =>
    ⟨mem_univ _, mem_univ _, hs.trans_lt hx⟩
  have hre : ∀ s ≤ t₀, 0 < (pos x - pos s).re := fun s hs => by
    rw [Complex.sub_re]; linarith [hB s hs]
  set D : ℝ → ℝ := fun s => θ s x - (pos x - pos s).arg with hD
  have hDc : ContinuousOn D (Iic t₀) := by
    refine (hθ.1.comp (f := fun s => (s, x))
      (continuous_id.prodMk continuous_const).continuousOn hdom).sub fun s hs => ?_
    have h1 : ContinuousAt Complex.arg (pos x - pos s) :=
      Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre s hs)))
    exact (ContinuousAt.comp (f := fun s => pos x - pos s) (x := s) h1
      (continuousAt_const.sub hpc.continuousAt)).continuousWithinAt
  have hcis : ∀ s ≤ t₀, Complex.exp ((D s : ℂ) * Complex.I) = 1 := by
    intro s hs
    obtain ⟨hz, h1⟩ := hθ.2 _ (hdom s hs)
    have h2 := Complex.norm_mul_exp_arg_mul_I (pos x - pos s)
    have hn : ((‖pos x - pos s‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz
    have h3 : Complex.exp ((θ s x : ℂ) * Complex.I)
        = Complex.exp (((pos x - pos s).arg : ℂ) * Complex.I) := by
      refine mul_left_cancel₀ hn ?_
      rw [h2]; exact h1.symm
    rw [hD]; push_cast
    rw [sub_mul, Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
  obtain ⟨s0, hs0, hs0le⟩ := ((hθ0 x).and (eventually_le_atBot t₀)).exists
  have hD0 : D s0 = 0 := by simp only [hD, hs0, sub_self]
  have hDt : D t₀ = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (hcis t₀ le_rfl)
    have hDm : D t₀ = m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have hm0 : m ≠ 0 := fun h => hne (by rw [hDm, h, Int.cast_zero, zero_mul])
    have h2π : π < |D t₀| := by
      rw [hDm, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      nlinarith [pi_pos]
    have hIcc : ContinuousOn (fun s => |D s|) (Icc s0 t₀) :=
      (hDc.mono fun s hs => hs.2).abs
    obtain ⟨s, hs, hsπ⟩ := intermediate_value_Icc hs0le hIcc
      (show π ∈ Icc (|D s0|) (|D t₀|) by
        rw [hD0, abs_zero]; exact ⟨pi_pos.le, h2π.le⟩)
    have h1 := hcis s hs.2
    have h3 : Complex.exp ((D s : ℂ) * Complex.I) = -1 := by
      rcases (abs_eq pi_pos.le).1 hsπ with h | h
      · rw [h, Complex.exp_pi_mul_I]
      · rw [h]; push_cast
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [h3] at h1
    norm_num at h1
  have := hDt
  simp only [hD] at this
  linarith

/-! ## The reading on one arm -/

theorem farArg_sample {pos : ℝ → ℂ} (hpc : Continuous pos) (hpi : Function.Injective pos)
    (hbot : Tendsto (fun t => (pos t).re) atBot atBot)
    (htop : Tendsto (fun t => (pos t).re) atTop atTop)
    {θ : ℝ → ℝ → ℝ} (hθ : liftedSecants univ pos θ)
    (hθ0 : ∀ t, ∀ᶠ s in atBot, θ s t = (pos t - pos s).arg)
    (a : OffRay) (ha : Continuous a.u) {T0 : ℝ} (hT0 : 0 ≤ T0) {σ : ℝ → ℝ}
    (hσm : MonotoneOn σ (Ici T0)) (hσt : Tendsto σ atTop atTop)
    (heq : ∀ t ≥ T0, a.u t = pos (σ t)) (g : Curve) {t₁ t₂ : ℝ} (h12 : t₁ ≠ t₂)
    (h1 : σ T0 < t₁) (h2 : σ T0 < t₂) (hn1 : pos t₁ ∉ a.u '' Icc 0 T0)
    (hn2 : pos t₂ ∉ a.u '' Icc 0 T0) :
    ∀ᶠ N : ℕ in atTop, farArg (nearEnd g N a.sample) (pt (pos t₁)) (pt (pos t₂))
      = θ (min t₁ t₂) (max t₁ t₂) := by
  have hemb : IsClosedEmbedding pos := by
    have hp : IsProperMap pos := by
      refine isProperMap_iff_tendsto_cocompact.2 ⟨hpc, ?_⟩
      rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← comap_norm_atTop, tendsto_comap_iff,
        cocompact_eq_atBot_atTop]
      refine tendsto_sup.2 ⟨?_, ?_⟩
      · refine tendsto_atTop_mono (fun t => ?_) (tendsto_neg_atBot_atTop.comp hbot)
        exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      · refine tendsto_atTop_mono (fun t => ?_) htop
        exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    exact IsClosedEmbedding.of_continuous_injective_isClosedMap hpc hpi hp.isClosedMap
  have hσc : ContinuousOn σ (Ici T0) :=
    hemb.isInducing.continuousOn_iff.2 (ha.continuousOn.congr fun t ht => (heq t ht).symm)
  -- the first time the arm is at a point of the line
  have hfirst : ∀ t, σ T0 < t → pos t ∉ a.u '' Icc 0 T0 →
      ∃ s, T0 < s ∧ σ s = t ∧ ∀ r, 0 ≤ r → a.u r = pos t → s ≤ r := by
    intro t ht hnt
    obtain ⟨R, hR, hRt⟩ := ((eventually_ge_atTop T0).and (hσt.eventually_ge_atTop t)).exists
    have hIcc : ContinuousOn σ (Icc T0 R) := hσc.mono fun x hx => hx.1
    have hcpt : IsCompact (Icc T0 R ∩ σ ⁻¹' {t}) :=
      isCompact_Icc.of_isClosed_subset
        (hIcc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hR hIcc ⟨ht.le, hRt⟩
    obtain ⟨s, hs, hmin⟩ := hcpt.exists_isLeast ⟨x, hx, hxt⟩
    have hsσ : σ s = t := hs.2
    have hsT : T0 < s := lt_of_le_of_ne hs.1.1 fun h => by
      rw [← h] at hsσ
      exact absurd (hsσ ▸ ht) (lt_irrefl _)
    refine ⟨s, hsT, hsσ, fun r hr0 hr => ?_⟩
    by_contra hrs
    rw [not_le] at hrs
    rcases le_or_gt r T0 with h | h
    · exact hnt ⟨r, ⟨hr0, h⟩, hr⟩
    · rw [heq r h.le] at hr
      have := hmin ⟨⟨h.le, hrs.le.trans hs.1.2⟩, hpi hr⟩
      exact absurd (this.trans_lt hrs) (lt_irrefl _)
  obtain ⟨s₁, hs₁T, hs₁, hs₁f⟩ := hfirst t₁ h1 hn1
  obtain ⟨s₂, hs₂T, hs₂, hs₂f⟩ := hfirst t₂ h2 hn2
  set tn := min t₁ t₂ with htn
  set tx := max t₁ t₂ with htx
  have hnx : tn < tx := min_lt_max.2 h12
  obtain ⟨X, hX⟩ := eventually_atTop.1 (secant_far hpc hbot htop hθ hθ0 tn)
  obtain ⟨RX, hRX⟩ := eventually_atTop.1 (hσt.eventually_ge_atTop X)
  have hre : Tendsto (fun t => (a.u t).re) atTop atTop := by
    refine (htop.comp hσt).congr' ?_
    filter_upwards [eventually_ge_atTop T0] with t ht
    rw [heq t ht]; rfl
  have hfar : ∀ t, ∃ t' ≥ t, a.u t' ≠ a.u t := fun t => by
    obtain ⟨t', h, h'⟩ := ((eventually_ge_atTop t).and
      (hre.eventually_gt_atTop (a.u t).re)).exists
    exact ⟨t', h, fun e => by rw [e] at h'; exact lt_irrefl _ h'⟩
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 (hre.eventually_gt_atTop (a.u 0).re)
  set M := max (max s₁ s₂) (max RX R0) with hM
  have hM0 : 0 ≤ M := (hT0.trans hs₁T.le).trans ((le_max_left _ _).trans (le_max_left _ _))
  filter_upwards [nearEnd_sample a ha hfar g hM0] with N hN
  obtain ⟨T, hMT, hN⟩ := hN
  rw [hN]
  have hT : 0 < T := hM0.trans_lt hMT
  have hs₁M : s₁ < T := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hMT
  have hs₂M : s₂ < T := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hMT
  have hTX : X ≤ σ T := hRX T (((le_max_left _ _).trans (le_max_right _ _)).trans hMT.le)
  have hT0T : T0 ≤ T := hs₁T.le.trans hs₁M.le
  set e := a.liftedPart T with he
  set P := armRaw a ha T with hP
  have heP : e = Curve.ofRaw P := N17_2Chart.ofFun_eq (p := P) fun _ => rfl
  have hL : 0 < Curve.clock P 1 := by
    refine lt_of_le_of_ne (clock_nonneg _ _) fun h => ?_
    have h3 := eq_of_clock_eq P (show (0 : unitInterval) ≤ 1 from zero_le_one' ℝ)
      (by rw [clock_zero]; exact h)
    change pt (a.u (T * 0)) = pt (a.u (T * 1)) at h3
    rw [mul_zero, mul_one] at h3
    have h4 := hR0 T (((le_max_right _ _).trans (le_max_right _ _)).trans hMT.le)
    rw [← OnePoint.coe_injective h3] at h4
    exact lt_irrefl _ h4
  have hrep : ∀ v : unitInterval, e.rep (Phi P v) = pt (a.u (T * v)) := fun v => by
    rw [heP, N1_1.rep_ofRaw hL, q_Phi P hL]; rfl
  have hhit : ∀ (t s : ℝ), T0 < s → s < T → σ s = t →
      (∀ r, 0 ≤ r → a.u r = pos t → s ≤ r) → ∀ v : unitInterval, (v : ℝ) = s / T →
      hitTime e (pt (pos t)) = (Phi P v : ℝ) := by
    intro t s hsT0 hsT hσs hf v hv
    have hTv : T * (v : ℝ) = s := by rw [hv]; exact mul_div_cancel₀ _ hT.ne'
    refine IsLeast.csInf_eq ⟨⟨Phi P v, rfl, by rw [hrep, hTv, heq s hsT0.le, hσs]⟩, ?_⟩
    rintro τ ⟨u, rfl, hu⟩
    obtain ⟨w, rfl⟩ := Phi_surj P hL u
    rw [hrep] at hu
    have hw := hf (T * w) (mul_nonneg hT.le w.2.1) (OnePoint.coe_injective hu)
    rw [← hTv] at hw
    exact Phi_mono P (Subtype.coe_le_coe.1 (le_of_mul_le_mul_left hw hT))
  have hv₁ : s₁ / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hT0.trans hs₁T.le) hT.le, (div_le_one hT).2 hs₁M.le⟩
  have hv₂ : s₂ / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hT0.trans hs₂T.le) hT.le, (div_le_one hT).2 hs₂M.le⟩
  set v₁ : unitInterval := ⟨s₁ / T, hv₁⟩ with hv₁d
  set v₂ : unitInterval := ⟨s₂ / T, hv₂⟩ with hv₂d
  have hit₁ := hhit t₁ s₁ hs₁T hs₁M hs₁ hs₁f v₁ rfl
  have hit₂ := hhit t₂ s₂ hs₂T hs₂M hs₂ hs₂f v₂ rfl
  have hr₁ : e.rep (Phi P v₁) = pt (pos t₁) := by
    rw [hrep, show T * (v₁ : ℝ) = s₁ from mul_div_cancel₀ _ hT.ne', heq s₁ hs₁T.le, hs₁]
  have hr₂ : e.rep (Phi P v₂) = pt (pos t₂) := by
    rw [hrep, show T * (v₂ : ℝ) = s₂ from mul_div_cancel₀ _ hT.ne', heq s₂ hs₂T.le, hs₂]
  have hPne : Phi P v₁ ≠ Phi P v₂ := fun h => by
    rw [h, hr₂] at hr₁
    exact h12 (hpi (OnePoint.coe_injective hr₁)).symm
  have hsmono : ∀ {a b sa sb : ℝ}, a < b → T0 ≤ sa → T0 ≤ sb → σ sa = a → σ sb = b →
      sa ≤ sb := by
    intro a b sa sb hab h1 h2 e1 e2
    by_contra h
    rw [not_le] at h
    have := hσm h2 h1 h.le
    rw [e1, e2] at this
    exact absurd (hab.trans_le this) (lt_irrefl _)
  obtain ⟨vm, hvm0, hvmσ, hfp⟩ : ∃ vm : unitInterval, T0 ≤ T * vm ∧ σ (T * vm) = tx ∧
      farPath e (pt (pos t₁)) (pt (pos t₂)) = fun t => value (e.rep (projIcc (0 : ℝ) 1
        zero_le_one ((Phi P vm : ℝ) + t * (1 - (Phi P vm : ℝ))))) - pos tn := by
    have e1 : T * (v₁ : ℝ) = s₁ := mul_div_cancel₀ _ hT.ne'
    have e2 : T * (v₂ : ℝ) = s₂ := mul_div_cancel₀ _ hT.ne'
    rcases lt_or_gt_of_ne h12 with h | h
    · have hss : s₁ ≤ s₂ := hsmono h hs₁T.le hs₂T.le hs₁ hs₂
      have hcond : (Phi P v₁ : ℝ) ≤ Phi P v₂ :=
        Phi_mono P (show v₁ ≤ v₂ from div_le_div_of_nonneg_right hss hT.le)
      refine ⟨v₂, by rw [e2]; exact hs₂T.le, by rw [e2, hs₂, htx, max_eq_right h.le], ?_⟩
      funext t
      simp only [farPath, hit₁, hit₂, if_pos hcond, htn, min_eq_left h.le]
      rfl
    · have hss : s₂ ≤ s₁ := hsmono h hs₂T.le hs₁T.le hs₂ hs₁
      have hle : Phi P v₂ ≤ Phi P v₁ :=
        Phi_mono P (show v₂ ≤ v₁ from div_le_div_of_nonneg_right hss hT.le)
      have hcond : ¬(Phi P v₁ : ℝ) ≤ Phi P v₂ := fun h' =>
        hPne (le_antisymm (show Phi P v₁ ≤ Phi P v₂ from h') hle)
      refine ⟨v₁, by rw [e1]; exact hs₁T.le, by rw [e1, hs₁, htx, max_eq_left h.le], ?_⟩
      funext t
      simp only [farPath, hit₁, hit₂, if_neg hcond, htn, min_eq_right h.le]
      rfl
  set w : ℝ → ℝ := fun t => (Phi P vm : ℝ) + t * (1 - (Phi P vm : ℝ)) with hw
  set pr : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one with hpr
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v : unitInterval, vm ≤ v ∧ Phi P v = pr (w t) := by
    intro t ht
    have h0 := (Phi P vm).2
    have hwm : (Phi P vm : ℝ) ≤ w t := le_add_of_nonneg_right
      (mul_nonneg ht.1 (sub_nonneg.2 h0.2))
    have hw1 : w t ≤ 1 := by
      have := mul_le_of_le_one_left (sub_nonneg.2 h0.2) ht.2
      simp only [hw]; linarith
    set φ : ℝ → ℝ := fun x => (Phi P (pr x) : ℝ) with hφ
    have hφc : Continuous φ :=
      continuous_subtype_val.comp ((Phi_continuous P).comp continuous_projIcc)
    have hφm : φ vm = (Phi P vm : ℝ) := by simp only [hφ, hpr, projIcc_val]
    have hφ1 : φ 1 = 1 := by
      have : pr 1 = 1 := by rw [hpr, projIcc_right]; rfl
      simp only [hφ, this, Phi_one P hL]; rfl
    obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc vm.2.2 hφc.continuousOn
      (show w t ∈ Icc (φ vm) (φ 1) by rw [hφm, hφ1]; exact ⟨hwm, hw1⟩)
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨vm.2.1.trans hx.1, hx.2⟩
    have hprx : pr x = ⟨x, hx01⟩ := projIcc_of_mem _ hx01
    refine ⟨⟨x, hx01⟩, hx.1, ?_⟩
    have hwt : w t ∈ Icc (0 : ℝ) 1 := ⟨h0.1.trans hwm, hw1⟩
    rw [hpr, projIcc_of_mem _ hwt]
    refine Subtype.ext ?_
    rw [← hprx]; exact hxw
  set F : ℝ → ℂ := fun t => value (e.rep (pr (w t))) with hF
  set x : ℝ → ℝ := fun t => Function.invFun pos (F t) with hx
  have hFx : ∀ t ∈ Icc (0 : ℝ) 1, e.rep (pr (w t)) ≠ pole ∧ F t = pos (x t) ∧ tx ≤ x t := by
    intro t ht
    obtain ⟨v, hv, hvw⟩ := hpt t ht
    have hr : e.rep (pr (w t)) = pt (a.u (T * v)) := by rw [← hvw, hrep]
    have hTv : T0 ≤ T * v := hvm0.trans (mul_le_mul_of_nonneg_left hv hT.le)
    have hF1 : F t = pos (σ (T * v)) := by
      simp only [hF, hr]; exact heq _ hTv
    have hxt : x t = σ (T * v) := by
      simp only [hx, hF1]; exact Function.leftInverse_invFun hpi _
    refine ⟨by rw [hr]; exact OnePoint.coe_ne_infty _, by rw [hF1, hxt], ?_⟩
    rw [hxt, ← hvmσ]
    exact hσm hvm0 hTv (mul_le_mul_of_nonneg_left hv hT.le)
  have hFc : ContinuousOn F (Icc 0 1) := by
    intro t ht
    have hwc : Continuous w := by rw [hw]; fun_prop
    have h1 : Continuous fun t => e.rep (pr (w t)) := by
      rw [hpr]
      exact e.rep.continuous.comp
        ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp hwc)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun t => e.rep (pr (w t)))
      (contAt_value (hFx t ht).1) h1.continuousWithinAt
  have hxc : ContinuousOn x (Icc 0 1) :=
    hemb.isInducing.continuousOn_iff.2 (hFc.congr fun t ht => ((hFx t ht).2.1).symm)
  have hdom : ∀ t ∈ Icc (0 : ℝ) 1, (tn, x t) ∈ secantDomain (univ : Set ℝ) := fun t ht =>
    ⟨mem_univ _, mem_univ _, hnx.trans_le (hFx t ht).2.2⟩
  have hfpF : farPath e (pt (pos t₁)) (pt (pos t₂)) = fun t => F t - pos tn := hfp
  have harg : argChange (farPath e (pt (pos t₁)) (pt (pos t₂))) = θ tn (x 1) - θ tn (x 0) := by
    refine argChange_eq (θ := fun t => θ tn (x t))
      (hθ.1.comp (f := fun t => (tn, x t)) (continuousOn_const.prodMk hxc) hdom) fun t ht => ?_
    have h := hθ.2 _ (hdom t ht)
    rw [← (hFx t ht).2.1] at h
    rw [hfpF]; exact h
  have hx0 : x 0 = tx := by
    have h : pr (w 0) = Phi P vm := by
      have : w 0 = (Phi P vm : ℝ) := by simp [hw]
      rw [this, hpr, projIcc_val]
    have hF0 : F 0 = pos tx := by
      simp only [hF, h, hrep]
      change a.u (T * vm) = pos tx
      rw [heq _ hvm0, hvmσ]
    simp only [hx, hF0]; exact Function.leftInverse_invFun hpi _
  have hF1 : F 1 = pos (σ T) := by
    have h : pr (w 1) = Phi P 1 := by
      have : w 1 = 1 := by simp [hw]
      rw [this, hpr, projIcc_right, Phi_one P hL]; rfl
    simp only [hF, h, hrep]
    change a.u (T * 1) = pos (σ T)
    rw [mul_one, heq _ hT0T]
  have hx1 : x 1 = σ T := by
    simp only [hx, hF1]; exact Function.leftInverse_invFun hpi _
  unfold farArg
  rw [harg, hx0, hx1, hfpF]
  simp only [hF1]
  rw [← (hX (σ T) hTX).2]
  ring

/-! ## Piece E -/

/-- The value of the arm on the far tail of a sheet of any ray, read from its samples with one
reading for all rays. -/
theorem tail_value_rays (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (I : ℕ → (ℚ → Option Curve) → ℚ × ℚ × ℚ × ℚ) (hI : ∀ k, Measurable (I k))
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∃ V : ℕ → (ℚ → Option Curve) → ℝ, (∀ k, Measurable (V k)) ∧
      ∀ γ : WPField p.r → PlaneRay,
      (∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
        let S := sheets p (π / 2) (γ x).sequence n
        Continuous S.pos ∧ Function.Injective S.pos ∧
          Tendsto (fun t => (S.pos t).re) atBot atBot ∧
          Tendsto (fun t => (S.pos t).re) atTop atTop) →
      ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
        (∃ T : ℝ, ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧
          ∀ t ≥ T, σ t ∈ (sheets p (π / 2) (γ x).sequence n).I ∧
            (regularArms p x.rep u).1.u t
              = (sheets p (π / 2) (γ x).sequence n).pos (σ t)) → ∀ᶠ k in atTop,
          ∀ σ₁ σ₂ : ℝ,
          let m := (regularPair p x.rep u).1.1
          let S := sheets p (π / 2) (γ x).sequence n
          let c := Curve.ofFun fun t => pt (S.pos (σ₁ + t * (σ₂ - σ₁)))
          let y := (I k m).2.2.1
          let r := (I k m).2.2.2
          let f := fun z : ℂ => localCoord c.slitChart (z + (y : ℝ))
          (∀ a d : Curve, (regularArms p x.rep u).1.sample (I k m).1 = some a →
            (regularArms p x.rep u).1.sample (I k m).2.1 = some d → d.after a = c) →
          (k : ℝ) ≤ σ₁ → σ₁ < σ₂ → Icc σ₁ σ₂ ⊆ S.I →
          (c.Simple ∧ pole ∉ c.trace ∧ 0 < r ∧ r < |y| ∧
            (∀ z ∈ closure (halfDisk r), c.slitChart (pt (z + (y : ℝ))) ≠ pole) ∧
            InjOn (Complex.exp ∘ f) (closure (halfDisk r))) →
          (∀ z ∈ closure (halfDisk r), ∀ t ∈ S.I,
            Complex.exp (f z) = Complex.exp (S.pos t) → z.im = 0 ∧ t ∈ Icc σ₁ σ₂) →
          (I k m).1 < (I k m).2.1 →
          (regularArms p x.rep u).1.sample (I k m).1 ≠ none →
          (regularArms p x.rep u).1.sample (I k m).2.1 ≠ none →
          (∃ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk r)) f L ∧
              Tendsto (L (r / 2 * Complex.I)) (𝓝[closure (halfDisk r) \ {(r / 2 * Complex.I : ℂ)}]
                (r / 2 * Complex.I)) (𝓝 (deriv f (r / 2 * Complex.I)).arg)) ∧
          ∀ L : ℂ → ℂ → ℝ, (PairLift (closure (halfDisk r)) f L ∧
              Tendsto (L (r / 2 * Complex.I)) (𝓝[closure (halfDisk r) \ {(r / 2 * Complex.I : ℂ)}]
                (r / 2 * Complex.I)) (𝓝 (deriv f (r / 2 * Complex.I)).arg)) →
          ∃ t₁ ∈ S.I, ∃ t₂ ∈ S.I, f (-(r : ℝ) / 2 : ℝ) = S.pos t₁ ∧ f ((r : ℝ) / 2 : ℝ) = S.pos t₂ ∧
            V k m = p.σ * (S.arg (min t₁ t₂) (max t₁ t₂)
              - L (-(r : ℝ) / 2 : ℝ) ((r : ℝ) / 2 : ℝ)) := by
  set g0 : Curve := Curve.const pole with hg0
  refine ⟨fun k m => -tailRead p.σ g0 (I k m) m, fun k => ?_, fun γ hγ => ?_⟩
  · have h : Measurable fun z : (ℚ × ℚ × ℚ × ℚ) × (ℚ → Option Curve) =>
        tailRead p.σ g0 z.1 z.2 :=
      measurable_from_prod_countable_right fun i => measurable_tailRead _ _ i
    exact (h.comp ((hI k).prodMk measurable_id)).neg
  have hr0 := N21_2.seed_r_pos hp.2.2.1
  have hk4 : p.q < 4 := by
    have h16 : p.q = 16 / K := hp.2.1
    rw [h16, div_lt_iff₀ (by linarith)]
    linarith
  have harm : ∀ᵐ x ∂wpField p.r, Continuous (regularArms p x.rep u).1.u := by
    filter_upwards [ae_continuation_start p hp.2.2.1 hk4 u (period p.q / 4) h29] with x hx
    exact hx.1.1
  filter_upwards [harm, hγ] with x hcont hline n hrun
  obtain ⟨T, σ, hσm, hσt, he⟩ := hrun
  set S := sheets p (π / 2) (γ x).sequence n with hS
  set a := (regularArms p x.rep u).1 with haa
  obtain ⟨hpc, hpi, hbot, htop⟩ := hline n
  have hSI : S.I = univ := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨s, hsT, hts⟩ := ((eventually_ge_atTop T).and (hσt.eventually_ge_atTop t)).exists
    have h : ∀ {s t : ℝ}, t ≤ s → s ∈ S.I → t ∈ S.I := by
      intro s t hts hs
      obtain ⟨j, hj⟩ := hs
      exact ⟨j, le_trans (by exact_mod_cast hts) hj⟩
    exact h hts (he s hsT).1
  have hsec := N27_1.LiveSecants.logSecants_spec_of (I := univ) (f := S.pos) isOpen_univ univ_nonempty
    (fun _ _ => subset_univ _) hpc.continuousOn hpi.injOn hbot
  have hSarg : S.arg = logSecants univ S.pos := by
    rw [← hSI]; rfl
  have hθ : liftedSecants univ S.pos S.arg := hSarg ▸ hsec.1
  have hθ0 : ∀ t, ∀ᶠ s in atBot, S.arg s t = (S.pos t - S.pos s).arg := by
    rw [hSarg]; exact fun t => hsec.2 t (mem_univ _)
  set T0 := max T 0 with hT0
  have hT00 : 0 ≤ T0 := le_max_right _ _
  have heq : ∀ t ≥ T0, a.u t = S.pos (σ t) := fun t ht => (he t ((le_max_left _ _).trans ht)).2
  have hσm0 : MonotoneOn σ (Ici T0) := hσm.mono (Ici_subset_Ici.2 (le_max_left _ _))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T0)).bddAbove_image
    (Complex.continuous_re.comp hcont).continuousOn
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (htop.eventually_gt_atTop B)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (max Y (σ T0))] with k hk
  intro σ₁ σ₂ m S' c y r f hsame hkσ h12 hsub hadm hclear hq hn1 hn2
  obtain ⟨d1, hd1⟩ := Option.ne_none_iff_exists'.1 hn1
  obtain ⟨d2, hd2⟩ := Option.ne_none_iff_exists'.1 hn2
  have hm : m = a.sample := rfl
  have hcut : cutCurve g0 (I k m) m = c := by
    have h1 : cutCurve g0 (I k m) m
        = d2.part (((I k m).1 : ℝ) / (I k m).2.1) 1 := by
      unfold cutCurve orElse'
      rw [show m (I k m).2.1 = some d2 from hd2]
      push_cast
      rfl
    rw [h1, ← after_sample a hcont hq hd1 hd2]
    exact hsame d1 d2 hd1 hd2
  obtain ⟨hcs, hcp, hr, -, hne, hinj⟩ := hadm
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  set K' := closure (halfDisk (r : ℝ)) with hK'
  have hKim : ∀ z ∈ K', 0 ≤ z.im := fun z hz =>
    closure_minimal (t := {b : ℂ | 0 ≤ b.im})
      (fun (w : ℂ) (hw : w ∈ halfDisk (r : ℝ)) => le_of_lt (show (0 : ℝ) < w.im from hw.1))
      (isClosed_le continuous_const Complex.continuous_im) hz
  have hreal : ∀ s : ℝ, |s| < r → (s : ℂ) ∈ K' := by
    intro s hs
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun ε : ℝ => (s : ℂ) + (ε : ℂ) * Complex.I) ?_ ?_
    · have h : Continuous fun ε : ℝ => (s : ℂ) + (ε : ℂ) * Complex.I := by fun_prop
      have h2 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h2
    · have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r - |s| :=
        (eventually_lt_nhds (sub_pos.2 hs)).filter_mono nhdsWithin_le_nhds
      filter_upwards [h, self_mem_nhdsWithin] with ε h1 h2
      have h2' : (0 : ℝ) < ε := h2
      refine ⟨?_, ?_⟩
      · show 0 < ((s : ℂ) + (ε : ℂ) * Complex.I).im
        simpa using h2'
      · rw [mem_ball_zero_iff]
        refine lt_of_le_of_lt (norm_add_le _ _) ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2']
        linarith
  have hsl := (slit_spec hcs hcp).1
  have hfc : ContinuousOn f K' := by
    intro z hz
    refine ContinuousAt.comp_continuousWithinAt (g := value)
      (f := fun z : ℂ => c.slitChart (pt (z + (y : ℝ)))) (contAt_value (hne z hz)) ?_
    refine (hsl.2.comp (f := fun z : ℂ => pt (z + (y : ℝ))) ?_ fun w hw => ?_) z hz
    · exact (OnePoint.continuous_coe.comp (continuous_id.add continuous_const)).continuousOn
    · exact pt_mem_closure (by simpa using hKim w hw)
  have hfi : InjOn f K' := fun z hz w hw e => hinj hz hw (congrArg Complex.exp e)
  have hfd : DifferentiableOn ℂ f (halfDisk (r : ℝ)) := by
    intro z hz
    have hw : z + ((y : ℝ) : ℂ) ∈ H := by
      show 0 < (z + ((y : ℝ) : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hz.1
    have h1 : DifferentiableAt ℂ (localCoord c.slitChart) (z + ((y : ℝ) : ℂ)) :=
      hsl.1.2.2.2.2 _ (mem_image_of_mem pt hw) (hne z (subset_closure hz))
    exact (DifferentiableAt.comp (f := fun w : ℂ => w + ((y : ℝ) : ℂ)) z h1
      (differentiableAt_id.add_const _)).differentiableWithinAt
  obtain ⟨hex, hall⟩ := sided_lift hr hfc hfi hfd
  have hcast : ((r : ℝ) : ℂ) = (r : ℂ) := Complex.ofReal_ratCast r
  try simp only [hcast] at hex hall
  refine ⟨hex, fun L hL => ?_⟩
  have hLv := hall L hL.1 hL.2
  have hr2 : |(-(r : ℝ) / 2)| < r ∧ |((r : ℝ) / 2)| < r := by
    constructor
    · rw [neg_div, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have htr : c.trace = (fun t : ℝ => pt (S.pos (σ₁ + t * (σ₂ - σ₁)))) '' unitInterval := by
    have h : Continuous fun t : ℝ => pt (S.pos (σ₁ + t * (σ₂ - σ₁))) :=
      continuous_pt.comp (hpc.comp (by fun_prop))
    exact N5_2.trace_ofFun h.continuousOn
  have hend : ∀ s : ℝ, |s| < r → ∃ t ∈ Icc σ₁ σ₂, f s = S.pos t ∧
      c.slitChart (pt ((s : ℂ) + ((y : ℝ) : ℂ))) = pt (S.pos t) := by
    intro s hs
    have hnp := hne _ (hreal s hs)
    have hcst : ((s + (y : ℝ) : ℝ) : ℂ) = (s : ℂ) + ((y : ℝ) : ℂ) := by push_cast; ring
    have h1 := slit_real hsl (t := s + (y : ℝ)) (by rw [hcst]; exact hnp)
    rw [hcst] at h1
    have h2 : c.slitChart (pt ((s : ℂ) + ((y : ℝ) : ℂ))) ∈ c.trace := not_not.1 h1
    rw [htr] at h2
    obtain ⟨t, ht, e⟩ := h2
    have h01 : t ∈ Icc (0 : ℝ) 1 := ht
    refine ⟨σ₁ + t * (σ₂ - σ₁), ⟨?_, ?_⟩, ?_, e.symm⟩
    · exact le_add_of_nonneg_right (mul_nonneg h01.1 (sub_nonneg.2 h12.le))
    · have := mul_le_of_le_one_left (sub_nonneg.2 h12.le) h01.2
      linarith
    · show value (c.slitChart (pt ((s : ℂ) + ((y : ℝ) : ℂ)))) = _
      rw [← e]; rfl
  obtain ⟨t₁, ht₁, hf₁, hE₁⟩ := hend _ hr2.1
  obtain ⟨t₂, ht₂, hf₂, hE₂⟩ := hend _ hr2.2
  have h12' : t₁ ≠ t₂ := by
    intro h
    have := hfi (hreal _ hr2.1) (hreal _ hr2.2) (by rw [hf₁, hf₂, h])
    have := Complex.ofReal_injective this
    linarith
  refine ⟨t₁, hsub ht₁, t₂, hsub ht₂, hf₁, hf₂, ?_⟩
  have hfar : ∀ t ∈ Icc σ₁ σ₂, σ T0 < t ∧ S.pos t ∉ a.u '' Icc 0 T0 := by
    intro t ht
    have htk : max Y (σ T0) < t := hk.trans_le (hkσ.trans ht.1)
    refine ⟨(le_max_right _ _).trans_lt htk, ?_⟩
    rintro ⟨s, hs, e⟩
    have h1 : (a.u s).re ≤ B := hB ⟨s, hs, rfl⟩
    have h2 := hY t ((le_max_left _ _).trans htk.le)
    rw [← e] at h2
    exact absurd (h2.trans_le h1) (lt_irrefl _)
  have hfarev := farArg_sample hpc hpi hbot htop hθ hθ0 a hcont hT00 hσm0 hσt heq g0 h12'
    (hfar t₁ ht₁).1 (hfar t₂ ht₂).1 (hfar t₁ ht₁).2 (hfar t₂ ht₂).2
  -- the reading at this rectangle
  have hfdef : tailChart c y = f := rfl
  have hOK : tailOK g0 (I k m) m := by
    refine ⟨hrR, ?_, ?_⟩
    · rw [hcut]; exact hcs
    · rw [hcut]; exact hcp
  show -tailRead p.σ g0 (I k m) m = _
  rw [neg_eq_iff_eq_neg, ← mul_neg, neg_sub]
  unfold tailRead
  rw [if_pos hOK]
  unfold tailVal
  simp only [hcut]
  change p.σ * ((tailDeriv (tailChart c y) r).arg
      + argChange (tailPath (tailChart c y) r (tailDeriv (tailChart c y) r))
      - limUnder atTop fun N : ℕ => farArg (nearEnd g0 N m) (leftEnd c y r) (rightEnd c y r)) = _
  have hleft : leftEnd c y r = pt (S.pos t₁) := by
    have h : ((-(r : ℝ) / 2 : ℝ) : ℂ) = -((r : ℝ) : ℂ) / 2 := by push_cast; ring
    rw [h] at hE₁; exact hE₁
  have hright : rightEnd c y r = pt (S.pos t₂) := by
    have h : (((r : ℝ) / 2 : ℝ) : ℂ) = ((r : ℝ) : ℂ) / 2 := by push_cast; ring
    rw [h] at hE₂; exact hE₂
  have hlim : (limUnder atTop fun N : ℕ => farArg (nearEnd g0 N m) (leftEnd c y r)
      (rightEnd c y r)) = S.arg (min t₁ t₂) (max t₁ t₂) := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [hfarev] with N hN
    rw [hleft, hright, hm]; exact hN.symm
  set z0 : ℂ := ((r : ℝ) : ℂ) / 2 * Complex.I with hz0
  have hz0U : z0 ∈ halfDisk (r : ℝ) := by
    have e : z0 = (((r : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by rw [hz0]; push_cast; ring
    refine ⟨?_, ?_⟩
    · show 0 < z0.im
      rw [e]; simpa using half_pos hrR
    · rw [mem_ball_zero_iff, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hrR)]
      exact half_lt_self hrR
  have hUo : IsOpen (halfDisk (r : ℝ)) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hd : tailDeriv f r = deriv f z0 := by
    have h1 : HasDerivAt f (deriv f z0) z0 :=
      (hfd.differentiableAt (hUo.mem_nhds hz0U)).hasDerivAt
    refine Tendsto.limUnder_eq ((hasDerivAt_iff_tendsto_slope.1 h1).comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => ?_⟩
    · have h0 : Tendsto (fun N : ℕ => (((r : ℝ) / 4 / ((N : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((r : ℝ) / 4)
        rw [mul_zero] at h
        have h' := Complex.continuous_ofReal.tendsto (0 : ℝ) |>.comp h
        rw [Complex.ofReal_zero] at h'
        refine h'.congr fun N => ?_
        simp only [Function.comp_apply, mul_one_div]
      have := h0.const_add z0
      rwa [add_zero] at this
    · have hpos : (0 : ℝ) < (r : ℝ) / 4 / ((N : ℝ) + 1) := by positivity
      refine fun h => hpos.ne' ?_
      have := add_eq_left.1 (mem_singleton_iff.1 h)
      exact_mod_cast this
  have hpath : argChange (tailPath f r (tailDeriv f r))
      = argChange (secPath f z0 (-((r : ℝ) : ℂ) / 2) (((r : ℝ) : ℂ) / 2)) := by
    refine argChange_congr fun t ht => ?_
    have hm' : max 0 (min t 1) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
    rw [hd]
    simp only [tailPath, secPath, hm', ← hz0]
  simp only [hz0, hcast] at hLv hpath hd
  rw [hfdef, hlim, hpath, hd]
  have hL1 : ((-(r : ℝ) / 2 : ℝ) : ℂ) = -(r : ℂ) / 2 := by
    rw [← hcast]; push_cast; ring
  have hL2 : (((r : ℝ) / 2 : ℝ) : ℂ) = (r : ℂ) / 2 := by
    rw [← hcast]; push_cast; ring
  rw [hL1, hL2, hLv]
/-- **The value of the arm on its far tail is a measurable reading of its samples.** -/
theorem tail_value (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (I : ℕ → (ℚ → Option Curve) → ℚ × ℚ × ℚ × ℚ) (hI : ∀ k, Measurable (I k))
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∃ V : ℕ → (ℚ → Option Curve) → ℝ, (∀ k, Measurable (V k)) ∧
      ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
        (∃ T : ℝ, ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧
          ∀ t ≥ T, σ t ∈ (sheets p (π / 2) (sectorWalls p x.rep).1 n).I ∧
            (regularArms p x.rep u).1.u t
              = (sheets p (π / 2) (sectorWalls p x.rep).1 n).pos (σ t)) → ∀ᶠ k in atTop,
          ∀ σ₁ σ₂ : ℝ,
          let m := (regularPair p x.rep u).1.1
          let S := sheets p (π / 2) (sectorWalls p x.rep).1 n
          let c := Curve.ofFun fun t => pt (S.pos (σ₁ + t * (σ₂ - σ₁)))
          let y := (I k m).2.2.1
          let r := (I k m).2.2.2
          let f := fun z : ℂ => localCoord c.slitChart (z + (y : ℝ))
          (∀ a d : Curve, (regularArms p x.rep u).1.sample (I k m).1 = some a →
            (regularArms p x.rep u).1.sample (I k m).2.1 = some d → d.after a = c) →
          (k : ℝ) ≤ σ₁ → σ₁ < σ₂ → Icc σ₁ σ₂ ⊆ S.I →
          (c.Simple ∧ pole ∉ c.trace ∧ 0 < r ∧ r < |y| ∧
            (∀ z ∈ closure (halfDisk r), c.slitChart (pt (z + (y : ℝ))) ≠ pole) ∧
            InjOn (Complex.exp ∘ f) (closure (halfDisk r))) →
          (∀ z ∈ closure (halfDisk r), ∀ t ∈ S.I,
            Complex.exp (f z) = Complex.exp (S.pos t) → z.im = 0 ∧ t ∈ Icc σ₁ σ₂) →
          (I k m).1 < (I k m).2.1 →
          (regularArms p x.rep u).1.sample (I k m).1 ≠ none →
          (regularArms p x.rep u).1.sample (I k m).2.1 ≠ none →
          (∃ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk r)) f L ∧
              Tendsto (L (r / 2 * Complex.I)) (𝓝[closure (halfDisk r) \ {(r / 2 * Complex.I : ℂ)}]
                (r / 2 * Complex.I)) (𝓝 (deriv f (r / 2 * Complex.I)).arg)) ∧
          ∀ L : ℂ → ℂ → ℝ, (PairLift (closure (halfDisk r)) f L ∧
              Tendsto (L (r / 2 * Complex.I)) (𝓝[closure (halfDisk r) \ {(r / 2 * Complex.I : ℂ)}]
                (r / 2 * Complex.I)) (𝓝 (deriv f (r / 2 * Complex.I)).arg)) →
          ∃ t₁ ∈ S.I, ∃ t₂ ∈ S.I, f (-(r : ℝ) / 2 : ℝ) = S.pos t₁ ∧ f ((r : ℝ) / 2 : ℝ) = S.pos t₂ ∧
            V k m = p.σ * (S.arg (min t₁ t₂) (max t₁ t₂)
              - L (-(r : ℝ) / 2 : ℝ) ((r : ℝ) / 2 : ℝ)) := by
  obtain ⟨V, hV, h⟩ := tail_value_rays K p hK hp u I hI h29
  refine ⟨V, hV, h (fun x => originRay p (π / 2) x.rep) ?_⟩
  have hr0 := N21_2.seed_r_pos hp.2.2.1
  obtain ⟨a', c', ha', -, -, -, -, hlines⟩ :=
    exists_measurable_wallLines K p hK hp (fun _ => True) (by simp)
  filter_upwards [hlines] with x hline n
  intro S
  set S0 := a' x with hS0
  have hS0e : S0 = sheets p (π / 2) (sectorWalls p x.rep).1 0 :=
    (congrArg Prod.fst hline).symm
  have hline0 := ha' x
  rw [← hS0] at hline0
  have hposn : ∀ t, S.pos t = S0.pos t + (n : ℂ) * (fullTurn : ℂ) * Complex.I := by
    intro t
    rw [hS0e]
    show (sheets p (π / 2) (sectorWalls p x.rep).1 n).pos t = _
    simp [sheets, Passage.logLine, deck]
    ring
  have hre : ∀ t, (S.pos t).re = (S0.pos t).re := fun t => by
    rw [hposn]; simp
  refine ⟨?_, fun s t h => ?_, ?_, ?_⟩
  · rw [funext hposn]; exact hline0.cont.add continuous_const
  · rw [hposn, hposn] at h; exact hline0.inj (add_right_cancel h)
  · simp only [hre]; exact hline0.bot
  · simp only [hre]; exact hline0.top

end IGBlueprint.Lib.N46_1
