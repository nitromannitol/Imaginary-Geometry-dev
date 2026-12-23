import IGBlueprint.Lib.N62_8FinBkGate

/-!
# Node 66.1, `ReadStep`: a flow line has side charts

`Sided O c τ`: the passage `c` has a side chart at the time `τ` with the half disc in `O`. `Slit.sided`: the chart of the slit gives one at each inner time.
`reg_sided`: so a stage has side charts on its first excursion. `sided_carry`: side charts move with a conformal map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N27_5Fin

/-- The passage has a side chart at the time `τ`, on one of its sides. -/
def Sided (O : Set ℂ) (c : Passage) (τ : ℝ) : Prop :=
  ∃ (σ : Side) (r : ℝ) (Φ : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (α : ℂ → ℝ) (ρ : ℝ → ℝ), SideChart c σ τ r Φ L α ρ ∧ MapsTo Φ (halfDisk r) O

variable {F : ℂ → ℂ} {β : ℂ → ℝ} {A B : ℝ}

/-- **The chart of a slit is a side chart at each inner time.** -/
theorem slit_sided {p : Passage} {u τ : ℝ} (hu : 0 < u) (hτ : τ ∈ Ioo 0 u) (hI : Ioo 0 u ⊆ p.I)
    (S : Slit (fun s => p.pos (u * s)) F β A B) (ha : liftedSecants (Icc 0 u) p.pos p.arg)
    (h0 : ∀ t ∈ Ioc 0 u, p.arg 0 t = (p.pos t).arg) : Sided H p τ := by
  obtain ⟨c, T, b⟩ := S.exists_bank .right
  have hs : ∀ y : ℝ, Side.right.sign * y = y := fun y => by simp [Side.sign]
  obtain ⟨LF, hLF, hLFd, -⟩ := S.exists_turn b (a := fun s t => p.arg (u * s) (u * t))
    ⟨ha.1.comp (f := fun q : ℝ × ℝ => (u * q.1, u * q.2)) (by fun_prop) fun q hq =>
      ⟨⟨mul_nonneg hu.le hq.1.1, by nlinarith [hq.1.2]⟩, ⟨mul_nonneg hu.le hq.2.1.1, by nlinarith [hq.2.1.2]⟩,
        mul_lt_mul_of_pos_left hq.2.2 hu⟩, fun q hq => ha.2 (u * q.1, u * q.2)
      ⟨⟨mul_nonneg hu.le hq.1.1, by nlinarith [hq.1.2]⟩, ⟨mul_nonneg hu.le hq.2.1.1, by nlinarith [hq.2.1.2]⟩,
        mul_lt_mul_of_pos_left hq.2.2 hu⟩⟩
    (fun t ht => by
      rw [mul_zero]; exact h0 _ ⟨mul_pos hu ht.1, by nlinarith [ht.2]⟩)
  -- the point of the bank
  have hτu : τ / u ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hτ.1 hu, (div_lt_one hu).2 hτ.2⟩
  obtain ⟨y, hy, hTy⟩ : ∃ y ∈ Ioo 0 c, T y = τ / u := by
    obtain ⟨y, hy, h1⟩ := intermediate_value_Icc' b.pos.le b.cont (by rw [b.tip, b.root]; exact Ioo_subset_Icc_self hτu)
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, h1⟩
    · rintro rfl; rw [b.tip] at h1; exact hτu.2.ne h1.symm
    · rintro rfl; rw [b.root] at h1; exact hτu.1.ne h1
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r > 0, r ≤ y ∧ r ≤ c - y := ⟨min y (c - y), lt_min hy.1 (by linarith [hy.2]), min_le_left _ _, min_le_right _ _⟩
  have hx : ∀ x ∈ Ioo (-r) r, y + x ∈ Ioo 0 c := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb : ∀ z ∈ base r, (y : ℂ) + z ∈ halfSide .right := fun z hz => by
    have h1 : |z.re| < r := (Complex.abs_re_le_norm z).trans_lt hz.2
    rcases hz.1.eq_or_lt with h2 | h2
    · refine Or.inr ⟨by simp [← h2], ?_⟩
      rw [hs]; simp only [Complex.add_re, Complex.ofReal_re]; linarith [(abs_lt.1 h1).1]
    · refine Or.inl ?_
      show 0 < ((y : ℂ) + z).im
      simpa using h2
  have hh : ∀ z ∈ halfDisk r, (y : ℂ) + z ∈ QuantumZipper.H := fun z hz => by
    have h2 : 0 < z.im := hz.1
    show 0 < ((y : ℂ) + z).im
    simpa using h2
  have hcF : ContinuousOn F (halfSide .right) := S.plate.cont.mono (halfSide_bar _)
  have hne : ∀ z ∈ halfSide .right, ∀ w ∈ halfSide .right, z ≠ w → F z ≠ F w := fun z hz w hw hzw e => by
    have h1 := (hLF.2 z hz w hw hzw).1
    exact h1.1 (by rw [e, sub_self, zero_div])
  refine ⟨.right, r, fun z => F (y + z), fun z w => LF (y + z) (y + w), fun z => β (y + z), fun x => u * T (y + x), ⟨hr, hcF.comp (by fun_prop) hb,
    fun z hz w hw e => ?_, S.plate.hol.comp (by fun_prop) hh, ⟨?_, fun z hz w hw hzw => ?_⟩, fun z hz => ?_, ?_, ?_, ?_, fun x hx' => ?_⟩, fun z hz => ?_⟩
  · by_contra hzw
    exact hne _ (hb z hz) _ (hb w hw) (fun h => hzw (add_left_cancel h)) e
  · exact hLF.1.comp (f := fun q : ℂ × ℂ => ((y : ℂ) + q.1, (y : ℂ) + q.2)) (by fun_prop) fun q hq =>
      ⟨hb _ hq.1, hb _ hq.2.1, fun e => hq.2.2 (add_left_cancel e)⟩
  · have h1 := hLF.2 _ (hb z hz) _ (hb w hw) fun e => hzw (add_left_cancel e)
    refine ⟨?_, h1.2⟩
    have := h1.1
    rwa [add_sub_add_left_eq_sub] at this
  · refine (hLFd _ (hh z hz)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun w : ℂ => (y : ℂ) + w).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw e using hw (add_left_cancel e)
  · show u * T (y + 0) = τ
    rw [add_zero, hTy]; field_simp
  · exact (b.cont.comp (by fun_prop) fun x hx' => Ioo_subset_Icc_self (hx x hx')).const_smul u
  · intro x hx1 x' hx2 hxx
    have h1 := b.anti (Ioo_subset_Icc_self (hx x hx1)) (Ioo_subset_Icc_self (hx x' hx2)) (show y + x < y + x' by linarith)
    simp only [Side.opp, Side.sign]
    nlinarith
  · have h1 := hx x hx'
    have h2 := b.mem _ (Ioo_subset_Icc_self h1)
    have h3 : T (y + x) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · rw [← b.root]; exact b.anti (Ioo_subset_Icc_self h1) (right_mem_Icc.2 b.pos.le) h1.2
      · rw [← b.tip]; exact b.anti (left_mem_Icc.2 b.pos.le) (Ioo_subset_Icc_self h1) h1.1
    refine ⟨hI ⟨mul_pos hu h3.1, by nlinarith [h3.2]⟩, ?_⟩
    have h4 := h2.2
    rw [hs] at h4
    rw [← h4]; push_cast; rfl
  · exact (S.real_off (hh z hz)).1

/-- **A stage has side charts on its first excursion** (as `N62_8Fin.reg_banked`). -/
theorem reg_sided {w : Word} {a : Stage} {t : ℝ≥0} (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life)
    (hup : ∀ s ∈ Ioc 0 t, 0 < (a.η s).im) {p : Passage} {u : ℝ}
    (hu : 0 < u) {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 u)) (hm : StrictMonoOn φ (Icc 0 u)) (h0 : φ 0 = 0)
    (h1 : φ u = t) (hp : ∀ s ∈ Icc 0 u, p.pos s = a.η (φ s).toNNReal) (ha : liftedSecants (Icc 0 u) p.pos p.arg)
    (hn : ∀ s ∈ Ioc 0 u, p.arg 0 s = (p.pos s).arg) (hI : Ioo 0 u ⊆ p.I) {τ : ℝ} (hτ : τ ∈ Ioo 0 u) :
    Sided H p τ := by
  obtain ⟨A, B, S⟩ := stage_slit h ht0 ht hup
  have ht' : (0 : ℝ) < t := ht0
  have hI' : MapsTo (fun s => u * s) (Icc 0 1) (Icc 0 u) := fun s hs =>
    ⟨mul_nonneg hu.le hs.1, mul_le_of_le_one_right hu.le hs.2⟩
  have S' := S.reparam (φ := fun s => φ (u * s) / t) ((hc.comp (by fun_prop) hI').div_const _)
    (fun s hs r hr hsr => (div_lt_div_iff_of_pos_right ht').2 (hm (hI' hs) (hI' hr) (mul_lt_mul_of_pos_left hsr hu)))
    (by simp [h0]) (by simp only [mul_one, h1]; exact div_self ht'.ne')
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, arcOf a t (φ (u * s) / t) = p.pos (u * s) := fun s hs => by
    unfold arcOf
    rw [mul_div_cancel₀ _ ht'.ne', hp _ (hI' hs)]
  have him : (fun s => p.pos (u * s)) '' Ioc 0 1 = (fun s => arcOf a t (φ (u * s) / t)) '' Ioc 0 1 :=
    (image_congr fun s hs => hγ s (Ioc_subset_Icc_self hs)).symm
  have E := S'.ext
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have S'' : Slit (fun s => p.pos (u * s)) (zipMap a t) (zipArg a t) A B :=
    ⟨⟨E.neg, E.pos, E.cont, by rw [him]; exact E.bij, E.diff, E.inf, E.tip.trans (hγ 1 z1), E.left, E.right, E.low,
      E.high, E.top, E.bot, fun x hx => by rw [him]; exact E.mid x hx, E.injL, E.injR, E.injO⟩, S'.plate, S'.tame,
      S'.cont.congr fun s hs => (hγ s hs).symm, fun s hs r hr hsr => S'.inj hs hr (by
        simp only [hγ s hs, hγ r hr]; exact hsr), (hγ 0 z0).symm.trans S'.zero, fun s hs => by
        rw [← hγ s (Ioc_subset_Icc_self hs)]; exact S'.up s hs⟩
  exact slit_sided hu hτ hI S'' ha hn

/-- The inverse of a continuous injection on a compact set is continuous. -/
theorem cont_inv {X Y : Type*} [TopologicalSpace X] [Nonempty X] [TopologicalSpace Y] [T2Space Y] {K : Set X}
    (hK : IsCompact K) {F : X → Y} (hF : ContinuousOn F K) (hi : InjOn F K) :
    ContinuousOn (Function.invFunOn F K) (F '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨F '' (t ∩ K),
    ((hK.inter_left ht).image_of_continuousOn (hF.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at h
    exact ⟨⟨x, ⟨h, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn hx.2]; exact hx.1, x, hx.2, rfl⟩

/-- **Side charts move with a conformal map**, with the formulas. `g` is the inverse of the time `t`. -/
theorem side_carry {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {β : ℂ → ℝ} {a v : Passage} {s u k c : ℝ} {I : Set ℝ} {t : ℝ → ℝ}
    (hd : DifferentiableOn ℂ f V) (hi : InjOn f V) (hT : PairLift V f T)
    (hdiag : ∀ z ∈ V, Tendsto (T z) (𝓝[≠] z) (𝓝 (β z))) (C : Carries k c V f T a v I t) (hI : I ∈ 𝓝 s) (hts : t s = u)
    {σ : Side} {r : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ} (S : SideChart v σ u r Φ L α ρ) :
    ∃ r₀ ∈ Ioc 0 r, ∃ g : ℝ → ℝ, SideChart a σ s r₀ (f ∘ Φ) (fun z w => L z w + T (Φ z) (Φ w)) (fun z => α z + β (Φ z)) (fun x => g (ρ x)) ∧
      MapsTo Φ (base r₀) V ∧ ∀ x ∈ Ioo (-r₀) r₀, g (ρ x) ∈ I ∧ t (g (ρ x)) = ρ x := by
  have hr := S.pos
  have hs := mem_of_mem_nhds hI
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hb0 : (0 : ℂ) ∈ base r := by simpa using N62_8Fin.mem_base h0
  have hΦ0 : Φ 0 ∈ V := by
    have := (S.mem 0 h0).2
    rw [Complex.ofReal_zero, S.at_, ← hts] at this
    rw [this]; exact (C.pos s hs).1
  -- a neighbourhood of `s` in which the time `t` can be inverted
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.1 hI
  have hJ : Icc (s - ε / 2) (s + ε / 2) ⊆ I := fun x hx => hεI (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  set J := Icc (s - ε / 2) (s + ε / 2) with hJd
  have hle : s - ε / 2 ≤ s + ε / 2 := by linarith
  have him : t '' J = Icc (t (s - ε / 2)) (t (s + ε / 2)) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hle (C.cont.mono hJ))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨C.mono.monotoneOn (hJ (left_mem_Icc.2 hle)) (hJ hx) hx.1, C.mono.monotoneOn (hJ hx) (hJ (right_mem_Icc.2 hle)) hx.2⟩
  have hu1 : u ∈ Ioo (t (s - ε / 2)) (t (s + ε / 2)) := by
    rw [← hts]
    exact ⟨C.mono (hJ (left_mem_Icc.2 hle)) hs (by linarith), C.mono hs (hJ (right_mem_Icc.2 hle)) (by linarith)⟩
  set g := Function.invFunOn t J with hg
  have g1 : ∀ y ∈ t '' J, g y ∈ J ∧ t (g y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have g2 : ContinuousOn g (t '' J) :=  cont_inv isCompact_Icc (C.cont.mono hJ) (C.mono.injOn.mono hJ)
  have g3 : ∀ y ∈ t '' J, ∀ y' ∈ t '' J, y < y' → g y < g y' := fun y hy y' hy' h => by
    refine (C.mono.lt_iff_lt (hJ (g1 y hy).1) (hJ (g1 y' hy').1)).1 ?_
    rwa [(g1 y hy).2, (g1 y' hy').2]
  -- a small radius
  obtain ⟨r₁, hr₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 (S.cont 0 hb0 (hV.mem_nhds hΦ0))
  have hρ0 : ContinuousAt ρ 0 := S.time.continuousAt (Ioo_mem_nhds h0.1 h0.2)
  obtain ⟨r₂, hr₂, h2⟩ := Metric.mem_nhds_iff.1 (hρ0 (by rw [S.at_]; exact Ioo_mem_nhds hu1.1 hu1.2))
  obtain ⟨r₀, hr₀, hl1, hl2, hl3⟩ : ∃ r₀ > 0, r₀ ≤ r ∧ r₀ ≤ r₁ ∧ r₀ ≤ r₂ :=
    ⟨min r (min r₁ r₂), lt_min hr (lt_min hr₁ hr₂), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hB : base r₀ ⊆ base r := base_mono' hl1
  have hH : halfDisk r₀ ⊆ halfDisk r := half_mono hl1
  have hJ' : Ioo (-r₀) r₀ ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) hl1
  have hin : MapsTo Φ (base r₀) V := fun z hz => h1 ⟨mem_ball_zero_iff.2 (hz.2.trans_le hl2), hB hz⟩
  have hρJ : ∀ x ∈ Ioo (-r₀) r₀, ρ x ∈ t '' J := fun x hx => by
    rw [him]
    exact Ioo_subset_Icc_self (h2 (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have hP : PairLift (base r₀) (f ∘ Φ) fun z w => L z w + T (Φ z) (Φ w) :=
    N27_3Fin.pairLift_comp (PairLift.mono' S.pair hB) (S.cont.mono hB) hT hin
  refine ⟨r₀, ⟨hr₀, hl1⟩, g, ⟨hr₀, hd.continuousOn.comp (S.cont.mono hB) hin,
    fun z hz w hw e => S.inj (hB hz) (hB hw) (hi (hin hz) (hin hw) e), hd.comp (S.diff.mono hH) (hin.mono_left half_base), hP, fun z hz => ?_, ?_,
    g2.comp (S.time.mono hJ') hρJ, fun x hx y hy hxy => ?_, fun x hx => ?_⟩, hin, fun x hx => ⟨hJ (g1 _ (hρJ x hx)).1, (g1 _ (hρJ x hx)).2⟩⟩
  · have hz' := (half_open r₀).mem_nhds hz
    refine (S.diag z (hH hz)).add ((hdiag _ (hin (half_base hz))).comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨((S.diff.mono hH z hz).differentiableAt hz').continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hz'] with w hw hw' he
    exact hw (S.inj (hB (half_base hw')) (hB (half_base hz)) he)
  · show g (ρ 0) = s
    have h3 := g1 _ (hρJ 0 ⟨by linarith, hr₀⟩)
    rw [S.at_] at h3 ⊢
    exact C.mono.injOn (hJ h3.1) hs (h3.2.trans hts.symm)
  · have h3 := S.mono (hJ' hx) (hJ' hy) hxy
    dsimp only at h3 ⊢
    cases σ <;> simp only [Side.opp, Side.sign, one_mul, neg_mul, neg_lt_neg_iff] at h3 ⊢
    · exact g3 _ (hρJ x hx) _ (hρJ y hy) h3
    · exact g3 _ (hρJ y hy) _ (hρJ x hx) h3
  · obtain ⟨h3, h4⟩ := g1 _ (hρJ x hx)
    refine ⟨C.sub (hJ h3), ?_⟩
    show f (Φ x) = _
    rw [(S.mem x (hJ' hx)).2, ← (C.pos _ (hJ h3)).2, h4]

/-- **Side charts move with a conformal map.** -/
theorem sided_carry {O V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {β : ℂ → ℝ} {a v : Passage} {s u k c : ℝ} {I : Set ℝ} {t : ℝ → ℝ}
    (hd : DifferentiableOn ℂ f V) (hi : InjOn f V) (hm : MapsTo f V O) (hT : PairLift V f T)
    (hdiag : ∀ z ∈ V, Tendsto (T z) (𝓝[≠] z) (𝓝 (β z))) (C : Carries k c V f T a v I t) (hI : I ∈ 𝓝 s) (hts : t s = u)
    {W : Set ℂ} (h : Sided W v u) : Sided O a s := by
  obtain ⟨σ, r, Φ, L, α, ρ, S, -⟩ := h
  obtain ⟨r₀, -, g, h1, h2, -⟩ := side_carry hV hd hi hT hdiag C hI hts S
  exact ⟨σ, r₀, _, _, _, _, h1, fun z hz => hm (h2 (half_base hz))⟩

end IGBlueprint.Lib.N66_1Fin
