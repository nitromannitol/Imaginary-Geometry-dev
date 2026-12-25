import IGBlueprint.Lib.PrintedP5S6aConicSlit

/-! A conic flow line and an ordinary flow line with a common arc, the conic line being simple only
since a fresh time. On the arc, away from the seed, the height of the conic line is the height of the
ordinary line plus `α` times the argument carried by the tip logarithm plus `β` times the logarithm
of the modulus, up to one multiple of the period. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedP5

open Set Filter Topology Metric Complex
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

/-- **The conic line against the ordinary field of the same ray, near a fresh arc.** -/
theorem conic_diff_arc (k α β : ℝ) (hk : 0 < k) (arc : ℝ → ℂ) (x : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (e : PlaneRay) (T : ℝ) (q : ℂ) (he : ArcRay e T q arc x ρ)
    (u t₀ : ℝ) (hut : u < t₀) (ht₀ : t₀ < T) (hiu : InjOn e.η (Icc u T))
    (hfresh : Disjoint (e.η '' Ioc u T) (e.trace u))
    (hne : ∀ t ≤ T, e.η t ≠ 0) (hl : ContinuousOn e.tipLog (Iic T))
    (hx : e.η t₀ + q = x)
    (θ : ℂ → ℝ) (hθ : ContinuousOn θ (ball x ρ)) (hθa : ∀ z ∈ ball x ρ, ArgOf (θ z) (z - q))
    (hθx : θ x = (e.tipLog t₀).im) :
    ∃ δ ∈ Ioc 0 ρ, ∀ y ∈ arc '' Icc 0 1 ∩ ball x δ,
      Tendsto (fun z => e.mean (Seed.flow k α β) T (z - q) - e.mean (Seed.flow k 0 0) T (z - q)
          - α * θ z - β * Real.log ‖z - q‖)
        (𝓝[ball x δ \ arc '' Icc 0 1] y) (𝓝 0) := by
  have h2π : 0 < 2 * π := by positivity
  have hc := he.1
  have hfree := he.2.2.2
  have hg := hc.1
  set K := e.trace T with hKdef
  have hK : Hull K := hull_trace hg le_rfl
  obtain ⟨-, hex, hjc⟩ := Hull.ray_eq (e := e) (K := K) (by rw [capOf_trace hg le_rfl])
  rw [capOf_trace hg le_rfl] at hex hjc
  have hcap : capOf K = T := capOf_trace hg le_rfl
  have huT : u < T := hut.trans ht₀
  set γ := slitArc e u T q with hγ
  have hA : ArcData γ := arcData_slit hg.2.2.1 huT hiu q
  have hγq : ∀ τ, γ τ - q = e.η (u + τ * (T - u)) := fun τ => by
    rw [hγ, slitArc, add_sub_cancel_right]
  set τ₀ := (t₀ - u) / (T - u) with hτ₀def
  have hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hut) (sub_pos.2 huT), (div_lt_one (sub_pos.2 huT)).2 (by linarith)⟩
  have hτt : u + τ₀ * (T - u) = t₀ := by
    rw [hτ₀def, div_mul_cancel₀ _ (sub_ne_zero.2 huT.ne')]
    ring
  have hx' : γ τ₀ = x := by
    show e.η (u + τ₀ * (T - u)) + q = x
    rw [hτt, hx]
  have hinK' : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ - q ∈ K := fun τ hτ => by
    rw [hγq]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (slitTime_mem huT hτ).2)
  have hcl : IsClosed (e.trace u) := (hull_trace hg huT.le).comp.isClosed
  have hfresh' : ∀ τ ∈ Ioc (0 : ℝ) 1, γ τ - q ∉ e.trace u := by
    intro τ hτ h
    rw [hγq] at h
    have hs := slitTime_mem' huT hτ
    rcases h with h0 | h0
    · exact hne _ hs.2 h0
    · exact hfresh.le_bot ⟨mem_image_of_mem _ hs, mem_insert_of_mem _ h0⟩
  have hsplit : ∀ z, z - q ∈ K → z - q ∈ e.trace u ∨ z ∈ γ '' Icc 0 1 := by
    rintro z (h | ⟨s, hs, h⟩)
    · exact Or.inl (by rw [h]; exact mem_insert _ _)
    rcases le_or_gt s u with hsu | hsu
    · exact Or.inl (mem_insert_of_mem _ ⟨s, hsu, h⟩)
    refine Or.inr ⟨(s - u) / (T - u),
      ⟨div_nonneg (sub_nonneg.2 hsu.le) (sub_nonneg.2 huT.le),
        (div_le_one (sub_pos.2 huT)).2 (sub_le_sub_right hs _)⟩, ?_⟩
    show e.η (u + (s - u) / (T - u) * (T - u)) + q = z
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 huT.ne'), add_sub_cancel, h, sub_add_cancel]
  have hF1 : ∀ z ∈ ball x ρ, z ∉ arc '' Icc 0 1 → z - q ∈ ext K := by
    intro z hz hz'
    have := hfree z ⟨hz, hz'⟩
    rwa [hex] at this
  obtain ⟨P, hP0, hP1⟩ := exists_sidePts_ends hA hτ₀
  set Iv : Set ℝ := Ioo P.θ₀ (P.θ₀ + 2 * π) with hIv
  set Z : ℂ → ℂ := fun v => F (baseArc γ) v + γ 0 - q with hZ
  have hsubc : (puncDisc : Set ℂ) ⊆ closedBall (0 : ℂ) 1 \ {0} := fun v hv =>
    ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hv).1.le, (mem_punc.1 hv).2⟩
  have hcm : ∀ t : ℝ, cis t ∈ closedBall (0 : ℂ) 1 \ {0} := fun t =>
    ⟨mem_closedBall_zero_iff.2 (norm_cis' t).le,
      norm_ne_zero_iff.1 (by rw [norm_cis']; exact one_ne_zero)⟩
  have hZc : ContinuousOn Z (puncDisc : Set ℂ) :=
    ((hA.hull.F_cont.mono hsubc).add continuousOn_const).sub continuousOn_const
  have hZt : ∀ t : ℝ, Tendsto Z (𝓝[(puncDisc : Set ℂ)] cis t) (𝓝 (γ (P.φ t) - q)) := by
    intro t
    have h1 := (ContinuousWithinAt.mono (hA.hull.F_cont _ (hcm t)) hsubc).tendsto
    have h2 := (h1.add_const (γ 0)).sub_const q
    rwa [P.F_eq, sub_add_cancel] at h2
  have hZK : ∀ t ∈ Iv, ∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] cis t, Z v ∉ K := by
    intro t ht
    have h1 := (hZt t).eventually (hcl.isOpen_compl.mem_nhds (hfresh' _ (P.pos_of_mem hP0 ht)))
    filter_upwards [h1, self_mem_nhdsWithin] with v h2 hv h3
    rcases hsplit (Z v + q) (by rwa [add_sub_cancel_right]) with h | h
    · rw [add_sub_cancel_right] at h
      exact h2 h
    · simp only [hZ, sub_add_cancel] at h
      rw [← ArcData.sub_mem_base, add_sub_cancel_right] at h
      exact Hull.ext_disjoint (hA.hull.F_mem hv) h
  have hLI : P.θL ∈ Iv :=
    ⟨P.L.1, P.L.2.trans P.lt1⟩
  have h1I : P.θ₁ ∈ Iv := ⟨P.lt01, P.lt1⟩
  -- the two sides lie in the unbounded complement
  have hball : ∀ t ∈ Iv, ∃ ε ∈ Ioc (0 : ℝ) 1,
      ∀ v ∈ ball (cis t) ε ∩ ball (0 : ℂ) 1, v ∈ (puncDisc : Set ℂ) ∧ Z v ∉ K := by
    intro t ht
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 (hZK t ht)
    refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun v hv => ?_⟩
    have h0 : v ≠ 0 := by
      intro h0
      have := mem_ball.1 (ball_subset_ball (min_le_right _ _) hv.1)
      rw [h0, dist_zero_left, norm_cis'] at this
      exact lt_irrefl _ this
    have hp : v ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨mem_ball_zero_iff.1 hv.2, h0⟩
    exact ⟨hp, h ⟨ball_subset_ball (min_le_left _ _) hv.1, hp⟩⟩
  have hspread : ∀ t ∈ Iv, ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∀ v ∈ ball (cis t) ε ∩ ball (0 : ℂ) 1, v ∈ (puncDisc : Set ℂ) ∧ Z v ∉ K) →
      (∃ v ∈ ball (cis t) ε ∩ ball (0 : ℂ) 1, Z v ∈ ext K) →
      ∀ v ∈ ball (cis t) ε ∩ ball (0 : ℂ) 1, Z v ∈ ext K := by
    rintro t - ε - hW ⟨w, hw, hwe⟩ v hv
    have hpre : IsPreconnected (Z '' (ball (cis t) ε ∩ ball (0 : ℂ) 1)) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _
        (hZc.mono fun a ha => (hW a ha).1)
    have hdis : Disjoint (Z '' (ball (cis t) ε ∩ ball (0 : ℂ) 1)) K := by
      rw [disjoint_left]
      rintro _ ⟨a, ha, rfl⟩
      exact (hW a ha).2
    exact ext_of_preconnected hpre hdis (mem_image_of_mem _ hw) hwe (mem_image_of_mem _ hv)
  have hmeet : ∀ (t : ℝ) (ε : ℝ), 0 < ε → ∀ t', cis t' ∈ ball (cis t) ε →
      ∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] cis t', v ∈ ball (cis t) ε ∩ ball (0 : ℂ) 1 := by
    intro t ε _ t' ht'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht'), self_mem_nhdsWithin]
      with v h1 h2
    exact ⟨h1, mem_ball_zero_iff.2 (mem_punc.1 h2).1⟩
  have hcisc : Continuous fun t : ℝ => cis t := by
    show Continuous fun t : ℝ => Complex.exp ((t : ℂ) * I)
    fun_prop
  have hloc : ∀ t ∈ Iv, ∀ᶠ t' in 𝓝 t,
      ((∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] cis t', Z v ∈ ext K) ↔
        (∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] cis t, Z v ∈ ext K)) := by
    intro t ht
    obtain ⟨ε, hε, hW⟩ := hball t ht
    have hev : ∀ t', cis t' ∈ ball (cis t) ε →
        ((∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] cis t', Z v ∈ ext K) ↔
          ∃ v ∈ ball (cis t) ε ∩ ball (0 : ℂ) 1, Z v ∈ ext K) := by
      intro t' ht'
      have := neBot_punc (norm_cis' t')
      constructor
      · intro h
        obtain ⟨v, h1, h2⟩ := (h.and (hmeet t ε hε.1 t' ht')).exists
        exact ⟨v, h2, h1⟩
      · intro h
        exact (hmeet t ε hε.1 t' ht').mono fun v hv => hspread t ht ε hε hW h v hv
    have h1 : ∀ᶠ t' in 𝓝 t, cis t' ∈ ball (cis t) ε :=
      (hcisc.tendsto t).eventually (ball_mem_nhds _ hε.1)
    filter_upwards [h1] with t' ht'
    exact (hev t' ht').trans (hev t (mem_ball_self hε.1)).symm
  have hZL : ∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] cis P.θL, Z v ∈ ext K := by
    have h0 : γ (P.φ P.θL) = x := by rw [P.φL, hx']
    have h1 := (hZt P.θL).eventually (ball_mem_nhds _ hρ)
    rw [h0] at h1
    filter_upwards [hZK _ hLI, h1] with v h2 h3
    have h4 : Z v + q ∈ ball x ρ := by
      rw [mem_ball]
      rwa [← dist_sub_right _ _ q, add_sub_cancel_right]
    have h5 : Z v + q ∉ arc '' Icc 0 1 := fun h => by
      have h6 := hfree
      refine h2 ?_
      obtain ⟨σ, hσ, h7⟩ := h
      have h8 : arc σ - q ∈ K := by
        obtain ⟨-, ⟨u₁, t₁, -, htT, -, -, -, himg⟩, -, -⟩ := he
        have h9 : arc σ ∈ (fun s => e.η s + q) '' Icc u₁ t₁ := by
          rw [himg]
          exact mem_image_of_mem _ hσ
        obtain ⟨s, hs, h10⟩ := h9
        rw [← h10, add_sub_cancel_right]
        exact mem_insert_of_mem _ (mem_image_of_mem _ (hs.2.trans htT))
      rwa [h7, add_sub_cancel_right] at h8
    have := hF1 _ h4 h5
    rwa [add_sub_cancel_right] at this
  have hZext : ∀ t ∈ Iv, ∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] cis t, Z v ∈ ext K := by
    intro t ht
    have : PreconnectedSpace Iv := Subtype.preconnectedSpace isPreconnected_Ioo
    have hlc : IsLocallyConstant fun s : Iv =>
        (∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] cis s.1, Z v ∈ ext K) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
        (continuous_subtype_val.tendsto s).eventually
          ((hloc s.1 s.2).mono fun _ h => propext h)
    have := hlc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨P.θL, hLI⟩
    exact Eq.mpr this hZL
  -- the boundary values on the circle
  set Ψ : ℝ → ℂ := fun t => limUnder (𝓝[(puncDisc : Set ℂ)] cis t) (fun v => J K (Z v)) with hΨ
  have hchart : ∀ t ∈ Iv, ∃ R : ℝ, 0 < R ∧ ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Ioo (-R) R) ∧
      ∀ y ∈ Ioo (-R) R,
        Tendsto (fun v => J K (Z v)) (𝓝[(puncDisc : Set ℂ)] cis (t + y)) (𝓝 (cis (ψ y))) ∧
        F K (cis (ψ y)) = γ (P.φ (t + y)) - q := by
    intro t ht
    obtain ⟨ε, hε, hW⟩ := hball t ht
    have hext : ∀ v ∈ ball (cis t) ε ∩ ball (0 : ℂ) 1, Z v ∈ ext K := by
      refine hspread t ht ε hε hW ?_
      have := neBot_punc (norm_cis' t)
      obtain ⟨v, h1, h2⟩ :=
        ((hZext t ht).and (hmeet t ε hε.1 t (mem_ball_self hε.1))).exists
      exact ⟨v, h2, h1⟩
    have hside : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.exp (((t : ℂ) + z) * I) ∈ ball (cis t) ε := by
      have h1 : Continuous fun z : ℂ => Complex.exp (((t : ℂ) + z) * I) := by fun_prop
      have h2 : Complex.exp (((t : ℂ) + 0) * I) = cis t := by
        rw [add_zero]
        rfl
      have h3 := h1.tendsto 0
      rw [h2] at h3
      exact h3.eventually (ball_mem_nhds _ hε.1)
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hside
    set R := min (min r 1) (min (t - P.θ₀) (P.θ₀ + 2 * π - t)) with hR
    have hR0 : 0 < R :=
      lt_min (lt_min hr one_pos) (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))
    have hRr : R ≤ r := (min_le_left _ _).trans (min_le_left _ _)
    have hR1 : R ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hRa : R ≤ t - P.θ₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hRb : R ≤ P.θ₀ + 2 * π - t := (min_le_right _ _).trans (min_le_right _ _)
    have hyI : ∀ y ∈ Ioo (-R) R, t + y ∈ Iv := fun y hy =>
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hf : ∀ z, arcSide γ t z - q = Z (Complex.exp (((t : ℂ) + z) * I)) := fun z => rfl
    obtain ⟨ψ, -, hψc, -, hψ, -⟩ := hull_side hK (f := arcSide γ t) (c := q) hR0
      ((arcSide_cont hA t).mono (closure_minimal (fun z hz => (mem_halfDisk'.1 hz).1.le)
        (isClosed_le continuous_const Complex.continuous_im)))
      ((arcSide_inj hA t).mono (show halfDisk R ⊆ {z : ℂ | 0 < z.im ∧ ‖z‖ < 1} from fun z hz =>
        ⟨(mem_halfDisk'.1 hz).1, (mem_halfDisk'.1 hz).2.trans_le hR1⟩))
      ((arcSide_diff hA t).mono (show halfDisk R ⊆ {z : ℂ | 0 < z.im} from fun z hz =>
        (mem_halfDisk'.1 hz).1))
      (fun z hz => by
        rw [hf]
        refine hext _ ⟨hr' (by rw [dist_zero_right]; exact (mem_halfDisk'.1 hz).2.trans_le hRr), ?_⟩
        exact mem_ball_zero_iff.2 (mem_punc.1 (exp_side_punc (mem_halfDisk'.1 hz).1)).1)
      (fun y hy => by
        rw [arcSide_real P.F_eq]
        exact hinK' _ (P.mem _))
    refine ⟨R, hR0, ψ, hψc, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hψ y hy
    refine ⟨?_, by rw [h2, arcSide_real P.F_eq]⟩
    set w : ℂ → ℂ := fun v => (y : ℂ) - I * Complex.log (v * cis (-(t + y))) with hw
    have hone : cis (t + y) * cis (-(t + y)) = 1 := by
      rw [cis_mul_cis_neg, sub_self]
      simp [cis]
    have hwt : Tendsto w (𝓝[(puncDisc : Set ℂ)] cis (t + y)) (𝓝 (y : ℂ)) := by
      have h3 : Tendsto (fun v : ℂ => v * cis (-(t + y))) (𝓝 (cis (t + y))) (𝓝 1) := by
        rw [← hone]
        exact (continuous_mul_const _).tendsto _
      have h4 := ((continuousAt_clog one_mem_slitPlane).tendsto.comp h3).const_mul I
      rw [Complex.log_one, mul_zero] at h4
      have h5 := h4.const_sub (y : ℂ)
      rw [sub_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    have hwim : ∀ v ∈ (puncDisc : Set ℂ), (w v).im = -Real.log ‖v‖ := by
      intro v _
      simp [hw, Complex.log_re, norm_cis']
    have hwH : ∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] cis (t + y), w v ∈ halfDisk R := by
      have h3 : (y : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_lt.2 hy
      filter_upwards [hwt.eventually (isOpen_ball.mem_nhds h3), self_mem_nhdsWithin] with v h4 hv
      refine mem_halfDisk'.2 ⟨?_, mem_ball_zero_iff.1 h4⟩
      rw [hwim v hv]
      exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 (mem_punc.1 hv).2) (mem_punc.1 hv).1)
    refine (h1.comp (tendsto_nhdsWithin_iff.2 ⟨hwt, hwH⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    show J K (arcSide γ t (w v) - q) = J K (Z v)
    rw [hf]
    congr 2
    have h3 : v * cis (-(t + y)) ≠ 0 :=
      mul_ne_zero (mem_punc.1 hv).2 (norm_ne_zero_iff.1 (by rw [norm_cis']; exact one_ne_zero))
    have h4 : ((t : ℂ) + w v) * I = ((t + y : ℝ) : ℂ) * I + Complex.log (v * cis (-(t + y))) := by
      simp only [hw]
      push_cast
      linear_combination (-Complex.log (v * cis (-(t + y)))) * Complex.I_sq
    rw [h4, Complex.exp_add, Complex.exp_log h3]
    show cis (t + y) * (v * cis (-(t + y))) = v
    rw [mul_left_comm, hone, mul_one]
  have hΨv : ∀ t : ℝ, ∀ a : ℂ,
      Tendsto (fun v => J K (Z v)) (𝓝[(puncDisc : Set ℂ)] cis t) (𝓝 a) → Ψ t = a := by
    intro t a h
    have := neBot_punc (norm_cis' t)
    exact h.limUnder_eq
  have hΨ1 : ∀ t ∈ Iv,
      Tendsto (fun v => J K (Z v)) (𝓝[(puncDisc : Set ℂ)] cis t) (𝓝 (Ψ t)) ∧ ‖Ψ t‖ = 1 ∧
      F K (Ψ t) = γ (P.φ t) - q ∧ ContinuousAt Ψ t := by
    intro t ht
    obtain ⟨R, hR, ψ, hψc, hψ⟩ := hchart t ht
    have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.2 hR, hR⟩
    have h1 := hψ 0 h0
    rw [add_zero] at h1
    have h2 : Ψ t = cis (ψ 0) := hΨv _ _ h1.1
    refine ⟨h2 ▸ h1.1, by rw [h2, norm_cis'], by rw [h2]; exact h1.2, ?_⟩
    have h3 : Ψ =ᶠ[𝓝 t] fun s => cis (ψ (s - t)) := by
      have h4 : ∀ᶠ s in 𝓝 t, s - t ∈ Ioo (-R) R := by
        have : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
          rw [← sub_self t]
          exact tendsto_id.sub_const t
        exact this.eventually (Ioo_mem_nhds h0.1 h0.2)
      filter_upwards [h4] with s hs
      have h5 := (hψ _ hs).1
      rw [add_sub_cancel] at h5
      exact hΨv _ _ h5
    refine ContinuousAt.congr ?_ h3.symm
    refine hcisc.continuousAt.comp ?_
    have h6 : ContinuousAt ψ (t - t) := by
      rw [sub_self]
      exact hψc.continuousAt (Ioo_mem_nhds h0.1 h0.2)
    exact ContinuousAt.comp (g := ψ) (f := fun s => s - t) h6 (by fun_prop)
  -- the force point
  set V : ℝ := -(e.U T + e.X T) with hV
  have hFV : F K (cis V) ∈ e.trace u := by
    have h1 : ∀ s ∈ Ioo u T, F K (cis V) ∈ e.trace s := by
      intro s hs
      set σ := (u + s) / 2 with hσ
      have hσ1 : u < σ := by rw [hσ]; linarith [hs.1]
      have hσ2 : σ < s := by rw [hσ]; linarith [hs.1]
      have hσT : σ < T := hσ2.trans hs.2
      have hτσ : (σ - u) / (T - u) ∈ Ioo (P.φ P.θ₀) (P.φ P.θ₁) := by
        rw [hP0, hP1]
        exact ⟨div_pos (sub_pos.2 hσ1) (sub_pos.2 huT),
          (div_lt_one (sub_pos.2 huT)).2 (by linarith)⟩
      obtain ⟨t, ht, hφ⟩ := intermediate_value_Ioo P.lt01.le P.cont.continuousOn hτσ
      have htI : t ∈ Iv := ⟨ht.1, ht.2.trans P.lt1⟩
      obtain ⟨-, hn, hF, -⟩ := hΨ1 t htI
      have hFσ : F K (Ψ t) = e.η σ := by
        rw [hF, hφ, hγq, div_mul_cancel₀ _ (sub_ne_zero.2 huT.ne'), add_sub_cancel]
      refine force_mem hc hs.2 hn ?_
      rw [← hKdef, hFσ]
      rintro ⟨r, hr, h⟩
      have h2 := hiu ⟨(hs.1.trans_le hr.1).le, hr.2⟩ ⟨hσ1.le, hσT.le⟩ h
      linarith [hr.1]
    by_contra h
    have h0 : F K (cis V) ≠ 0 := fun h0 => h (by rw [h0]; exact mem_insert _ _)
    have h2 : ∀ s ∈ Ioo u T, ∃ σ, u < σ ∧ σ ≤ s ∧ e.η σ = F K (cis V) := by
      intro s hs
      rcases h1 s hs with h3 | ⟨σ, hσ, h3⟩
      · exact absurd h3 h0
      refine ⟨σ, ?_, hσ, h3⟩
      by_contra h4
      exact h (mem_insert_of_mem _ ⟨σ, not_lt.1 h4, h3⟩)
    obtain ⟨σ, hσ1, hσ2, hσ3⟩ := h2 ((u + T) / 2) ⟨by linarith, by linarith⟩
    obtain ⟨σ', hσ1', hσ2', hσ3'⟩ := h2 ((u + σ) / 2) ⟨by linarith, by linarith⟩
    have h3 := hiu ⟨hσ1.le, by linarith⟩ ⟨hσ1'.le, by linarith⟩ (hσ3.trans hσ3'.symm)
    linarith
  have hΨV : ∀ t ∈ Iv, Ψ t ≠ cis V := by
    intro t ht h
    have h1 := (hΨ1 t ht).2.2.1
    rw [h] at h1
    rw [h1] at hFV
    exact hfresh' _ (P.pos_of_mem hP0 ht) hFV
  -- the logarithm
  obtain ⟨hQd, hQt, hQe⟩ := IGBlueprint.Lib.N21_3.extLog_Q_spec (e := e) (s := T)
    (hg.2.2.2 T le_rfl).2.1.1
  set Q := e.extLog T (fun x => x * e.jCoord T x / Real.exp T) with hQ
  have hmapsE : MapsTo (F K) (puncDisc : Set ℂ) (e.exterior T) := fun v hv => by
    rw [hex]; exact hK.F_mem hv
  have hj : ∀ v ∈ (puncDisc : Set ℂ), e.jCoord T (F K v) = v := fun v hv => by
    rw [hjc]; exact hK.J_F hv
  set N : ℂ → ℂ := Function.update (fun v => Q (F K v)) 0 0 with hNdef
  have hNQ : ∀ v ∈ (puncDisc : Set ℂ), N v = Q (F K v) := fun v hv =>
    Function.update_of_ne (mem_punc.1 hv).2 _ _
  have hN0 : N 0 = 0 := Function.update_self _ _ _
  have hsub : (puncDisc : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (mem_punc.1 hz).1
  have hNd : DifferentiableOn ℂ N (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds (0 : ℂ) one_pos)).1 ⟨?_, ?_⟩
    · have h1 : ball (0 : ℂ) 1 \ {0} = (puncDisc : Set ℂ) := rfl
      rw [h1]
      exact (hQd.comp hK.F_diff hmapsE).congr hNQ
    · refine continuousAt_update_same.2 ?_
      rw [← nhds_punc]
      exact hQt.comp (tendsto_F_zero hK)
  have hNe : ∀ v ∈ (puncDisc : Set ℂ), Complex.exp (N v) = v * F K v / Real.exp T :=
    fun v hv => by rw [hNQ v hv, hQe _ (hmapsE hv), hj v hv, mul_comm (F K v)]
  have hNc : ContinuousOn N (puncDisc : Set ℂ) := hNd.continuousOn.mono hsub
  have hNe' : ∀ v ∈ (puncDisc : Set ℂ),
      Complex.exp (N v) = v * (F K v - 0) / Real.exp (capOf K) := fun v hv => by
    rw [sub_zero, hcap]
    exact hNe v hv
  have hbd := fun (a : ℂ) (ha : ‖a‖ = 1) (hab : F K a ≠ 0) =>
    exists_boundary_N hK hNc hNe' ha hab
  set s : ℝ → ℝ := fun t => u + P.φ t * (T - u) with hs
  have hsI : ∀ t ∈ Iv, s t ∈ Ioc u T := fun t ht => slitTime_mem' huT (P.pos_of_mem hP0 ht)
  have hFs : ∀ t ∈ Iv, F K (Ψ t) = e.η (s t) := fun t ht => by
    rw [(hΨ1 t ht).2.2.1, hγq]
  have hF0 : ∀ t ∈ Iv, F K (Ψ t) ≠ 0 := fun t ht => by
    rw [hFs t ht]
    exact hne _ (hsI t ht).2
  have hncis : ∀ t : ℝ, ‖Ψ t * cis (-V)‖ = ‖Ψ t‖ := fun t => by
    rw [norm_mul, norm_cis', mul_one]
  have hcis1 : ∀ t ∈ Iv, Ψ t * cis (-V) ≠ 1 := by
    intro t ht h
    refine hΨV t ht ?_
    have h3 : cis (-V) * cis V = 1 := by
      rw [mul_comm, cis_mul_cis_neg, sub_self]
      simp [cis]
    calc Ψ t = Ψ t * (cis (-V) * cis V) := by rw [h3, mul_one]
      _ = cis V := by rw [← mul_assoc, h, one_mul]
  set H : ℝ → ℝ := fun t => -π - V - 2 * (1 - Ψ t * cis (-V)).arg + (cN N (Ψ t)).im -
    (e.tipLog (s t)).im with hH
  have hHc : ContinuousOn H Iv := by
    intro t ht
    obtain ⟨-, hn, -, hcont⟩ := hΨ1 t ht
    have h1 : ContinuousWithinAt (fun r => (1 - Ψ r * cis (-V)).arg) Iv t := by
      have h2 : 1 - Ψ t * cis (-V) ∈ slitPlane :=
        one_sub_mem_slit (by rw [hncis, hn]) (hcis1 t ht)
      exact (ContinuousAt.comp (g := arg) (f := fun r => 1 - Ψ r * cis (-V))
        (continuousAt_arg h2) ((hcont.mul_const _).const_sub 1)).continuousWithinAt
    have h3 : ContinuousWithinAt (fun r => cN N (Ψ r)) Iv t := by
      refine ContinuousWithinAt.comp (g := cN N) (f := Ψ) (t := sphere (0 : ℂ) 1)
        (hbd _ hn (hF0 t ht)).2.2 hcont.continuousWithinAt fun r hr => ?_
      exact mem_sphere_zero_iff_norm.2 (hΨ1 r hr).2.1
    have h4 : ContinuousWithinAt (fun r => e.tipLog (s r)) Iv t := by
      refine ContinuousWithinAt.comp (g := e.tipLog) (f := s) (t := Iic T)
        (hl _ (hsI t ht).2) ?_ fun r hr => (hsI r hr).2
      exact (continuous_const.add (P.cont.mul continuous_const)).continuousWithinAt
    exact ((continuousWithinAt_const.sub (continuousWithinAt_const.mul h1)).add
      (Complex.continuous_im.continuousAt.comp_continuousWithinAt h3)).sub
      (Complex.continuous_im.continuousAt.comp_continuousWithinAt h4)
  have hHe : ∀ t ∈ Iv, Complex.exp ((H t : ℂ) * I) = 1 := by
    intro t ht
    obtain ⟨-, hn, -, -⟩ := hΨ1 t ht
    obtain ⟨r, hr, hra⟩ := exists_angle_window V hn
    have hrV : r - V ∈ Ico 0 (2 * π) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hmul : Ψ t * cis (-V) = cis (r - V) := by rw [← hra, cis_mul_cis_neg]
    have hne1 : cis (r - V) ≠ 1 := by rw [← hmul]; exact hcis1 t ht
    have hfl : ⌊(r - V) / (2 * π)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg hrV.1 h2π.le, (div_lt_one h2π).2 hrV.2⟩
    have harg : (1 - Ψ t * cis (-V)).arg = (r - V - π) / 2 := by
      rw [hmul, arg_one_sub_cis hne1, hfl, Int.cast_zero, mul_zero, sub_zero]
    have hsT := (hsI t ht).2
    have h1 : Complex.exp (e.tipLog (s t)) = e.η (s t) :=
      IGBlueprint.Lib.N29_1.exp_tipLog (hg.2.2.2 _ hsT).2.1 (hne _ hsT)
    have h2 : Complex.exp (cN N (Ψ t)) =
        Complex.exp (e.tipLog (s t) + (r : ℂ) * I - (T : ℂ)) := by
      rw [(hbd _ hn (hF0 t ht)).1, sub_zero, hcap, Complex.exp_sub, Complex.exp_add, h1,
        hFs t ht, ← Complex.ofReal_exp, ← hra,
        mul_comm (e.η (s t))]
      rfl
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : H t = n * (2 * π) := by
      have h4 := congrArg Complex.im hn'
      simp at h4
      simp only [hH, harg]
      linarith
    refine Complex.exp_eq_one_iff.2 ⟨n, ?_⟩
    rw [h3]
    push_cast
    ring
  -- its value at the end of the arc
  have hW : Ψ P.θ₁ = cis (-e.U T) := by
    have hγ1 : γ 1 - q = e.η T := by
      rw [hγq, one_mul, add_sub_cancel]
    have hFW : F K (cis (-e.U T)) = e.η T := F_driver hg le_rfl
    have hne' := neBot_punc (norm_cis' (-e.U T))
    set l : Ultrafilter ℂ := Ultrafilter.of (𝓝[(puncDisc : Set ℂ)] cis (-e.U T)) with hldef
    have hll : (l : Filter ℂ) ≤ 𝓝[(puncDisc : Set ℂ)] cis (-e.U T) := Ultrafilter.of_le _
    have hlp : ∀ᶠ w in (l : Filter ℂ), w ∈ (puncDisc : Set ℂ) := hll self_mem_nhdsWithin
    set g : ℂ → ℂ := fun w => psi γ K q w with hgdef
    have hq' : ∀ z ∈ γ '' Icc 0 1, z - q ∈ K := by
      rintro _ ⟨τ, hτ, rfl⟩
      exact hinK' τ hτ
    have hg1 : ∀ w ∈ (puncDisc : Set ℂ), g w ∈ (puncDisc : Set ℂ) ∧ Z (g w) = F K w := by
      intro w hw
      refine ⟨psi_mem hA hK hq' hw, ?_⟩
      have h1 : F (baseArc γ) (g w) = F K w - (γ 0 - q) :=
        hA.hull.F_J (F_sub_mem hA hK hq' hw)
      simp only [hZ, h1]
      ring
    have hgp : ∀ᶠ w in (l : Filter ℂ), g w ∈ (puncDisc : Set ℂ) :=
      hlp.mono fun w hw => (hg1 w hw).1
    obtain ⟨c, hc1, hgc⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
      (l.map g) (le_principal_iff.2 (by
        show ∀ᶠ w in (l : Filter ℂ), g w ∈ closedBall (0 : ℂ) 1
        exact hgp.mono fun w hw => (hsubc hw).1))
    have hgT : Tendsto g l (𝓝 c) := hgc
    have hFg : Tendsto (fun w => F (baseArc γ) (g w)) l (𝓝 (γ 1 - γ 0)) := by
      have h1 : Tendsto (F K) l (𝓝 (e.η T)) := by
        rw [← hFW]
        exact ((ContinuousWithinAt.mono (hK.F_cont _ (hcm _)) hsubc).tendsto).mono_left hll
      have h2 := h1.sub_const (γ 0 - q)
      have h3 : e.η T - (γ 0 - q) = γ 1 - γ 0 := by
        rw [← hγ1]
        ring
      rw [h3] at h2
      refine h2.congr' (hlp.mono fun w hw => ?_)
      exact (hA.hull.F_J (F_sub_mem hA hK hq' hw)).symm
    have hc0 : c ≠ 0 := by
      intro h
      rw [h] at hgT
      have h1 : Tendsto g l (𝓝[(puncDisc : Set ℂ)] 0) := tendsto_nhdsWithin_iff.2 ⟨hgT, hgp⟩
      have h2 : Tendsto (fun w => ‖F (baseArc γ) (g w)‖) l atTop := by
        have h3 := tendsto_F_zero hA.hull
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at h3
        exact h3.comp h1
      exact not_tendsto_nhds_of_tendsto_atTop h2 _ hFg.norm
    have hc2 : ‖c‖ ≤ 1 := by simpa using hc1
    have hFc : F (baseArc γ) c = γ 1 - γ 0 := by
      have h1 : Tendsto g l (𝓝[closedBall (0 : ℂ) 1 \ {0}] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hgT, hgp.mono fun w hw => hsubc hw⟩
      exact tendsto_nhds_unique ((hA.hull.F_cont c ⟨hc1, hc0⟩).tendsto.comp h1) hFg
    have h1mem : γ 1 - γ 0 ∈ baseArc γ :=
      ArcData.sub_mem_base.2 (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)
    have hc3 : ‖c‖ = 1 := by
      refine le_antisymm hc2 (not_lt.1 fun h => ?_)
      have h2 := hA.hull.F_mem (mem_punc.2 ⟨h, hc0⟩)
      rw [hFc] at h2
      exact Hull.ext_disjoint h2 h1mem
    obtain ⟨t, -, htc⟩ := exists_angle_window 0 hc3
    have hφt : P.φ t = 1 := by
      have h1 := P.F_eq t
      rw [htc, hFc] at h1
      exact (hA.inj ⟨zero_le_one, le_rfl⟩ (P.mem t) (sub_left_injective h1)).symm
    have hct : c = cis P.θ₁ := htc.symm.trans (P.cis_of_end hP0 hP1 hφt)
    have h1 : Tendsto g l (𝓝[(puncDisc : Set ℂ)] cis P.θ₁) :=
      tendsto_nhdsWithin_iff.2 ⟨hct ▸ hgT, hgp⟩
    have h2 := (hΨ1 _ h1I).1.comp h1
    have h3 : Tendsto (fun w : ℂ => w) l (𝓝 (Ψ P.θ₁)) := by
      refine h2.congr' (hlp.mono fun w hw => ?_)
      show J K (Z (g w)) = w
      rw [(hg1 w hw).2]
      exact hK.J_F hw
    have h4 : Tendsto (fun w : ℂ => w) l (𝓝 (cis (-e.U T))) :=
      tendsto_id'.2 (hll.trans nhdsWithin_le_nhds)
    exact tendsto_nhds_unique h3 h4
  have hH1 : H P.θ₁ = 0 := by
    have hX : e.X T ∈ Icc 0 (2 * π) := (hg.2.2.2 T le_rfl).1
    have hmul : Ψ P.θ₁ * cis (-V) = cis (e.X T) := by
      rw [hW, cis_mul_cis_neg]
      congr 1
      rw [hV]
      ring
    have hne1 : cis (e.X T) ≠ 1 := by rw [← hmul]; exact hcis1 _ h1I
    have hX2 : e.X T ≠ 2 * π := by
      intro h
      refine hne1 ?_
      rw [h]
      show Complex.exp (((2 * π : ℝ) : ℂ) * I) = 1
      push_cast
      exact Complex.exp_two_pi_mul_I
    have hfl : ⌊e.X T / (2 * π)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg hX.1 h2π.le, (div_lt_one h2π).2 (lt_of_le_of_ne hX.2 hX2)⟩
    have harg : (1 - Ψ P.θ₁ * cis (-V)).arg = (e.X T - π) / 2 := by
      rw [hmul, arg_one_sub_cis hne1, hfl, Int.cast_zero, mul_zero, sub_zero]
    have hFa0 := hF0 _ h1I
    rw [hW] at hFa0
    have h1 := hbd _ (norm_cis' (-e.U T)) hFa0
    have hN' : ∀ v ∈ (puncDisc : Set ℂ),
        Complex.exp (N v) = v * F (e.trace T) v / Real.exp T := hNe
    have h2 := tipLog_of_log hg hNd hN0 hN' h1.2.1
    have hsT : s P.θ₁ = T := by
      simp only [hs, hP1]
      ring
    have h3 : (e.tipLog T).im = (cN N (cis (-e.U T))).im + e.U T := by
      rw [h2]
      simp
    simp only [hH, harg]
    rw [hsT, h3, hW, hV]
    ring
  have hH0 : ∀ t ∈ Iv, H t = 0 := by
    intro t ht
    have h1 := const_of_exp_eq_one isPreconnected_Ioo (f := fun r => (H r : ℂ) * I)
      ((Complex.continuous_ofReal.comp_continuousOn hHc).mul continuousOn_const) hHe ht h1I
    have h2 := congrArg Complex.im h1
    simpa [hH1] using h2
  -- the neighbourhood
  have hxq : x - q ∉ e.trace u := by
    rw [← hx']
    exact hfresh' _ ⟨hτ₀.1, hτ₀.2.le⟩
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hxq
  obtain ⟨δ₁, hδ₁, hnear⟩ := SidePts.nearby hA hτ₀ P one_pos hρ
  obtain ⟨δ₂, hδ₂, hang⟩ := angle_slit hg huT hiu hne hl hρ ⟨hτ₀.1.le, hτ₀.2.le⟩ hx' hθ hθa
    (by rw [hτt]; exact hθx)
  set δ := min (min δ₁ δ₂) ε with hδ
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε := min_le_right _ _
  have hδρ : δ ≤ ρ := hδ1.trans hδ₁.2
  have harc : ∀ z ∈ ball x δ, z ∈ arc '' Icc 0 1 → z ∈ γ '' Icc 0 1 := by
    intro z hz hza
    have h1 : z - q ∈ K := by
      obtain ⟨σ, hσ, h7⟩ := hza
      obtain ⟨-, ⟨u₁, t₁, -, htT, -, -, -, himg⟩, -, -⟩ := he
      have h9 : arc σ ∈ (fun s => e.η s + q) '' Icc u₁ t₁ := by
        rw [himg]
        exact mem_image_of_mem _ hσ
      obtain ⟨r, hr, h10⟩ := h9
      rw [← h7, ← h10, add_sub_cancel_right]
      exact mem_insert_of_mem _ (mem_image_of_mem _ (hr.2.trans htT))
    refine (hsplit z h1).resolve_left (hεu ?_)
    rw [mem_ball, dist_sub_right]
    exact (mem_ball.1 hz).trans_le hδε
  have harc' : ∀ z ∈ ball x ρ, z ∈ γ '' Icc 0 1 → z ∈ arc '' Icc 0 1 := by
    rintro z hz ⟨τ, hτ, h⟩
    by_contra h1
    exact Hull.ext_disjoint (hF1 z hz h1) (h ▸ hinK' τ hτ)
  refine ⟨δ, ⟨lt_min (lt_min hδ₁.1 hδ₂.1) hε, hδρ⟩, fun y hy => ?_⟩
  obtain ⟨hyarc, hyb⟩ := hy
  have hyρ : y ∈ ball x ρ := ball_subset_ball hδρ hyb
  obtain ⟨τ, hτ, hτy⟩ := harc y hyb hyarc
  have hyq : y - q ≠ 0 := by
    rw [← hτy, hγq]
    exact hne _ (slitTime_mem huT hτ).2
  obtain ⟨hτ1, ⟨wa, -, hφa, haI⟩, ⟨wb, -, hφb, hbI⟩⟩ := hnear τ hτ
    (by rw [hτy, hx']; exact ball_subset_ball hδ1 hyb)
  set Φ : ℂ × ℂ → ℝ := fun p => -π * α - α * V - 2 * α * (1 - p.1 * cis (-V)).arg +
    α * p.2.im + β * Real.log ‖p.1‖ with hΦ
  have hform : ∀ z ∈ ball x δ \ arc '' Icc 0 1,
      e.mean (Seed.flow k α β) T (z - q) - e.mean (Seed.flow k 0 0) T (z - q)
          - α * θ z - β * Real.log ‖z - q‖ =
        Φ (J K (z - q), N (J K (z - q))) - α * θ z := by
    intro z hz
    have hzK : z - q ∈ ext K := hF1 z (ball_subset_ball hδρ hz.1) hz.2
    set v := J K (z - q) with hv
    have hvp : v ∈ (puncDisc : Set ℂ) := hK.J_mem hzK
    have hFv : F K v = z - q := hK.F_J hzK
    have hzE : z - q ∈ e.exterior T := by rw [hex]; exact hzK
    have h2 := conic_sub_ordinary (α := α) (β := β) hk (e := e) (T := T) (w := z - q) (y := v)
      hQ hzE (by rw [hjc])
    have h3 : Q (z - q) = N v := by rw [← hFv, hNQ v hvp]
    have h4 : (N v).re + T = Real.log ‖v‖ + Real.log ‖z - q‖ := by
      have h5 := congrArg (fun c : ℂ => Real.log ‖c‖) (hNe v hvp)
      have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (mem_punc.1 hvp).2
      have hz0 : ‖z - q‖ ≠ 0 := norm_ne_zero_iff.2 fun h =>
        Hull.ext_disjoint hzK (h ▸ mem_insert _ _)
      simp only [Complex.norm_exp, Real.log_exp, hFv, norm_div, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at h5
      rw [Real.log_div (mul_ne_zero hv0 hz0) (Real.exp_pos _).ne', Real.log_mul hv0 hz0,
        Real.log_exp] at h5
      linarith
    rw [h2, h3, h4]
    simp only [hΦ, hV]
    ring
  rw [tendsto_iff_ultrafilter]
  intro l hl'
  have hSl : ∀ᶠ z in (l : Filter ℂ), z ∈ ball x δ \ arc '' Icc 0 1 := hl' self_mem_nhdsWithin
  have hzy : Tendsto (fun z : ℂ => z) l (𝓝 y) := tendsto_id'.2 (hl'.trans nhdsWithin_le_nhds)
  set g : ℂ → ℂ := fun z => J (baseArc γ) (z - γ 0) with hgdef
  have hgS : ∀ᶠ z in (l : Filter ℂ), g z ∈ (puncDisc : Set ℂ) ∧
      F (baseArc γ) (g z) = z - γ 0 ∧ Z (g z) = z - q := by
    filter_upwards [hSl] with z hz
    have h1 : z ∉ γ '' Icc 0 1 := fun h => hz.2 (harc' z (ball_subset_ball hδρ hz.1) h)
    have h2 := hA.mem_ext h1
    have h3 : F (baseArc γ) (g z) = z - γ 0 := hA.hull.F_J h2
    refine ⟨hA.hull.J_mem h2, h3, ?_⟩
    simp only [hZ, h3]
    ring
  obtain ⟨c, hc1, hgc⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (l.map g) (le_principal_iff.2 (by
      show ∀ᶠ z in (l : Filter ℂ), g z ∈ closedBall (0 : ℂ) 1
      exact hgS.mono fun z h => (hsubc h.1).1))
  have hgT : Tendsto g l (𝓝 c) := hgc
  have hFg : Tendsto (fun z => F (baseArc γ) (g z)) l (𝓝 (y - γ 0)) :=
    (hzy.sub_const (γ 0)).congr' (hgS.mono fun _ h => h.2.1.symm)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hgT
    have h1 : Tendsto g l (𝓝[(puncDisc : Set ℂ)] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hgT, hgS.mono fun _ h => h.1⟩
    have h2 : Tendsto (fun z => ‖F (baseArc γ) (g z)‖) l atTop := by
      have h3 := tendsto_F_zero hA.hull
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at h3
      exact h3.comp h1
    exact not_tendsto_nhds_of_tendsto_atTop h2 _ hFg.norm
  have hc2 : ‖c‖ ≤ 1 := by simpa using hc1
  have hFc : F (baseArc γ) c = y - γ 0 := by
    have h1 : Tendsto g l (𝓝[closedBall (0 : ℂ) 1 \ {0}] c) :=
      tendsto_nhdsWithin_iff.2 ⟨hgT, hgS.mono fun _ h => hsubc h.1⟩
    exact tendsto_nhds_unique ((hA.hull.F_cont c ⟨hc1, hc0⟩).tendsto.comp h1) hFg
  have hymem : y - γ 0 ∈ baseArc γ := ArcData.sub_mem_base.2 ⟨τ, hτ, hτy⟩
  have hc3 : ‖c‖ = 1 := by
    refine le_antisymm hc2 (not_lt.1 fun h => ?_)
    have h2 := hA.hull.F_mem (mem_punc.2 ⟨h, hc0⟩)
    rw [hFc] at h2
    exact Hull.ext_disjoint h2 hymem
  obtain ⟨t, htI, htc⟩ := exists_angle_window P.θ₀ hc3
  have hφt : P.φ t = τ := by
    have h1 := P.F_eq t
    rw [htc, hFc, ← hτy] at h1
    exact (hA.inj hτ (P.mem t) (sub_left_injective h1)).symm
  have htI' : t ∈ Iv := by
    refine ⟨lt_of_le_of_ne htI.1 fun h => ?_, htI.2⟩
    rw [← h, hP0] at hφt
    exact hτ1.1.ne hφt
  have htab : t = P.θL + wa ∨ t = P.θR + wb := by
    rcases lt_trichotomy t P.θ₁ with h | h | h
    · exact Or.inl (P.mono.injOn ⟨htI'.1.le, h.le⟩ ⟨haI.1.le, haI.2.le⟩ (hφt.trans hφa.symm))
    · rw [h, hP1] at hφt
      exact absurd hφt hτ1.2.ne'
    · exact Or.inr (P.anti.injOn ⟨h.le, htI'.2.le⟩ ⟨hbI.1.le, hbI.2.le⟩ (hφt.trans hφb.symm))
  obtain ⟨hΨt, hn, -, -⟩ := hΨ1 t htI'
  have h1 : Tendsto g l (𝓝[(puncDisc : Set ℂ)] cis t) :=
    tendsto_nhdsWithin_iff.2 ⟨htc ▸ hgT, hgS.mono fun _ h => h.1⟩
  have huT' : Tendsto (fun z => J K (z - q)) l (𝓝 (Ψ t)) :=
    (hΨt.comp h1).congr' (hgS.mono fun z h => by
      show J K (Z (g z)) = J K (z - q)
      rw [h.2.2])
  have huP : Tendsto (fun z => J K (z - q)) l (𝓝[(puncDisc : Set ℂ)] Ψ t) :=
    tendsto_nhdsWithin_iff.2 ⟨huT', hSl.mono fun z hz =>
      hK.J_mem (hF1 z (ball_subset_ball hδρ hz.1) hz.2)⟩
  have hbv := hbd _ hn (hF0 t htI')
  have hθy : θ y = (e.tipLog (s t)).im := by
    rw [← hτy]
    have h2 := hang τ hτ (by rw [← hγ, hτy]; exact ball_subset_ball hδ2 hyb)
    simp only [← hγ] at h2
    rw [h2]
    simp only [hs, hφt]
  have hval : Φ (Ψ t, cN N (Ψ t)) - α * θ y = 0 := by
    have h2 := hH0 t htI'
    simp only [hH] at h2
    simp only [hΦ, hn, Real.log_one, mul_zero, add_zero, hθy]
    linear_combination α * h2
  have hlim : Tendsto (fun z => Φ (J K (z - q), N (J K (z - q))) - α * θ z) l
      (𝓝 (Φ (Ψ t, cN N (Ψ t)) - α * θ y)) := by
    refine Tendsto.sub ?_ (Tendsto.const_mul α
      ((hθ.continuousAt (isOpen_ball.mem_nhds hyρ)).tendsto.comp hzy))
    have hNt : Tendsto (fun z => N (J K (z - q))) l (𝓝 (cN N (Ψ t))) := hbv.2.1.comp huP
    have hslit : 1 - Ψ t * cis (-V) ∈ slitPlane :=
      one_sub_mem_slit (by rw [hncis, hn]) (hcis1 t htI')
    have h2 : Tendsto (fun z => (1 - J K (z - q) * cis (-V)).arg) l
        (𝓝 (1 - Ψ t * cis (-V)).arg) :=
      (continuousAt_arg hslit).tendsto.comp ((huT'.mul_const _).const_sub 1)
    have h3 : Tendsto (fun z => Real.log ‖J K (z - q)‖) l (𝓝 (Real.log ‖Ψ t‖)) :=
      (Real.continuousAt_log (by rw [hn]; exact one_ne_zero)).tendsto.comp huT'.norm
    exact ((tendsto_const_nhds.sub (h2.const_mul (2 * α))).add
      (((Complex.continuous_im.tendsto _).comp hNt).const_mul α)).add (h3.const_mul β)
  rw [hval] at hlim
  exact hlim.congr' (hSl.mono fun z hz => (hform z hz).symm)

/-- **A conic line and an ordinary line with a common arc: one integer on the two sides.** The conic
line is only asked to be simple since a fresh time before the point. -/
theorem p5_S6a_conic_arc (k α β : ℝ) (hk : 0 < k) (hk4 : k < 4)
    (arc : ℝ → ℂ) (hc : ContinuousOn arc (Icc 0 1)) (hi : InjOn arc (Icc 0 1))
    (τ₀ : ℝ) (hτ : τ₀ ∈ Ioo (0 : ℝ) 1) (ρ : ℝ) (hρ : 0 < ρ)
    (h0 : arc 0 ∉ Metric.closedBall (arc τ₀) ρ) (h1 : arc 1 ∉ Metric.closedBall (arc τ₀) ρ)
    (e₁ e₂ : PlaneRay) (T₁ T₂ : ℝ) (q₁ q₂ : ℂ)
    (he₁ : ArcRay e₁ T₁ q₁ arc (arc τ₀) ρ) (he₂ : ArcRay e₂ T₂ q₂ arc (arc τ₀) ρ)
    (u t₀ : ℝ) (hut : u < t₀) (ht₀ : t₀ < T₁) (hiu : InjOn e₁.η (Icc u T₁))
    (hfresh : Disjoint (e₁.η '' Ioc u T₁) (e₁.trace u))
    (hne : ∀ t ≤ T₁, e₁.η t ≠ 0) (hl : ContinuousOn e₁.tipLog (Iic T₁))
    (hx : e₁.η t₀ + q₁ = arc τ₀)
    (θ : ℂ → ℝ) (hθ : ContinuousOn θ (ball (arc τ₀) ρ))
    (hθa : ∀ z ∈ ball (arc τ₀) ρ, ArgOf (θ z) (z - q₁))
    (hθx : θ (arc τ₀) = (e₁.tipLog t₀).im) :
    ∃ m : ℤ, ∃ δ ∈ Ioc 0 ρ, ∀ y ∈ arc '' Icc 0 1 ∩ Metric.ball (arc τ₀) δ,
      Tendsto (fun z => e₁.mean (Seed.flow k α β) T₁ (z - q₁) -
          e₂.mean (Seed.flow k 0 0) T₂ (z - q₂) - α * θ z - β * Real.log ‖z - q₁‖)
        (𝓝[Metric.ball (arc τ₀) δ \ arc '' Icc 0 1] y) (𝓝 (m * period k)) := by
  obtain ⟨m, δ₁, hδ₁, h₁⟩ := p5_S6a k hk hk4 arc hc hi τ₀ hτ ρ hρ h0 h1 e₁ e₂ T₁ T₂ q₁ q₂ he₁ he₂
  obtain ⟨δ₂, hδ₂, h₂⟩ := conic_diff_arc k α β hk arc (arc τ₀) ρ hρ e₁ T₁ q₁ he₁ u t₀ hut ht₀ hiu
    hfresh hne hl hx θ hθ hθa hθx
  refine ⟨m, min δ₁ δ₂, ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans hδ₁.2⟩, fun y hy => ?_⟩
  have a1 := h₁ y ⟨hy.1, ball_subset_ball (min_le_left _ _) hy.2⟩
  have a2 := h₂ y ⟨hy.1, ball_subset_ball (min_le_right _ _) hy.2⟩
  have m1 : 𝓝[ball (arc τ₀) (min δ₁ δ₂) \ arc '' Icc 0 1] y ≤
      𝓝[ball (arc τ₀) δ₁ \ arc '' Icc 0 1] y :=
    nhdsWithin_mono _ (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _)))
  have m2 : 𝓝[ball (arc τ₀) (min δ₁ δ₂) \ arc '' Icc 0 1] y ≤
      𝓝[ball (arc τ₀) δ₂ \ arc '' Icc 0 1] y :=
    nhdsWithin_mono _ (sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _)))
  have := (a2.mono_left m2).add (a1.mono_left m1)
  rw [zero_add] at this
  exact this.congr fun z => by ring

end IGBlueprint.PrintedP5
