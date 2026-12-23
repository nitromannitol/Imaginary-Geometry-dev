import IGBlueprint.Lib.GrownDriver
import IGBlueprint.Lib.GrownRing
import IGBlueprint.Lib.RingGrowthAll
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1CapTrap
import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N74_1Bdry
import IGBlueprint.Lib.N19_2Geo

/-!
The corner of a grown cut at which the driving ray's own driver reads the tip is the point of the new inner circle that the
ring map sends to the end of the grown line.  `exists_tip` is stated on the ring map `M` of the old cut alone.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Function
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.GrownTip
open IGBlueprint
open IGBlueprint.Lib.N30_1FinKoebe (Ann)
open IGBlueprint.Lib.GrownRing (cAnn subset_closure_ann)
open IGBlueprint.Lib.RingGrowth (fill outer)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- Curves at matching cost zero traverse the same initial pieces. -/
theorem exists_matched (j p : RawCurve) (h : matchCost j p = 0) (σ : unitInterval) :
    ∃ x, j σ = p x ∧ j '' Iic σ = p '' Iic x := by
  have hex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, CurveBorel.mc j p e < 1 / ((n : ℝ) + 1) :=
    fun n => CurveBorel.exists_mc_lt (by rw [h]; positivity)
  choose e he using hex
  have key : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ (u : ℕ → unitInterval) (v y : unitInterval),
      Tendsto u atTop (𝓝 v) → Tendsto (fun n => e (ψ n) (u n)) atTop (𝓝 y) → j v = p y := by
    intro ψ hψ u v y hu hy
    have h1 : Tendsto (fun n => j (u n)) atTop (𝓝 (j v)) := (j.continuous.tendsto v).comp hu
    have h2 : Tendsto (fun n => p (e (ψ n) (u n))) atTop (𝓝 (p y)) := (p.continuous.tendsto y).comp hy
    have h3 : Tendsto (fun n => dist (j (u n)) (p (e (ψ n) (u n)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop)
      exact (CurveBorel.dist_le_sdist _ _).trans ((CurveBorel.le_mc _ _ _ _).trans (he (ψ n)).le)
    exact dist_eq_zero.1 (tendsto_nhds_unique (h1.dist h2) h3)
  obtain ⟨x, -, φ, hφ, hx⟩ := isCompact_univ.tendsto_subseq (x := fun n => e n σ) (fun _ => mem_univ _)
  have hσ : j σ = p x := key φ hφ (fun _ => σ) σ x tendsto_const_nhds hx
  refine ⟨x, hσ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨y, -, ψ, hψ, hy⟩ := isCompact_univ.tendsto_subseq (x := fun n => e (φ n) u) (fun _ => mem_univ _)
    have hyx : y ≤ x := le_of_tendsto_of_tendsto' hy (hx.comp hψ.tendsto_atTop)
      fun n => (e (φ (ψ n))).monotone hu
    exact ⟨y, hyx, (key (φ ∘ ψ) (hφ.comp hψ) (fun _ => u) u y tendsto_const_nhds hy).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases (show y ≤ x from hy).eq_or_lt with h' | h'
    · exact ⟨σ, le_refl σ, h' ▸ hσ⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (lt_mem_nhds h'))
    set u : ℕ → unitInterval := fun n => (e (φ (n + N))).symm y with hu
    have huσ : ∀ n, u n ≤ σ := fun n => by
      have h1 : y ≤ e (φ (n + N)) σ := (hN (n + N) (Nat.le_add_left _ _)).le
      have h2 := (e (φ (n + N))).symm.monotone h1
      rwa [OrderIso.symm_apply_apply] at h2
    obtain ⟨v, -, ψ, hψ, hv⟩ := isCompact_univ.tendsto_subseq (x := u) (fun _ => mem_univ _)
    have hvσ : v ≤ σ := le_of_tendsto' hv fun n => huσ _
    refine ⟨v, hvσ, key (fun n => φ (ψ n + N)) (fun a b hab => hφ (Nat.add_lt_add_right (hψ hab) N))
      (u ∘ ψ) v y hv ?_⟩
    have : (fun n => e (φ (ψ n + N)) ((u ∘ ψ) n)) = fun _ => y := by
      funext n
      exact (e (φ (ψ n + N))).apply_symm_apply y
    rw [this]
    exact tendsto_const_nhds

lemma isOpen_ann (a b : ℝ) : IsOpen (Ann a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma isClosed_cAnn (a : ℝ) : IsClosed (cAnn a) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

lemma closure_ann_sub (a : ℝ) : closure (Ann a 1) ⊆ cAnn a :=
  closure_minimal (fun _ h => ⟨h.1.le, h.2.le⟩) (isClosed_cAnn a)

lemma ann_nontrivial {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : (Ann a 1).Nontrivial := by
  set r : ℝ := (a + 1) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have h1 : a < r := by rw [hr]; linarith
  have h2 : r < 1 := by rw [hr]; linarith
  refine ⟨r, ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, -r,
    ⟨by rw [norm_neg, hn]; exact h1, by rw [norm_neg, hn]; exact h2⟩, fun e => ?_⟩
  have := congrArg Complex.re e
  simp at this
  linarith

/-- An injective holomorphic map of an annulus is open. -/
lemma open_of_inj {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (Ann a 1))
    (hi : InjOn g (Ann a 1)) : ∀ V ⊆ Ann a 1, IsOpen V → IsOpen (g '' V) := by
  intro V hV hVo
  rcases (hd.analyticOnNhd (isOpen_ann a 1)).is_constant_or_isOpen
      (Lib.RingGrowth.isPreconnected_ann ha0.le) with ⟨c, hc⟩ | h
  · obtain ⟨x, hx, y, hy, hxy⟩ := ann_nontrivial ha0 ha1
    exact absurd (hi hx hy ((hc x hx).trans (hc y hy).symm)) hxy
  · exact h V hV hVo

/-- The inner circle goes to the hull. -/
theorem inner_to_hull {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hgc : ContinuousOn g (cAnn a)) (hgd : DifferentiableOn ℂ g (Ann a 1))
    (hgb : BijOn g (Ann a 1) (ball 0 1 \ K)) (hge : BijOn g (sphere 0 1) (sphere 0 1)) {z : ℂ} (hz : ‖z‖ = a) :
    g z ∈ K ∧ g z ∈ closure (ball 0 1 \ K) := by
  have hzc : z ∈ cAnn a := ⟨hz.ge, hz.le.trans ha1.le⟩
  obtain ⟨zs, hzs, hzt⟩ := mem_closure_iff_seq_limit.1 (subset_closure_ann ha0 ha1 hzc)
  have hlim : ∀ (w : ℂ) (ws : ℕ → ℂ), w ∈ cAnn a → (∀ n, ws n ∈ Ann a 1) → Tendsto ws atTop (𝓝 w) →
      Tendsto (fun n => g (ws n)) atTop (𝓝 (g w)) := fun w ws hw hws hwt =>
    (hgc w hw).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hwt, Eventually.of_forall fun n => ⟨(hws n).1.le, (hws n).2.le⟩⟩)
  have hgz := hlim z zs hzc hzs hzt
  have hcl : g z ∈ closure (ball 0 1 \ K) :=
    mem_closure_of_tendsto hgz (Eventually.of_forall fun n => hgb.mapsTo (hzs n))
  refine ⟨?_, hcl⟩
  by_contra hy
  set y := g z with hydef
  have hy1 : ‖y‖ ≤ 1 := by
    have : closure (ball (0 : ℂ) 1 \ K) ⊆ closedBall 0 1 :=
      closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
    exact mem_closedBall_zero_iff.1 (this hcl)
  have h2 : ∃ w1 : ℂ, g w1 = y ∧ a < ‖w1‖ ∧ ‖w1‖ ≤ 1 ∧ (‖y‖ < 1 → ‖w1‖ < 1) ∧
      ∃ ws : ℕ → ℂ, (∀ n, ws n ∈ Ann a 1) ∧ Tendsto ws atTop (𝓝 w1) ∧ Tendsto (fun n => g (ws n)) atTop (𝓝 y) := by
    rcases hy1.lt_or_eq with h | h
    · obtain ⟨w1, hw1, e⟩ := hgb.surjOn ⟨mem_ball_zero_iff.2 h, hy⟩
      refine ⟨w1, e, hw1.1, hw1.2.le, fun _ => hw1.2, fun _ => w1, fun _ => hw1, tendsto_const_nhds, ?_⟩
      show Tendsto (fun _ : ℕ => g w1) atTop (𝓝 y)
      rw [e]
      exact tendsto_const_nhds
    · obtain ⟨w1, hw1, e⟩ := hge.surjOn (mem_sphere_zero_iff_norm.2 h)
      have hw1n : ‖w1‖ = 1 := mem_sphere_zero_iff_norm.1 hw1
      have hw1c : w1 ∈ cAnn a := ⟨ha1.le.trans hw1n.ge, hw1n.le⟩
      obtain ⟨ws, hws, hwt⟩ := mem_closure_iff_seq_limit.1 (subset_closure_ann ha0 ha1 hw1c)
      refine ⟨w1, e, by rw [hw1n]; exact ha1, hw1n.le, fun h' => absurd h (ne_of_lt h'), ws, hws, hwt, ?_⟩
      rw [← e]
      exact hlim w1 ws hw1c hws hwt
  obtain ⟨w1, hw1e, hw1a, hw1b, hw1i, ws, hws, hwt, hwg⟩ := h2
  set c : ℝ := (a + ‖w1‖) / 2 with hc
  have hac : a < c := by rw [hc]; linarith
  have hcw : c < ‖w1‖ := by rw [hc]; linarith
  have hc1 : c < 1 := by rw [hc]; linarith
  set H := ball (0 : ℂ) 1 \ K with hH
  set h := invFunOn g (Ann a 1) with hh
  have hgo := open_of_inj ha0 ha1 hgd hgb.injOn
  have hhc : ContinuousOn h H := by
    refine continuousOn_iff'.2 fun V hV => ⟨g '' (V ∩ Ann a 1),
      hgo _ inter_subset_right (hV.inter (isOpen_ann a 1)), ?_⟩
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h x, ⟨h1, invFunOn_mem (hgb.surjOn h2)⟩, invFunOn_eq (hgb.surjOn h2)⟩, h2⟩
    · rintro ⟨⟨v, ⟨hv1, hv2⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show h (g v) ∈ V
      rw [hh, hgb.injOn.leftInvOn_invFunOn hv2]
      exact hv1
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl y hy
  have hstep : ∀ n : ℕ, ∃ p : ℂ, ‖p‖ = c ∧ p ∈ Ann a 1 ∧ dist (g p) y < min ε (1 / ((n : ℝ) + 1)) := by
    intro n
    set ρ := min ε (1 / ((n : ℝ) + 1)) with hρdef
    have hρ : 0 < ρ := lt_min hε (by positivity)
    set Dn := ball y ρ ∩ ball (0 : ℂ) 1 with hDn
    have hDH : Dn ⊆ H := fun x hx => ⟨hx.2, hεK (ball_subset_ball (min_le_left _ _) hx.1)⟩
    have hpc : IsPreconnected (h '' Dn) :=
      ((convex_ball y ρ).inter (convex_ball (0 : ℂ) 1)).isPreconnected.image h (hhc.mono hDH)
    have hA : ∀ᶠ k in atTop, g (zs k) ∈ ball y ρ ∧ ‖zs k‖ < c :=
      (hgz.eventually (ball_mem_nhds y hρ)).and (hzt.norm.eventually (gt_mem_nhds (by rw [hz]; exact hac)))
    have hB : ∀ᶠ k in atTop, g (ws k) ∈ ball y ρ ∧ c < ‖ws k‖ :=
      (hwg.eventually (ball_mem_nhds y hρ)).and (hwt.norm.eventually (lt_mem_nhds hcw))
    obtain ⟨k, hk1, hk2⟩ := hA.exists
    obtain ⟨l, hl1, hl2⟩ := hB.exists
    have mem : ∀ x ∈ Ann a 1, g x ∈ ball y ρ → x ∈ h '' Dn := fun x hx hb =>
      ⟨g x, ⟨hb, (hgb.mapsTo hx).1⟩, hgb.injOn.leftInvOn_invFunOn hx⟩
    have hiv := hpc.intermediate_value (mem _ (hzs k) hk1) (mem _ (hws l) hl1) continuous_norm.continuousOn
      (show c ∈ Icc ‖zs k‖ ‖ws l‖ from ⟨hk2.le, hl2.le⟩)
    obtain ⟨p, ⟨x, hx, rfl⟩, hp⟩ := hiv
    have hxH := hDH hx
    have hpA : h x ∈ Ann a 1 := invFunOn_mem (hgb.surjOn hxH)
    have hgp : g (h x) = x := invFunOn_eq (hgb.surjOn hxH)
    refine ⟨h x, hp, hpA, ?_⟩
    rw [hgp]
    exact hx.1
  choose p hpn hpA hpd using hstep
  obtain ⟨p0, hp0, φ, hφ, hpt⟩ := (isCompact_sphere (0 : ℂ) c).tendsto_subseq (x := p)
    (fun n => mem_sphere_zero_iff_norm.2 (hpn n))
  have hp0n : ‖p0‖ = c := mem_sphere_zero_iff_norm.1 hp0
  have hp0A : p0 ∈ Ann a 1 := ⟨by rw [hp0n]; exact hac, by rw [hp0n]; exact hc1⟩
  have hgp0 : g p0 = y := by
    have h1 : Tendsto (fun n => g (p (φ n))) atTop (𝓝 (g p0)) :=
      (hgd.continuousOn.continuousAt ((isOpen_ann a 1).mem_nhds hp0A)).tendsto.comp hpt
    have h2 : Tendsto (fun n => g (p (φ n))) atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hpd (φ n)).le.trans (min_le_right _ _))
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have hb := hgb.mapsTo hp0A
  rw [hgp0] at hb
  have hw1A : w1 ∈ Ann a 1 := ⟨hw1a, hw1i (mem_ball_zero_iff.1 hb.1)⟩
  have heq := hgb.injOn hp0A hw1A (hgp0.trans hw1e.symm)
  rw [heq] at hp0n
  rw [hp0n] at hcw
  exact lt_irrefl _ hcw

lemma continuousAt_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 continuousAt_id

lemma pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  rfl

/-- The ring map of a cut is not constant along a piece of a simple line. -/
theorem not_const_on_line {m : ℝ} (hm : 0 < m) {M : ℂ → Sph} (hMc : ContinuousOn M (cAnn (Real.exp (-m))))
    (hMi : InjOn M (Ann (Real.exp (-m)) 1))
    (hMd : DifferentiableOn ℂ (fun y => value (M y)) (Ann (Real.exp (-m)) 1))
    (hMf : ∀ y ∈ Ann (Real.exp (-m)) 1, M y ≠ pole) {α : ℝ → ℂ} {T τ : ℝ} (hTτ : T < τ)
    (hαc : ContinuousOn α (Icc T τ)) (hαi : InjOn α (Icc T τ)) (hαre : ∀ u ∈ Icc T τ, (α u).re ∈ Ico 0 m)
    {c : Sph} (hcf : c ≠ pole) (hc : ∀ u ∈ Icc T τ, M (Complex.exp (α u - m)) = c) : False := by
  set q := Real.exp (-m) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have hnorm : ∀ u, ‖Complex.exp (α u - m)‖ = Real.exp ((α u).re - m) := by
    intro u
    rw [Complex.norm_exp]
    simp
  by_cases h : ∃ u ∈ Icc T τ, 0 < (α u).re
  · obtain ⟨u, hu, hre⟩ := h
    have hring : ∀ v ∈ Icc T τ, 0 < (α v).re → Complex.exp (α v - m) ∈ Ann q 1 := by
      intro v hv hv0
      refine ⟨?_, ?_⟩
      · rw [hnorm, hq]; exact Real.exp_lt_exp.2 (by linarith)
      · rw [hnorm, Real.exp_lt_one_iff]; linarith [(hαre v hv).2]
    obtain ⟨S, hS, hne, huS⟩ : ∃ S ⊆ Icc T τ, (𝓝[S] u).NeBot ∧ u ∉ S := by
      rcases hu.2.lt_or_eq with h1 | h1
      · refine ⟨Ioo u τ, fun v hv => ⟨hu.1.trans hv.1.le, hv.2.le⟩, ?_, fun h => lt_irrefl _ h.1⟩
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h1.ne]
        exact ⟨le_rfl, h1.le⟩
      · have h2 : T < u := by rw [h1]; exact hTτ
        refine ⟨Ioo T u, fun v hv => ⟨hv.1.le, hv.2.le.trans hu.2⟩, ?_, fun h => lt_irrefl _ h.2⟩
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h2.ne]
        exact ⟨h2.le, le_rfl⟩
    have ht : Tendsto α (𝓝[S] u) (𝓝 (α u)) := (hαc u hu).mono hS
    have h1 : ∀ᶠ v in 𝓝[S] u, ‖α v - α u‖ < 1 ∧ 0 < (α v).re := by
      refine Filter.Eventually.and ?_ ?_
      · refine (ht.eventually (ball_mem_nhds (α u) one_pos)).mono fun v hv => ?_
        rwa [dist_eq_norm] at hv
      · exact (Complex.continuous_re.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds hre)
    obtain ⟨v, ⟨hv1, hv2⟩, hvS⟩ := (h1.and self_mem_nhdsWithin).exists
    have hvI := hS hvS
    have heq : Complex.exp (α v - m) = Complex.exp (α u - m) :=
      hMi (hring v hvI hv2) (hring u hu hre) ((hc v hvI).trans (hc u hu).symm)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
    have hd : α v - α u = n * (2 * π * Complex.I) := by linear_combination hn
    have hn0 : n = 0 := by
      by_contra hn0
      have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h3 : ‖α v - α u‖ = |(n : ℝ)| * (2 * π) := by
        rw [hd, norm_mul, Complex.norm_intCast]
        simp [abs_of_pos Real.pi_pos]
      have h4 : 1 * (2 * π) ≤ |(n : ℝ)| * (2 * π) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith [Real.pi_gt_three]
    have : α v = α u := by
      rw [hn0] at hd
      simpa [sub_eq_zero] using hd
    exact huS (hαi hvI hu this ▸ hvS)
  · have h0 : ∀ u ∈ Icc T τ, (α u).re = 0 := fun u hu =>
      le_antisymm (not_lt.1 fun h' => h ⟨u, hu, h'⟩) (hαre u hu).1
    set β : ℝ → ℝ := fun u => (α u).im with hβ
    have hβc : ContinuousOn β (Icc T τ) := Complex.continuous_im.comp_continuousOn hαc
    have hTm : T ∈ Icc T τ := ⟨le_rfl, hTτ.le⟩
    have hτm : τ ∈ Icc T τ := ⟨hTτ.le, le_rfl⟩
    have hne : β T ≠ β τ := by
      intro e
      have : α T = α τ := Complex.ext ((h0 T hTm).trans (h0 τ hτm).symm) e
      exact hTτ.ne (hαi hTm hτm this)
    set lo := min (β T) (β τ) with hlo
    set hi := max (β T) (β τ) with hhi
    have hlh : lo < hi := min_lt_max.2 hne
    have harc : ∀ θ ∈ Ioo lo hi, M ((q : ℂ) * cis θ) = c := by
      intro θ hθ
      have h1 : θ ∈ uIcc (β T) (β τ) := ⟨hθ.1.le, hθ.2.le⟩
      obtain ⟨u, hu, e⟩ := intermediate_value_uIcc (a := T) (b := τ) (f := β)
        (by rw [uIcc_of_le hTτ.le]; exact hβc) h1
      rw [uIcc_of_le hTτ.le] at hu
      have h2 : Complex.exp (α u - m) = (q : ℂ) * cis θ := by
        have h3 : α u = (θ : ℂ) * Complex.I := by
          refine Complex.ext ?_ ?_
          · simpa using h0 u hu
          · simpa using e
        rw [h3, hq, cis, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [← h2]
      exact hc u hu
    set θ0 : ℝ := (lo + hi) / 2 with hθ0
    set ζ : ℂ := cis (-θ0) with hζ
    have hζn : ‖ζ‖ = 1 := Lib.ArcNonconstancy.norm_cis _
    have hcis : ∀ x y : ℝ, cis x * cis y = cis (x + y) := by
      intro x y
      rw [cis, cis, cis, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have harg : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
    obtain ⟨δ1, hδ1, hδ1a⟩ := Metric.continuousAt_iff.1 harg ((hi - lo) / 4) (by linarith)
    set δ : ℝ := min δ1 ((1 - q) / 2) with hδ
    have hδ0 : 0 < δ := lt_min hδ1 (by linarith)
    have hwin : ∀ w ∈ ball (0 : ℂ) 1 ∩ ball ζ δ, (q : ℂ) / w ∈ Ann q 1 := by
      intro w hw
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
      have h2 : ‖w - ζ‖ < δ := by simpa [dist_eq_norm] using hw.2
      have h3 : q < ‖w‖ := by
        have h4 := norm_sub_norm_le ζ w
        rw [norm_sub_rev, hζn] at h4
        have h5 : δ ≤ (1 - q) / 2 := min_le_right _ _
        linarith
      have hw0 : 0 < ‖w‖ := hq0.trans h3
      have hn : ‖(q : ℂ) / w‖ = q / ‖w‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      refine ⟨?_, ?_⟩
      · rw [hn, lt_div_iff₀ hw0]
        calc q * ‖w‖ < q * 1 := mul_lt_mul_of_pos_left h1 hq0
          _ = q := mul_one q
      · rw [hn, div_lt_one hw0]; exact h3
    have hw0 : ∀ w ∈ ball ζ δ, w ≠ 0 := by
      intro w hw h
      have h2 : ‖w - ζ‖ < δ := by simpa [dist_eq_norm] using hw
      rw [h, zero_sub, norm_neg, hζn] at h2
      have h5 : δ ≤ (1 - q) / 2 := min_le_right _ _
      linarith
    have hval : ∀ z : ℂ, ‖z‖ = 1 → z ∈ ball ζ δ → M ((q : ℂ) / z) = c := by
      intro z hz hzb
      have h1 : ‖z * cis θ0 - 1‖ < δ1 := by
        have h2 : z * cis θ0 - 1 = (z - ζ) * cis θ0 := by
          rw [sub_mul, hζ, hcis, neg_add_cancel]
          simp [cis]
        rw [h2, norm_mul, Lib.ArcNonconstancy.norm_cis, mul_one, ← dist_eq_norm]
        exact (mem_ball.1 hzb).trans_le (min_le_left _ _)
      have h3 := hδ1a (show dist (z * cis θ0) 1 < δ1 by rwa [dist_eq_norm])
      rw [Complex.arg_one, Real.dist_0_eq_abs] at h3
      set ψ := Complex.arg (z * cis θ0) with hψ
      have h4 : cis ψ = z * cis θ0 := by
        have h5 := Complex.norm_mul_exp_arg_mul_I (z * cis θ0)
        rw [norm_mul, hz, Lib.ArcNonconstancy.norm_cis, mul_one, Complex.ofReal_one, one_mul] at h5
        exact h5
      have h6 : (q : ℂ) / z = (q : ℂ) * cis (θ0 - ψ) := by
        have h7 : cis (θ0 - ψ) * z = 1 := by
          have h8 : cis (θ0 - ψ) * cis ψ = cis θ0 := by rw [hcis]; ring_nf
          have h9 : cis θ0 ≠ 0 := Complex.exp_ne_zero _
          rw [h4, ← mul_assoc] at h8
          exact mul_right_cancel₀ h9 (h8.trans (one_mul _).symm)
        have hz0 : z ≠ 0 := by
          intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
        rw [div_eq_iff hz0, mul_assoc, h7, mul_one]
      rw [h6]
      have h10 := abs_lt.1 h3
      exact harc _ ⟨by rw [hθ0]; linarith [h10.2], by rw [hθ0]; linarith [h10.1]⟩
    set F : ℂ → ℂ := fun w => value (M ((q : ℂ) / w)) with hF
    refine Lib.N74_1Bdry.not_const_on_arc (F := F) (ζ := ζ) (δ := δ) ?_ ?_ hζn hδ0 ?_ (value c)
      (fun z hz hzb => by show value (M ((q : ℂ) / z)) = value c; rw [hval z hz hzb])
    · intro w hw
      have h1 := (hMd _ (hwin w hw)).differentiableAt ((isOpen_ann q 1).mem_nhds (hwin w hw))
      have h2 : DifferentiableAt ℂ (fun w : ℂ => (q : ℂ) / w) w :=
        (differentiableAt_const _).div differentiableAt_id (hw0 w hw.2)
      exact (h1.comp w h2).differentiableWithinAt
    · intro w1 h1 w2 h2 e
      have e1 : M ((q : ℂ) / w1) = M ((q : ℂ) / w2) := by
        rw [← pt_value (hMf _ (hwin w1 h1)), ← pt_value (hMf _ (hwin w2 h2))]
        exact congrArg pt e
      have e2 := hMi (hwin w1 h1) (hwin w2 h2) e1
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      rw [div_eq_mul_inv, div_eq_mul_inv] at e2
      exact inv_injective (mul_left_cancel₀ hq' e2)
    · have hmap : MapsTo (fun w : ℂ => (q : ℂ) / w) (closedBall 0 1 ∩ ball ζ δ) (cAnn q) := by
        intro w hw
        have h1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw.1
        have h2 : ‖w - ζ‖ < δ := by simpa [dist_eq_norm] using hw.2
        have h3 : q < ‖w‖ := by
          have h4 := norm_sub_norm_le ζ w
          rw [norm_sub_rev, hζn] at h4
          have h5 : δ ≤ (1 - q) / 2 := min_le_right _ _
          linarith
        have hwn : 0 < ‖w‖ := hq0.trans h3
        have hn : ‖(q : ℂ) / w‖ = q / ‖w‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        refine ⟨?_, ?_⟩
        · rw [hn, le_div_iff₀ hwn]
          calc q * ‖w‖ ≤ q * 1 := mul_le_mul_of_nonneg_left h1 hq0.le
            _ = q := mul_one q
        · rw [hn, div_le_one hwn]; exact h3.le
      intro w hw
      have hfin : M ((q : ℂ) / w) ≠ pole := by
        rcases (mem_closedBall_zero_iff.1 hw.1).lt_or_eq with h1 | h1
        · exact hMf _ (hwin w ⟨mem_ball_zero_iff.2 h1, hw.2⟩)
        · rw [hval w h1 hw.2]; exact hcf
      have h2 : ContinuousWithinAt (fun w : ℂ => (q : ℂ) / w) (closedBall 0 1 ∩ ball ζ δ) w :=
        (continuousAt_const.div continuousAt_id (hw0 w hw.2)).continuousWithinAt
      have h3 : ContinuousWithinAt (M ∘ fun w : ℂ => (q : ℂ) / w) (closedBall 0 1 ∩ ball ζ δ) w :=
        (hMc _ (hmap hw)).comp h2 hmap
      exact Tendsto.comp (continuousAt_value hfin).tendsto h3

/-- A point of a filled set off the set itself lies in a whole component of the filled set. -/
lemma comp_sub_fill {D A : Set ℂ} {y : ℂ} (hy : y ∈ D \ A) (hf : y ∈ fill D A) :
    connectedComponentIn (D \ A) y ⊆ fill D A := by
  intro x hx
  have hxDA := connectedComponentIn_subset _ _ hx
  refine ⟨hxDA.1, fun ho => hf.2 ⟨hy, fun C hC hCD hsub => ?_⟩⟩
  refine ho.2 C hC hCD ?_
  rw [← connectedComponentIn_eq hx]
  exact hsub

/-- The complement of a component of the complement of a continuum is connected. -/
theorem isPreconnected_compl_component {P : Set Sph} (hP : IsConnected P) (hPc : IsClosed P) (x : Sph)
    (hx : x ∉ P) : IsPreconnected (connectedComponentIn Pᶜ x)ᶜ := by
  set O := connectedComponentIn Pᶜ x with hO
  have hOo : IsOpen O := hPc.isOpen_compl.connectedComponentIn
  obtain ⟨p0, hp0⟩ := hP.nonempty
  have hOP : ∀ w ∈ O, w ∉ P := fun w hw => connectedComponentIn_subset _ _ hw
  have key : ∀ y ∉ O, ∃ S : Set Sph, IsPreconnected S ∧ p0 ∈ S ∧ y ∈ S ∧ S ⊆ Oᶜ := by
    intro y hy
    by_cases hyP : y ∈ P
    · exact ⟨P, hP.isPreconnected, hp0, hyP, fun w hw h => hOP w h hw⟩
    set C := connectedComponentIn Pᶜ y with hC
    have hCo : IsOpen C := hPc.isOpen_compl.connectedComponentIn
    have hyC : y ∈ C := mem_connectedComponentIn hyP
    have hCO : Disjoint C O := by
      refine disjoint_left.2 fun w hwC hwO => hy ?_
      have h1 : connectedComponentIn Pᶜ w = C := (connectedComponentIn_eq hwC).symm
      have h2 : connectedComponentIn Pᶜ w = O := (connectedComponentIn_eq hwO).symm
      rw [← h2, h1]
      exact hyC
    have hmeet : (closure C ∩ P).Nonempty := by
      by_contra hcon
      have hsub : closure C ⊆ Pᶜ := fun w hw hwP => hcon ⟨w, hw, hwP⟩
      have hcl : closure C ⊆ C := isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hyC) hsub
      have hclopen : IsClopen C := ⟨closure_subset_iff_isClosed.1 hcl, hCo⟩
      rcases isClopen_iff.1 hclopen with h | h
      · rw [h] at hyC; exact hyC
      · exact connectedComponentIn_subset _ _ (show p0 ∈ C by rw [h]; trivial) hp0
    obtain ⟨p1, hp1C, hp1P⟩ := hmeet
    refine ⟨P ∪ closure C, ?_, Or.inl hp0, Or.inr (subset_closure hyC), ?_⟩
    · exact hP.isPreconnected.union p1 hp1P hp1C isPreconnected_connectedComponentIn.closure
    · rintro w (hw | hw) hwO
      · exact hOP w hwO hw
      · obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hw O hOo hwO
        exact disjoint_left.1 hCO hv2 hv1
  refine isPreconnected_of_forall p0 fun y hy => ?_
  obtain ⟨S, hS, h0, hyS, hSO⟩ := key y hy
  exact ⟨S, hSO, h0, hyS, hS⟩

/-- **The tip corner.** `M` is the ring map of the old cut, `S` its stub, `α` the line in the strip, `g` the ring map of the
disc minus the hull grown to time `T`, and `e` the driving ray. -/
theorem exists_tip {m a T t' t'' : ℝ} {M : ℂ → Sph} {S O : Set Sph} {α : ℝ → ℂ} {g : ℂ → ℂ} {e : PlaneRay}
    {j : RawCurve} (hm : 0 < m) (ha0 : 0 < a) (ha1 : a < 1)
    (hMc : ContinuousOn M (cAnn (Real.exp (-m)))) (hMi : InjOn M (Ann (Real.exp (-m)) 1))
    (hMd : DifferentiableOn ℂ (fun y => value (M y)) (Ann (Real.exp (-m)) 1))
    (hO : IsOpen O) (hpO : pole ∉ O) (hOc : IsPreconnected Oᶜ) (h0S : pt 0 ∈ S) (hSO : S ⊆ O)
    (hMS : ∀ y ∈ Ann (Real.exp (-m)) 1, M y ∉ S) (hMO : MapsTo M (Ann (Real.exp (-m)) 1) O)
    (hsurj : ∀ p ∈ O, p ∈ connectedComponentIn Sᶜ pole → p ∈ M '' Ann (Real.exp (-m)) 1)
    (hin : ∀ y : ℂ, ‖y‖ = Real.exp (-m) → M y ∈ S) (hout : ∀ y : ℂ, ‖y‖ = 1 → M y ∉ O)
    (hαc : ContinuousOn α (Icc 0 1)) (hαre : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re ∈ Ico 0 m) (hαi : InjOn α (Icc 0 1))
    (hT : T ∈ Ioo (0 : ℝ) 1)
    (hHc : IsCompact (fill (ball 0 1) (closedBall 0 (Real.exp (-m)) ∪ (fun u => Complex.exp (α u - m)) '' Icc 0 T)))
    (hHs : fill (ball 0 1) (closedBall 0 (Real.exp (-m)) ∪ (fun u => Complex.exp (α u - m)) '' Icc 0 T) ⊆ ball 0 1)
    (hgc : ContinuousOn g (cAnn a)) (hgd : DifferentiableOn ℂ g (Ann a 1))
    (hgb : BijOn g (Ann a 1)
      (ball 0 1 \ fill (ball 0 1) (closedBall 0 (Real.exp (-m)) ∪ (fun u => Complex.exp (α u - m)) '' Icc 0 T)))
    (hge : BijOn g (sphere 0 1) (sphere 0 1)) (he : e.generated) (htt : t' < t'')
    (hZ : pt '' e.trace t' = S ∪ (fun u => M (Complex.exp (α u - m))) '' Icc 0 T)
    (hj : Curve.ofRaw j = e.prefixTo t'')
    (hσ : ∀ u ∈ Icc (0 : ℝ) 1, ∃ σ, j σ = M (Complex.exp (α u - m)) ∧
      j '' Iic σ = S ∪ (fun v => M (Complex.exp (α v - m))) '' Icc 0 u) :
    ∃ z0 : ℂ, ‖z0‖ = a ∧ g z0 = Complex.exp (α T - m) ∧
      Tendsto (fun z => value (InverseOn (e.inv t') disc (M (g z)))) (𝓝[Ann a 1] z0) (𝓝 (cis (e.w t'))) := by
  set q := Real.exp (-m) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  set β : ℝ → ℂ := fun u => Complex.exp (α u - m) with hβ
  set L : ℝ → Sph := fun u => M (β u) with hL
  set K0T : Set ℂ := closedBall 0 q ∪ β '' Icc 0 T with hK0T
  set H : Set ℂ := fill (ball 0 1) K0T with hH
  set Z : Set Sph := pt '' e.trace t' with hZdef
  set U : Region := connectedComponentIn Zᶜ pole with hU
  have hTsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2.le
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have hnorm : ∀ u, ‖β u‖ = Real.exp ((α u).re - m) := by
    intro u
    rw [hβ]
    show ‖Complex.exp (α u - m)‖ = _
    rw [Complex.norm_exp]
    simp
  have hβc : ContinuousOn β (Icc 0 1) := Complex.continuous_exp.comp_continuousOn (hαc.sub continuousOn_const)
  have hβcl : ∀ u ∈ Icc (0 : ℝ) 1, β u ∈ cAnn q := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [hnorm, hq]; exact Real.exp_le_exp.2 (by linarith [(hαre u hu).1])
    · rw [hnorm, Real.exp_le_one_iff]; linarith [(hαre u hu).2]
  have hβlt : ∀ u ∈ Icc (0 : ℝ) 1, β u ∈ ball (0 : ℂ) 1 := by
    intro u hu
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff]
    linarith [(hαre u hu).2]
  have hβring : ∀ u ∈ Icc (0 : ℝ) 1, L u ∉ S → β u ∈ Ann q 1 := by
    intro u hu hS
    refine ⟨?_, mem_ball_zero_iff.1 (hβlt u hu)⟩
    rcases (hβcl u hu).1.lt_or_eq with h | h
    · exact h
    · exact absurd (hin _ h.symm) hS
  have hLO : ∀ u ∈ Icc (0 : ℝ) 1, L u ∈ O := by
    intro u hu
    by_cases hS : L u ∈ S
    · exact hSO hS
    · exact hMO (hβring u hu hS)
  have hLc : ContinuousOn L (Icc 0 1) := hMc.comp hβc hβcl
  have hZO : Z ⊆ O := by
    rw [hZ]
    rintro p (hp | ⟨u, hu, rfl⟩)
    · exact hSO hp
    · exact hLO u (hTsub hu)
  have hZc : IsClosed Z := by
    have h1 : (e.prefixTo t').trace = Z := Lib.N23_1.prefix_trace_eq he t'
    rw [← h1]
    exact (Lib.N19_2.isCompact_trace (e.prefixTo t')).isClosed
  have hSZ : S ⊆ Z := by rw [hZ]; exact subset_union_left
  have hLZ : ∀ u ∈ Icc (0 : ℝ) T, L u ∈ Z := fun u hu => by
    rw [hZ]; exact Or.inr ⟨u, hu, rfl⟩
  have hpZ : pole ∉ Z := fun h => hpO (hZO h)
  have hUZ : Disjoint U Z := disjoint_left.2 fun p hp => connectedComponentIn_subset _ _ hp
  have hpU : pole ∈ U := mem_connectedComponentIn hpZ
  -- the hull
  have hK0H : K0T ∩ ball 0 1 ⊆ H := fun x hx => ⟨hx.2, fun h => h.1.2 hx.1⟩
  have hgring : MapsTo g (Ann a 1) (Ann q 1) := by
    intro z hz
    have h1 := hgb.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK0H ⟨Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)), h1.1⟩)
  have hgcl : MapsTo g (cAnn a) (cAnn q) := by
    intro z hz
    have h1 := hgring.closure_of_continuousOn (hgc.mono (closure_ann_sub a)) (subset_closure_ann ha0 ha1 hz)
    exact closure_ann_sub q h1
  -- conditions of the corner lemma
  have hmc : ContinuousOn (fun z => M (g z)) (cAnn a) := hMc.comp hgc hgcl
  have hmi : InjOn (fun z => M (g z)) (Ann a 1) := hMi.comp hgb.injOn hgring
  have hmp : ∀ z ∈ Ann a 1, M (g z) ≠ pole := fun z hz h => hpO (h ▸ hMO (hgring hz))
  have hmd : DifferentiableOn ℂ (fun z => value (M (g z))) (Ann a 1) := hMd.comp hgd hgring
  have hin' : ∀ z : ℂ, ‖z‖ = a → M (g z) ∈ Z := by
    intro z hz
    obtain ⟨h1, h2⟩ := inner_to_hull ha0 ha1 hHc hgc hgd hgb hge hz
    have h3 : g z ∈ K0T := by
      by_contra h3
      have hW : g z ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHs h1, h3⟩
      have hK0Tc : IsClosed K0T := by
        refine isClosed_closedBall.union ?_
        exact (isCompact_Icc.image_of_continuousOn (hβc.mono hTsub)).isClosed
      have hVo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) (g z)) :=
        (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      obtain ⟨w, hwV, hwH⟩ := mem_closure_iff.1 h2 _ hVo (mem_connectedComponentIn hW)
      exact hwH.2 (comp_sub_fill hW h1 hwV)
    have h4 := (hgcl ⟨hz.ge, hz.le.trans ha1.le⟩).1
    rcases h3 with h | ⟨u, hu, h⟩
    · exact hSZ (hin _ (le_antisymm (mem_closedBall_zero_iff.1 h) h4))
    · rw [← h]; exact hLZ u hu
  have hout' : ∀ z : ℂ, ‖z‖ = 1 → M (g z) ∈ Oᶜ := fun z hz =>
    hout _ (mem_sphere_zero_iff_norm.1 (hge.mapsTo (mem_sphere_zero_iff_norm.2 hz)))
  have hmU : MapsTo (fun z => M (g z)) (Ann a 1) U := by
    obtain ⟨z1, hz1⟩ : ∃ z1 : ℂ, ‖z1‖ = 1 := ⟨1, norm_one⟩
    set p := M (g z1) with hp
    have hpO' : p ∉ O := hout' z1 hz1
    have hpZ' : p ∉ Z := fun h => hpO' (hZO h)
    set W := connectedComponentIn Zᶜ p with hW
    have hWo : IsOpen W := hZc.isOpen_compl.connectedComponentIn
    have hz1c : z1 ∈ cAnn a := ⟨ha1.le.trans hz1.ge, hz1.le⟩
    have himg : IsPreconnected ((fun z => M (g z)) '' Ann a 1) :=
      (Lib.RingGrowth.isPreconnected_ann ha0.le).image _
        (hmc.mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
    have himgZ : (fun z => M (g z)) '' Ann a 1 ⊆ Zᶜ := by
      rintro _ ⟨z, hz, rfl⟩ h
      rw [hZ] at h
      have hr := hgring hz
      rcases h with h | ⟨u, hu, h⟩
      · exact hMS _ hr h
      · have h' : L u = M (g z) := h
        have h1 : β u ∈ Ann q 1 := hβring u (hTsub hu) (by rw [h']; exact hMS _ hr)
        have h2 : β u = g z := hMi h1 hr h'
        exact (hgb.mapsTo hz).2 (h2 ▸ hK0H ⟨Or.inr ⟨u, hu, rfl⟩, hβlt u (hTsub hu)⟩)
    have hmeet : (W ∩ (fun z => M (g z)) '' Ann a 1).Nonempty := by
      have hcl : p ∈ closure ((fun z => M (g z)) '' Ann a 1) := by
        have h1 : ContinuousWithinAt (fun z => M (g z)) (Ann a 1) z1 :=
          (hmc z1 hz1c).mono fun z hz => ⟨hz.1.le, hz.2.le⟩
        exact h1.mem_closure_image (subset_closure_ann ha0 ha1 hz1c)
      exact mem_closure_iff.1 hcl W hWo (mem_connectedComponentIn hpZ')
    have himgW : (fun z => M (g z)) '' Ann a 1 ⊆ W := by
      obtain ⟨w, hwW, hwI⟩ := hmeet
      rw [hW, connectedComponentIn_eq hwW]
      exact himg.subset_connectedComponentIn hwI himgZ
    have hOW : Oᶜ ⊆ W := hOc.subset_connectedComponentIn hpO' (compl_subset_compl.2 hZO)
    have hWU : W = U := connectedComponentIn_eq (hOW hpO)
    intro z hz
    rw [← hWU]
    exact himgW (mem_image_of_mem _ hz)
  have hrest : U \ (fun z => M (g z)) '' Ann a 1 ⊆ Oᶜ := by
    rintro p ⟨hpUm, hpn⟩ hpOm
    have hUS : U ⊆ connectedComponentIn Sᶜ pole :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hpU
        fun w hw h => (connectedComponentIn_subset _ _ hw) (hSZ h)
    obtain ⟨y, hy, hyp⟩ := hsurj p hpOm (hUS hpUm)
    have hyH : y ∉ H := by
      intro hyH
      have hyK : y ∉ K0T := by
        rintro (h | ⟨u, hu, h⟩)
        · exact absurd hy.1 (not_lt.2 (mem_closedBall_zero_iff.1 h))
        · have h' : L u = p := by rw [← hyp, ← h]
          exact (connectedComponentIn_subset _ _ hpUm) (h' ▸ hLZ u hu)
      have hyW : y ∈ ball (0 : ℂ) 1 \ K0T := ⟨mem_ball_zero_iff.2 hy.2, hyK⟩
      have hK0Tc : IsClosed K0T := by
        refine isClosed_closedBall.union ?_
        exact (isCompact_Icc.image_of_continuousOn (hβc.mono hTsub)).isClosed
      set V := connectedComponentIn (ball (0 : ℂ) 1 \ K0T) y with hV
      have hVo : IsOpen V := (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      have hVH : V ⊆ H := comp_sub_fill hyW hyH
      have hcVH : closure V ⊆ H := closure_minimal hVH hHc.isClosed
      have hVring : V ⊆ Ann q 1 := by
        intro x hx
        have h1 := connectedComponentIn_subset _ _ hx
        refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
        by_contra h
        exact h1.2 (Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)))
      have hcVcl : closure V ⊆ cAnn q := closure_minimal (fun x hx => ⟨(hVring hx).1.le, (hVring hx).2.le⟩)
        (isClosed_cAnn q)
      have hcVc : IsCompact (closure V) := hHc.of_isClosed_subset isClosed_closure hcVH
      have hfr : ∀ x ∈ closure V, x ∉ V → x ∈ K0T := by
        intro x hx hxV
        by_contra h
        have hxW : x ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHs (hcVH hx), h⟩
        have hxo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) x) :=
          (isOpen_ball.sdiff hK0Tc).connectedComponentIn
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx _ hxo (mem_connectedComponentIn hxW)
        apply hxV
        rw [hV, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
        exact mem_connectedComponentIn hxW
      set E : Set Sph := M '' V with hE
      have hEo : IsOpen E := by
        have h1 : E = pt '' ((fun y => value (M y)) '' V) := by
          rw [image_image]
          exact image_congr fun x hx => (pt_value (fun h => hpO (h ▸ hMO (hVring hx)))).symm
        rw [h1]
        refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (open_of_inj hq0 hq1 hMd ?_ V hVring hVo)
        intro x hx z hz h
        refine hMi hx hz ?_
        rw [← pt_value (fun h => hpO (h ▸ hMO hx)), ← pt_value (fun h => hpO (h ▸ hMO hz))]
        exact congrArg pt h
      have hEc : closure E ⊆ M '' closure V :=
        closure_minimal (image_mono subset_closure)
          (hcVc.image_of_continuousOn (hMc.mono hcVcl)).isClosed
      have hUE : U ⊆ E := by
        refine IsPreconnected.subset_left_of_subset_union (u := E) (v := (closure E)ᶜ) hEo
          isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_
          ⟨p, hpUm, ⟨y, mem_connectedComponentIn hyW, hyp⟩⟩ isPreconnected_connectedComponentIn
        intro x hx
        by_cases hxc : x ∈ closure E
        · obtain ⟨w, hw, rfl⟩ := hEc hxc
          by_cases hwV : w ∈ V
          · exact Or.inl ⟨w, hwV, rfl⟩
          exfalso
          refine (connectedComponentIn_subset _ _ hx) ?_
          rcases hfr w hw hwV with h | ⟨u, hu, h⟩
          · exact hSZ (hin _ (le_antisymm (mem_closedBall_zero_iff.1 h) (hcVcl hw).1))
          · rw [← h]; exact hLZ u hu
        · exact Or.inr hxc
      obtain ⟨w, hw, h⟩ := hUE hpU
      exact hpO (h ▸ hMO (hVring hw))
    obtain ⟨z, hz, e'⟩ := hgb.surjOn ⟨mem_ball_zero_iff.2 hy.2, hyH⟩
    exact hpn ⟨z, hz, by show M (g z) = p; rw [e']; exact hyp⟩
  -- the ray
  have hat : ∀ s, e.atTip s := fun s => ((he s).2.2.2 s le_rfl).2.1
  have h0tr : ∀ s, (0 : ℂ) ∈ e.trace s := fun s => mem_insert _ _
  have hmono : ∀ s1 s2, s1 ≤ s2 → e.trace s1 ⊆ e.trace s2 := fun s1 s2 h =>
    insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
  have hstrict : ∀ s1 s2 : ℝ, s1 < s2 → e.trace s1 ≠ e.trace s2 := by
    intro s1 s2 h heq
    have h1 := (hat s1).1
    have h2 := (hat s2).1
    rw [heq] at h1
    have := Lib.N24_5Ray.exp_le_of_reciprocalDisk (h0tr s2) h1 h2
    have := Real.exp_le_exp.1 this
    linarith
  have htip : e.inv t' (cpt (e.w t')) ∈ Z := by
    rw [(hat t').2]
    exact mem_image_of_mem pt (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl)))
  have hv : Extended (e.inv t') disc U := (hat t').1.1
  obtain ⟨z0, hz0, hm0, hlim, hseq⟩ := Lib.GrownDriver.exists_corner a (e.w t') (fun z => M (g z)) (e.inv t') U Z Oᶜ
    ha0 ha1 hmc hmi hmU hmp hmd hv hUZ hO.isClosed_compl (disjoint_compl_left.mono_right hZO) hin' hout'
    hrest htip
  refine ⟨z0, hz0, ?_, hlim⟩
  -- points of the line just after `T`
  set p : RawCurve := Lib.N30_1PrefixParts.prefixRaw e.η 0 t'' (he t'').2.2.1 (he t'').1 with hpdef
  have hpj : matchCost j p = 0 := by
    have h1 : Curve.ofRaw j = Curve.ofRaw p :=
      hj.trans (Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo (he t''))
    exact Lib.CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h1)
  have hpx : ∀ x : unitInterval, p x = pt (if (x : ℝ) ≤ 0 then 0 else e.η (t'' + Real.log (x : ℝ))) :=
    fun x => rfl
  have hp0 : ∀ x : unitInterval, (x : ℝ) ≤ 0 → p x = pt 0 ∧ p '' Iic x = {pt 0} := by
    intro x hx
    have h1 : ∀ u ≤ x, p u = pt 0 := fun u hu => by
      rw [hpx, if_pos (le_trans (Subtype.coe_le_coe.2 hu) hx)]
    refine ⟨h1 x le_rfl, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact h1 u hu
    · rintro _ rfl
      exact ⟨x, le_refl x, h1 x le_rfl⟩
  have hp1 : ∀ x : unitInterval, 0 < (x : ℝ) → p x = pt (e.η (t'' + Real.log (x : ℝ))) ∧
      p '' Iic x = pt '' e.trace (t'' + Real.log (x : ℝ)) := by
    intro x hx
    refine ⟨by rw [hpx, if_neg (not_le.2 hx)], Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [hpx]
      refine mem_image_of_mem _ ?_
      split_ifs with h
      · exact h0tr _
      · refine mem_insert_of_mem _ (mem_image_of_mem _ ?_)
        exact add_le_add le_rfl (Real.log_le_log (not_le.1 h) (Subtype.coe_le_coe.2 hu))
    · rintro _ ⟨w, (rfl | ⟨r, hr, rfl⟩), rfl⟩
      · exact ⟨0, x.2.1, (hpx 0).trans (congrArg pt (if_pos le_rfl))⟩
      · have hr' : r - t'' ≤ Real.log (x : ℝ) := by
          have : r ≤ t'' + Real.log (x : ℝ) := hr
          linarith
        have h1 : Real.exp (r - t'') ≤ (x : ℝ) := by
          rw [← Real.exp_log hx]; exact Real.exp_le_exp.2 hr'
        set u : unitInterval := ⟨Real.exp (r - t''), (Real.exp_pos _).le, h1.trans x.2.2⟩ with hu
        refine ⟨u, h1, ?_⟩
        rw [hpx, if_neg (not_le.2 (show (0 : ℝ) < (u : ℝ) from Real.exp_pos _))]
        show pt (e.η (t'' + Real.log (Real.exp (r - t'')))) = pt (e.η r)
        rw [Real.log_exp]
        congr 2
        ring
  have hpt_inj : Injective pt := OnePoint.coe_injective
  have hZne : Z ≠ {pt 0} := by
    intro h
    have h1 : e.trace t' = {0} := by
      apply hpt_inj.image_injective
      rw [image_singleton]
      exact h
    have h2 : e.trace (t' - 1) = {0} :=
      Subset.antisymm (h1 ▸ hmono _ _ (by linarith)) (singleton_subset_iff.2 (h0tr _))
    exact hstrict (t' - 1) t' (by linarith) (h2.trans h1.symm)
  have hex : ∀ τ ∈ Ioc T 1, ∃ u ∈ Ioc T τ, L u ∉ Z := by
    intro τ hτ
    by_contra hcon
    have hall : ∀ u ∈ Ioc T τ, L u ∈ Z := fun u hu => by
      by_contra h
      exact hcon ⟨u, hu, h⟩
    have hconst : ∀ u ∈ Ioc T τ, L u = pt (e.η t') := by
      intro u hu
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨(hT.1.trans hu.1).le, hu.2.trans hτ.2⟩
      obtain ⟨σ, hσ1, hσ2⟩ := hσ u huI
      have hW : j '' Iic σ = Z := by
        rw [hσ2, hZ]
        refine Subset.antisymm (union_subset subset_union_left ?_)
          (union_subset_union_right _ (image_mono (Icc_subset_Icc_right hu.1.le)))
        rintro _ ⟨v, hv', rfl⟩
        rcases le_or_gt v T with h | h
        · exact Or.inr ⟨v, ⟨hv'.1, h⟩, rfl⟩
        · have h1 := hall v ⟨h, hv'.2.trans hu.2⟩
          rwa [hZ] at h1
      obtain ⟨x, hx1, hx2⟩ := exists_matched j p hpj σ
      rw [hW] at hx2
      rcases le_or_gt (x : ℝ) 0 with hx | hx
      · exact absurd (hx2.trans (hp0 x hx).2) hZne
      have h1 : e.trace t' = e.trace (t'' + Real.log (x : ℝ)) := by
        apply hpt_inj.image_injective
        exact hx2.trans (hp1 x hx).2
      have h2 : t'' + Real.log (x : ℝ) = t' := by
        rcases lt_trichotomy (t'' + Real.log (x : ℝ)) t' with h | h | h
        · exact absurd h1.symm (hstrict _ _ h)
        · exact h
        · exact absurd h1 (hstrict _ _ h)
      show M (β u) = pt (e.η t')
      rw [← hσ1, hx1, (hp1 x hx).1, h2]
    have hsubI : Icc T τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hT.1.le hτ.2
    have hconst' : ∀ u ∈ Icc T τ, M (Complex.exp (α u - m)) = pt (e.η t') := by
      intro u hu
      rcases hu.1.lt_or_eq with h | h
      · exact hconst u ⟨h, hu.2⟩
      rw [← h]
      have hne : (𝓝[Ioc T τ] T).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hτ.1.ne]
        exact ⟨le_rfl, hτ.1.le⟩
      have h1 : Tendsto L (𝓝[Ioc T τ] T) (𝓝 (L T)) :=
        (hLc T hTI).mono (Ioc_subset_Icc_self.trans hsubI)
      have h2 : Tendsto L (𝓝[Ioc T τ] T) (𝓝 (pt (e.η t'))) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv' => (hconst v hv').symm)
      exact tendsto_nhds_unique h1 h2
    exact not_const_on_line hm hMc hMi hMd (fun y hy h => hpO (h ▸ hMO hy)) hτ.1 (hαc.mono hsubI)
      (hαi.mono hsubI) (fun u hu => hαre u (hsubI hu)) (OnePoint.coe_ne_infty _) hconst'
  have hτex : ∀ n : ℕ, ∃ u ∈ Ioc T (min 1 (T + 1 / ((n : ℝ) + 1))), L u ∉ Z := by
    intro n
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hex _ ⟨lt_min hT.2 (by linarith), min_le_left _ _⟩
  choose τ hτ hτZ using hτex
  have hτI : ∀ n, τ n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨(hT.1.trans (hτ n).1).le, (hτ n).2.trans (min_le_left _ _)⟩
  have hsex : ∀ n, ∃ s ≤ t'', pt '' e.trace s = S ∪ L '' Icc 0 (τ n) ∧ pt (e.η s) = L (τ n) := by
    intro n
    obtain ⟨σ, hσ1, hσ2⟩ := hσ (τ n) (hτI n)
    obtain ⟨x, hx1, hx2⟩ := exists_matched j p hpj σ
    rcases le_or_gt (x : ℝ) 0 with hx | hx
    · refine absurd (hSZ ?_) (hτZ n)
      have : L (τ n) = pt 0 := by
        show M (β (τ n)) = pt 0
        rw [← hσ1, hx1, (hp0 x hx).1]
      rw [this]; exact h0S
    refine ⟨t'' + Real.log (x : ℝ), ?_, ?_, ?_⟩
    · have := Real.log_nonpos x.2.1 x.2.2
      linarith
    · rw [← (hp1 x hx).2, ← hx2]; exact hσ2
    · rw [← (hp1 x hx).1, ← hx1]; exact hσ1
  choose s hs1 hs2 hs3 using hsex
  have hst : ∀ n, t' < s n := by
    intro n
    by_contra h
    refine hτZ n ?_
    rw [← hs3 n]
    exact image_mono (hmono _ _ (not_lt.1 h))
      (mem_image_of_mem pt (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl))))
  have hτT : Tendsto τ atTop (𝓝 T) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => T) (h := fun n : ℕ => T + 1 / ((n : ℝ) + 1))
      tendsto_const_nhds ?_ (fun n => (hτ n).1.le) (fun n => (hτ n).2.trans (min_le_right _ _))
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add T
  have hsT : Tendsto s atTop (𝓝 t') := by
    rw [tendsto_order]
    refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans (hst n), fun b hb => ?_⟩
    set r := min ((t' + b) / 2) t'' with hr
    have htr : t' < r := lt_min (by linarith) htt
    have hrb : r < b := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨w, hwr, hwt⟩ : ∃ w ∈ e.trace r, w ∉ e.trace t' := by
      by_contra h
      refine hstrict t' r htr (Subset.antisymm (hmono _ _ htr.le) fun w hw => ?_)
      by_contra hw'
      exact h ⟨w, hw, hw'⟩
    have hwZ : pt w ∉ Z := fun ⟨w', hw', h⟩ => hwt (hpt_inj h ▸ hw')
    have hev : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] T, L u ≠ pt w :=
      (hLc T hTI).eventually (isOpen_ne.mem_nhds fun h => hwZ (by rw [← h]; exact hLZ T ⟨hT.1.le, le_rfl⟩))
    obtain ⟨δ, hδ, hδL⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
    refine hsmall.mono fun n hn => ?_
    by_contra hsn
    have h1 : pt w ∈ pt '' e.trace (s n) :=
      mem_image_of_mem _ (hmono _ _ (hrb.le.trans (not_lt.1 hsn)) hwr)
    rw [hs2 n] at h1
    rcases h1 with h1 | ⟨u, hu, h1⟩
    · exact hwZ (hSZ h1)
    rcases le_or_gt u T with h | h
    · exact hwZ (by rw [← h1]; exact hLZ u ⟨hu.1, h⟩)
    have h2 : u ≤ T + 1 / ((n : ℝ) + 1) := hu.2.trans ((hτ n).2.trans (min_le_right _ _))
    refine hδL (y := u) ?_ ⟨hu.1, hu.2.trans (hτI n).2⟩ h1
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  -- their disc coordinates
  set r : Radial := e.inward t' with hr
  obtain ⟨hWc, hrv, hrl⟩ := Lib.N27_1.MapBack.inward_good_at he t'
  set tn : ℕ → ℝ≥0 := fun n => (s n - t').toNNReal with htn
  have htn' : ∀ n, t' + (tn n : ℝ) = s n := by
    intro n
    rw [htn]
    simp only
    rw [Real.coe_toNNReal _ (by linarith [hst n])]
    ring
  set y : ℕ → ℂ := fun n => r.tip (tn n) with hy
  have hstep : ∀ n, e.inv t' (pt (y n)) = L (τ n) := by
    intro n
    have h1 := (((he t'').2.2.2 t' htt.le).2.2.2 (tn n) (by rw [htn']; exact hs1 n)).2.1
    rw [htn'] at h1
    exact h1.trans (hs3 n)
  have hytend : Tendsto y atTop (𝓝 (cis (e.w t'))) := by
    have h0 : r.tip 0 = cis (e.w t') := by
      rw [Lib.N27_1.CapTrap.tip_zero hrv hrl]
      congr 1
      show e.w t' - (e.U (t' + ((0 : ℝ≥0) : ℝ)) - e.U t') = e.w t'
      rw [NNReal.coe_zero, add_zero, sub_self, sub_zero]
    have hcont : ContinuousOn r.tip {t : ℝ≥0 | t' + t ≤ t''} := ((he t'').2.2.2 t' htt.le).2.2.1
    have htn0 : Tendsto tn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => s n - t') atTop (𝓝 0) := by
        simpa using hsT.sub_const t'
      have h2 := (continuous_real_toNNReal.tendsto 0).comp h1
      rwa [Real.toNNReal_zero] at h2
    rw [← h0]
    have h0m : (0 : ℝ≥0) ∈ {t : ℝ≥0 | t' + t ≤ t''} := by
      show t' + ((0 : ℝ≥0) : ℝ) ≤ t''
      rw [NNReal.coe_zero, add_zero]; exact htt.le
    refine (hcont 0 h0m).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htn0, Eventually.of_forall fun n => ?_⟩)
    show t' + (tn n : ℝ) ≤ t''
    rw [htn']; exact hs1 n
  have hyball : ∀ n, y n ∈ ball (0 : ℂ) 1 := by
    intro n
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (Lib.N27_1.MapBack.tip_norm_le_one hrv hrl _) fun h => hτZ n ?_
    have h1 : pt (y n) ∈ unitCircle := mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h)
    have h2 := Lib.ArcNonconstancy.mapsTo_frontier hv h1
    rw [hstep n] at h2
    by_contra h3
    have hxo : IsOpen (connectedComponentIn Zᶜ (L (τ n))) := hZc.isOpen_compl.connectedComponentIn
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h2.1 _ hxo (mem_connectedComponentIn h3)
    apply h2.2
    rw [hv.1.2.1.1.interior_eq, hU, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
    exact mem_connectedComponentIn h3
  have hzex : ∀ n, ∃ z ∈ Ann a 1, M (g z) = L (τ n) := by
    intro n
    have hdisc : pt (y n) ∈ disc := mem_image_of_mem pt (hyball n)
    have h1 : L (τ n) ∈ U := by rw [← hstep n]; exact hv.1.2.2.1.mapsTo hdisc
    by_contra h
    exact hrest ⟨h1, fun ⟨z, hz, e'⟩ => h ⟨z, hz, e'⟩⟩ (hLO _ (hτI n))
  choose z hz hzm using hzex
  have hGz : ∀ n, value (InverseOn (e.inv t') disc (M (g (z n)))) = y n := by
    intro n
    have hdisc : pt (y n) ∈ disc := mem_image_of_mem pt (hyball n)
    have hex' : ∃ x, x ∈ disc ∧ e.inv t' x = M (g (z n)) := ⟨pt (y n), hdisc, by rw [hzm n]; exact hstep n⟩
    have h1 := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ e.inv t' x = M (g (z n))) hex'
    have h2 : InverseOn (e.inv t') disc (M (g (z n))) = pt (y n) :=
      hv.1.2.2.1.injOn h1.1 hdisc (h1.2.trans (by rw [hzm n, hstep n]))
    rw [h2]
    rfl
  have hzt : Tendsto z atTop (𝓝 z0) := hseq z hz (hytend.congr fun n => (hGz n).symm)
  have hgz : ∀ n, g (z n) = β (τ n) := by
    intro n
    have h1 : β (τ n) ∈ Ann q 1 := hβring _ (hτI n) fun h => hτZ n (hSZ h)
    exact hMi (hgring (hz n)) h1 (hzm n)
  have hz0c : z0 ∈ cAnn a := ⟨hz0.ge, hz0.le.trans ha1.le⟩
  have h1 : Tendsto (fun n => g (z n)) atTop (𝓝 (g z0)) :=
    (hgc z0 hz0c).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hzt, Eventually.of_forall fun n => ⟨(hz n).1.le, (hz n).2.le⟩⟩)
  have h2 : Tendsto (fun n => g (z n)) atTop (𝓝 (β T)) := by
    have h3 : Tendsto (fun n => β (τ n)) atTop (𝓝 (β T)) :=
      (hβc T hTI).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hτT, Eventually.of_forall hτI⟩)
    exact h3.congr fun n => (hgz n).symm
  exact tendsto_nhds_unique h1 h2

end IGBlueprint.Lib.GrownTip
end
