import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N29_5FinUnif

/-! The secant argument of the walls of a lens between points near its two ends. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

attribute [local irreducible] pkArg

variable {F : ℂ → ℂ} {T : ℂ → ℂ → ℝ}

/-- The normalized argument of a secant in diamond coordinates, through the chart. -/
def Mf (F : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (p : ℂ × ℂ) : ℝ :=
  T p.1 p.2 + (p.2.arg + (1 - p.1 / p.2).arg) + pkArg (F p.1) (F p.2)

/-- Pairs of points of the closed half plane with increasing modulus. -/
def Pr : Set (ℂ × ℂ) := {p | p.1 ∈ closure H \ {0} ∧ p.2 ∈ closure H \ {0} ∧ ‖p.1‖ < ‖p.2‖}

theorem pr_ne {p : ℂ × ℂ} (hp : p ∈ Pr) : p.1 ≠ p.2 := fun h => by have := hp.2.2; rw [h] at this; exact lt_irrefl _ this

theorem pr_re {p : ℂ × ℂ} (hp : p ∈ Pr) : 0 < (1 - p.1 / p.2).re := by
  have h1 : ‖p.1 / p.2‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hp.2.1.2)).2 hp.2.2
  have h2 := (Complex.re_le_norm (p.1 / p.2)).trans_lt h1
  rw [Complex.sub_re, Complex.one_re]; linarith

theorem quot_arg {p : ℂ × ℂ} (hp : p ∈ Pr) : ArgOf (p.2.arg + (1 - p.1 / p.2).arg) (p.2 - p.1) := by
  have h1 : (1 - p.1 / p.2) ≠ 0 := fun h => by have := pr_re hp; rw [h] at this; simp at this
  have h2 := N27_3Fin.argOf_mul (argOf_principal hp.2.1.2) (argOf_principal h1)
  have h3 : p.2 * (1 - p.1 / p.2) = p.2 - p.1 := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.2.1.2]
  rwa [h3] at h2

theorem Mf_arg (hT : PairLift (closure H \ {0}) F T) (hi : InjOn F (closure H \ {0})) {p : ℂ × ℂ} (hp : p ∈ Pr) :
    ArgOf (Mf F T p) (pk (F p.2) - pk (F p.1)) := by
  have hne := pr_ne hp
  have h1 := N27_3Fin.argOf_mul (hT.2 _ hp.1 _ hp.2.1 hne).1 (quot_arg hp)
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm)] at h1
  exact pkArg_argOf (fun h => hne (hi hp.1 hp.2.1 h)) h1

theorem Mf_cont (hT : PairLift (closure H \ {0}) F T) (hc : ContinuousOn F (closure H \ {0}))
    (hi : InjOn F (closure H \ {0})) : ContinuousOn (Mf F T) Pr := by
  have h1 : ContinuousOn (fun p : ℂ × ℂ => T p.1 p.2) Pr := hT.1.mono fun p hp => ⟨hp.1, hp.2.1, pr_ne hp⟩
  have h2 : ContinuousOn (fun p : ℂ × ℂ => p.2.arg) Pr :=
    contOn_arg.comp continuousOn_snd fun p hp => ⟨mem_clH.1 hp.2.1.1, hp.2.1.2⟩
  have h3 : ContinuousOn (fun p : ℂ × ℂ => (1 - p.1 / p.2).arg) Pr := by
    intro p hp
    have h4 : ContinuousAt (fun p : ℂ × ℂ => 1 - p.1 / p.2) p :=
      continuousAt_const.sub (continuousAt_fst.div continuousAt_snd hp.2.1.2)
    exact (ContinuousAt.comp (f := fun p : ℂ × ℂ => 1 - p.1 / p.2)
      (Complex.continuousAt_arg (Or.inl (pr_re hp))) h4).continuousWithinAt
  have h5 : ContinuousOn (fun p : ℂ × ℂ => (F p.1, F p.2)) Pr :=
    (hc.comp continuousOn_fst fun p hp => hp.1).prodMk (hc.comp continuousOn_snd fun p hp => hp.2.1)
  have hm : MapsTo (fun p : ℂ × ℂ => (F p.1, F p.2)) Pr {p : ℂ × ℂ | p.1 ≠ p.2} := by
    intro p hp h
    exact pr_ne hp (hi hp.1 hp.2.1 h)
  have h6 := pkArg_cont.comp h5 hm
  exact (h1.add (h2.add h3)).add h6

/-- Half annuli are connected. -/
theorem annulus_preconnected {J : Set ℝ} (hJ : IsPreconnected J) (hpos : ∀ r ∈ J, 0 < r) :
    IsPreconnected {z | z ∈ closure H \ {0} ∧ ‖z‖ ∈ J} := by
  have h1 : {z | z ∈ closure H \ {0} ∧ ‖z‖ ∈ J} = (fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) '' (J ×ˢ Icc 0 π) := by
    ext z
    constructor
    · rintro ⟨hz, hJz⟩
      exact ⟨(‖z‖, z.arg), ⟨hJz, Complex.arg_nonneg_iff.2 (mem_clH.1 hz.1), Complex.arg_le_pi _⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hr0 := hpos r hr
      have hr : r ∈ J := hr
      refine ⟨⟨mem_clH.2 ?_, mul_ne_zero (by exact_mod_cast hr0.ne') (Complex.exp_ne_zero _)⟩, ?_⟩
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_nonneg hr0.le (Real.sin_nonneg_of_mem_Icc hθ)
      · show ‖(r : ℂ) * cexp (θ * I)‖ ∈ J
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact hr
  rw [h1]
  exact (hJ.prod isPreconnected_Icc).image _ (by fun_prop)

/-- The two ends of a lens in diamond coordinates. -/
structure EndsAt (F : ℂ → ℂ) (P Q : ℂ) : Prop where
  start : Tendsto (fun z => pk (F z)) (𝓝[closure H \ {0}] 0) (𝓝 P)
  finish : Tendsto (fun z => pk (F z)) (comap norm atTop ⊓ 𝓟 (closure H \ {0})) (𝓝 Q)

theorem exists_ends {l : Lens} (hv : l.valid) (hL : LiftOK l) {P Q : ℂ} (hP : l.entry = pt P) (hQ : l.exit = pt Q) :
    EndsAt l.liftMap P Q := by
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  have hcc := hv.2.2.1
  constructor
  · rw [hind.tendsto_nhds_iff, ← hP]
    have h1 : Tendsto l.chart (𝓝[closure half] (pt 0)) (𝓝 l.entry) := hcc (pt 0) (N4_5.pt_mem_closure_half (by simp))
    have h2 : Tendsto pt (𝓝[closure H \ {0}] 0) (𝓝[closure half] (pt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact N4_5.pt_mem_closure_half (mem_clH.1 hz.1)
    refine (h1.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hL.chart z hz
  · rw [hind.tendsto_nhds_iff, ← hQ]
    have h1 : Tendsto l.chart (𝓝[closure half] pole) (𝓝 l.exit) := hcc pole N4_5.pole_mem_closure_half
    have h2 : Tendsto pt (comap norm atTop ⊓ 𝓟 (closure H \ {0})) (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨N1_1.tendsto_pole_of_norm (tendsto_comap.mono_left inf_le_left), ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      exact N4_5.pt_mem_closure_half (mem_clH.1 hz.1)
    refine (h1.comp h2).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using hL.chart z hz

/-- **The normalized argument has a limit at the pair of ends.** -/
theorem exists_limit_ends (hT : PairLift (closure H \ {0}) F T) (hc : ContinuousOn F (closure H \ {0}))
    (hi : InjOn F (closure H \ {0})) {P Q : ℂ} (hE : EndsAt F P Q) (hPQ : P ≠ Q) :
    ∃ m : ℝ, ∀ ε > 0, ∃ r > 0, ∃ R > r, ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, ‖z‖ < r → R < ‖w‖ →
      |Mf F T (z, w) - m| < ε := by
  have hD : Q - P ≠ 0 := sub_ne_zero.2 hPQ.symm
  -- both ends together
  have key : ∀ V ∈ 𝓝 (1 : ℂ), ∃ r > 0, ∃ R > r, ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, ‖z‖ < r → R < ‖w‖ →
      (pk (F w) - pk (F z)) / (Q - P) ∈ V := by
    intro V hV
    have h1 : Tendsto (fun p : ℂ × ℂ => (p.2 - p.1) / (Q - P)) (𝓝 P ×ˢ 𝓝 Q) (𝓝 1) := by
      rw [← nhds_prod_eq]
      have : Continuous fun p : ℂ × ℂ => (p.2 - p.1) / (Q - P) := by fun_prop
      have h2 := this.tendsto (P, Q)
      simp only [div_self hD] at h2
      exact h2
    obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.mem_prod_iff.1 (h1 hV)
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 (hE.start hU₁)
    have h3 := hE.finish hU₂
    rw [mem_map, mem_inf_principal, mem_comap] at h3
    obtain ⟨W, hW, hW'⟩ := h3
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 hW
    refine ⟨r, hr, max R (r + 1), (lt_add_one r).trans_le (le_max_right _ _), fun z hz w hw hzr hwR => ?_⟩
    exact hU (mk_mem_prod (hr' ⟨by rw [mem_ball_zero_iff]; exact hzr, hz⟩)
      (hW' (show ‖w‖ ∈ W from hR _ ((le_max_left _ _).trans hwR.le)) hw))
  have hslit : ball (1 : ℂ) 1 ∈ 𝓝 (1 : ℂ) := ball_mem_nhds _ one_pos
  have hre : ∀ q ∈ ball (1 : ℂ) 1, 0 < q.re := by
    intro q hq
    rw [mem_ball_iff_norm] at hq
    have := (Complex.abs_re_le_norm (q - 1)).trans_lt hq
    rw [Complex.sub_re, Complex.one_re, abs_lt] at this
    linarith [this.1]
  obtain ⟨r₀, hr₀, R₀, hR₀, h0⟩ := key _ hslit
  set N : Set (ℂ × ℂ) := {z | z ∈ closure H \ {0} ∧ ‖z‖ ∈ Ioo 0 r₀} ×ˢ {z | z ∈ closure H \ {0} ∧ ‖z‖ ∈ Ioi R₀} with hN
  have hNc : IsPreconnected N := (annulus_preconnected isPreconnected_Ioo fun r hr => hr.1).prod
    (annulus_preconnected isPreconnected_Ioi fun r hr => (hr₀.trans hR₀).trans hr)
  have hNP : N ⊆ Pr := fun p hp => ⟨hp.1.1, hp.2.1, (hp.1.2.2.trans hR₀).trans hp.2.2⟩
  set q : ℂ × ℂ → ℂ := fun p => (pk (F p.2) - pk (F p.1)) / (Q - P) with hq
  have hqN : ∀ p ∈ N, 0 < (q p).re := fun p hp => hre _ (h0 _ hp.1.1 _ hp.2.1 hp.1.2.2 hp.2.2)
  have hqc : ContinuousOn q N := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ => pk (F p.2)) N :=
      continuous_pk.comp_continuousOn (hc.comp continuousOn_snd fun p hp => hp.2.1)
    have h2 : ContinuousOn (fun p : ℂ × ℂ => pk (F p.1)) N :=
      continuous_pk.comp_continuousOn (hc.comp continuousOn_fst fun p hp => hp.1.1)
    exact (h1.sub h2).div_const _
  have hac : ContinuousOn (fun p => (Q - P).arg + (q p).arg) N := by
    refine continuousOn_const.add fun p hp => ?_
    exact Filter.Tendsto.comp (Complex.continuousAt_arg (Or.inl (hqN p hp))) (hqc p hp)
  obtain ⟨j, hj⟩ := arg_const hNc ((Mf_cont hT hc hi).mono hNP) hac (fun p hp => Mf_arg hT hi (hNP hp))
    (fun p hp => by
      have h1 : q p ≠ 0 := fun h => by have := hqN p hp; rw [h] at this; simp at this
      have h2 := N27_3Fin.argOf_mul (argOf_principal hD) (argOf_principal h1)
      rwa [mul_div_cancel₀ _ hD] at h2)
  refine ⟨(Q - P).arg + j * (2 * π), fun ε hε => ?_⟩
  have h1 : {q : ℂ | |q.arg| < ε} ∈ 𝓝 (1 : ℂ) := by
    have h2 : Tendsto Complex.arg (𝓝 1) (𝓝 0) := by
      have := (Complex.continuousAt_arg (x := 1) (Or.inl (by simp))).tendsto
      rwa [Complex.arg_one] at this
    filter_upwards [h2 (Metric.ball_mem_nhds 0 hε)] with q hq
    rwa [mem_preimage, mem_ball_zero_iff] at hq
  obtain ⟨r₁, hr₁, R₁, hR₁, h3⟩ := key _ h1
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, max R₀ R₁, (min_le_left _ _).trans_lt (hR₀.trans_le (le_max_left _ _)),
    fun z hz w hw hzr hwR => ?_⟩
  have h4 := hj (z, w) ⟨⟨hz, norm_pos_iff.2 hz.2, hzr.trans_le (min_le_left _ _)⟩, hw, (le_max_left _ _).trans_lt hwR⟩
  have h5 : |(q (z, w)).arg| < ε := h3 z hz w hw (hzr.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hwR)
  rw [h4]
  have : (Q - P).arg + (q (z, w)).arg + j * (2 * π) - ((Q - P).arg + j * (2 * π)) = (q (z, w)).arg := by ring
  rw [this]; exact h5

/-- A time is recovered continuously from the point of the arc. -/
theorem time_tendsto {f : ℝ → ℂ} (hf : ProperLine f) {α : Type*} {L : Filter α} {x : α → ℝ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : ∀ᶠ i in L, x i ∈ Icc (0 : ℝ) 1)
    (h : Tendsto (fun i => lineArc f (x i)) L (𝓝 (lineArc f s))) : Tendsto x L (𝓝 s) := by
  have h1 := N29_5Fin.continuousOn_invFunOn isCompact_Icc (lineArc_continuousOn hf) (lineArc_injOn hf)
  have h2 : ∀ {y}, y ∈ Icc (0 : ℝ) 1 → Function.invFunOn (lineArc f) (Icc 0 1) (lineArc f y) = y := fun hy =>
    (lineArc_injOn hf).leftInvOn_invFunOn hy
  have h3 : Tendsto (fun i => lineArc f (x i)) L (𝓝[lineArc f '' Icc 0 1] (lineArc f s)) :=
    tendsto_nhdsWithin_iff.2 ⟨h, hx.mono fun i hi => mem_image_of_mem _ hi⟩
  have h4 := (h1 _ (mem_image_of_mem _ hs)).tendsto.comp h3
  rw [h2 hs] at h4
  refine h4.congr' ?_
  filter_upwards [hx] with i hi using h2 hi

end IGBlueprint.Lib.N29_7Fin
