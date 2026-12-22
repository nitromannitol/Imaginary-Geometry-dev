import IGBlueprint.Lib.N27_3CapWitness
import IGBlueprint.Lib.N27_1CorridorFit

/-! Measurable inverses of injective holomorphic maps and the measurable branch of the argument of
their derivative, for families of collar maps. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- An injective holomorphic map is open at every point of its open domain. -/
theorem image_mem_nhds_of_injOn {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g V) (hi : InjOn g V) {v : ℂ} (hv : v ∈ V) {s : Set ℂ}
    (hs : s ∈ 𝓝 v) : g '' s ∈ 𝓝 (g v) := by
  rcases (hd.analyticAt (hV.mem_nhds hv)).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h' : ∀ᶠ u in 𝓝[≠] v, (g u = g v ∧ u ∈ V) ∧ u ∈ ({v}ᶜ : Set ℂ) :=
      ((h.and (hV.mem_nhds hv)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨u, ⟨hu, huV⟩, huv⟩ := h'.exists
    exact huv (hi huV hv hu)
  · exact h (image_mem_map hs)

/-- The inverse of a measurable family of injective holomorphic maps at a measurable point. -/
theorem measurable_openInverse {X : Type} [MeasurableSpace X] {V : Set ℂ} (hV : IsOpen V)
    (hVn : V.Nonempty) (G : X → ℂ → ℂ) (T : X → ℂ) (hG : ∀ d ∈ V, Measurable fun x => G x d)
    (hT : Measurable T) :
    ∃ I : X → ℂ, Measurable I ∧ ∀ x, DifferentiableOn ℂ (G x) V → InjOn (G x) V →
      ∀ v ∈ V, G x v = T x → I x = v := by
  classical
  have : Nonempty V := hVn.to_subtype
  let d : ℕ → ℂ := fun n => (TopologicalSpace.denseSeq V n : ℂ)
  have hdV (n : ℕ) : d n ∈ V := (TopologicalSpace.denseSeq V n).2
  let P : ℕ → ℕ → X → Prop := fun k n x => ‖G x (d n) - T x‖ < 1 / ((k : ℝ) + 1)
  have hex (k : ℕ) (x : X) : ∃ n, P k n x ∨ ∀ m, ¬ P k m x := by
    by_cases h : ∃ m, P k m x
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have hP (k n : ℕ) : MeasurableSet {x | P k n x} :=
    measurableSet_lt ((hG _ (hdV n)).sub hT).norm measurable_const
  have hN (k : ℕ) : Measurable fun x => Nat.find (hex k x) := by
    refine measurable_find _ fun n => ?_
    have he : {x | P k n x ∨ ∀ m, ¬ P k m x} = {x | P k n x} ∪ ⋂ m, {x | P k m x}ᶜ := by
      ext x
      simp
    rw [he]
    exact (hP k n).union (MeasurableSet.iInter fun m => (hP k m).compl)
  refine ⟨fun x => limUnder atTop fun k => d (Nat.find (hex k x)), ?_, ?_⟩
  · exact (StronglyMeasurable.limUnder fun k =>
      ((measurable_from_nat (f := d)).comp (hN k)).stronglyMeasurable).measurable
  intro x hd hi v hv hvT
  refine Tendsto.limUnder_eq (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hs : ball v ε ∩ V ∈ 𝓝 v := inter_mem (ball_mem_nhds v hε) (hV.mem_nhds hv)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (image_mem_nhds_of_injOn hV hd hi hv hs)
  have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with k hk
  have hsol : ∃ n, P k n x := by
    have hc : ContinuousAt (G x) v := (hd.differentiableAt (hV.mem_nhds hv)).continuousAt
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hnear : ∀ᶠ u in 𝓝 v, ‖G x u - T x‖ < 1 / ((k : ℝ) + 1) ∧ u ∈ V := by
      refine Filter.Eventually.and ?_ (hV.mem_nhds hv)
      filter_upwards [Metric.tendsto_nhds.1 hc.tendsto _ hpos] with u hu
      rwa [← hvT, ← dist_eq_norm]
    obtain ⟨O, hO, hOo, hvO⟩ := _root_.mem_nhds_iff.1 hnear
    have hne : ((Subtype.val : V → ℂ) ⁻¹' O).Nonempty := ⟨⟨v, hv⟩, hvO⟩
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq V).exists_mem_open
      (hOo.preimage continuous_subtype_val) hne
    exact ⟨n, (hO hn).1⟩
  have hfind : P k (Nat.find (hex k x)) x := by
    obtain h | h := Nat.find_spec (hex k x)
    · exact h
    · obtain ⟨n, hn⟩ := hsol
      exact absurd hn (h n)
  have hmem : G x (d (Nat.find (hex k x))) ∈ ball (G x v) δ := by
    rw [mem_ball, dist_eq_norm, hvT]
    exact lt_trans hfind hk
  obtain ⟨u, ⟨hu, huV⟩, hue⟩ := hsub hmem
  rw [← hi huV (hdV _) hue]
  exact hu

/-- A continuous function with integer values on a preconnected set is constant. -/
theorem eq_of_isPreconnected_of_int {S : Set ℂ} (hS : IsPreconnected S) {g : ℂ → ℝ}
    (hg : ContinuousOn g S) (hint : ∀ z ∈ S, ∃ n : ℤ, g z = n) {x y : ℂ} (hx : x ∈ S)
    (hy : y ∈ S) : g x = g y := by
  have key : ∀ x ∈ S, ∀ y ∈ S, ¬ g x < g y := by
    intro x hx y hy h
    obtain ⟨n, hn⟩ := hint x hx
    obtain ⟨m, hm⟩ := hint y hy
    have hnm : n < m := by
      rw [hn, hm] at h
      exact_mod_cast h
    have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hmid : (n : ℝ) + 1 / 2 ∈ Icc (g x) (g y) := by
      rw [hn, hm]
      constructor <;> linarith
    obtain ⟨z, hz, hgz⟩ := hS.intermediate_value hx hy hg hmid
    obtain ⟨l, hl⟩ := hint z hz
    rw [hl] at hgz
    have h2 : (2 : ℤ) * l = 2 * n + 1 := by
      have : (2 : ℝ) * l = 2 * n + 1 := by rw [hgz]; ring
      exact_mod_cast this
    omega
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

theorem cis_eq_of_argOf {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) : cis a = cis b := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.2 ha.1)
  exact mul_left_cancel₀ hn (ha.2.symm.trans hb.2)

theorem argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf (Complex.arg z) z :=
  ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

/-- The argument of the derivative of a collar map, with limit zero on the whole flat. -/
theorem exists_collarLift {q : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hq : CollarMap q r) :
    ∃ L : ℂ → ℝ, Lift H q L ∧ ∀ t ∈ Ioo (-r) r, Tendsto L (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hHo : IsOpen H := isOpen_halfPlane
  obtain ⟨a, ha⟩ := N27_1.exists_lift_H (hq.diff.mono subset_union_left)
    (hq.inj.mono subset_union_left)
  have hloc : ∀ t ∈ Ioo (-r) r, ∃ δ > 0, ∃ n : ℤ, ∀ t' : ℝ, (t' : ℂ) ∈ ball (t : ℂ) δ →
      t' ∈ Ioo (-r) r ∧ Tendsto a (𝓝[H] (t' : ℂ)) (𝓝 ((n : ℝ) * (2 * π))) := by
    intro t ht
    have htb := ofReal_mem_ball ht
    have hdq : DifferentiableOn ℂ q (ball 0 r) := hq.diff.mono subset_union_right
    have hcd : ContinuousOn (deriv q) (ball 0 r) := (hdq.deriv isOpen_ball).continuousOn
    obtain ⟨d, hd, hdt⟩ := (hq.real t ht).2
    have hev : ∀ᶠ z in 𝓝 (t : ℂ), 0 < (deriv q z).re ∧ z ∈ ball (0 : ℂ) r := by
      refine Filter.Eventually.and ?_ (isOpen_ball.mem_nhds htb)
      have hc := Complex.continuous_re.continuousAt.comp
        (hcd.continuousAt (isOpen_ball.mem_nhds htb))
      refine hc.eventually (lt_mem_nhds ?_)
      show 0 < (deriv q t).re
      rw [hdt, Complex.ofReal_re]
      exact hd
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set B : Set ℂ := ball (t : ℂ) δ ∩ H with hB
    have hBc : IsPreconnected B := by
      have h1 : Convex ℝ H := convex_halfSpace_im_gt 0
      exact ((convex_ball _ _).inter h1).isPreconnected
    have hslit : ∀ z ∈ ball (t : ℂ) δ, deriv q z ∈ Complex.slitPlane := fun z hz =>
      Or.inl (hsub z hz).1
    have hargc : ∀ z ∈ ball (t : ℂ) δ, ContinuousAt (fun z => Complex.arg (deriv q z)) z :=
      fun z hz => (Complex.continuousAt_arg (hslit z hz)).comp
        (hcd.continuousAt (isOpen_ball.mem_nhds (hsub z hz).2))
    set g : ℂ → ℝ := fun z => (a z - Complex.arg (deriv q z)) / (2 * π) with hg
    have hgc : ContinuousOn g B :=
      ((ha.1.mono inter_subset_right).sub fun z hz => (hargc z hz.1).continuousWithinAt).div_const _
    have hint : ∀ z ∈ B, ∃ n : ℤ, g z = n := by
      intro z hz
      have h1 := ha.2 z hz.2
      have h2 := cis_eq_of_argOf h1 (argOf_arg h1.1)
      have h3 : cis (a z - Complex.arg (deriv q z)) = 1 := by
        have : cis (a z - Complex.arg (deriv q z)) * cis (Complex.arg (deriv q z)) = cis (a z) := by
          unfold cis
          rw [← Complex.exp_add]
          push_cast
          ring_nf
        rw [h2] at this
        have hne : cis (Complex.arg (deriv q z)) ≠ 0 := Complex.exp_ne_zero _
        exact mul_right_cancel₀ hne (this.trans (one_mul _).symm)
      unfold cis at h3
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h3
      refine ⟨n, ?_⟩
      have h4 : a z - Complex.arg (deriv q z) = n * (2 * π) := by
        have := congrArg Complex.im hn
        simpa using this
      show (a z - Complex.arg (deriv q z)) / (2 * π) = n
      rw [h4]
      exact mul_div_cancel_right₀ _ (by positivity)
    have hz0 : (t : ℂ) + (δ / 2 : ℝ) * Complex.I ∈ B := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · show 0 < ((t : ℂ) + (δ / 2 : ℝ) * Complex.I).im
        simp [hδ]
    obtain ⟨n, hn⟩ := hint _ hz0
    refine ⟨δ, hδ, n, fun t' ht' => ?_⟩
    have ht'r : t' ∈ Ioo (-r) r := by
      have := (hsub _ ht').2
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
      exact abs_lt.1 this
    refine ⟨ht'r, ?_⟩
    have heq : ∀ᶠ z in 𝓝[H] (t' : ℂ), Complex.arg (deriv q z) + (n : ℝ) * (2 * π) = a z := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht')] with z hzH hzb
      have h1 : g z = n := (eq_of_isPreconnected_of_int hBc hgc hint ⟨hzb, hzH⟩ hz0).trans hn
      have h2 : a z - Complex.arg (deriv q z) = n * (2 * π) := by
        have h3 : (a z - Complex.arg (deriv q z)) / (2 * π) = n := h1
        rwa [div_eq_iff (by positivity : (2 * π) ≠ 0)] at h3
      linarith
    have h0 : Complex.arg (deriv q t') = 0 := by
      obtain ⟨d', hd', hdt'⟩ := (hq.real t' ht'r).2
      rw [hdt', Complex.arg_ofReal_of_nonneg hd'.le]
    have hlim : Tendsto (fun z => Complex.arg (deriv q z) + (n : ℝ) * (2 * π)) (𝓝[H] (t' : ℂ))
        (𝓝 (Complex.arg (deriv q t') + (n : ℝ) * (2 * π))) :=
      ((hargc _ ht').tendsto.mono_left nhdsWithin_le_nhds).add_const _
    rw [h0, zero_add] at hlim
    exact hlim.congr' heq
  have hne (t : ℝ) : (𝓝[H] (t : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [this]
    simp
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have : PreconnectedSpace (Ioo (-r) r) := Subtype.preconnectedSpace isPreconnected_Ioo
  set c : Ioo (-r) r → ℝ := fun t => limUnder (𝓝[H] ((t : ℝ) : ℂ)) a with hc
  have hlc : IsLocallyConstant c := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨δ, hδ, n, hn⟩ := hloc t t.2
    have hcont : Continuous fun s : Ioo (-r) r => ((s : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp continuous_subtype_val
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)] with s hs
    have := hne (s : ℝ)
    have := hne (t : ℝ)
    have h1 : c s = n * (2 * π) := (hn s hs).2.limUnder_eq
    have h2 : c t = n * (2 * π) := (hn t (mem_ball_self hδ)).2.limUnder_eq
    rw [h1, h2]
  obtain ⟨δ0, hδ0, n0, hn0⟩ := hloc 0 h0
  have hlim : ∀ t ∈ Ioo (-r) r, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 ((n0 : ℝ) * (2 * π))) := by
    intro t ht
    obtain ⟨δ, hδ, n, hn⟩ := hloc t ht
    have h1 := (hn t (mem_ball_self hδ)).2
    have := hne t
    have := hne (0 : ℝ)
    have h2 : c ⟨t, ht⟩ = n * (2 * π) := h1.limUnder_eq
    have h3 : c ⟨0, h0⟩ = n0 * (2 * π) := (hn0 0 (mem_ball_self hδ0)).2.limUnder_eq
    rwa [← h3, hlc.apply_eq_of_preconnectedSpace ⟨0, h0⟩ ⟨t, ht⟩, h2]
  refine ⟨fun z => a z - n0 * (2 * π), ⟨ha.1.sub continuousOn_const, fun z hz => ?_⟩,
    fun t ht => ?_⟩
  · have h1 := ha.2 z hz
    refine ⟨h1.1, ?_⟩
    have h2 : cis (a z - n0 * (2 * π)) = cis (a z) := by
      have h3 : Complex.exp (-((n0 : ℂ) * (2 * π * Complex.I))) = 1 := by
        rw [Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I, inv_one]
      unfold cis
      have h4 : (((a z - n0 * (2 * π) : ℝ)) : ℂ) * Complex.I =
          (a z : ℂ) * Complex.I + -((n0 : ℂ) * (2 * π * Complex.I)) := by
        push_cast
        ring
      rw [h4, Complex.exp_add, h3, mul_one]
    rw [h2]
    exact h1.2
  · have := (hlim t ht).sub_const ((n0 : ℝ) * (2 * π))
    rwa [sub_self] at this

/-- The sum of the turns of a map along the segment from `a` to `u`, in `N` steps. -/
def turnSum (g : ℂ → ℂ) (a u : ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    Complex.arg (g (a + ((((k + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) * (u - a)) /
      g (a + ((((k : ℝ) / N : ℝ)) : ℂ) * (u - a)))

theorem tendsto_turnSum {g : ℂ → ℂ} {L : ℂ → ℝ} (hL : ContinuousOn L H)
    (hg : ∀ z ∈ H, ArgOf (L z) (g z)) {a u : ℂ} (ha : a ∈ H) (hu : u ∈ H)
    {g' : ℂ → ℂ} (hg' : ∀ z ∈ H, g' z = g z) :
    Tendsto (turnSum g' a u) atTop (𝓝 (L u - L a)) := by
  set γ : ℝ → ℂ := fun s => a + (s : ℂ) * (u - a) with hγ
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ H := by
    intro s hs
    have h1 : Convex ℝ H := convex_halfSpace_im_gt 0
    have h2 := h1.add_smul_sub_mem ha hu hs
    rwa [Complex.real_smul] at h2
  have hγc : Continuous γ := by
    rw [hγ]
    fun_prop
  have huc : UniformContinuousOn (fun s => L (γ s)) (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hL.comp hγc.continuousOn hmem)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc π Real.pi_pos
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < δ :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hfrac : ∀ k ≤ N, ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]
    exact_mod_cast hk
  have hstep : ∀ k ∈ Finset.range N,
      Complex.arg (g' (γ (((k + 1 : ℕ) : ℝ) / N)) / g' (γ ((k : ℝ) / N))) =
        L (γ (((k + 1 : ℕ) : ℝ) / N)) - L (γ ((k : ℝ) / N)) := by
    intro k hk
    have hk' : k < N := Finset.mem_range.1 hk
    have h1 := hfrac (k + 1) hk'
    have h0 := hfrac k hk'.le
    have hdist : dist (((k + 1 : ℕ) : ℝ) / N) ((k : ℝ) / N) < δ := by
      have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by
        push_cast
        ring
      rw [Real.dist_eq, this, abs_of_pos (by positivity)]
      exact hN
    have hsmall := hδ' _ h1 _ h0 hdist
    rw [Real.dist_eq, abs_lt] at hsmall
    have ha1 := hg _ (hmem _ h1)
    have ha0 := hg _ (hmem _ h0)
    rw [hg' _ (hmem _ h1), hg' _ (hmem _ h0)]
    set α := L (γ (((k + 1 : ℕ) : ℝ) / N)) with hα
    set β := L (γ ((k : ℝ) / N)) with hβ
    set z1 := g (γ (((k + 1 : ℕ) : ℝ) / N)) with hz1
    set z0 := g (γ ((k : ℝ) / N)) with hz0
    have hratio : z1 / z0 = ((‖z1‖ / ‖z0‖ : ℝ) : ℂ) *
        (Complex.cos ((α - β : ℝ) : ℂ) + Complex.sin ((α - β : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_mul_I]
      have hsub : Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) = cis α / cis β := by
        unfold cis
        rw [← Complex.exp_sub]
        push_cast
        ring_nf
      rw [hsub]
      conv_lhs => rw [ha1.2, ha0.2]
      rw [Complex.ofReal_div, mul_div_mul_comm]
    rw [hratio, Complex.arg_mul_cos_add_sin_mul_I]
    · exact div_pos (norm_pos_iff.2 ha1.1) (norm_pos_iff.2 ha0.1)
    · exact ⟨hsmall.1, hsmall.2.le⟩
  have hsum : turnSum g' a u N =
      ∑ k ∈ Finset.range N, (L (γ (((k + 1 : ℕ) : ℝ) / N)) - L (γ ((k : ℝ) / N))) :=
    Finset.sum_congr rfl hstep
  rw [hsum, Finset.sum_range_sub fun k => L (γ ((k : ℝ) / N))]
  have h1 : γ ((N : ℝ) / N) = u := by
    rw [div_self hNpos.ne']
    show a + ((1 : ℝ) : ℂ) * (u - a) = u
    rw [Complex.ofReal_one, one_mul, add_sub_cancel]
  have h0 : γ (((0 : ℕ) : ℝ) / N) = a := by
    show a + ((((0 : ℕ) : ℝ) / N : ℝ) : ℂ) * (u - a) = a
    rw [Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
  rw [h1, h0]

theorem measurable_turnSum {Y : Type} [MeasurableSpace Y] {D : Y → ℂ → ℂ}
    (hD : Measurable fun p : Y × ℂ => D p.1 p.2) {I : Y → ℂ} (hI : Measurable I) (a : ℂ) (N : ℕ) :
    Measurable fun y => turnSum (D y) a (I y) N := by
  unfold turnSum
  refine Finset.measurable_sum _ fun k _ => Complex.measurable_arg.comp (Measurable.div ?_ ?_)
  all_goals
    exact hD.comp (measurable_id.prodMk (measurable_const.add
      (measurable_const.mul (hI.sub measurable_const))))

/-- The inverse of a collar map and the argument of its derivative, measurably in the map. -/
theorem measurable_collarInverse {X : Type} [MeasurableSpace X] (Q : X → ℂ → ℂ)
    (hQ : Measurable fun p : X × ℂ => Q p.1 p.2) :
    ∃ F : X → ℂ → ℂ, ∃ A : X → ℂ → ℝ,
      (Measurable fun p : X × ℂ => F p.1 p.2) ∧ (Measurable fun p : X × ℂ => A p.1 p.2) ∧
      ∀ x (q : ℂ → ℂ) (r : ℝ), CollarMap q r → (∀ u ∈ H, Q x u = q u) →
        (∀ u ∈ H, F x (q u) = u) ∧ ContinuousOn (A x) (q '' H) ∧
        (∀ w ∈ q '' H, ArgOf (A x w) (deriv (F x) w)) ∧
        ∀ t ∈ Ioo (-r) r, Tendsto (A x) (𝓝[q '' H] (q t)) (𝓝 0) := by
  have hHo : IsOpen H := isOpen_halfPlane
  have hHn : H.Nonempty := ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  obtain ⟨I, hIm, hI⟩ := measurable_openInverse (X := X × ℂ) hHo hHn (fun p u => Q p.1 u)
    (fun p => p.2) (fun d _ => hQ.comp (measurable_fst.prodMk measurable_const)) measurable_snd
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  obtain ⟨D, hD, hDdef⟩ : ∃ D : X → ℂ → ℂ, (Measurable fun p : X × ℂ => D p.1 p.2) ∧
      ∀ x v, D x v = limUnder atTop fun n => (Q x (v + (h n : ℂ)) - Q x v) / (h n : ℂ) :=
    ⟨_, (StronglyMeasurable.limUnder fun n => (((hQ.comp (measurable_fst.prodMk
      (measurable_snd.add_const _))).sub hQ).div_const _).stronglyMeasurable).measurable,
      fun _ _ => rfl⟩
  have hI1 : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  obtain ⟨G, hG, hGdef⟩ : ∃ G : X → ℂ → ℝ,
      (∀ I' : X × ℂ → ℂ, Measurable I' → Measurable fun p : X × ℂ => G p.1 (I' p)) ∧
      ∀ x u, G x u = (limUnder atTop fun N => turnSum (D x) Complex.I u N) +
        Complex.arg (D x Complex.I) := by
    refine ⟨_, fun I' hI' => ?_, fun _ _ => rfl⟩
    have hD' : Measurable fun p : (X × ℂ) × ℂ => D p.1.1 p.2 :=
      hD.comp (measurable_fst.fst.prodMk measurable_snd)
    have hT (N : ℕ) : Measurable fun p : X × ℂ => turnSum (D p.1) Complex.I (I' p) N :=
      measurable_turnSum (D := fun p : X × ℂ => D p.1) hD' hI' Complex.I N
    exact (StronglyMeasurable.limUnder fun N => (hT N).stronglyMeasurable).measurable.add
      (Complex.measurable_arg.comp (hD.comp (measurable_fst.prodMk measurable_const)))
  obtain ⟨c, hc, hcdef⟩ : ∃ c : X × ℂ → ℝ, Measurable c ∧
      ∀ p, c p = 2 * π * (round ((limUnder atTop fun m => G p.1 ((h m : ℂ) * Complex.I)) /
        (2 * π)) : ℤ) := by
    have h1 (m : ℕ) : Measurable fun p : X × ℂ => G p.1 ((h m : ℂ) * Complex.I) :=
      hG (fun _ => (h m : ℂ) * Complex.I) measurable_const
    have h2 : Measurable fun p : X × ℂ =>
        limUnder atTop fun m => G p.1 ((h m : ℂ) * Complex.I) :=
      (StronglyMeasurable.limUnder fun m => (h1 m).stronglyMeasurable).measurable
    have h3 : Measurable fun x : ℝ => (round (x / (2 * π)) : ℤ) := by
      simp only [round_eq]
      exact Int.measurable_floor.comp ((measurable_id.div_const _).add_const _)
    have h4 : Measurable fun n : ℤ => 2 * π * (n : ℝ) := measurable_from_top
    exact ⟨_, h4.comp (h3.comp h2), fun _ => rfl⟩
  let A : X → ℂ → ℝ := fun x w => -(G x (I (x, w)) - c (x, w))
  have hA : Measurable fun p : X × ℂ => A p.1 p.2 := ((hG I hIm).sub hc).neg
  refine ⟨fun x w => I (x, w), A, hIm, hA, fun x q r hq hQq => ?_⟩
  have hdq : DifferentiableOn ℂ q H := hq.diff.mono subset_union_left
  have hiq : InjOn q H := hq.inj.mono subset_union_left
  have hQd : DifferentiableOn ℂ (Q x) H := hdq.congr hQq
  have hQi : InjOn (Q x) H := hiq.congr fun u hu => (hQq u hu).symm
  have hF : ∀ u ∈ H, I (x, q u) = u := fun u hu => hI (x, q u) hQd hQi u hu (hQq u hu)
  obtain ⟨L, hL, hL0⟩ : ∃ L : ℂ → ℝ, Lift H q L ∧
      ∀ t ∈ Ioo (-r) r, Tendsto L (𝓝[H] (t : ℂ)) (𝓝 0) := by
    by_cases hr : 0 < r
    · exact exists_collarLift hr hq
    · obtain ⟨a, ha⟩ := N27_1.exists_lift_H hdq hiq
      exact ⟨a, ha, fun t ht => absurd (ht.1.trans ht.2) (by
        rw [neg_lt_self_iff]
        exact hr)⟩
  have hDq : ∀ v ∈ H, D x v = deriv q v := by
    intro v hv
    have hh (n : ℕ) : v + (h n : ℂ) ∈ H := by
      show 0 < (v + (h n : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hv
    have h0 : Tendsto (fun n => (h n : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp this
      · have : h n ≠ 0 := by positivity
        exact mem_compl_singleton_iff.2 (Complex.ofReal_ne_zero.2 this)
    have hs := (hasDerivAt_iff_tendsto_slope_zero.1
      (hdq.differentiableAt (hHo.mem_nhds hv)).hasDerivAt).comp h0
    rw [hDdef]
    refine (hs.congr fun n => ?_).limUnder_eq
    show ((h n : ℂ))⁻¹ • (q (v + (h n : ℂ)) - q v) = (Q x (v + (h n : ℂ)) - Q x v) / (h n : ℂ)
    rw [hQq _ (hh n), hQq v hv, smul_eq_mul, inv_mul_eq_div]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, L Complex.I - Complex.arg (deriv q Complex.I) = n * (2 * π) := by
    have h1 := hL.2 _ hI1
    have h2 := cis_eq_of_argOf h1 (argOf_arg h1.1)
    have h3 : cis (L Complex.I - Complex.arg (deriv q Complex.I)) = 1 := by
      have : cis (L Complex.I - Complex.arg (deriv q Complex.I)) *
          cis (Complex.arg (deriv q Complex.I)) = cis (L Complex.I) := by
        unfold cis
        rw [← Complex.exp_add]
        push_cast
        ring_nf
      rw [h2] at this
      have hne : cis (Complex.arg (deriv q Complex.I)) ≠ 0 := Complex.exp_ne_zero _
      exact mul_right_cancel₀ hne (this.trans (one_mul _).symm)
    unfold cis at h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h3
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  have hGq : ∀ u ∈ H, G x u = L u - n * (2 * π) := by
    intro u hu
    rw [hGdef, (tendsto_turnSum hL.1 hL.2 hI1 hu hDq).limUnder_eq, hDq _ hI1]
    linarith
  have hsub : ∀ u ∈ H, ∃ l : ℤ, A x (q u) = -(L u - l * (2 * π)) ∧ (0 < r → l = 0) := by
    intro u hu
    set N := limUnder atTop fun m => G x ((h m : ℂ) * Complex.I) with hN
    refine ⟨n + round (N / (2 * π)), ?_, fun hr => ?_⟩
    · show -(G x (I (x, q u)) - c (x, q u)) = _
      rw [hF u hu, hGq u hu, hcdef, ← hN]
      push_cast
      ring
    · have hτ (m : ℕ) : (h m : ℂ) * Complex.I ∈ H := by
        show 0 < ((h m : ℂ) * Complex.I).im
        rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
        positivity
      have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
      have h1 : Tendsto (fun m => (h m : ℂ) * Complex.I) atTop (𝓝 0) := by
        have h2 : Tendsto (fun m => (h m : ℂ)) atTop (𝓝 0) :=
          (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using h2.mul_const Complex.I
      have h3 : Tendsto (fun m => L ((h m : ℂ) * Complex.I)) atTop (𝓝 0) :=
        (hL0 0 h0).comp (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall hτ⟩)
      have h4 : N = 0 - n * (2 * π) := by
        refine ((h3.sub_const _).congr fun m => ?_).limUnder_eq
        exact (hGq _ (hτ m)).symm
      have h5 : N / (2 * π) = ((-n : ℤ) : ℝ) := by
        rw [h4]
        push_cast
        field_simp
        ring
      rw [h5, round_intCast]
      ring
  have hAc : ∀ u ∈ H, ∀ w ∈ H, A x (q u) + L u = A x (q w) + L w := by
    intro u hu w hw
    have h1 : c (x, q u) = c (x, q w) := by rw [hcdef, hcdef]
    show -(G x (I (x, q u)) - c (x, q u)) + L u = -(G x (I (x, q w)) - c (x, q w)) + L w
    rw [hF u hu, hF w hw, hGq u hu, hGq w hw, h1]
    ring
  have hopen : IsOpen (q '' H) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    exact image_mem_nhds_of_injOn hHo hdq hiq hu (hHo.mem_nhds hu)
  have hFc : ∀ u ∈ H, ContinuousAt (fun w => I (x, w)) (q u) := by
    intro u hu
    show Tendsto (fun w => I (x, w)) (𝓝 (q u)) (𝓝 (I (x, q u)))
    rw [hF u hu]
    intro s hs
    have h1 := image_mem_nhds_of_injOn hHo hdq hiq hu (inter_mem hs (hHo.mem_nhds hu))
    refine mem_map.2 ?_
    filter_upwards [h1] with w hw
    obtain ⟨v, ⟨hvs, hvH⟩, rfl⟩ := hw
    show I (x, q v) ∈ s
    rw [hF v hvH]
    exact hvs
  refine ⟨hF, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun w => -L (I (x, w)) + (A x (q Complex.I) + L Complex.I))
        (q '' H) := by
      refine ((hL.1.comp (fun w hw => ?_) (fun w hw => ?_)).neg).add continuousOn_const
      · obtain ⟨u, hu, rfl⟩ := hw
        exact (hFc u hu).continuousWithinAt
      · obtain ⟨u, hu, rfl⟩ := hw
        show I (x, q u) ∈ H
        rw [hF u hu]
        exact hu
    refine h1.congr fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hw
    have h2 := hAc u hu _ hI1
    show A x (q u) = -L (I (x, q u)) + (A x (q Complex.I) + L Complex.I)
    rw [hF u hu]
    linarith
  · rintro _ ⟨u, hu, rfl⟩
    have harg := hL.2 u hu
    have hder : HasDerivAt (fun w => I (x, w)) (deriv q u)⁻¹ (q u) := by
      refine HasDerivAt.of_local_left_inverse (f := q) (hFc u hu) ?_ harg.1 ?_
      · rw [hF u hu]
        exact (hdq.differentiableAt (hHo.mem_nhds hu)).hasDerivAt
      · filter_upwards [hopen.mem_nhds (mem_image_of_mem q hu)] with w hw
        obtain ⟨v, hv, rfl⟩ := hw
        rw [hF v hv]
    obtain ⟨l, hl, -⟩ := hsub u hu
    rw [hder.deriv, hl]
    refine ⟨inv_ne_zero harg.1, ?_⟩
    have h1 : cis (-(L u - l * (2 * π))) = (cis (L u))⁻¹ := by
      have h3 : Complex.exp ((l : ℂ) * (2 * π * Complex.I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I _
      unfold cis
      rw [← Complex.exp_neg]
      have h4 : ((-(L u - l * (2 * π)) : ℝ) : ℂ) * Complex.I =
          -((L u : ℂ) * Complex.I) + (l : ℂ) * (2 * π * Complex.I) := by
        push_cast
        ring
      rw [h4, Complex.exp_add, h3, mul_one]
    conv_lhs => rw [harg.2]
    rw [h1, mul_inv, norm_inv, Complex.ofReal_inv]
  · intro t ht
    have htb := ofReal_mem_ball ht
    have hdb : DifferentiableOn ℂ q (ball 0 r) := hq.diff.mono subset_union_right
    have hcd : ContinuousOn (deriv q) (ball 0 r) := (hdb.deriv isOpen_ball).continuousOn
    obtain ⟨d, hd, hdt⟩ := (hq.real t ht).2
    have hFt : Tendsto (fun w => I (x, w)) (𝓝[q '' H] (q t)) (𝓝[H] (t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, ?_⟩
      swap
      · filter_upwards [self_mem_nhdsWithin] with w hw
        obtain ⟨v, hv, rfl⟩ := hw
        rw [hF v hv]
        exact hv
      have hev : ∀ᶠ z in 𝓝 (t : ℂ), 0 < (deriv q z).re ∧ z ∈ ball (0 : ℂ) r ∧
          z ∈ ball (t : ℂ) ε := by
        refine Filter.Eventually.and ?_
          (Filter.Eventually.and (isOpen_ball.mem_nhds htb) (ball_mem_nhds _ hε))
        have hc := Complex.continuous_re.continuousAt.comp
          (hcd.continuousAt (isOpen_ball.mem_nhds htb))
        refine hc.eventually (lt_mem_nhds ?_)
        show 0 < (deriv q t).re
        rw [hdt, Complex.ofReal_re]
        exact hd
      obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
      have hat : HasStrictDerivAt q (d : ℂ) t := by
        have h1 := ((hdb.analyticAt (isOpen_ball.mem_nhds htb)).hasStrictDerivAt)
        rwa [hdt] at h1
      have hnb : q '' ball (t : ℂ) δ ∈ 𝓝 (q t) := by
        have h1 := hat.map_nhds_eq (by exact_mod_cast hd.ne')
        rw [← h1]
        exact image_mem_map (ball_mem_nhds _ hδ)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnb, self_mem_nhdsWithin] with w hw hwH
      obtain ⟨v, hv, rfl⟩ := hw
      have hqv : 0 < (q v).im := by
        obtain ⟨u, hu, he⟩ := hwH
        rw [← he]
        exact hq.mapsH hu
      have hre : (v.re : ℂ) ∈ ball (t : ℂ) δ := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hv)
        simpa using Complex.abs_re_le_norm (v - t)
      have hreIoo : v.re ∈ Ioo (-r) r := by
        have h1 := (hsub _ hre).2.1
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h1
        exact abs_lt.1 h1
      have hvH : v ∈ H := by
        by_contra hvn
        have hvim : v.im ≤ 0 := not_lt.1 hvn
        have hseg : ∀ y ∈ Icc v.im 0, (v.re : ℂ) + y * Complex.I ∈ ball (t : ℂ) δ := by
          intro y hy
          have h1 : |y| ≤ |v.im| := by
            rw [abs_of_nonpos hy.2, abs_of_nonpos hvim]
            exact neg_le_neg hy.1
          rw [mem_ball, dist_eq_norm]
          refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hv)
          rw [Complex.norm_def, Complex.norm_def]
          refine Real.sqrt_le_sqrt ?_
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
            zero_add]
          have h2 := sq_le_sq.2 h1
          nlinarith [h2]
        have hder : ∀ y ∈ Icc v.im 0, HasDerivAt
            (fun y : ℝ => (q ((v.re : ℂ) + y * Complex.I)).im)
            (deriv q ((v.re : ℂ) + y * Complex.I)).re y := by
          intro y hy
          have hz := hsub _ (hseg y hy)
          have h1 : HasDerivAt q (deriv q ((v.re : ℂ) + y * Complex.I))
              ((v.re : ℂ) + y * Complex.I) :=
            (hdb.differentiableAt (isOpen_ball.mem_nhds hz.2.1)).hasDerivAt
          have h2 : HasDerivAt (fun y : ℝ => (v.re : ℂ) + y * Complex.I) Complex.I y := by
            simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (v.re : ℂ)
          have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (h1.comp y h2)
          simpa [Function.comp_def, Complex.mul_im] using h3
        have hmono : MonotoneOn (fun y : ℝ => (q ((v.re : ℂ) + y * Complex.I)).im)
            (Icc v.im 0) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (f' := fun y => (deriv q ((v.re : ℂ) + y * Complex.I)).re)
            (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
            (fun y hy => (hder y (interior_subset hy)).hasDerivWithinAt)
            (fun y hy => (hsub _ (hseg y (interior_subset hy))).1.le)
        have h1 := hmono (left_mem_Icc.2 hvim) (right_mem_Icc.2 hvim) hvim
        simp only [Complex.re_add_im, Complex.ofReal_zero, zero_mul, add_zero] at h1
        rw [(hq.real _ hreIoo).1] at h1
        exact absurd hqv (not_lt.2 h1)
      rw [hF v hvH]
      exact (hsub v hv).2.2
    have h1 := ((hL0 t ht).comp hFt).neg
    rw [neg_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨u, hu, rfl⟩ := hw
    show -L (I (x, q u)) = A x (q u)
    obtain ⟨l, hl, hl0⟩ := hsub u hu
    have hr : 0 < r := by linarith [ht.1, ht.2]
    rw [hF u hu, hl, hl0 hr]
    simp

end IGBlueprint.Lib.N27_3
