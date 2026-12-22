import IGBlueprint.Lib.N27_5BankLift

/-! Piece C of lemma W (node 28.2): the chord lift of a chart rescaled at a point of the arm.
The lift is the turn of the chart off the diagonal and the argument of the derivative on it. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N28_2W

open IGBlueprint IGBlueprint.Lib N27_5

/-- Two arguments of one number differ by a whole number of turns. -/
private theorem argOf_sub {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) :
    ∃ n : ℤ, (a - b) / (2 * π) = n := by
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha.1)
  have h : cis a = cis b := mul_left_cancel₀ hn (ha.2.symm.trans hb.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 : a = b + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  rw [div_eq_iff (by positivity), h2]
  ring

private theorem argOf_pos_mul {θ ρ : ℝ} {w : ℂ} (hρ : 0 < ρ) (h : ArgOf θ w) :
    ArgOf θ ((ρ : ℂ) * w) := by
  refine ⟨mul_ne_zero (ofReal_ne_zero.2 hρ.ne') h.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  conv_lhs => rw [h.2]
  push_cast
  ring

/-- A continuous integer valued function is constant on a preconnected set. -/
private theorem const_of_int {s : Set ℂ} (hs : IsPreconnected s) {g : ℂ → ℝ}
    (hg : ContinuousOn g s) (hi : ∀ x ∈ s, ∃ n : ℤ, g x = n) {a b : ℂ} (ha : a ∈ s)
    (hb : b ∈ s) : g a = g b := by
  have key : ∀ a ∈ s, ∀ b ∈ s, ¬ g a < g b := by
    intro a ha b hb hlt
    obtain ⟨na, hna⟩ := hi a ha
    obtain ⟨nb, hnb⟩ := hi b hb
    have hn : na < nb := by exact_mod_cast (hna ▸ hnb ▸ hlt)
    have h1 : (na : ℝ) + 1 ≤ nb := by exact_mod_cast Int.add_one_le_iff.2 hn
    obtain ⟨x, hx, hxe⟩ := hs.intermediate_value ha hb hg
      (show (na : ℝ) + 1 / 2 ∈ Icc (g a) (g b) from
        ⟨by rw [hna]; linarith, by rw [hnb]; linarith⟩)
    obtain ⟨n, hnx⟩ := hi x hx
    have h2 : ((2 * n : ℤ) : ℝ) = ((2 * na + 1 : ℤ) : ℝ) := by
      push_cast
      rw [← hnx, hxe]
      ring
    have h3 : 2 * n = 2 * na + 1 := by exact_mod_cast h2
    omega
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

private theorem isPreconnected_punctured (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball z r \ {z}) := by
  have he : ball z r \ {z} = (fun w => z + Complex.exp w) '' {w : ℂ | w.re < Real.log r} := by
    ext u
    constructor
    · rintro ⟨hu, hne⟩
      have h0 : u - z ≠ 0 := sub_ne_zero.2 hne
      refine ⟨Complex.log (u - z), ?_, ?_⟩
      · rw [mem_setOf_eq, Complex.log_re]
        exact Real.log_lt_log (norm_pos_iff.2 h0) (by rwa [mem_ball, dist_eq_norm] at hu)
      · simp only [Complex.exp_log h0]
        ring
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.2 hw
          _ = r := Real.exp_log hr
      · rw [mem_singleton_iff, add_eq_left]
        exact Complex.exp_ne_zero w
  rw [he]
  exact (convex_halfSpace_re_lt _).isPreconnected.image _ (by fun_prop)

/-- Near a point of the diagonal the turn and the argument of the derivative are one continuous
function. -/
private theorem exists_local_angle {f : ℂ → ℂ} {turn : ℂ → ℂ → ℝ} {α : ℂ → ℝ}
    {U : Set ℂ} (hU : IsOpen U) (hfd : DifferentiableOn ℂ f U)
    (hpl : ∀ z ∈ U, ∀ w ∈ U, z ≠ w → ArgOf (turn z w) ((f w - f z) / (w - z)))
    (hplc : ContinuousOn (Function.uncurry turn) {q | q.1 ∈ U ∧ q.2 ∈ U ∧ q.1 ≠ q.2})
    (hα : Lift U f α)
    (hdiag : ∀ z ∈ U, Tendsto (turn z) (𝓝[≠] z) (𝓝 (α z)))
    {c : ℂ} (hc : c ∈ U) :
    ∃ β : ℂ × ℂ → ℝ, ContinuousAt β (c, c) ∧ ∀ᶠ q in 𝓝 (c, c),
      (q.1 = q.2 → β q = α q.1) ∧ (q.1 ≠ q.2 → turn q.1 q.2 = β q) := by
  set D : ℂ × ℂ → ℂ := fun q => if q.1 = q.2 then deriv f q.1
    else (f q.2 - f q.1) / (q.2 - q.1) with hD
  have hDdiag : ∀ z, D (z, z) = deriv f z := fun z => if_pos rfl
  have hfc : ∀ z ∈ U, ContinuousAt f z := fun z hz =>
    (hfd.differentiableAt (hU.mem_nhds hz)).continuousAt
  have hDc : ∀ q : ℂ × ℂ, q.1 ∈ U → q.2 ∈ U → ContinuousAt D q := by
    intro q h1 h2
    by_cases hq : q.1 = q.2
    · have hq' : q = (q.1, q.1) := Prod.ext rfl hq.symm
      rw [hq', ContinuousAt, hDdiag]
      exact tendsto_dividedDifference hU hfd h1
    · have ha : ContinuousAt (fun q : ℂ × ℂ => f q.1) q :=
        ContinuousAt.comp (g := f) (hfc _ h1) continuousAt_fst
      have hb : ContinuousAt (fun q : ℂ × ℂ => f q.2) q :=
        ContinuousAt.comp (g := f) (hfc _ h2) continuousAt_snd
      have h3 : ContinuousAt (fun q : ℂ × ℂ => (f q.2 - f q.1) / (q.2 - q.1)) q :=
        (hb.sub ha).div (continuousAt_snd.sub continuousAt_fst) (sub_ne_zero.2 (Ne.symm hq))
      refine h3.congr ?_
      have h4 : ∀ᶠ p : ℂ × ℂ in 𝓝 q, p.1 ≠ p.2 :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hq
      filter_upwards [h4] with p hp
      exact (if_neg hp).symm
  set d0 : ℂ := deriv f c with hd0
  have h0 : d0 ≠ 0 := (hα.2 c hc).1
  set β : ℂ × ℂ → ℝ := fun q => α c + arg (D q / d0) with hβ
  have hβc : ∀ q : ℂ × ℂ, q.1 ∈ U → q.2 ∈ U → D q / d0 ∈ slitPlane → ContinuousAt β q := by
    intro q h1 h2 h3
    exact continuousAt_const.add
      ((continuousAt_arg h3).comp (f := fun q => D q / d0) ((hDc q h1 h2).div_const _))
  have hone : D (c, c) / d0 = 1 := by rw [hDdiag, ← hd0, div_self h0]
  have hev : ∀ᶠ q in 𝓝 (c, c), q.1 ∈ U ∧ q.2 ∈ U ∧ D q / d0 ∈ slitPlane := by
    have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c, c), q.1 ∈ U ∧ q.2 ∈ U :=
      (hU.prod hU).mem_nhds ⟨hc, hc⟩
    have h2 : ∀ᶠ q in 𝓝 (c, c), D q / d0 ∈ slitPlane :=
      ((hDc (c, c) hc hc).div_const d0).preimage_mem_nhds
        (isOpen_slitPlane.mem_nhds (by rw [hone]; exact one_mem_slitPlane))
    filter_upwards [h1, h2] with q hq hq2
    exact ⟨hq.1, hq.2, hq2⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hgood : ∀ z ∈ ball c r, ∀ w ∈ ball c r, z ∈ U ∧ w ∈ U ∧ D (z, w) / d0 ∈ slitPlane := by
    intro z hz w hw
    refine hball (z, w) ?_
    rw [← ball_prod_same]
    exact ⟨hz, hw⟩
  have hArg : ∀ z ∈ ball c r, ∀ w ∈ ball c r, ArgOf (β (z, w)) (D (z, w)) := by
    intro z hz w hw
    have hs := (hgood z hz w hw).2.2
    have hq0 : D (z, w) / d0 ≠ 0 := slitPlane_ne_zero hs
    have hD0 : D (z, w) ≠ 0 := fun e => hq0 (by rw [e, zero_div])
    refine ⟨hD0, ?_⟩
    have h1 : d0 = (‖d0‖ : ℂ) * cis (α c) := (hα.2 c hc).2
    have h2 : D (z, w) / d0 = (‖D (z, w) / d0‖ : ℂ) * cis (arg (D (z, w) / d0)) :=
      (norm_mul_exp_arg_mul_I _).symm
    have h3 : D (z, w) = d0 * (D (z, w) / d0) := (mul_div_cancel₀ _ h0).symm
    have h4 : ‖D (z, w)‖ = ‖d0‖ * ‖D (z, w) / d0‖ := by rw [← norm_mul, ← h3]
    have h5 : cis (β (z, w)) = cis (α c) * cis (arg (D (z, w) / d0)) := by
      simp only [hβ, cis, ofReal_add, add_mul, Complex.exp_add]
    calc D (z, w) = d0 * (D (z, w) / d0) := h3
      _ = ((‖d0‖ : ℂ) * cis (α c)) *
          ((‖D (z, w) / d0‖ : ℂ) * cis (arg (D (z, w) / d0))) := by rw [← h1, ← h2]
      _ = (‖D (z, w)‖ : ℂ) * cis (β (z, w)) := by
          rw [h4, h5]; push_cast; ring
  have hr4 : r / 4 ≤ r := by linarith
  have hsmall : ball c (r / 4) ⊆ ball c r := ball_subset_ball hr4
  have hdiagβ : ∀ z ∈ ball c (r / 4), α z = β (z, z) := by
    intro z hz
    set k : ℂ → ℝ := fun z => (α z - β (z, z)) / (2 * π) with hk
    have hkc : ContinuousOn k (ball c (r / 4)) := by
      intro u hu
      have hu' := hgood u (hsmall hu) u (hsmall hu)
      have h1 : ContinuousAt α u := hα.1.continuousAt (hU.mem_nhds hu'.1)
      have h2 : ContinuousAt (fun u => β (u, u)) u :=
        (hβc (u, u) hu'.1 hu'.1 hu'.2.2).comp (f := fun u : ℂ => (u, u))
          (continuousAt_id.prodMk continuousAt_id)
      exact ((h1.sub h2).div_const _).continuousWithinAt
    have hki : ∀ u ∈ ball c (r / 4), ∃ n : ℤ, k u = n := by
      intro u hu
      have hu' := hgood u (hsmall hu) u (hsmall hu)
      refine argOf_sub (hα.2 u hu'.1) ?_
      have := hArg u (hsmall hu) u (hsmall hu)
      rwa [hDdiag] at this
    have hcm : c ∈ ball c (r / 4) := mem_ball_self (by linarith)
    have h1 := const_of_int (convex_ball c (r / 4)).isPreconnected hkc hki hz hcm
    have h2 : k c = 0 := by
      have : β (c, c) = α c := by simp only [hβ, hone, arg_one, add_zero]
      simp only [hk, this, sub_self, zero_div]
    rw [h2] at h1
    have h3 : α z - β (z, z) = 0 := by
      have := (div_eq_zero_iff.1 h1).resolve_right (by positivity)
      exact this
    linarith
  have hoff : ∀ z ∈ ball c (r / 4), ∀ w ∈ ball c (r / 4), z ≠ w → turn z w = β (z, w) := by
    intro z hz w hw hne
    set S : Set ℂ := ball z (r / 2) \ {z} with hS
    have hSsub : ball z (r / 2) ⊆ ball c r := by
      refine ball_subset_ball' ?_
      have := mem_ball.1 hz
      linarith
    have hzr : z ∈ ball c r := hsmall hz
    set e : ℂ → ℝ := fun u => (turn z u - β (z, u)) / (2 * π) with he
    have hmem : ∀ u ∈ S, z ∈ U ∧ u ∈ U ∧ D (z, u) / d0 ∈ slitPlane := fun u hu =>
      hgood z hzr u (hSsub hu.1)
    have hec : ContinuousOn e S := by
      have h1 : ContinuousOn (fun u => turn z u) S :=
        hplc.comp (f := fun u : ℂ => (z, u)) (continuous_const.prodMk continuous_id).continuousOn
          fun u hu => ⟨(hmem u hu).1, (hmem u hu).2.1, fun e => hu.2 e.symm⟩
      have h2 : ContinuousOn (fun u => β (z, u)) S := fun u hu =>
        ((hβc (z, u) (hmem u hu).1 (hmem u hu).2.1 (hmem u hu).2.2).comp
          (f := fun u : ℂ => (z, u))
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      exact (h1.sub h2).div_const _
    have hei : ∀ u ∈ S, ∃ n : ℤ, e u = n := by
      intro u hu
      have hne' : z ≠ u := fun e => hu.2 e.symm
      refine argOf_sub (hpl z (hmem u hu).1 u (hmem u hu).2.1 hne') ?_
      have := hArg z hzr u (hSsub hu.1)
      rwa [show D (z, u) = (f u - f z) / (u - z) from if_neg hne'] at this
    have hwS : w ∈ S := by
      refine ⟨?_, fun e => hne e.symm⟩
      have h1 := mem_ball.1 hw
      have h2 := mem_ball.1 hz
      have h3 := dist_triangle w c z
      rw [dist_comm c z] at h3
      exact mem_ball.2 (by linarith)
    have hconst : ∀ u ∈ S, e u = e w := fun u hu =>
      const_of_int (isPreconnected_punctured z (by linarith)) hec hei hu hwS
    have hlim : Tendsto e (𝓝[≠] z) (𝓝 ((α z - β (z, z)) / (2 * π))) := by
      have hzz := hgood z hzr z hzr
      have h1 : Tendsto (fun u => β (z, u)) (𝓝[≠] z) (𝓝 (β (z, z))) :=
        ((hβc (z, z) hzz.1 hzz.1 hzz.2.2).comp (f := fun u : ℂ => (z, u))
          (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds
      exact ((hdiag z hzz.1).sub h1).div_const _
    have hlim2 : Tendsto e (𝓝[≠] z) (𝓝 (e w)) := by
      refine tendsto_const_nhds.congr' ?_
      have h1 : S ∈ 𝓝[≠] z := by
        rw [hS, sdiff_eq, inter_comm]
        exact inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (ball_mem_nhds z (by linarith)))
      filter_upwards [h1] with u hu
      exact (hconst u hu).symm
    have h1 := tendsto_nhds_unique hlim2 hlim
    rw [← hdiagβ z hz, sub_self, zero_div] at h1
    have h2 := (div_eq_zero_iff.1 h1).resolve_right (by positivity)
    linarith
  refine ⟨β, hβc (c, c) hc hc (by rw [hone]; exact one_mem_slitPlane), ?_⟩
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c, c), q ∈ ball (c, c) (r / 4) := ball_mem_nhds _ (by linarith)
  filter_upwards [h1] with q hq
  rw [← ball_prod_same] at hq
  refine ⟨fun h => ?_, fun h => hoff q.1 hq.1 q.2 hq.2 h⟩
  have h2 : q = (q.1, q.1) := Prod.ext rfl h.symm
  rw [hdiagβ q.1 hq.1, ← h2]

/-- C. A chord lift of the chart rescaled at a point of the arm, with the given argument of the
derivative on the diagonal and the turn of the chart on the flat side. -/
theorem chord_rescale {f : ℂ → ℂ} {turn : ℂ → ℂ → ℝ} {α : ℂ → ℝ}
    (hfc : ContinuousOn f (closure (halfDisk 2))) (hfi : InjOn f (closure (halfDisk 2)))
    (hfd : DifferentiableOn ℂ f (halfDisk 2))
    (hpl : PairLift (closure (halfDisk 2)) f turn)
    (hα : Lift (halfDisk 2) f α)
    (hdiag : ∀ z ∈ halfDisk 2, Tendsto (turn z) (𝓝[≠] z) (𝓝 (α z)))
    {x0 ρ : ℝ} (hρ : 0 < ρ) (hx : |x0| + ρ ≤ 1) :
    ∃ Λ : ℂ → ℂ → ℝ, ChordLift (fun w => f (x0 + ρ * w)) Λ ∧
      (∀ w ∈ halfDisk 1, Λ w w = α (x0 + ρ * w)) ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ z' ∈ Ioo (-1 : ℝ) 1, z < z' →
        Λ z z' = turn ((x0 + ρ * z : ℝ) : ℂ) ((x0 + ρ * z' : ℝ) : ℂ) := by
  set Z : ℂ → ℂ := fun w => (x0 : ℂ) + (ρ : ℂ) * w with hZ
  have hZc : Continuous Z := by fun_prop
  have hZinj : Function.Injective Z := fun a b h =>
    mul_left_cancel₀ (ofReal_ne_zero.2 hρ.ne') (add_left_cancel h)
  have hopen : IsOpen (halfDisk 2) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hZin : MapsTo Z (halfDisk 1) (halfDisk 2) := by
    intro w hw
    obtain ⟨him, hn⟩ := mem_halfDisk_one.1 hw
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · show 0 < (Z w).im
      simp only [hZ, add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
      exact mul_pos hρ him
    · calc ‖Z w‖ ≤ ‖(x0 : ℂ)‖ + ‖(ρ : ℂ) * w‖ := norm_add_le _ _
        _ = |x0| + ρ * ‖w‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg hρ.le]
        _ < 2 := by
            have := mul_le_mul_of_nonneg_left hn.le hρ.le
            linarith
  have hZflat : ∀ x ∈ Ioo (-1 : ℝ) 1, Z x ∈ closure (halfDisk 2) := by
    intro x hx'
    have h1 : |x0 + ρ * x| < 1 := by
      have h2 : |x| < 1 := abs_lt.2 hx'
      calc |x0 + ρ * x| ≤ |x0| + |ρ * x| := abs_add_le _ _
        _ = |x0| + ρ * |x| := by rw [abs_mul, abs_of_pos hρ]
        _ < |x0| + ρ * 1 := by
            have := mul_lt_mul_of_pos_left h2 hρ
            linarith
        _ ≤ 1 := by linarith
    have h3 : Z x ∈ flat := ⟨x0 + ρ * x, abs_lt.1 h1, by simp [hZ]⟩
    have h4 : halfDisk 1 ⊆ halfDisk 2 := fun u hu =>
      ⟨hu.1, ball_subset_ball (by norm_num) hu.2⟩
    exact closure_mono h4 (flat_subset_closure h3)
  have hZcl : ∀ w ∈ halfDisk 1 ∪ flat, Z w ∈ closure (halfDisk 2) := by
    rintro w (hw | ⟨x, hx', rfl⟩)
    · exact subset_closure (hZin hw)
    · exact hZflat x hx'
  set Λ : ℂ → ℂ → ℝ := fun a b => if a = b then α (Z a) else turn (Z a) (Z b) with hΛ
  refine ⟨Λ, ⟨?_, ?_⟩, fun w _ => if_pos rfl, ?_⟩
  · intro p hp
    by_cases hpd : p.1 = p.2
    · have ha : p.1 ∈ halfDisk 1 := hp.2.2 hpd
      have hsub : halfDisk 2 ⊆ closure (halfDisk 2) := subset_closure
      obtain ⟨β, hβc, hβ⟩ := exists_local_angle (turn := turn) (α := α) hopen hfd
        (fun z hz w hw h => (hpl.2 z (hsub hz) w (hsub hw) h).1)
        (hpl.1.mono fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩) hα hdiag (hZin ha)
      have hm : Tendsto (fun q : ℂ × ℂ => (Z q.1, Z q.2)) (𝓝 p) (𝓝 (Z p.1, Z p.1)) := by
        have h1 : Continuous fun q : ℂ × ℂ => (Z q.1, Z q.2) :=
          (hZc.comp continuous_fst).prodMk (hZc.comp continuous_snd)
        have h2 := h1.tendsto p
        rwa [← hpd] at h2
      have h3 : ContinuousAt (fun q : ℂ × ℂ => β (Z q.1, Z q.2)) p := by
        have h1 : Continuous fun q : ℂ × ℂ => (Z q.1, Z q.2) :=
          (hZc.comp continuous_fst).prodMk (hZc.comp continuous_snd)
        refine ContinuousAt.comp (g := β) ?_ h1.continuousAt
        rw [← hpd]
        exact hβc
      refine (h3.congr ?_).continuousWithinAt
      filter_upwards [hm.eventually hβ] with q hq
      show β (Z q.1, Z q.2) = Λ q.1 q.2
      by_cases h : q.1 = q.2
      · rw [hq.1 (congrArg Z h)]
        exact (if_pos h).symm
      · rw [← hq.2 fun e => h (hZinj e)]
        exact (if_neg h).symm
    · set T : Set (ℂ × ℂ) := chordDomain ∩ {q | q.1 ≠ q.2} with hT
      have hc : ContinuousOn (fun q : ℂ × ℂ => turn (Z q.1) (Z q.2)) T :=
        hpl.1.comp (f := fun q : ℂ × ℂ => (Z q.1, Z q.2))
          ((hZc.comp continuous_fst).prodMk (hZc.comp continuous_snd)).continuousOn
          fun q hq => ⟨hZcl _ hq.1.1, hZcl _ hq.1.2.1, fun e => hq.2 (hZinj e)⟩
      have hne : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ≠ q.2 :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hpd
      have hTn : T ∈ 𝓝[chordDomain] p :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hne)
      refine ((hc p ⟨hp, hpd⟩).mono_of_mem_nhdsWithin hTn).congr_of_eventuallyEq ?_ (if_neg hpd)
      filter_upwards [nhdsWithin_le_nhds hne] with q hq
      exact if_neg hq
  · intro p hp
    have hext : ∀ z ∈ halfDisk 1 ∪ flat,
        extendFrom (halfDisk 1) (fun w => f (x0 + ρ * w)) z = f (Z z) := by
      intro z hz
      have hcl : z ∈ closure (halfDisk 1) := by
        rcases hz with hz | hz
        · exact subset_closure hz
        · exact flat_subset_closure hz
      refine extendFrom_eq hcl ?_
      exact ContinuousWithinAt.comp (g := f) (f := Z) (hfc _ (hZcl z hz))
        hZc.continuousWithinAt (hZin.mono_right subset_closure)
    unfold chord
    by_cases hpd : p.1 = p.2
    · have ha : p.1 ∈ halfDisk 1 := hp.2.2 hpd
      have hdf : HasDerivAt f (deriv f (Z p.1)) (Z p.1) :=
        (hfd.differentiableAt (hopen.mem_nhds (hZin ha))).hasDerivAt
      have haff : HasDerivAt Z (ρ : ℂ) p.1 := by
        simpa [hZ] using ((hasDerivAt_id p.1).const_mul (ρ : ℂ)).const_add (x0 : ℂ)
      have hcomp : HasDerivAt (fun w => f (x0 + ρ * w)) (deriv f (Z p.1) * ρ) p.1 :=
        hdf.comp p.1 haff
      rw [if_pos hpd, hcomp.deriv, mul_comm, show Λ p.1 p.2 = α (Z p.1) from if_pos hpd]
      exact argOf_pos_mul hρ (hα.2 _ (hZin ha))
    · have hne : Z p.1 ≠ Z p.2 := fun e => hpd (hZinj e)
      rw [if_neg hpd, hext _ hp.1, hext _ hp.2.1,
        show Λ p.1 p.2 = turn (Z p.1) (Z p.2) from if_neg hpd]
      have h1 := (hpl.2 _ (hZcl _ hp.1) _ (hZcl _ hp.2.1) hne).1
      have h2 : (f (Z p.2) - f (Z p.1)) / (p.2 - p.1) =
          (ρ : ℂ) * ((f (Z p.2) - f (Z p.1)) / (Z p.2 - Z p.1)) := by
        have h3 : Z p.2 - Z p.1 = (ρ : ℂ) * (p.2 - p.1) := by simp only [hZ]; ring
        have h4 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
        rw [h3, mul_div_assoc', mul_div_mul_left _ _ h4]
      rw [h2]
      exact argOf_pos_mul hρ h1
  · intro z hz z' hz' hlt
    have hne : (z : ℂ) ≠ (z' : ℂ) := fun e => hlt.ne (ofReal_injective e)
    rw [show Λ z z' = turn (Z z) (Z z') from if_neg hne]
    congr 1 <;> simp [hZ]

end IGBlueprint.Lib.N28_2W
