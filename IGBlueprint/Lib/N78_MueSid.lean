import IGBlueprint.Lib.N78_MueLeg
import IGBlueprint.Lib.N78_MueLok
import IGBlueprint.Lib.N78_MhdOrd

/-!
# Node 78.1, `pair_agree_boundary`: the turn read from a side chart has the branch of the line

`f` is the chart of a chamber above the line `G`, `Φ` the chart of the whole side above `G` with `α → π/2` at a point of the outer edge, `f = Φ ∘ ψ`. If the turn `β`
of `f` minus `α ∘ ψ` tends to `2πk` at a point `x₀` of the line, and the turns of `f` are the secants of `G` there, then `k = 0` (`side_zero`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulWal (ray_down)
open IGBlueprint.Lib.N78_Mua (Reg H_open' real_cl real_bot arg_lim)

theorem arg_far {C ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ z : ℂ, |z.im| ≤ C → K < z.re → |z.arg| < ε := by
  have h1 : Tendsto Complex.arg (𝓝 1) (𝓝 0) := by
    have := (Complex.continuousAt_arg (x := 1) (Or.inl (by simp))).tendsto
    rwa [Complex.arg_one] at this
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (ball_mem_nhds 0 hε))
  refine ⟨max 0 (|C| / δ), fun z hz hK => ?_⟩
  have h3 : 0 < z.re := (le_max_left _ _).trans_lt hK
  have h4 : |C| < z.re * δ := (div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hK)
  have e1 : ((z.re⁻¹ : ℝ) : ℂ) * z - 1 = ((z.re⁻¹ * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [h3.ne']
    · simp
  have h5 : dist (((z.re⁻¹ : ℝ) : ℂ) * z) 1 < δ := by
    rw [dist_eq_norm, e1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 h3), inv_mul_lt_iff₀ h3]
    exact (hz.trans (le_abs_self C)).trans_lt h4
  have h6 := h2 h5
  rwa [Complex.arg_real_mul _ (inv_pos.2 h3), Real.dist_eq, sub_zero] at h6

theorem arg_up {C ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ z : ℂ, |z.re| ≤ C → K < z.im → |z.arg - π / 2| < ε := by
  obtain ⟨K, hK⟩ := arg_far (C := C) hε
  refine ⟨max K 0, fun z h1 h2 => ?_⟩
  have h3 : 0 < z.im := (le_max_right _ _).trans_lt h2
  have h4 := hK (-Complex.I * z) (by simpa using h1) (by simpa using (le_max_left _ _).trans_lt h2)
  have h5 : (-Complex.I * z).arg = z.arg - π / 2 := by
    have hz : z ≠ 0 := fun h => by rw [h] at h3; simp at h3
    have a1 := (Complex.arg_nonneg_iff.2 h3.le)
    have a2 := Complex.arg_le_pi z
    rw [Complex.arg_mul (neg_ne_zero.2 Complex.I_ne_zero) hz, Complex.arg_neg_I]
    · ring
    · rw [Complex.arg_neg_I]; constructor <;> linarith [Real.pi_pos]
  rwa [h5] at h4

theorem dia_unique {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hT : PairLift H f T) {β : ℂ → ℝ}
    (hβ : ∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (β z))) : ∃ S : ℂ × ℂ → ℝ, Dia f S ∧ (∀ z ∈ H, ∀ w ∈ H, z ≠ w → S (z, w) = T z w) ∧ ∀ z ∈ H, S (z, z) = β z := by
  obtain ⟨S, h1, h2, h3⟩ := N29_7Fin.turn_diag hd hi hT
  refine ⟨S, ⟨h1, h2⟩, fun z hz w hw h => (h3 (z, w) ⟨hz, hw⟩ h).symm, fun z hz => ?_⟩
  have h4 : ContinuousAt S (z, z) := h1.continuousAt ((H_open'.prod H_open').mem_nhds ⟨hz, hz⟩)
  have h5 : Tendsto (fun w => S (z, w)) (𝓝[≠] z) (𝓝 (S (z, z))) :=
    (ContinuousAt.comp (x := z) (g := S) (f := fun w => (z, w)) h4 (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h5 ((hβ z hz).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (H_open'.mem_nhds hz)] with w hw hw'
  exact h3 (z, w) ⟨hz, hw'⟩ (Ne.symm hw)

theorem dia_of_lift {Φ : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) (hα : Lift H Φ α) :
    ∃ S : ℂ × ℂ → ℝ, Dia Φ S ∧ ∀ z ∈ H, S (z, z) = α z := by
  have hHc : StarConvex ℝ Complex.I H := (convex_halfSpace_im_gt 0).starConvex I_mem
  obtain ⟨t, t1, t2, t3⟩ := extend_arg (S := H ×ˢ H) (O := (fun z : ℂ => (z, z)) '' H) (a := (Complex.I, Complex.I)) ⟨_, I_mem, rfl⟩
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨hz, hz⟩) (H_conn.image _ (by fun_prop)) (hHc.prod hHc) (N29_5Fin.continuousOn_dslope H_open' hd)
    (fun v hv => N29_5Fin.dslope_ne_zero H_open' hd hi hv.1 hv.2) (s := fun v => α v.1)
    (hα.1.comp continuousOn_fst (by rintro _ ⟨z, hz, rfl⟩; exact hz))
    (by rintro _ ⟨z, hz, rfl⟩; show ArgOf (α z) (dslope Φ z z); rw [dslope_same]; exact hα.2 z hz)
  exact ⟨t, ⟨t1, t2⟩, fun z hz => t3 _ ⟨z, hz, rfl⟩⟩

theorem argOf_sub_turn {x : ℝ} {z : ℂ} (h : ArgOf x z) (k : ℤ) : ArgOf (x - fullTurn * k) z := by
  refine ⟨h.1, h.2.trans ?_⟩
  have := N29_1.cis_sub_int_mul x k
  rw [mul_comm fullTurn, this]

/-- The divided differences of `Φ ∘ ψ`. -/
theorem ds_comp {Φ ψ f : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hψ : DifferentiableOn ℂ ψ H) (hm : MapsTo ψ H H) (hi : InjOn ψ H)
    (e : ∀ z ∈ H, Φ (ψ z) = f z) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) (h0 : dslope Φ (ψ z) (ψ w) ≠ 0) :
    dslope f z w / dslope Φ (ψ z) (ψ w) = dslope ψ z w := by
  rcases eq_or_ne z w with rfl | h
  · rw [dslope_same, dslope_same, dslope_same] at *
    have h1 : f =ᶠ[𝓝 z] Φ ∘ ψ := by filter_upwards [H_open'.mem_nhds hz] with u hu using (e u hu).symm
    rw [h1.deriv_eq, deriv_comp z ((hd _ (hm hz)).differentiableAt (H_open'.mem_nhds (hm hz))) ((hψ z hz).differentiableAt (H_open'.mem_nhds hz))]
    field_simp
  · have h1 : ψ z ≠ ψ w := fun h' => h (hi hz hw h')
    rw [ds_ne h1] at h0 ⊢
    rw [ds_ne h, ds_ne h, ← e z hz, ← e w hw]
    have h2 : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h3 : ψ w - ψ z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have h4 : Φ (ψ w) - Φ (ψ z) ≠ 0 := fun h' => h0 (by rw [h', zero_div])
    field_simp

/-- **The branch of a side chart.** -/
theorem side_zero {f Φ ψ : ℂ → ℂ} {G : ℝ → ℂ} {M h C T₁ x₀ x₁ p₀ q₀ y₀ s t : ℝ} {k : ℤ} {T : ℂ → ℂ → ℝ} {α β : ℂ → ℝ} (hL : Lane G M h C T₁)
    (fd : DifferentiableOn ℂ f H) (fc : ContinuousOn f (closure H)) (fi : InjOn f H) (hT : PairLift (closure H) f T)
    (hβ : ∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (β z))) (Φd : DifferentiableOn ℂ Φ H) (Φi : InjOn Φ H)
    (hinf : Tendsto Φ (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ)) (hα : Lift H Φ α) (hΩ : ∀ w ∈ H, Φ w ∈ upSet G ∧ (Φ w).re ∈ Ioo 0 M)
    (ψd : DifferentiableOn ℂ ψ H) (ψm : MapsTo ψ H H) (e : ∀ z ∈ H, Φ (ψ z) = f z)
    (hg : Reg (fun w => -Complex.I * (Φ w - M)) q₀ y₀) (hα0 : Tendsto α (𝓝[H] (q₀ : ℂ)) (𝓝 (π / 2)))
    (hψ : Reg ψ x₀ p₀) (hk : Tendsto (fun z => β z - α (ψ z)) (𝓝[H] (x₀ : ℂ)) (𝓝 (fullTurn * k)))
    (h01 : x₀ < x₁) (hst : s < t) (e0 : f x₀ = G s) (e1 : f x₁ = G t) (hsec : logSecants univ G s t = T x₀ x₁) : k = 0 := by
  have hG := hL.proper
  have ψi : InjOn ψ H := fun a ha b hb h => fi ha hb (by rw [← e a ha, ← e b hb, h])
  obtain ⟨S, hS, hSd⟩ := dia_of_lift Φd Φi hα
  have hTH := N27_3Fin.pairLift_mono hT (subset_closure (s := H))
  obtain ⟨Sf, hSf, hSf1, hSf2⟩ := dia_unique fd fi hTH hβ
  obtain ⟨-, -, hdis, hcov, -⟩ := hG.sides
  have off : ∀ w ∈ H, ∀ r, Φ w ≠ G r := fun w hw r h' => by
    have : Φ w ∈ upSet G ∪ downSet G := Or.inl (hΩ w hw).1
    rw [hcov] at this; exact this ⟨r, h'.symm⟩
  -- the two views
  have P0 : Tendsto (fun z => Φ (ψ z)) (𝓝[H] (x₀ : ℂ)) (𝓝 (G s)) := by
    rw [← e0]
    exact ((fc _ (real_cl x₀)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).congr' (eventually_nhdsWithin_of_forall fun z hz => (e z hz).symm)
  obtain ⟨L₁, a1, a2, a3, a4⟩ := ext_leg Φd ψd.continuousOn ψm hψ.lim P0 (fun w hw => off w hw s) hS
  have Q0 : Tendsto (fun z => Φ (id z)) (𝓝[H] (q₀ : ℂ)) (𝓝 (Complex.I * y₀ + M)) := by
    refine ((hg.lim.const_mul Complex.I).add_const (M : ℂ)).congr fun z => ?_
    show Complex.I * (-Complex.I * (Φ z - M)) + M = Φ z
    linear_combination (-(Φ z - M)) * Complex.I_mul_I
  obtain ⟨L₂, b1, b2, b3, b4⟩ := ext_leg Φd continuousOn_id (mapsTo_id H) (tendsto_id.mono_left nhdsWithin_le_nhds) Q0
    (fun w hw h' => by have := (hΩ w hw).2.2; rw [h'] at this; simp at this) hS
  -- the leg on the edge
  set g : ℂ → ℂ := fun w => -Complex.I * (Φ w - M) with hgd
  have gd : DifferentiableOn ℂ g H := (Φd.sub_const _).const_mul _
  have gm : MapsTo g H H := fun w hw => by
    show 0 < (-Complex.I * (Φ w - M)).im
    have := (hΩ w hw).2.2
    simp; linarith
  have gS : Dia g fun v => S v - π / 2 := ⟨hS.1.sub continuousOn_const, fun v hv => by
    have h1 := N29_1.argOf_product (hS.2 v hv) (argOf_arg (neg_ne_zero.2 Complex.I_ne_zero))
    rw [Complex.arg_neg_I, ← sub_eq_add_neg] at h1
    convert h1 using 1
    rcases eq_or_ne v.1 v.2 with h | h
    · rw [← h, dslope_same, dslope_same]
      have := ((Φd _ hv.1).differentiableAt (H_open'.mem_nhds hv.1))
      simp only [hgd]
      rw [deriv_const_mul _ (this.sub_const _), deriv_sub_const]; ring
    · rw [ds_ne h, ds_ne h]; simp only [hgd]; ring⟩
  have edge : ∀ w ∈ H, L₂ w - π / 2 = (g w - y₀).arg - (w - q₀).arg := fun w hw => by
    have hb := real_bot q₀
    refine tendsto_nhds_unique ((b3 w hw).sub_const _) (leg_arg gd gm hg gS ?_ hw)
    have := hα0.sub_const (π / 2)
    rw [sub_self] at this
    exact this.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      show α z - π / 2 = S (z, z) - π / 2; rw [hSd z hz])
  -- the leg on the line
  have ψS : Dia ψ fun v => Sf v - S (ψ v.1, ψ v.2) - fullTurn * k := by
    refine ⟨(hSf.1.sub (hS.1.comp ((ψd.continuousOn.comp continuousOn_fst fun v hv => hv.1).prodMk (ψd.continuousOn.comp continuousOn_snd fun v hv => hv.2))
      fun v hv => ⟨ψm hv.1, ψm hv.2⟩)).sub continuousOn_const, fun v hv => ?_⟩
    have h1 := hS.2 (ψ v.1, ψ v.2) ⟨ψm hv.1, ψm hv.2⟩
    rw [← ds_comp Φd ψd ψm ψi e hv.1 hv.2 h1.1]
    exact argOf_sub_turn (argOf_div (hSf.2 v hv) h1) k
  have line : ∀ w ∈ H, T x₀ w - L₁ (ψ w) - fullTurn * k = (ψ w - p₀).arg - (w - x₀).arg := fun w hw => by
    have hb := real_bot x₀
    have hne : (x₀ : ℂ) ≠ w := fun h' => not_H x₀ (by rw [h']; exact hw)
    refine tendsto_nhds_unique ?_ (leg_arg ψd ψm hψ ψS ?_ hw)
    · refine (Tendsto.sub ?_ (a3 (ψ w) (ψm hw))).sub_const _
      have h1 : ContinuousWithinAt (fun z : ℂ => T z w) (closure H ∩ {z | z ≠ w}) x₀ :=
        (hT.1 (x₀, w) ⟨real_cl x₀, subset_closure hw, hne⟩).comp (f := fun z : ℂ => (z, w)) (by fun_prop) fun z hz => ⟨hz.1, subset_closure hw, hz.2⟩
      have h2 : ∀ᶠ z : ℂ in 𝓝[H] (x₀ : ℂ), z ≠ w := mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)
      have h3 : 𝓝[H] (x₀ : ℂ) ≤ 𝓝[closure H ∩ {z | z ≠ w}] (x₀ : ℂ) := by
        refine nhdsWithin_le_iff.2 ?_
        filter_upwards [self_mem_nhdsWithin, h2] with z hz hz' using ⟨subset_closure hz, hz'⟩
      refine (h1.tendsto.mono_left h3).congr' ?_
      filter_upwards [self_mem_nhdsWithin, h2] with z hz hz' using (hSf1 z hz w hw hz').symm
    · have := hk.sub_const (fullTurn * (k : ℝ))
      rw [sub_self] at this
      exact this.congr' (eventually_nhdsWithin_of_forall fun z hz => by simp only; rw [hSf2 z hz, hSd (ψ z) (ψm hz)])
  -- the view from the line
  obtain ⟨A, hA⟩ := look_up hG s
  have ΦA : ∀ w ∈ H, Φ w ∈ closure (upSet G) \ {G s} := fun w hw => ⟨subset_closure (hΩ w hw).1, off w hw s⟩
  have np : ∀ (p : ℝ) (w : ℂ), w ∈ H → 0 < (w - p).im := fun p w hw => by have : 0 < w.im := hw; simpa using this
  have ne0 : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 := fun h h' => by rw [h'] at h; simp at h
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const H_conn ⟨_, I_mem⟩ (f := fun w => L₁ w + (w - p₀).arg) (g := fun w => A (Φ w)) (B := fun w => Φ w - G s)
    (a1.add (arg_cont_half fun w hw => Or.inr (np p₀ w hw).ne')) (hA.cont.comp Φd.continuousOn ΦA)
    (fun w hw => by
      have h1 := N29_1.argOf_product (a2 w hw) (argOf_arg (ne0 (np p₀ w hw)))
      rwa [div_mul_cancel₀ _ (ne0 (np p₀ w hw))] at h1) fun w hw => hA.arg _ (ΦA w hw)
  have hP : 0 ≤ (G s).re := by
    have hb := real_bot x₀
    exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp P0) (eventually_nhdsWithin_of_forall fun z hz => (hΩ _ (ψm hz)).2.1.le)
  -- far away
  have hpi := Real.pi_pos
  have hn0 : fullTurn * (n : ℝ) = 0 := by
    obtain ⟨R₁, r1⟩ := a4 Complex.I I_mem
    obtain ⟨R₂, r2⟩ := b4 (ψ Complex.I) (ψm I_mem)
    obtain ⟨K₁, k1⟩ := arg_up (C := |p₀| + |q₀|) (show (0 : ℝ) < π / 8 by positivity)
    obtain ⟨K₂, k2⟩ := arg_up (C := M + |(G s).re|) (show (0 : ℝ) < π / 8 by positivity)
    obtain ⟨K₃, k3⟩ := arg_far (C := M) (show (0 : ℝ) < π / 8 by positivity)
    set K := max (max (max R₁ R₂) (max C (K₂ + |(G s).im|))) (K₃ + |y₀|) with hK
    have far : ∀ᶠ r : ℝ in atTop, M + (|K| + |C|) < ‖Φ ((r : ℂ) * Complex.I)‖ := by
      have h1 : Tendsto (fun r : ℝ => (r : ℂ) * Complex.I) atTop (cocompact ℂ ⊓ 𝓟 H) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ((eventually_gt_atTop 0).mono fun r hr => by show 0 < ((r : ℂ) * Complex.I).im; simpa using hr)⟩
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun r => ?_) tendsto_id
        simpa using le_abs_self r
      have h2 := hinf.comp h1
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at h2
      exact h2.eventually_gt_atTop _
    obtain ⟨r, ⟨⟨r3, r4⟩, r5⟩, r6⟩ := (((far.and (eventually_gt_atTop 0)).and (eventually_ge_atTop (max R₁ R₂))).and (eventually_gt_atTop K₁)).exists
    set w : ℂ := (r : ℂ) * Complex.I with hw
    have wH : w ∈ H := by show 0 < ((r : ℂ) * Complex.I).im; simpa using r4
    have wn : ‖w‖ = r := by rw [hw]; simp [abs_of_pos r4]
    obtain ⟨h1, h2, h3⟩ := hΩ w wH
    have h4 : |K| + |C| < |(Φ w).im| := by
      have := Complex.norm_le_abs_re_add_abs_im (Φ w)
      rw [abs_of_pos h2] at this; linarith
    have h5 : 0 < (Φ w).im := by
      by_contra h'
      have h' := not_lt.1 h'
      rw [abs_of_nonpos h'] at h4
      have : Φ w ∈ downSet G := ray_down hG fun t' ht' => by
        have := (abs_le.1 (hL.bound t' (by rw [ht']; exact h2.le))).1
        linarith [abs_nonneg K, le_abs_self C]
      exact disjoint_left.1 hdis h1 this
    rw [abs_of_pos h5] at h4
    have h6 : K < (Φ w).im := by linarith [le_abs_self K, abs_nonneg C]
    have b0 : K₃ + |y₀| < (Φ w).im := (le_max_right _ _).trans_lt h6
    have b0' : max (max R₁ R₂) (max C (K₂ + |(G s).im|)) < (Φ w).im := (le_max_left _ _).trans_lt h6
    have b1' : max R₁ R₂ < (Φ w).im := (le_max_left _ _).trans_lt b0'
    have b2' : max C (K₂ + |(G s).im|) < (Φ w).im := (le_max_right _ _).trans_lt b0'
    have b3' : C < (Φ w).im := (le_max_left _ _).trans_lt b2'
    have b4' : K₂ + |(G s).im| < (Φ w).im := (le_max_right _ _).trans_lt b2'
    have h7 : max R₁ R₂ ≤ ‖Φ w‖ := b1'.le.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have c1 := abs_le.1 (r1 w wH ((le_max_left _ _).trans (r5.trans wn.ge)) ((le_max_left _ _).trans h7))
    have c2 := abs_le.1 (r2 w wH ((le_max_right _ _).trans (r5.trans wn.ge)) ((le_max_right _ _).trans h7))
    simp only [id] at c2
    have d1 := abs_lt.1 (k1 (w - p₀) (by rw [hw]; simp) (by rw [hw]; simpa using r6))
    have d2 := abs_lt.1 (k1 (w - q₀) (by rw [hw]; simp) (by rw [hw]; simpa using r6))
    have d3 := abs_lt.1 (k2 (Φ w - G s) (by
      rw [Complex.sub_re]; refine (abs_sub _ _).trans ?_; rw [abs_of_pos h2]; linarith) (by
      rw [Complex.sub_im]; linarith [le_abs_self (G s).im]))
    have d4 := abs_lt.1 (k3 (g w - y₀) (by
      simp only [hgd]; simp; rw [abs_le]; constructor <;> linarith) (by
      simp only [hgd]; simp; linarith [le_abs_self y₀]))
    have f1 := hn w wH
    have f2 := edge w wH
    have f3 := look_high hL hP hA h2.le b3'
    rw [f3] at f1
    have f4 : |fullTurn * (n : ℝ)| < fullTurn := by
      have : fullTurn = 2 * π := rfl
      rw [abs_lt]
      rw [this] at f1 ⊢
      constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2]
    have f5 : (0 : ℝ) < fullTurn := N78_Mhd.turn_pos
    rw [abs_mul, abs_of_pos f5] at f4
    have f6 : |(n : ℝ)| < 1 := by
      by_contra h'
      have := mul_le_mul_of_nonneg_left (not_lt.1 h') f5.le
      linarith
    have f7 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast f6
      exact Int.abs_lt_one_iff.1 this
    rw [f7]; simp
  -- the second point of the line
  have final : ∀ w ∈ H, T x₀ w - fullTurn * k = A (f w) - (w - x₀).arg := fun w hw => by
    have h1 := line w hw
    have h2 := hn (ψ w) (ψm hw)
    rw [e w hw, hn0] at h2
    linarith
  have hb := real_bot x₁
  have hne : (x₀ : ℂ) ≠ x₁ := fun h' => h01.ne (by exact_mod_cast h')
  have l1 : Tendsto (fun w : ℂ => T x₀ w) (𝓝[H] (x₁ : ℂ)) (𝓝 (T x₀ x₁)) := by
    have h1 : ContinuousWithinAt (fun w : ℂ => T x₀ w) (closure H ∩ {z | (x₀ : ℂ) ≠ z}) x₁ :=
      (hT.1 (x₀, x₁) ⟨real_cl x₀, real_cl x₁, hne⟩).comp (f := fun z : ℂ => ((x₀ : ℂ), z)) (by fun_prop) fun z hz => ⟨real_cl x₀, hz.1, hz.2⟩
    refine h1.tendsto.mono_left (nhdsWithin_mono _ fun z hz => ⟨subset_closure hz, fun h' => not_H x₀ ?_⟩)
    have h' : (x₀ : ℂ) = z := h'
    rw [h']; exact hz
  have l2 : Tendsto (fun w : ℂ => A (f w)) (𝓝[H] (x₁ : ℂ)) (𝓝 (A (G t))) := by
    have hm : G t ∈ closure (upSet G) \ {G s} := by
      refine ⟨(hG.subset_closure_sides ⟨t, rfl⟩).1, fun h' => hst.ne' (hG.inj h')⟩
    refine (hA.cont (G t) hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩)
    · rw [← e1]; exact (fc _ (real_cl x₁)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    · rw [← e w hw]; exact ΦA _ (ψm hw)
  have l3 : Tendsto (fun w : ℂ => (w - x₀).arg) (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
    have h1 : ((x₁ : ℂ) - x₀).arg = 0 := by rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (by linarith)
    rw [← h1]
    refine (arg_lim (sub_ne_zero.2 hne.symm)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => (np x₀ z hz).le⟩)
    exact ((continuous_id.sub continuous_const).tendsto (x₁ : ℂ)).mono_left nhdsWithin_le_nhds
  have l4 := tendsto_nhds_unique (l1.sub_const (fullTurn * (k : ℝ))) ((l2.sub l3).congr' (eventually_nhdsWithin_of_forall fun w hw => (final w hw).symm))
  rw [hA.sec t hst, hsec] at l4
  have f5 : (0 : ℝ) < fullTurn := N78_Mhd.turn_pos
  have : fullTurn * (k : ℝ) = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 this).resolve_left f5.ne'

end IGBlueprint.Lib.N78_Mue
