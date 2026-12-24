import IGBlueprint.Lib.N79_1PosStaCht
import IGBlueprint.Lib.N78_DiskLift

/-!
# Step 1a of 79.1, `StartStep`: the reflected chart at the mark

`exists_flat`: the map `G`; `flat_arg`: its argument and the argument of the chart add up to `-π/2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint

variable {f : SphereMap} {B : Set ℂ} {y' : Sph} {s y : ℝ}

/-- `G` reads the chart of the band in the common coordinate of scale `s` at the height `y`. -/
structure Flat (f : SphereMap) (s y : ℝ) (G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G (ball 0 4)
  inj : InjOn G (ball 0 4)
  zero : G 0 = 0
  maps : MapsTo G (halfDisk 4) H
  real : ∀ x ∈ Ioo (-4 : ℝ) 4, (G x).im = 0
  pos : ∀ x ∈ Ioo (-4 : ℝ) 4, ∃ d : ℝ, 0 < d ∧ deriv G (x : ℂ) = (d : ℂ)
  mono : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-4) 4)
  eq : ∀ z ∈ halfDisk 4, G z = inv f (spin s y z)
  back : ∀ z ∈ ball (0 : ℂ) 4, 0 ≤ z.im → f (pt (G z)) = pt (spin s y z)

theorem isOpen_half4 : IsOpen (halfDisk 4) := QuantumZipper.isOpen_H.inter isOpen_ball

theorem half4_near {x : ℂ} (hx : x ∈ ball (0 : ℂ) 4) : 𝓝[halfDisk 4] x = 𝓝[H] x := by
  show 𝓝[H ∩ ball 0 4] x = 𝓝[H] x
  rw [inter_comm]
  exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx))

theorem near_bot {x : ℂ} (h : 0 ≤ x.im) : (𝓝[H] x).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h1 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h1]; exact h

theorem exists_flat (hf : ChordChart f (pt '' B) (pt (y * Complex.I)) y') (hs : 0 < s) (hre : ∀ w ∈ B, 0 < w.re)
    (hin : ∀ z ∈ halfDisk 4, spin s y z ∈ B)
    (hout : ∀ x : ℝ, |x| < 4 → spin s y x ∉ B) (hy : ∀ x : ℝ, |x| < 4 → y' ≠ pt (spin s y x)) : ∃ G, Flat f s y G := by
  set g : ℂ → ℂ := fun z => inv f (spin s y z) with hg
  have hd : DifferentiableOn ℂ g (halfDisk 4) := (inv_diff hf).comp (spin_diff s y).differentiableOn hin
  have hi : InjOn g (halfDisk 4) := fun a ha b hb h => spin_inj hs.ne' y (inv_inj hf (hin a ha) (hin b hb) h)
  have hH : MapsTo g (halfDisk 4) H := fun z hz => (inv_spec hf (hin z hz)).1
  have hab : ∀ {x : ℝ}, (x : ℂ) ∈ ball (0 : ℂ) 4 → |x| < 4 := fun {x} h => by
    rwa [mem_ball_zero_iff, Complex.norm_real] at h
  have hl : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 4 → Tendsto (fun z => (g z).im) (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx => by
    rw [← half4_near hx]
    exact (inv_edge hf (hout x (hab hx)) (hy x (hab hx))).comp (tendsto_nhdsWithin_iff.2
      ⟨((spin_diff s y).continuous.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono hin⟩)
  obtain ⟨G, h1, h2, h3, h4, h5, -⟩ := N27_4.flat_reflect hd hi hH hl
  have e4 : ball ((0 : ℝ) : ℂ) 4 = ball (0 : ℂ) 4 := by rw [Complex.ofReal_zero]
  have e5 : ball ((0 : ℝ) : ℂ) 4 ∩ QuantumZipper.H = halfDisk 4 := by rw [e4, inter_comm]; rfl
  obtain ⟨G', a1, a2, -, -, a5⟩ := N27_4.exists_schwarz_inj_extension_of_im_zero (Φ := g) (x₀ := 0) (δ := 4) (by norm_num)
    (by rw [e5]; exact hd) (by rw [e5]; exact hH) (by rw [e5]; exact hi) (fun t ht => hl t (by
      rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  rw [e4] at a1 a5
  rw [e5] at a2
  have hz0 : (Complex.I : ℂ) ∈ halfDisk 4 := ⟨by show 0 < Complex.I.im; simp, by simp⟩
  have he : EqOn G' G (ball 0 4) := (a1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (h1.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hz0.2
    (Filter.eventuallyEq_of_mem (isOpen_half4.mem_nhds hz0) fun z hz => (a2 hz).trans (h2 hz).symm)
  have hcont : ContinuousOn G (ball 0 4) := h1.continuousOn
  have him : ∀ z ∈ ball (0 : ℂ) 4, 0 ≤ z.im → 0 ≤ (G z).im := fun z hz h => by
    rcases h.eq_or_lt with h0 | h0
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
      rw [e] at hz ⊢
      exact (h3 _ (abs_lt.1 (hab hz))).ge
    · rw [h2 ⟨h0, hz⟩]
      have h7 : 0 < (g z).im := hH ⟨h0, hz⟩
      exact h7.le
  have hback : ∀ z ∈ ball (0 : ℂ) 4, 0 ≤ z.im → f (pt (G z)) = pt (spin s y z) := fun z hz h => by
    have hb := near_bot h
    have hz' : 𝓝[halfDisk 4] z = 𝓝[H] z := half4_near hz
    have k1 : Tendsto G (𝓝[H] z) (𝓝 (G z)) := (hcont.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
    have k0 : ∀ᶠ u in 𝓝[H] z, u ∈ halfDisk 4 := hz' ▸ self_mem_nhdsWithin
    have k2 : pt (G z) ∈ closure half := N4_5.pt_mem_closure_half (him z hz h)
    have k3 : Tendsto (fun u => pt (G u)) (𝓝[H] z) (𝓝[closure half] (pt (G z))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp k1, k0.mono fun u hu => subset_closure ⟨G u, ?_, rfl⟩⟩
      rw [h2 hu]; exact hH hu
    have k4 := (hf.1.2 _ k2).tendsto.comp k3
    have k5 : Tendsto (fun u => pt (spin s y u)) (𝓝[H] z) (𝓝 (pt (spin s y z))) :=
      ((OnePoint.continuous_coe.comp (spin_diff s y).continuous).tendsto z).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (k4.congr' (k0.mono fun u hu => ?_)) k5
    show f (pt (G u)) = _
    rw [h2 hu, (chart_pt hf (hH hu)).2, (inv_spec hf (hin u hu)).2]
  have hzero : G 0 = 0 := by
    have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 4 := mem_ball_self (by norm_num)
    have := near_bot (x := 0) (by simp)
    -- points of the half-plane near 0 are images under `g` of points near 0
    have k1 : Tendsto (fun z => localCoord f z) (𝓝[H] 0) (𝓝 (y * Complex.I)) := by
      have k2 : Tendsto (fun z : ℂ => f (pt z)) (𝓝[H] 0) (𝓝 (pt (y * Complex.I))) := by
        rw [← hf.2.1]
        exact (hf.1.2 _ (N4_5.pt_mem_closure_half (by simp))).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(OnePoint.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => subset_closure ⟨z, hz, rfl⟩⟩)
      rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff]
      exact k2.congr' (eventually_mem_nhdsWithin.mono fun z hz => (chart_pt hf hz).2)
    set u : ℂ → ℂ := fun z => Complex.I * (localCoord f z - y * Complex.I) / s with hu
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    have k3 : ∀ z, spin s y (u z) = localCoord f z := fun z => by
      rw [hu, spin, mul_div_cancel₀ _ hs', ← mul_assoc, neg_mul, Complex.I_mul_I]; ring
    have k4 : Tendsto u (𝓝[H] 0) (𝓝 0) := by
      have k5 := ((k1.sub_const (y * Complex.I)).const_mul Complex.I).div_const (s : ℂ)
      rwa [sub_self, mul_zero, zero_div] at k5
    have k6 : ∀ᶠ z in 𝓝[H] (0 : ℂ), G (u z) = z := by
      filter_upwards [k4.eventually (isOpen_ball.mem_nhds m0), self_mem_nhdsWithin] with z hz hzH
      have hB := (chart_pt hf hzH).1
      have h7 := hre _ hB
      rw [← k3, spin_re] at h7
      have h8 : u z ∈ halfDisk 4 := ⟨pos_of_mul_pos_right h7 hs.le, hz⟩
      rw [h2 h8]
      show inv f (spin s y (u z)) = z
      rw [k3]
      exact chart_inj hf (inv_spec hf hB).1 hzH (inv_spec hf hB).2
    have k7 : Tendsto (fun z => G (u z)) (𝓝[H] 0) (𝓝 (G 0)) := (hcont.continuousAt (isOpen_ball.mem_nhds m0)).tendsto.comp k4
    exact tendsto_nhds_unique (k7.congr' k6) (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact ⟨G, h1, he.injOn_iff.1 a5, hzero, fun z hz => by rw [h2 hz]; exact hH hz, h3, h4, h5, fun z hz => h2 hz, hback⟩

theorem Flat.argument {G : ℂ → ℂ} (h : Flat f s y G) (hf : ChordChart f (pt '' B) (pt (y * Complex.I)) y') (hs : 0 < s)
    (hin : ∀ z ∈ halfDisk 4, spin s y z ∈ B) {A α : ℂ → ℝ} (hA : Lift H (localCoord f) A)
    (hA0 : Tendsto A (𝓝[H] 0) (𝓝 (-(π / 2)))) (hα : Lift (ball 0 4) G α) (hα0 : α 0 = 0) :
    ∀ z ∈ halfDisk 4, A (G z) + α z = -(π / 2) := by
  have hGc : ContinuousOn G (ball 0 4) := h.diff.continuousOn
  have hsub : halfDisk 4 ⊆ ball 0 4 := inter_subset_right
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 4 := mem_ball_self (by norm_num)
  have hc : ContinuousOn (fun z => A (G z) + α z) (halfDisk 4) :=
    (hA.1.comp (hGc.mono hsub) h.maps).add (hα.1.mono hsub)
  have hexp : ∀ z ∈ halfDisk 4, Complex.exp (((A (G z) + α z + π / 2 : ℝ) : ℂ) * Complex.I) = 1 := fun z hz => by
    have hH := h.maps hz
    have d1 := ((chart_diff hf).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hH)).hasDerivAt
    have d2 := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have d3 : HasDerivAt (localCoord f ∘ G) (-Complex.I * s) z := by
      refine (spin_deriv s y z).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_half4.mem_nhds hz] with u hu
      show localCoord f (G u) = _
      rw [h.eq u hu, (inv_spec hf (hin u hu)).2]
    have d4 := (d1.comp z d2).unique d3
    obtain ⟨n1, e1⟩ := hA.2 _ hH
    obtain ⟨n2, e2⟩ := hα.2 _ (hsub hz)
    have p1 := norm_pos_iff.2 n1
    have p2 := norm_pos_iff.2 n2
    have hn : ‖deriv (localCoord f) (G z)‖ * ‖deriv G z‖ = s := by
      rw [← norm_mul, d4, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have hcis : cis (A (G z)) * cis (α z) = -Complex.I := by
      have e3 : (s : ℂ) * (cis (A (G z)) * cis (α z)) = s * -Complex.I := by
        rw [mul_comm (s : ℂ) (-Complex.I), ← d4]
        conv_rhs => rw [e1, e2]
        rw [← hn]; push_cast; ring
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') e3
    have e4 : ((A (G z) + α z + π / 2 : ℝ) : ℂ) * Complex.I = (A (G z) : ℂ) * Complex.I + (α z : ℂ) * Complex.I + (π / 2 : ℂ) * Complex.I := by
      push_cast; ring
    have e5 : Complex.exp ((π / 2 : ℂ) * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
    rw [e4, Complex.exp_add, Complex.exp_add, e5]
    have e6 : Complex.exp ((A (G z) : ℂ) * Complex.I) * Complex.exp ((α z : ℂ) * Complex.I) = -Complex.I := hcis
    rw [e6, neg_mul, Complex.I_mul_I, neg_neg]
  have hpre : IsPreconnected (halfDisk 4) := ((convex_halfSpace_im_gt 0).inter (convex_ball 0 4)).isPreconnected
  have hconst : ∀ z ∈ halfDisk 4, ∀ w ∈ halfDisk 4, A (G z) + α z = A (G w) + α w := fun z hz w hw => by
    have k := N78_Member.const_of_exp_eq_one isOpen_half4 hpre
      (φ := fun z => ((A (G z) + α z + π / 2 : ℝ) : ℂ) * Complex.I)
      ((Complex.continuous_ofReal.comp_continuousOn (hc.add continuousOn_const)).mul continuousOn_const) hexp hz hw
    have k' := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero k)
    linarith
  intro z hz
  have hb := near_bot (x := 0) (by simp)
  have hnear : ∀ᶠ u in 𝓝[H] (0 : ℂ), u ∈ halfDisk 4 := half4_near m0 ▸ self_mem_nhdsWithin
  have t1 : Tendsto G (𝓝[H] 0) (𝓝[H] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hnear.mono h.maps⟩
    have := (hGc.continuousAt (isOpen_ball.mem_nhds m0)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rwa [h.zero] at this
  have t2 : Tendsto α (𝓝[H] 0) (𝓝 0) := by
    have := (hα.1.continuousAt (isOpen_ball.mem_nhds m0)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rwa [hα0] at this
  have t3 := (hA0.comp t1).add t2
  rw [add_zero] at t3
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hnear.mono fun u hu => hconst z hz u hu)) t3

end IGBlueprint.Lib.N79_1PosSta
