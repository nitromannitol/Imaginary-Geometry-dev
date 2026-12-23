import IGBlueprint.Geometry

/-! # Node 79.1: the inverse of the reference chart up to a level

The exterior chart `G` of the stub maps the strip of the cut into the disk, is `2πi`-periodic and injective
modulo `2πi`, covers a ring at the circle, and sends the left edge to the circle along a decreasing continuous
argument `α`. Then the logarithm `ψ` of `G`, extended to the left edge by `α`, has a continuous inverse on the
image of the closed collar `0 ≤ re ≤ x`; that image is closed, contains a neighbourhood of the real line in the
closed upper half plane, and is a neighbourhood there of every image of a point left of the level `x`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Inverse

open IGBlueprint

/-- A continuous real function on a preconnected set whose values differ by multiples of `2π` is constant. -/
theorem const_two_pi {S : Set ℂ} (hS : IsPreconnected S) {d : ℂ → ℝ} (hd : ContinuousOn d S)
    (hv : ∀ w ∈ S, ∃ k : ℤ, d w = k * (2 * π)) {w w' : ℂ} (hw : w ∈ S) (hw' : w' ∈ S) : d w = d w' := by
  have key : ∀ w ∈ S, ∀ w' ∈ S, ¬ d w < d w' := by
    intro w hw w' hw' hlt
    obtain ⟨k, hk⟩ := hv w hw
    obtain ⟨k', hk'⟩ := hv w' hw'
    have h2 : (0 : ℝ) < 2 * π := by positivity
    have hkk : k < k' := by
      rw [hk, hk'] at hlt
      exact_mod_cast lt_of_mul_lt_mul_right hlt h2.le
    have hge : d w + 2 * π ≤ d w' := by
      have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk
      rw [hk, hk']
      nlinarith
    have hmem : d w + π ∈ Icc (d w) (d w') := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨u, hu, hu'⟩ := hS.intermediate_value hw hw' hd hmem
    obtain ⟨j, hj⟩ := hv u hu
    have e : ((2 * (j - k) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      have : (j : ℝ) * (2 * π) = k * (2 * π) + π := by rw [← hj, ← hk]; exact hu'
      have h3 : (2 * ((j : ℝ) - k) - 1) * π = 0 := by linear_combination this
      have := (mul_eq_zero.1 h3).resolve_right Real.pi_ne_zero
      push_cast
      linarith
    have : 2 * (j - k) = 1 := by exact_mod_cast e
    omega
  exact le_antisymm (le_of_not_gt (key w' hw' w hw)) (le_of_not_gt (key w hw w' hw'))

/-- **The inverse of the reference chart on the collar.** -/
theorem strip_inverse {m x : ℝ} (hx : x ∈ Ioo 0 m) {S : Set ℂ} (hS : S = {w : ℂ | w.re ∈ Ioo 0 m})
    {G : ℂ → ℂ} {α : ℝ → ℝ} {a : ℂ → ℝ}
    (hd : DifferentiableOn ℂ G S) (h1 : ∀ w ∈ S, ‖G w‖ < 1)
    (hper : ∀ w ∈ S, G (w + (2 * π : ℝ) * I) = G w)
    (hinj : ∀ w ∈ S, ∀ w' ∈ S, G w = G w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I)
    (himg : ∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ S, G w = ζ)
    (hcpt : ∀ ε > 0, ∃ r < 1, ∀ w ∈ S, ε ≤ w.re → ‖G w‖ ≤ r)
    (hα : Continuous α) (hanti : StrictAnti α) (hαper : ∀ y, α (y + 2 * π) = α y - 2 * π)
    (ha : ContinuousOn a S) (harg : ∀ w ∈ S, ArgOf (a w) (G w))
    (hlim : ∀ y : ℝ, Tendsto a (𝓝[S] ((y : ℂ) * I)) (𝓝 (α y)))
    (hmod : ∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[S] ((y : ℂ) * I)) (𝓝 1)) :
    ∃ (N : Set ℂ) (Φ : ℂ → ℂ) (C δ : ℝ), IsClosed N ∧ ContinuousOn Φ N ∧ InjOn Φ N ∧ 0 < δ ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im < δ → z ∈ N) ∧
      (∀ z ∈ N, 0 ≤ z.im ∧ z.im ≤ C ∧ (Φ z).re ∈ Icc 0 x ∧ ((Φ z).re = 0 ↔ z.im = 0)) ∧
      (∀ z ∈ N, (Φ z).re < x → ∀ᶠ z' in 𝓝[{z : ℂ | 0 ≤ z.im}] z, z' ∈ N) ∧
      (∀ y : ℝ, (α y : ℂ) ∈ N ∧ Φ (α y) = y * I) ∧
      (∀ z ∈ N, 0 < z.im → Φ z ∈ S ∧ G (Φ z) = Complex.exp (I * z)) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hm : 0 < m := hx.1.trans hx.2
  have hSo : IsOpen S := hS ▸ isOpen_Ioo.preimage Complex.continuous_re
  have hSc : IsPreconnected S := by
    have : Convex ℝ S := hS ▸ (convex_Ioo 0 m).linear_preimage Complex.reLm
    exact this.isPreconnected
  have hmemS : ∀ w : ℂ, w ∈ S ↔ 0 < w.re ∧ w.re < m := fun w => by rw [hS]; rfl
  set ψ : ℂ → ℂ := fun w => (a w : ℂ) - I * (Real.log ‖G w‖ : ℂ) with hψ
  have hG0 : ∀ w ∈ S, 0 < ‖G w‖ := fun w hw => norm_pos_iff.2 (harg w hw).1
  have hψre : ∀ w, (ψ w).re = a w := fun w => by simp [hψ]
  have hψim : ∀ w, (ψ w).im = -Real.log ‖G w‖ := fun w => by simp [hψ]
  have hψpos : ∀ w ∈ S, 0 < (ψ w).im := fun w hw => by
    rw [hψim]
    exact neg_pos.2 (Real.log_neg (hG0 w hw) (h1 w hw))
  have hψexp : ∀ w ∈ S, Complex.exp (I * ψ w) = G w := by
    intro w hw
    have e : I * ψ w = (Real.log ‖G w‖ : ℂ) + (a w : ℂ) * I := by
      simp only [hψ]
      linear_combination (-(Real.log ‖G w‖ : ℂ)) * Complex.I_mul_I
    rw [e, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hG0 w hw)]
    exact (harg w hw).2.symm
  have hψc : ContinuousOn ψ S := by
    have hn : ContinuousOn (fun w => Real.log ‖G w‖) S :=
      (hd.continuousOn.norm).log fun w hw => (hG0 w hw).ne'
    exact (Complex.continuous_ofReal.comp_continuousOn ha).sub
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hn))
  have hψedge : ∀ y : ℝ, Tendsto ψ (𝓝[S] ((y : ℂ) * I)) (𝓝 (α y : ℂ)) := by
    intro y
    have h2 : Tendsto (fun w => Real.log ‖G w‖) (𝓝[S] ((y : ℂ) * I)) (𝓝 0) := by
      simpa using (hmod y).log one_ne_zero
    have := ((Complex.continuous_ofReal.tendsto _).comp (hlim y)).sub
      (((Complex.continuous_ofReal.tendsto _).comp h2).const_mul I)
    simpa [hψ, Function.comp_def] using this
  set φ : ℂ → ℂ := fun w => if w.re = 0 then (α w.im : ℂ) else ψ w with hφ
  set S0 : Set ℂ := {w : ℂ | w.re ∈ Ico 0 m} with hS0
  have hcases : ∀ w ∈ S0, w.re = 0 ∨ w ∈ S := fun w hw =>
    hw.1.eq_or_lt.imp Eq.symm fun h => (hmemS w).2 ⟨h, hw.2⟩
  have hφS : ∀ w ∈ S, φ w = ψ w := fun w hw => ite_eq_right ((hmemS w).1 hw).1.ne'
  have hφE : ∀ w : ℂ, w.re = 0 → φ w = α w.im := fun w hw => ite_eq_left hw
  have hedge : ∀ w : ℂ, w.re = 0 → (w.im : ℂ) * I = w := fun w hw =>
    Complex.ext (by simp [hw]) (by simp)
  have hφc : ContinuousOn φ S0 := by
    intro w hw
    rcases hcases w hw with h0 | hwS
    · have e : S0 = (S0 ∩ {u : ℂ | u.re = 0}) ∪ S := by
        ext u
        constructor
        · intro hu
          exact (hcases u hu).imp (fun h => ⟨hu, h⟩) id
        · rintro (hu | hu)
          · exact hu.1
          · exact ⟨((hmemS u).1 hu).1.le, ((hmemS u).1 hu).2⟩
      change Tendsto φ (𝓝[S0] w) (𝓝 (φ w))
      rw [hφE w h0]
      nth_rw 1 [e]
      rw [nhdsWithin_union, tendsto_sup]
      constructor
      · have hc : Tendsto (fun u : ℂ => (α u.im : ℂ)) (𝓝[S0 ∩ {u : ℂ | u.re = 0}] w) (𝓝 (α w.im : ℂ)) :=
          ((Complex.continuous_ofReal.comp (hα.comp Complex.continuous_im)).tendsto w).mono_left nhdsWithin_le_nhds
        exact hc.congr' (eventually_mem_nhdsWithin.mono fun u hu => (hφE u hu.2).symm)
      · have := hψedge w.im
        rw [hedge w h0] at this
        exact this.congr' (eventually_mem_nhdsWithin.mono fun u hu => (hφS u hu).symm)
    · have h : ContinuousAt φ w :=
        (hψc.continuousAt (hSo.mem_nhds hwS)).congr ((hSo.eventually_mem hwS).mono fun u hu => (hφS u hu).symm)
      exact h.continuousWithinAt
  -- periodicity
  have hshiftS : ∀ w ∈ S, w + (2 * π : ℝ) * I ∈ S := fun w hw => by
    rw [hmemS] at hw ⊢
    simpa using hw
  have hψk : ∀ w ∈ S, ∀ w' ∈ S, G w = G w' → ∃ k : ℤ, ψ w' = ψ w + k * (2 * π) := by
    intro w hw w' hw' he
    rw [← hψexp w hw, ← hψexp w' hw'] at he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he.symm
    refine ⟨n, ?_⟩
    have : I * ψ w' = I * (ψ w + n * (2 * π)) := by rw [hn]; ring
    exact mul_left_cancel₀ Complex.I_ne_zero this
  have hψper : ∀ w ∈ S, ψ (w + (2 * π : ℝ) * I) = ψ w - (2 * π : ℝ) := by
    set d : ℂ → ℂ := fun w => ψ (w + (2 * π : ℝ) * I) - ψ w with hdd
    have hdc : ContinuousOn d S := (hψc.comp (continuous_id.add continuous_const).continuousOn hshiftS).sub hψc
    have hdv : ∀ w ∈ S, ∃ k : ℤ, d w = k * (2 * π) := by
      intro w hw
      obtain ⟨k, hk⟩ := hψk w hw _ (hshiftS w hw) (hper w hw).symm
      exact ⟨k, by simp only [hdd, hk]; ring⟩
    have hre : ∀ w ∈ S, ∀ w' ∈ S, d w = d w' := by
      intro w hw w' hw'
      have h := const_two_pi hSc (Complex.continuous_re.comp_continuousOn hdc) (fun u hu => by
        obtain ⟨k, hk⟩ := hdv u hu
        exact ⟨k, by simp [hk]⟩) hw hw'
      obtain ⟨k, hk⟩ := hdv w hw
      obtain ⟨k', hk'⟩ := hdv w' hw'
      simp only [Function.comp_apply, hk, hk'] at h
      have h' : (k : ℝ) * (2 * π) = k' * (2 * π) := by simpa using h
      have : (k : ℝ) = k' := mul_right_cancel₀ h2π.ne' h'
      rw [hk, hk', show k = k' by exact_mod_cast this]
    intro w hw
    have h0 : (0 : ℝ) < m := hm
    have hne : (𝓝[S] (((0 : ℝ) : ℂ) * I)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, hS]
      change _ ∈ closure (Complex.re ⁻¹' Ioo 0 m)
      rw [Complex.closure_preimage_re, closure_Ioo h0.ne]
      simpa using h0.le
    have hshift : Tendsto (fun u => u + (2 * π : ℝ) * I) (𝓝[S] (((0 : ℝ) : ℂ) * I))
        (𝓝[S] (((2 * π : ℝ) : ℂ) * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hshiftS⟩
      have := (Continuous.tendsto (by fun_prop : Continuous fun u : ℂ => u + (2 * π : ℝ) * I)
        (((0 : ℝ) : ℂ) * I)).mono_left (nhdsWithin_le_nhds (s := S))
      simpa only [Complex.ofReal_zero, zero_mul, zero_add] using this
    have hl : Tendsto d (𝓝[S] (((0 : ℝ) : ℂ) * I)) (𝓝 ((α (2 * π) : ℂ) - α 0)) :=
      ((hψedge (2 * π)).comp hshift).sub (hψedge 0)
    have hc : Tendsto d (𝓝[S] (((0 : ℝ) : ℂ) * I)) (𝓝 (d w)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun u hu => hre w hw u hu)
    have e := tendsto_nhds_unique hc hl
    have hα0 : α (2 * π) = α 0 - 2 * π := by simpa using hαper 0
    rw [hα0] at e
    simp only [hdd, Complex.ofReal_sub] at e
    linear_combination e
  have hφper : ∀ w ∈ S0, φ (w + (2 * π : ℝ) * I) = φ w - (2 * π : ℝ) := by
    intro w hw
    rcases hcases w hw with h0 | hwS
    · rw [hφE w h0, hφE _ (by simpa using h0), show (w + (2 * π : ℝ) * I).im = w.im + 2 * π by simp, hαper]
      push_cast
      ring
    · rw [hφS w hwS, hφS _ (hshiftS w hwS), hψper w hwS]
  have hint : ∀ (w : ℂ), w ∈ S0 → ∀ j : ℤ, φ (w + (j * (2 * π) : ℝ) * I) = φ w - (j * (2 * π) : ℝ) := by
    intro w hw j
    have hmem : ∀ y : ℝ, (w.re : ℂ) + y * I ∈ S0 := fun y => by simpa [hS0] using hw
    set g : ℝ → ℂ := fun y => φ ((w.re : ℂ) + y * I) + y with hg
    have hgp : Function.Periodic g (2 * π) := by
      intro y
      have e : (w.re : ℂ) + ((y + 2 * π : ℝ) : ℂ) * I = ((w.re : ℂ) + y * I) + (2 * π : ℝ) * I := by
        push_cast
        ring
      simp only [hg]
      rw [e, hφper _ (hmem y)]
      push_cast
      ring
    have h := hgp.int_mul j w.im
    have e1 : (w.re : ℂ) + ((w.im + j * (2 * π) : ℝ) : ℂ) * I = w + (j * (2 * π) : ℝ) * I := by
      conv_rhs => rw [← Complex.re_add_im w]
      push_cast
      ring
    simp only [hg] at h
    rw [e1, Complex.re_add_im] at h
    push_cast at h ⊢
    linear_combination h
  -- injectivity
  have hφim : ∀ w ∈ S, 0 < (φ w).im := fun w hw => by rw [hφS w hw]; exact hψpos w hw
  have hφim0 : ∀ w : ℂ, w.re = 0 → (φ w).im = 0 := fun w hw => by rw [hφE w hw]; simp
  have hφinj : InjOn φ S0 := by
    intro w hw w' hw' he
    rcases hcases w hw with h0 | hwS <;> rcases hcases w' hw' with h0' | hwS'
    · rw [hφE w h0, hφE w' h0'] at he
      have := hanti.injective (Complex.ofReal_injective he)
      exact Complex.ext (h0.trans h0'.symm) this
    · exact absurd (hφim w' hwS') (by rw [← he, hφim0 w h0]; exact lt_irrefl 0)
    · exact absurd (hφim w hwS) (by rw [he, hφim0 w' h0']; exact lt_irrefl 0)
    · have hGe : G w = G w' := by
        rw [← hψexp w hwS, ← hψexp w' hwS', ← hφS w hwS, ← hφS w' hwS', he]
      obtain ⟨j, hj⟩ := hinj w hwS w' hwS' hGe
      have h := hint w hw j
      rw [← hj, ← he] at h
      have : (j : ℝ) * (2 * π) = 0 := by
        have h' : ((j * (2 * π) : ℝ) : ℂ) = 0 := by linear_combination h
        exact_mod_cast h'
      rw [hj, this]
      simp
  -- the neighbourhood of the real line
  have hsurj : Function.Surjective α := by
    intro t
    obtain ⟨k, hk⟩ := exists_nat_gt (|t - α 0| / (2 * π))
    have hk' : |t - α 0| < k * (2 * π) := (div_lt_iff₀ h2π).1 hk
    have hp : Function.Periodic (fun y => α y + y) (2 * π) := fun y => by
      simp only [hαper]
      ring
    have e1 := hp.int_mul (k : ℤ) 0
    have e2 := hp.int_mul (-(k : ℤ)) 0
    simp only [Int.cast_natCast, Int.cast_neg, zero_add, add_zero] at e1 e2
    have hab := abs_lt.1 hk'
    have : t ∈ α '' univ := by
      refine isPreconnected_univ.intermediate_value (mem_univ ((k : ℝ) * (2 * π))) (mem_univ (-(k : ℝ) * (2 * π)))
        hα.continuousOn ⟨?_, ?_⟩
      · linarith [hab.1]
      · linarith [hab.2]
    obtain ⟨y, -, hy⟩ := this
    exact ⟨y, hy⟩
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ z : ℂ, 0 ≤ z.im → z.im < δ → ∃ w ∈ S0, w.re < x ∧ φ w = z := by
    obtain ⟨r0, hr0, himg⟩ := himg
    obtain ⟨r, hr, hc⟩ := hcpt x hx.1
    set ρ := max (max r0 r) (1 / 2) with hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hρ1 : ρ < 1 := max_lt (max_lt hr0 hr) (by norm_num)
    refine ⟨-Real.log ρ, neg_pos.2 (Real.log_neg hρ0 hρ1), fun z hz hzd => ?_⟩
    rcases hz.eq_or_lt with h0 | hpos
    · obtain ⟨y, hy⟩ := hsurj z.re
      have hre : ((y : ℂ) * I).re = 0 := by simp
      refine ⟨(y : ℂ) * I, ⟨hre.symm.le, by rw [hre]; exact hm⟩, by rw [hre]; exact hx.1, ?_⟩
      rw [hφE _ hre]
      exact Complex.ext (by simpa using hy) (by simpa using h0)
    set ζ := Complex.exp (I * z) with hζ
    have hnζ : ‖ζ‖ = Real.exp (-z.im) := by rw [hζ, Complex.norm_exp]; simp
    have h2 : ρ < ‖ζ‖ := by
      rw [hnζ, ← Real.exp_log hρ0, Real.exp_lt_exp]
      linarith
    have h3 : ‖ζ‖ < 1 := by rw [hnζ, Real.exp_lt_one_iff]; linarith
    obtain ⟨w, hw, he⟩ := himg ζ (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) h2) h3
    have hwx : w.re < x := by
      by_contra h
      exact absurd (hc w hw (not_lt.1 h))
        (not_le.2 (he ▸ lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) h2))
    have hwS0 : w ∈ S0 := ⟨((hmemS w).1 hw).1.le, ((hmemS w).1 hw).2⟩
    have he' : Complex.exp (I * ψ w) = Complex.exp (I * z) := by rw [hψexp w hw, he]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he'
    have hz' : z = ψ w - n * (2 * π) := by
      have : I * z = I * (ψ w - n * (2 * π)) := by linear_combination -hn
      exact mul_left_cancel₀ Complex.I_ne_zero this
    refine ⟨w + ((n : ℤ) * (2 * π) : ℝ) * I, by simpa [hS0] using hwS0, by simpa using hwx, ?_⟩
    rw [hint w hwS0 n, hφS w hw, hz']
    push_cast
    ring
  -- bounds on the collar
  set K : Set ℂ := {w : ℂ | w.re ∈ Icc 0 x} with hK
  have hKS0 : K ⊆ S0 := fun w hw => ⟨hw.1, hw.2.trans_lt hx.2⟩
  have hKc : IsClosed K := isClosed_Icc.preimage Complex.continuous_re
  have hbox : ∀ M : ℝ, IsCompact (K ∩ {w : ℂ | |w.im| ≤ M}) := by
    intro M
    refine Metric.isCompact_of_isClosed_isBounded
      (hKc.inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := x + M)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add ?_ hw.2)
    exact abs_le.2 ⟨by linarith [hw.1.1, hx.1], hw.1.2⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ w ∈ K, ‖φ w - I * w‖ ≤ M := by
    have hcont : ContinuousOn (fun w => φ w - I * w) (K ∩ {w : ℂ | |w.im| ≤ 2 * π}) :=
      (hφc.mono (inter_subset_left.trans hKS0)).sub (continuousOn_const.mul continuousOn_id)
    obtain ⟨M, hM⟩ := (hbox (2 * π)).exists_bound_of_continuousOn hcont
    refine ⟨M, fun w hw => ?_⟩
    set j : ℤ := ⌊w.im / (2 * π)⌋ with hj
    set u : ℂ := w + ((-j : ℤ) * (2 * π) : ℝ) * I with hu
    have huim : u.im = w.im - j * (2 * π) := by simp [hu]; ring
    have h4 : (j : ℝ) * (2 * π) ≤ w.im := (le_div_iff₀ h2π).1 (Int.floor_le _)
    have h5 : w.im < ((j : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2π).1 (Int.lt_floor_add_one _)
    have huK : u ∈ K ∩ {w : ℂ | |w.im| ≤ 2 * π} := by
      refine ⟨by simpa [hu, hK] using hw, ?_⟩
      change |u.im| ≤ 2 * π
      rw [huim, abs_le]
      constructor <;> linarith
    have e : φ u - I * u = φ w - I * w := by
      rw [hu, hint w (hKS0 hw) (-j)]
      push_cast
      linear_combination ((j : ℂ) * (2 * π)) * Complex.I_mul_I
    rw [← e]
    exact hM u huK
  have hMim : ∀ w ∈ K, (φ w).im ≤ M + x ∧ |w.im| ≤ M + |(φ w).re| := by
    intro w hw
    have h := hM w hw
    have h6 := (Complex.abs_im_le_norm (φ w - I * w)).trans h
    have h7 := (Complex.abs_re_le_norm (φ w - I * w)).trans h
    have e1 : (φ w - I * w).im = (φ w).im - w.re := by simp
    have e2 : (φ w - I * w).re = (φ w).re + w.im := by simp
    rw [e1, abs_le] at h6
    rw [e2, abs_le] at h7
    refine ⟨by linarith [h6.2, hw.2], abs_le.2 ⟨?_, ?_⟩⟩
    · linarith [h7.1, le_abs_self (φ w).re]
    · linarith [h7.2, neg_abs_le (φ w).re]
  have hKinj : InjOn φ K := hφinj.mono hKS0
  set N := φ '' K with hN
  set Φ := Function.invFunOn φ K with hΦ
  have hΦφ : ∀ w ∈ K, Φ (φ w) = w := fun w hw => hKinj.leftInvOn_invFunOn hw
  have hnearbox : ∀ (z : ℂ) (w : ℂ), w ∈ K → φ w ∈ Metric.ball z 1 → w ∈ K ∩ {w : ℂ | |w.im| ≤ M + ‖z‖ + 1} := by
    intro z w hw h
    refine ⟨hw, (hMim w hw).2.trans ?_⟩
    have : ‖φ w‖ ≤ ‖z‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (φ w) z
      rw [Metric.mem_ball, dist_eq_norm] at h
      linarith
    linarith [(Complex.abs_re_le_norm (φ w)).trans this]
  have hNc : IsClosed N := by
    refine isClosed_of_closure_subset fun z hz => ?_
    set B := K ∩ {w : ℂ | |w.im| ≤ M + ‖z‖ + 1} with hB
    have hBc : IsClosed (φ '' B) := ((hbox _).image_of_continuousOn (hφc.mono (inter_subset_left.trans hKS0))).isClosed
    have hz1 : z ∈ closure (Metric.ball z 1 ∩ N) :=
      Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hz⟩
    have hsub : Metric.ball z 1 ∩ N ⊆ φ '' B := by
      rintro _ ⟨hb, w, hw, rfl⟩
      exact ⟨w, hnearbox z w hw hb, rfl⟩
    exact image_mono inter_subset_left (hBc.closure_subset (closure_mono hsub hz1))
  have hΦc : ContinuousOn Φ N := by
    rintro z ⟨w, hw, rfl⟩
    set z := φ w with hz
    set B := K ∩ {w : ℂ | |w.im| ≤ M + ‖z‖ + 1} with hB
    change Tendsto Φ (𝓝[N] z) (𝓝 (Φ z))
    refine (hbox (M + ‖z‖ + 1)).tendsto_nhds_of_unique_mapClusterPt ?_ fun c hc hcl => ?_
    · filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z one_pos)]
        with z' hz' hb
      obtain ⟨u, hu, rfl⟩ := hz'
      rw [hΦφ u hu]
      exact hnearbox z u hu hb
    · obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.1 hcl
      have hUN : ∀ᶠ z' in (U : Filter ℂ), z' ∈ N := hU eventually_mem_nhdsWithin
      have hUB : ∀ᶠ z' in (U : Filter ℂ), Φ z' ∈ K := by
        filter_upwards [hUN] with z' hz'
        exact Function.invFunOn_mem hz'
      have hφt : Tendsto (fun z' => φ (Φ z')) U (𝓝 (φ c)) :=
        (hφc c (hKS0 hc.1)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, hUB.mono fun _ h => hKS0 h⟩)
      have hid : Tendsto (fun z' => φ (Φ z')) U (𝓝 z) :=
        (tendsto_id'.2 (hU.trans nhdsWithin_le_nhds)).congr'
          (hUN.mono fun z' hz' => (Function.invFunOn_eq hz').symm)
      have : φ c = z := tendsto_nhds_unique hφt hid
      rw [hz, hΦφ w hw]
      exact hKinj hc.1 hw this
  have hΦmem : ∀ z ∈ N, Φ z ∈ K ∧ φ (Φ z) = z := fun z hz =>
    ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  have hre0 : ∀ z ∈ N, ((Φ z).re = 0 ↔ z.im = 0) := by
    intro z hz
    obtain ⟨hk, he⟩ := hΦmem z hz
    constructor
    · intro h
      rw [← he]
      exact hφim0 _ h
    · intro h
      refine (hcases _ (hKS0 hk)).resolve_right fun hw => ?_
      have := hφim _ hw
      rw [he, h] at this
      exact lt_irrefl 0 this
  have hmemN : ∀ z : ℂ, 0 ≤ z.im → z.im < δ → z ∈ N := by
    intro z hz hzd
    obtain ⟨w, hw, hwx, he⟩ := hnear z hz hzd
    exact ⟨w, ⟨hw.1, hwx.le⟩, he⟩
  refine ⟨N, Φ, M + x, δ, hNc, hΦc, ?_, hδ, hmemN, ?_, ?_, ?_, ?_⟩
  · intro z hz z' hz' h
    rw [← (hΦmem z hz).2, ← (hΦmem z' hz').2, h]
  · intro z hz
    obtain ⟨hk, he⟩ := hΦmem z hz
    refine ⟨?_, he ▸ (hMim _ hk).1, hk, hre0 z hz⟩
    rw [← he]
    rcases hcases _ (hKS0 hk) with h | h
    · exact (hφim0 _ h).symm.le
    · exact (hφim _ h).le
  · intro z hz hzx
    obtain ⟨hk, he⟩ := hΦmem z hz
    have hzim : 0 ≤ z.im := by
      rw [← he]
      rcases hcases _ (hKS0 hk) with h | h
      · exact (hφim0 _ h).symm.le
      · exact (hφim _ h).le
    rcases hzim.eq_or_lt with h0 | hpos
    · have hlt : ∀ᶠ z' in 𝓝[{z : ℂ | 0 ≤ z.im}] z, z'.im < δ :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage Complex.continuous_im).mem_nhds (by
          change z.im < δ
          rw [← h0]; exact hδ))
      filter_upwards [eventually_mem_nhdsWithin, hlt] with z' h1' h2'
      exact hmemN z' h1' h2'
    set w := Φ z with hw
    have hwS : w ∈ S := (hcases _ (hKS0 hk)).resolve_left fun h => hpos.ne' ((hre0 z hz).1 h)
    have hψw : ψ w = z := by rw [← hφS w hwS, he]
    have han : AnalyticAt ℂ G w := hd.analyticAt (hSo.mem_nhds hwS)
    have hopen : 𝓝 (G w) ≤ map G (𝓝 w) := by
      refine han.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hconst => ?_
      have hsmall : ∀ᶠ u in 𝓝 w, G u = G w ∧ u ∈ S ∧ u ∈ Metric.ball w 1 :=
        hconst.and ((hSo.eventually_mem hwS).and (Metric.ball_mem_nhds w one_pos))
      have hne : ∀ᶠ u in 𝓝[≠] w, (G u = G w ∧ u ∈ S ∧ u ∈ Metric.ball w 1) ∧ u ≠ w :=
        (hsmall.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
      obtain ⟨u, ⟨hGu, huS, hub⟩, hune⟩ := hne.exists
      obtain ⟨j, hj⟩ := hinj w hwS u huS hGu.symm
      refine hune ?_
      have hj0 : j = 0 := by
        by_contra h
        have h1j : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs h
        rw [Metric.mem_ball, dist_eq_norm, hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h2π] at hub
        nlinarith [Real.pi_gt_three]
      rw [hj, hj0]
      simp
    have hV : {u | u ∈ S ∧ u.re < x ∧ ψ u ∈ Metric.ball z 1} ∈ 𝓝 w := by
      have hwx : ∀ᶠ u in 𝓝 w, u.re < x := Complex.continuous_re.continuousAt.eventually_lt_const hzx
      have hψb : ∀ᶠ u in 𝓝 w, ψ u ∈ Metric.ball z 1 :=
        (hψc.continuousAt (hSo.mem_nhds hwS)).eventually_mem (hψw ▸ Metric.ball_mem_nhds _ one_pos)
      exact (hSo.eventually_mem hwS).and (hwx.and hψb)
    have himV := hopen (image_mem_map hV)
    have hexp : Tendsto (fun z' => Complex.exp (I * z')) (𝓝 z) (𝓝 (G w)) := by
      rw [← hψexp w hwS, hψw]
      exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto z
    have hev : ∀ᶠ z' in 𝓝 z, z' ∈ N := by
      filter_upwards [hexp.eventually_mem himV, Metric.ball_mem_nhds z one_pos] with z' hz' hb
      obtain ⟨u, ⟨huS, hux, hub⟩, hGu⟩ := hz'
      have he' : Complex.exp (I * ψ u) = Complex.exp (I * z') := by rw [hψexp u huS, hGu]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he'
      have hz'' : ψ u = z' + n * (2 * π) := by
        have : I * ψ u = I * (z' + n * (2 * π)) := by rw [hn]; ring
        exact mul_left_cancel₀ Complex.I_ne_zero this
      have hn0 : n = 0 := by
        by_contra h
        have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
        have h8 : dist (ψ u) z' < 2 := by
          have := dist_triangle (ψ u) z z'
          rw [Metric.mem_ball] at hub hb
          rw [dist_comm z z'] at this
          linarith
        rw [dist_eq_norm, hz'', add_sub_cancel_left, show (n : ℂ) * (2 * π) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h2π] at h8
        nlinarith [Real.pi_gt_three]
      refine ⟨u, ⟨((hmemS u).1 huS).1.le, hux.le⟩, ?_⟩
      rw [hφS u huS, hz'', hn0]
      simp
    exact mem_nhdsWithin_of_mem_nhds hev
  · intro y
    have hre : ((y : ℂ) * I).re = 0 := by simp
    have hyK : (y : ℂ) * I ∈ K := ⟨hre.symm.le, by rw [hre]; exact hx.1.le⟩
    have e : φ ((y : ℂ) * I) = α y := by rw [hφE _ hre]; simp
    exact ⟨⟨_, hyK, e⟩, e ▸ hΦφ _ hyK⟩
  · intro z hz hpos
    obtain ⟨hk, he⟩ := hΦmem z hz
    have hwS : Φ z ∈ S := (hcases _ (hKS0 hk)).resolve_left fun h => hpos.ne' ((hre0 z hz).1 h)
    exact ⟨hwS, by rw [← hψexp _ hwS, ← hφS _ hwS, he]⟩

#print axioms strip_inverse

end IGBlueprint.Lib.N79_1Inverse
