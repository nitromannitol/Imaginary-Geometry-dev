import IGBlueprint.Lib.N29_1Secants

/-! Two whole lines through the same two points, of which the second cannot return to the first
behind the first common point, have the same lifted secant angle between the two points. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open IGBlueprint.Lib.N29_1
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- Two lifts of the direction of one vector differ by a multiple of a full turn. -/
lemma argOf_lattice {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ n : ℤ, x - y = n * (2 * π) := by
  have h0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hx.1
  have h : cis x = cis y := mul_left_cancel₀ h0 (hx.2.symm.trans hy.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

lemma argOf_rot {x θ : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (x + θ) (cis θ * z) := by
  have hc : ‖cis θ‖ = 1 := by simp [cis, Complex.norm_exp_ofReal_mul_I]
  have hadd : cis (x + θ) = cis θ * cis x := by
    simp only [cis]
    push_cast
    rw [← Complex.exp_add]
    ring_nf
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) h.1, ?_⟩
  rw [norm_mul, hc, one_mul, hadd, mul_left_comm, ← h.2]

/-- A continuous function with values in the multiples of a full turn is constant on a connected
set. -/
lemma const_of_lattice {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f : X → ℝ} (hf : ContinuousOn f S) (h : ∀ x ∈ S, ∃ n : ℤ, f x = n * (2 * π))
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  by_contra hne
  wlog hlt : f x < f y generalizing x y
  · exact this hy hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨m, hm⟩ := h x hx
  obtain ⟨n, hn⟩ := h y hy
  have hmn : m < n := by
    rw [hm, hn] at hlt
    exact_mod_cast lt_of_mul_lt_mul_right hlt Real.two_pi_pos.le
  have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hmem : f x + π ∈ Icc (f x) (f y) := by
    refine ⟨by linarith [Real.pi_pos], ?_⟩
    rw [hm, hn]
    nlinarith [Real.pi_pos]
  obtain ⟨w, hw, e⟩ := hS.intermediate_value hx hy hf hmem
  obtain ⟨k, hk⟩ := h w hw
  have h2 : ((2 * (k - m) : ℤ) : ℝ) * π = 1 * π := by
    push_cast
    linarith [hk, hm, e]
  have h3 := mul_right_cancel₀ Real.pi_ne_zero h2
  have h4 : 2 * (k - m) = 1 := by exact_mod_cast h3
  omega

/-- Two common points of two lines: if the second line cannot return to the first after the first
common point unless it has passed it too, the lifted secant angles between the points agree. -/
theorem twin_secants {a c : ℝ → ℂ} (ha : ProperLine a) (hc : ProperLine c) {σ₁ σ₂ τ₁ τ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hτ : τ₁ < τ₂) (h₁ : a σ₁ = c τ₁) (h₂ : a σ₂ = c τ₂)
    (hord : ∀ t u, a t = c u → σ₁ < t → τ₁ < u) :
    logSecants univ a σ₁ σ₂ = logSecants univ c τ₁ τ₂ := by
  obtain ⟨⟨hAc, hAa⟩, hAp⟩ := logSecants_spec ha
  obtain ⟨⟨hCc, hCa⟩, hCp⟩ := logSecants_spec hc
  set A := logSecants univ a with hA
  set C := logSecants univ c with hC
  set B : ℝ × ℝ → ℂ := fun p => a (max p.2 σ₂) - c (min p.1 τ₁) with hB
  have hBc : Continuous B := (ha.cont.comp (continuous_snd.max continuous_const)).sub
    (hc.cont.comp (continuous_fst.min continuous_const))
  have hne : ∀ p, B p ≠ 0 := by
    intro p h
    have e : a (max p.2 σ₂) = c (min p.1 τ₁) := sub_eq_zero.1 h
    exact absurd (hord _ _ e (hσ.trans_le (le_max_right _ _))) (not_lt.2 (min_le_right _ _))
  haveI : ContractibleSpace (univ : Set (ℝ × ℝ)) :=
    convex_univ.contractibleSpace ⟨0, mem_univ _⟩
  obtain ⟨L, hL, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := (univ : Set (ℝ × ℝ))) (show SimplyConnectedSpace (univ : Set (ℝ × ℝ)) from inferInstance)
    isOpen_univ hBc.continuousOn (by
      rintro ⟨p, -, h⟩
      exact hne p h)
  have hLc : Continuous fun p => (L p).im :=
    Complex.continuous_im.comp (continuousOn_univ.1 hL)
  have hLa : ∀ p, ArgOf (L p).im (B p) := by
    intro p
    have e : Complex.exp (L p) = B p := hLexp (mem_univ p)
    refine ⟨hne p, ?_⟩
    rw [← e, Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  -- far to the left in the first variable the secant points to the right
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ≥ σ₂, M < (a t).re := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 (ha.hi.eventually (eventually_ge_atTop (0 : ℝ)))
    obtain ⟨v, -, hv⟩ := (isCompact_Icc (a := σ₂) (b := max T σ₂)).exists_isMinOn
      (nonempty_Icc.2 (le_max_right _ _))
      (Complex.continuous_re.comp ha.cont).continuousOn
    refine ⟨min (a v).re 0 - 1, fun t ht => ?_⟩
    rcases le_or_gt t (max T σ₂) with h | h
    · have : (a v).re ≤ (a t).re := hv ⟨ht, h⟩
      linarith [min_le_left (a v).re 0]
    · have : 0 ≤ (a t).re := hT t ((le_max_left _ _).trans h.le)
      linarith [min_le_right (a v).re 0]
  obtain ⟨u₀, hu₀, hu₀τ⟩ : ∃ u₀, (∀ u ≤ u₀, (c u).re < M) ∧ u₀ ≤ τ₁ := by
    obtain ⟨m, hm⟩ := eventually_atBot.1 (hc.lo.eventually (eventually_lt_atBot M))
    exact ⟨min m τ₁, fun u hu => hm u (hu.trans (min_le_left _ _)), min_le_right _ _⟩
  have hpos : ∀ p : ℝ × ℝ, p.1 ≤ u₀ → 0 < (B p).re := by
    intro p hp
    have h1 : (c (min p.1 τ₁)).re < M := by
      rw [min_eq_left (hp.trans hu₀τ)]
      exact hu₀ _ hp
    have h2 := hM (max p.2 σ₂) (le_max_right _ _)
    simp only [hB, Complex.sub_re]
    linarith
  set R : Set (ℝ × ℝ) := Iic u₀ ×ˢ univ with hR
  have hRc : IsPreconnected R := isPreconnected_Iic.prod isPreconnected_univ
  have hargB : ContinuousOn (fun p => (B p).arg) R :=
    Complex.continuousOn_arg.comp hBc.continuousOn fun p hp => Or.inl (hpos p hp.1)
  have hargOf : ∀ z : ℂ, z ≠ 0 → ArgOf z.arg z := fun z hz =>
    ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  have hκc : ∀ p ∈ R, (L p).im - (B p).arg = (L (u₀, σ₂)).im - (B (u₀, σ₂)).arg := by
    intro p hp
    refine const_of_lattice (f := fun p => (L p).im - (B p).arg) hRc
      (hLc.continuousOn.sub hargB) (fun q _ => argOf_lattice (hLa q) (hargOf _ (hne q))) hp
      ⟨le_refl u₀, mem_univ _⟩
  set κ := (L (u₀, σ₂)).im - (B (u₀, σ₂)).arg with hκ
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℤ, κ = n * (2 * π) :=
    argOf_lattice (hLa (u₀, σ₂)) (hargOf _ (hne _))
  set Ψ : ℝ × ℝ → ℝ := fun p => (L p).im - κ with hΨ
  have hΨc : Continuous Ψ := hLc.sub continuous_const
  have hΨa : ∀ p, ArgOf (Ψ p) (B p) := by
    intro p
    have h := argOf_rot (θ := -κ) (hLa p)
    have h1 : cis (-κ) = 1 := by
      have : ((-κ : ℝ) : ℂ) * Complex.I = ((-n₀ : ℤ) : ℂ) * (2 * π * Complex.I) := by
        rw [hn₀]
        push_cast
        ring
      rw [cis, this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, one_mul, ← sub_eq_add_neg] at h
    exact h
  have hΨp : ∀ p : ℝ × ℝ, p.1 ≤ u₀ → Ψ p = (B p).arg := by
    intro p hp
    have := hκc p ⟨hp, mem_univ _⟩
    simp only [hΨ]
    linarith
  -- values of `B` in the two quadrants used below
  have hBσ : ∀ t ≥ σ₂, ∀ u ≤ τ₁, B (u, t) = a t - c u := by
    intro t ht u hu
    simp only [hB, max_eq_left ht, min_eq_left hu]
  have hmem : ∀ s t : ℝ, s < t → (s, t) ∈ secantDomain univ := fun s t h =>
    ⟨mem_univ _, mem_univ _, h⟩
  -- a far target
  obtain ⟨T, hTσ, hTa, hTc⟩ : ∃ T, σ₂ ≤ T ∧ (∀ s ≤ σ₁, (a s).re < (a T).re) ∧
      (∀ u ≤ τ₁, (c u).re < (a T).re) := by
    have bound : ∀ (f : ℝ → ℂ), ProperLine f → ∀ x : ℝ, ∃ N : ℝ, ∀ s ≤ x, (f s).re < N := by
      intro f hf x
      obtain ⟨m, hm⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot (0 : ℝ)))
      obtain ⟨v, -, hv⟩ := (isCompact_Icc (a := min m x) (b := x)).exists_isMaxOn
        (nonempty_Icc.2 (min_le_right _ _)) (Complex.continuous_re.comp hf.cont).continuousOn
      refine ⟨max (f v).re 0 + 1, fun s hs => ?_⟩
      rcases le_or_gt (min m x) s with h | h
      · have : (f s).re ≤ (f v).re := hv ⟨h, hs⟩
        linarith [le_max_left (f v).re 0]
      · have : (f s).re < 0 := hm s (h.le.trans (min_le_left _ _))
        linarith [le_max_right (f v).re 0]
    obtain ⟨N₁, h₁'⟩ := bound a ha σ₁
    obtain ⟨N₂, h₂'⟩ := bound c hc τ₁
    obtain ⟨T, hT1, hT2⟩ := ((eventually_ge_atTop σ₂).and
      (ha.hi.eventually (eventually_ge_atTop (max N₁ N₂)))).exists
    exact ⟨T, hT1, fun s hs => (h₁' s hs).trans_le ((le_max_left _ _).trans hT2),
      fun u hu => (h₂' u hu).trans_le ((le_max_right _ _).trans hT2)⟩
  have hσT : σ₁ < T := hσ.trans_le hTσ
  -- the first secant angle at the far target is the principal one
  have hAT : A σ₁ T = (a T - a σ₁).arg := by
    have hsT : ∀ s ∈ Iic σ₁, s < T := fun s hs => lt_of_le_of_lt hs hσT
    have hp : ∀ s ∈ Iic σ₁, 0 < (a T - a s).re := fun s hs => by
      rw [Complex.sub_re]
      exact sub_pos.2 (hTa s hs)
    have hnz : ∀ s ∈ Iic σ₁, a T - a s ≠ 0 := by
      intro s hs h
      have := hp s hs
      rw [h] at this
      exact lt_irrefl _ this
    have hcont : ContinuousOn (fun s => A s T - (a T - a s).arg) (Iic σ₁) := by
      refine ContinuousOn.sub ?_ ?_
      · exact hAc.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => hmem s T (hsT s hs)
      · exact Complex.continuousOn_arg.comp (continuous_const.sub ha.cont).continuousOn
          fun s hs => Or.inl (hp s hs)
    obtain ⟨s, hs1, hs2⟩ := ((hAp T).and (eventually_le_atBot σ₁)).exists
    have hlat : ∀ s ∈ Iic σ₁, ∃ n : ℤ, A s T - (a T - a s).arg = n * (2 * π) := fun s hs =>
      argOf_lattice (hAa (s, T) (hmem s T (hsT s hs))) (hargOf _ (hnz s hs))
    have h := const_of_lattice isPreconnected_Iic hcont hlat (x := s) (y := σ₁) hs2 self_mem_Iic
    rw [hs1, sub_self] at h
    exact sub_eq_zero.1 h.symm
  have hΨT : Ψ (τ₁, T) = (a T - c τ₁).arg := by
    have hp : ∀ u ∈ Iic τ₁, 0 < (a T - c u).re := fun u hu => by
      rw [Complex.sub_re]
      exact sub_pos.2 (hTc u hu)
    have hcont : ContinuousOn (fun u => Ψ (u, T) - (a T - c u).arg) (Iic τ₁) := by
      refine (hΨc.comp (continuous_id.prodMk continuous_const)).continuousOn.sub ?_
      exact Complex.continuousOn_arg.comp (continuous_const.sub hc.cont).continuousOn
        fun u hu => Or.inl (hp u hu)
    have hlat : ∀ u ∈ Iic τ₁, ∃ n : ℤ, Ψ (u, T) - (a T - c u).arg = n * (2 * π) := by
      intro u hu
      have h1 := hΨa (u, T)
      rw [hBσ T hTσ u hu] at h1
      exact argOf_lattice h1 (hargOf _ h1.1)
    have h := const_of_lattice isPreconnected_Iic hcont hlat (x := u₀) (y := τ₁) hu₀τ self_mem_Iic
    rw [hΨp (u₀, T) (le_refl u₀), hBσ T hTσ u₀ hu₀τ, sub_self] at h
    exact sub_eq_zero.1 h.symm
  -- move the target back to the second common point
  have hfirst : A σ₁ σ₂ = Ψ (τ₁, σ₂) := by
    have hsub : ∀ t ∈ Ici σ₂, σ₁ < t := fun t ht => hσ.trans_le ht
    have hcont : ContinuousOn (fun t => A σ₁ t - Ψ (τ₁, t)) (Ici σ₂) := by
      refine ContinuousOn.sub ?_ (hΨc.comp (continuous_const.prodMk continuous_id)).continuousOn
      exact hAc.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => hmem σ₁ t (hsub t ht)
    have hlat : ∀ t ∈ Ici σ₂, ∃ n : ℤ, A σ₁ t - Ψ (τ₁, t) = n * (2 * π) := by
      intro t ht
      have h1 := hΨa (τ₁, t)
      rw [hBσ t ht τ₁ le_rfl, ← h₁] at h1
      exact argOf_lattice (hAa (σ₁, t) (hmem σ₁ t (hsub t ht))) h1
    have h := const_of_lattice isPreconnected_Ici hcont hlat (x := σ₂) (y := T) self_mem_Ici hTσ
    rw [hAT, hΨT, ← h₁, sub_self] at h
    exact sub_eq_zero.1 h
  -- the second secant angle with the same target
  have hsecond : C τ₁ τ₂ = Ψ (τ₁, σ₂) := by
    have hut : ∀ u ∈ Iic τ₁, u < τ₂ := fun u hu => lt_of_le_of_lt hu hτ
    have hcont : ContinuousOn (fun u => C u τ₂ - Ψ (u, σ₂)) (Iic τ₁) := by
      refine ContinuousOn.sub ?_ (hΨc.comp (continuous_id.prodMk continuous_const)).continuousOn
      exact hCc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu => hmem u τ₂ (hut u hu)
    have hlat : ∀ u ∈ Iic τ₁, ∃ n : ℤ, C u τ₂ - Ψ (u, σ₂) = n * (2 * π) := by
      intro u hu
      have h1 := hΨa (u, σ₂)
      rw [hBσ σ₂ le_rfl u hu, h₂] at h1
      exact argOf_lattice (hCa (u, τ₂) (hmem u τ₂ (hut u hu))) h1
    obtain ⟨u, hu1, hu2⟩ := ((hCp τ₂).and (eventually_le_atBot u₀)).exists
    have h := const_of_lattice isPreconnected_Iic hcont hlat (x := u) (y := τ₁)
      (hu2.trans hu₀τ) self_mem_Iic
    rw [hu1, hΨp (u, σ₂) hu2, hBσ σ₂ le_rfl u (hu2.trans hu₀τ), h₂, sub_self] at h
    exact sub_eq_zero.1 h.symm
  rw [hfirst, hsecond]

end IGBlueprint.Lib.N34_4
