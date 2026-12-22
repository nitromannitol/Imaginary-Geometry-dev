import IGBlueprint.Lib.N29_1Secants

/-!
# Node 27.1: the normalized secants of a live log path

For a simple log path `v` on an open interval `I` which is unbounded below, with `Re v → -∞`, the
secants `logSecants I v` are a continuous lift, and agree with the principal argument for early
first times (`secants_spec`). They can be read along any path which avoids the past and starts far
to the right (`secant_read`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1

/-- A simple log path on the live times. -/
structure LogArc (I : Set ℝ) (v : ℝ → ℂ) : Prop where
  op : IsOpen I
  low : ∀ t ∈ I, Iic t ⊆ I
  cont : ContinuousOn v I
  inj : InjOn v I
  far : Tendsto (Complex.re ∘ v) atBot atBot

variable {I : Set ℝ} {v : ℝ → ℂ}

theorem argOf_im {L w : ℂ} (h : Complex.exp L = w) : ArgOf L.im w := by
  rw [← h]; exact argOf_exp_im L

theorem argOf_arg {w : ℂ} (hw : w ≠ 0) : ArgOf w.arg w := by
  have h := argOf_im (Complex.exp_log hw)
  rwa [Complex.log_im] at h

/-- Two arguments of one number differ by whole turns. -/
theorem argOf_diff {x y : ℝ} {w : ℂ} (hx : ArgOf x w) (hy : ArgOf y w) :
    ∃ n : ℤ, x - y = n * fullTurn := by
  have h1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
  have h2 : cis x = cis y := mul_left_cancel₀ h1 (hx.2.symm.trans hy.2)
  unfold cis at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp [Complex.mul_im] at this
  unfold fullTurn; linarith

/-- Two continuous lifts on a connected set which agree somewhere agree. -/
theorem lift_unique {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {a b : X → ℝ} {w : X → ℂ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (ea : ∀ x ∈ S, ArgOf (a x) (w x)) (eb : ∀ x ∈ S, ArgOf (b x) (w x)) {x₀ : X} (h₀ : x₀ ∈ S)
    (h : a x₀ = b x₀) : ∀ x ∈ S, a x = b x := by
  intro x hx
  have := connected_turn_constant hS (ha.sub hb) (fun y hy => argOf_diff (ea y hy) (eb y hy)) hx h₀
  change a x - b x = a x₀ - b x₀ at this
  linarith

/-- A lift of a continuous nonvanishing function on an open convex set of the plane. -/
theorem exists_lift {D : Set (ℝ × ℝ)} (ho : IsOpen D) (hc : Convex ℝ D) (hne : D.Nonempty)
    {B : ℝ × ℝ → ℂ} (hB : ContinuousOn B D) (h0 : ∀ p ∈ D, B p ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, ContinuousOn L D ∧ ∀ p ∈ D, Complex.exp (L p) = B p := by
  have : ContractibleSpace D := hc.contractibleSpace hne
  obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := D) (show SimplyConnectedSpace D from inferInstance) ho hB (by
      rintro ⟨p, hp, h⟩; exact h0 p hp h)
  exact ⟨L, hL, fun p hp => he hp⟩

namespace LogArc

variable (h : LogArc I v)
include h

theorem dom_open : IsOpen (secantDomain I) := by
  have : secantDomain I = {p : ℝ × ℝ | p.1 < p.2} ∩ Prod.snd ⁻¹' I := by
    ext p
    exact ⟨fun hp => ⟨hp.2.2, hp.2.1⟩, fun hp => ⟨h.low _ hp.2 (le_of_lt hp.1 : p.1 ≤ p.2), hp.2, hp.1⟩⟩
  rw [this]
  exact (isOpen_lt continuous_fst continuous_snd).inter (h.op.preimage continuous_snd)

theorem ordConnected : I.OrdConnected :=
  ⟨fun _ _ y hy _ hz => h.low y hy hz.2⟩

theorem dom_convex : Convex ℝ (secantDomain I) := by
  intro x hx y hy a b ha hb hab
  have hI : Convex ℝ I := h.ordConnected.convex
  refine ⟨hI hx.1 hy.1 ha hb hab, hI hx.2.1 hy.2.1 ha hb hab, ?_⟩
  change a * x.1 + b * y.1 < a * x.2 + b * y.2
  have h1 := hx.2.2
  have h2 := hy.2.2
  rcases eq_or_lt_of_le ha with h | h
  · have hb' : b = 1 := by linarith
    subst hb'; rw [← h]; linarith
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 h) (mul_le_mul_of_nonneg_left h2.le hb)

theorem sub_cont : ContinuousOn (fun p : ℝ × ℝ => v p.2 - v p.1) (secantDomain I) :=
  (h.cont.comp continuousOn_snd fun _ hp => hp.2.1).sub
    (h.cont.comp continuousOn_fst fun _ hp => hp.1)

theorem sub_ne (p : ℝ × ℝ) (hp : p ∈ secantDomain I) : v p.2 - v p.1 ≠ 0 :=
  sub_ne_zero.2 fun he => hp.2.2.ne (h.inj hp.1 hp.2.1 he.symm)

/-- Early points lie to the left of a compact set of times. -/
theorem early {s t : ℝ} (ht : t ∈ I) (hst : s ≤ t) :
    ∃ m : ℝ, ∀ p < m, ∀ u ∈ Icc s t, p < u ∧ (v p).re < (v u).re := by
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst)
    (Complex.continuous_re.comp_continuousOn (h.cont.mono fun u hu => h.low t ht hu.2))
  obtain ⟨m, hm⟩ := eventually_atBot.1 (h.far.eventually (eventually_lt_atBot (v u₀).re))
  refine ⟨min m s, fun p hp u hu => ⟨(hp.trans_le (min_le_right _ _)).trans_le hu.1, ?_⟩⟩
  exact (hm p (hp.trans_le (min_le_left _ _)).le).trans_le (hmin hu)

/-- **The normalized secants exist.** -/
theorem spec : liftedSecants I v (logSecants I v) ∧
    ∀ t ∈ I, ∀ᶠ s in atBot, logSecants I v s t = (v t - v s).arg := by
  refine Classical.epsilon_spec (p := fun a => liftedSecants I v a ∧
    ∀ t ∈ I, ∀ᶠ s in atBot, a s t = (v t - v s).arg) ?_
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨fun _ _ => 0, ⟨by rw [show secantDomain (∅ : Set ℝ) = ∅ from
      eq_empty_of_forall_notMem fun p hp => hp.1]; exact continuousOn_empty _,
      fun p hp => absurd hp.1 (notMem_empty _)⟩, fun t ht => absurd ht (notMem_empty _)⟩
  obtain ⟨m₀, hm₀⟩ := h.early ht₀ le_rfl
  have hp₀ : (m₀ - 1, t₀) ∈ secantDomain I := by
    have := (hm₀ (m₀ - 1) (by linarith) t₀ ⟨le_rfl, le_rfl⟩).1
    exact ⟨h.low t₀ ht₀ this.le, ht₀, this⟩
  obtain ⟨L, hL, he⟩ := exists_lift h.dom_open h.dom_convex ⟨_, hp₀⟩ h.sub_cont h.sub_ne
  -- on early rectangles the lift differs from the principal argument by one constant
  have key : ∀ t ∈ I, ∃ m : ℝ, ∀ s < m, (L (s, t)).im - (v t - v s).arg =
      (L (s, t₀)).im - (v t₀ - v s).arg := by
    intro t ht
    have hmax : max t t₀ ∈ I := by rcases max_choice t t₀ with h' | h' <;> rw [h'] <;> assumption
    obtain ⟨m, hm⟩ := h.early hmax (min_le_max : min t t₀ ≤ max t t₀)
    refine ⟨m, fun s hs => ?_⟩
    have hsub : ∀ u ∈ Icc (min t t₀) (max t t₀), (s, u) ∈ secantDomain I := fun u hu =>
      ⟨h.low _ hmax ((hm s hs u hu).1.le.trans hu.2), h.low _ hmax hu.2, (hm s hs u hu).1⟩
    have hpos : ∀ u ∈ Icc (min t t₀) (max t t₀), v u - v s ∈ Complex.slitPlane := fun u hu =>
      Complex.mem_slitPlane_iff.2 (Or.inl (by
        rw [Complex.sub_re]; exact sub_pos.2 (hm s hs u hu).2))
    have hc := connected_turn_constant (U := Icc (min t t₀) (max t t₀)) isPreconnected_Icc
      (d := fun u => (L (s, u)).im - (v u - v s).arg) (by
        refine ContinuousOn.sub ?_ ?_
        · exact Complex.continuous_im.comp_continuousOn
            (hL.comp (by fun_prop) fun u hu => hsub u hu)
        · refine Complex.continuousOn_arg.comp ?_ hpos
          exact ContinuousOn.sub (h.cont.mono fun u hu => h.low _ hmax hu.2) continuousOn_const)
      (fun u hu => argOf_diff (argOf_im (he _ (hsub u hu)))
        (argOf_arg (h.sub_ne _ (hsub u hu))))
      (x := t) (y := t₀) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    exact hc
  -- the constant does not depend on the early time
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ s < m₀, (L (s, t₀)).im - (v t₀ - v s).arg = n * fullTurn := by
    have hin : ∀ s < m₀, (s, t₀) ∈ secantDomain I := fun s hs => by
      have := (hm₀ s hs t₀ ⟨le_rfl, le_rfl⟩).1
      exact ⟨h.low t₀ ht₀ this.le, ht₀, this⟩
    have hint : ∀ s < m₀, ∃ j : ℤ, (L (s, t₀)).im - (v t₀ - v s).arg = j * fullTurn :=
      fun s hs => argOf_diff (argOf_im (he _ (hin s hs))) (argOf_arg (h.sub_ne _ (hin s hs)))
    obtain ⟨n, hn⟩ := hint (m₀ - 1) (by linarith)
    refine ⟨n, fun s hs => ?_⟩
    rw [← hn]
    refine connected_turn_constant (U := Iio m₀) isPreconnected_Iio
      (d := fun u => (L (u, t₀)).im - (v t₀ - v u).arg) ?_ hint hs (by
        show m₀ - 1 < m₀; linarith)
    refine ContinuousOn.sub (Complex.continuous_im.comp_continuousOn
      (hL.comp (by fun_prop) fun u hu => hin u hu)) (Complex.continuousOn_arg.comp
        (continuousOn_const.sub (h.cont.mono fun u hu => (hin u hu).1)) fun u hu => ?_)
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by
      rw [Complex.sub_re]; exact sub_pos.2 (hm₀ u hu t₀ ⟨le_rfl, le_rfl⟩).2))
  refine ⟨fun s t => (L (s, t)).im - n * fullTurn, ⟨?_, fun p hp => ?_⟩, fun t ht => ?_⟩
  · exact (Complex.continuous_im.comp_continuousOn hL).sub continuousOn_const
  · have h1 := (argOf_add_int_mul (x := (L p).im) (z := v p.2 - v p.1) (-n)).2 (argOf_im (he p hp))
    have e : (L (p.1, p.2)).im - n * fullTurn = (L p).im + ((-n : ℤ) : ℝ) * fullTurn := by
      push_cast; ring
    show ArgOf ((L (p.1, p.2)).im - n * fullTurn) _
    rw [e]; exact h1
  · obtain ⟨m, hm⟩ := key t ht
    filter_upwards [eventually_lt_atBot m, eventually_lt_atBot m₀] with s hs hs'
    have := hm s hs
    rw [hn s hs'] at this
    show (L (s, t)).im - n * fullTurn = _
    linarith

/-- **Reading a secant along a path.** Let `c` run from a point to the right of the past up to
time `u₁` to `v u₂`, off this past. The secant from `u₁` to `u₂` is the continuous lift of the
secants from `v u₁` to `c`, started at the principal argument. -/
theorem read {u₁ u₂ : ℝ} (h2 : u₂ ∈ I) (h12 : u₁ < u₂) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (h1 : c 1 = v u₂) (hoff : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u ≤ u₁, c r ≠ v u)
    (h0 : ∀ u ≤ u₁, (v u).re < (c 0).re) {α : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 1))
    (hl : ∀ r ∈ Icc (0 : ℝ) 1, ArgOf (α r) (c r - v u₁)) (hα0 : α 0 = (c 0 - v u₁).arg) :
    logSecants I v u₁ u₂ = α 1 := by
  obtain ⟨⟨hsc, hsa⟩, hsn⟩ := h.spec
  have hI1 : u₁ ∈ I := h.low u₂ h2 h12.le
  -- a lift on the rectangle, after extending `c` and `v` by constants
  let c' : ℝ → ℂ := fun r => c (max 0 (min r 1))
  let v' : ℝ → ℂ := fun u => v (min u u₁)
  have hcl : ∀ r : ℝ, max 0 (min r 1) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc' : Continuous c' := hc.comp_continuous (by fun_prop) hcl
  have hv' : Continuous v' := h.cont.comp_continuous (by fun_prop) fun u =>
    h.low u₁ hI1 (min_le_right u u₁ : min u u₁ ≤ u₁)
  have hBc : Continuous fun p : ℝ × ℝ => c' p.2 - v' p.1 := by fun_prop
  have hB0 : ∀ p : ℝ × ℝ, c' p.2 - v' p.1 ≠ 0 := fun p =>
    sub_ne_zero.2 (hoff _ (hcl _) _ (min_le_right _ _))
  obtain ⟨L, hL, he⟩ := exists_lift isOpen_univ convex_univ ⟨(0, 0), mem_univ _⟩
    hBc.continuousOn fun p _ => hB0 p
  have hLc : Continuous L := continuousOn_univ.1 hL
  have hc0 : c' 0 = c 0 := by show c _ = c 0; norm_num
  have hc1 : c' 1 = c 1 := by show c _ = c 1; norm_num
  have hcr : ∀ r ∈ Icc (0 : ℝ) 1, c' r = c r := fun r hr => by
    show c _ = c r
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hvu : ∀ u ≤ u₁, v' u = v u := fun u hu => by show v _ = v u; rw [min_eq_left hu]
  -- an early time to the left of the whole path
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (Complex.continuous_re.comp_continuousOn hc)
  obtain ⟨m, hm⟩ := ((h.far.eventually (eventually_lt_atBot (c r₀).re)).and
    ((eventually_le_atBot u₁).and (hsn u₂ h2))).exists
  obtain ⟨hm1, hm2, hm3⟩ := hm
  have hright : ∀ r ∈ Icc (0 : ℝ) 1, (v m).re < (c r).re := fun r hr => lt_of_lt_of_le hm1 (hmin hr)
  have hslit : ∀ {w : ℂ}, 0 < w.re → w ∈ Complex.slitPlane := fun hw =>
    Complex.mem_slitPlane_iff.2 (Or.inl hw)
  -- along the first side and along the bottom the lift is principal up to the same constant
  have s1 := connected_turn_constant (U := Icc (0 : ℝ) 1) isPreconnected_Icc
    (d := fun r => (L (m, r)).im - (c' r - v' m).arg) (by
      refine ContinuousOn.sub (by fun_prop) (Complex.continuousOn_arg.comp (by fun_prop) ?_)
      intro r hr
      refine hslit ?_
      show 0 < (c' r - v' m).re
      rw [hcr r hr, hvu m hm2, Complex.sub_re]
      exact sub_pos.2 (hright r hr))
    (fun r _ => argOf_diff (argOf_im (he (m, r) (mem_univ _))) (argOf_arg (hB0 (m, r))))
    (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have s2 := connected_turn_constant (U := Iic u₁) isPreconnected_Iic
    (d := fun u => (L (u, 0)).im - (c' 0 - v' u).arg) (by
      refine ContinuousOn.sub (by fun_prop) (Complex.continuousOn_arg.comp (by fun_prop) ?_)
      intro u hu
      refine hslit ?_
      show 0 < (c' 0 - v' u).re
      rw [hc0, hvu u hu, Complex.sub_re]
      exact sub_pos.2 (h0 u hu))
    (fun u _ => argOf_diff (argOf_im (he (u, 0) (mem_univ _))) (argOf_arg (hB0 (u, 0))))
    (x := m) (y := u₁) hm2 (mem_Iic.2 le_rfl)
  -- along the top it follows the secants
  have s3 := connected_turn_constant (U := Iic u₁) isPreconnected_Iic
    (d := fun u => (L (u, 1)).im - logSecants I v u u₂) (by
      refine ContinuousOn.sub (by fun_prop) ?_
      exact hsc.comp (f := fun u : ℝ => (u, u₂)) (by fun_prop) fun u hu =>
        ⟨h.low u₁ hI1 hu, h2, lt_of_le_of_lt hu h12⟩)
    (fun u hu => by
      have hd : (u, u₂) ∈ secantDomain I := ⟨h.low u₁ hI1 hu, h2, lt_of_le_of_lt hu h12⟩
      have e : c' 1 - v' u = v u₂ - v u := by rw [hc1, h1, hvu u hu]
      have h4 := argOf_im (he (u, 1) (mem_univ _))
      change ArgOf _ (c' 1 - v' u) at h4
      rw [e] at h4
      exact argOf_diff h4 (hsa _ hd))
    (x := m) (y := u₁) hm2 (mem_Iic.2 le_rfl)
  have s4 := connected_turn_constant (U := Icc (0 : ℝ) 1) isPreconnected_Icc
    (d := fun r => (L (u₁, r)).im - α r) (by
      exact ContinuousOn.sub (by fun_prop) hα)
    (fun r hr => by
      have h4 := argOf_im (he (u₁, r) (mem_univ _))
      change ArgOf _ (c' r - v' u₁) at h4
      rw [hcr r hr, hvu u₁ le_rfl] at h4
      exact argOf_diff h4 (hl r hr))
    (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  beta_reduce at s1 s2 s3 s4
  rw [hc1, h1, hvu m hm2, hc0] at s1
  rw [hc0, hvu m hm2, hvu u₁ le_rfl] at s2
  rw [hm3] at s3
  rw [hα0] at s4
  linarith

end LogArc

end IGBlueprint.Lib.N27_1Fin
