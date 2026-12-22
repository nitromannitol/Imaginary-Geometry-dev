import IGBlueprint.Lib.N27_6FinChd
import IGBlueprint.Lib.N27_1FinWall
import IGBlueprint.Lib.N27_1FinIdxB

/-!
# Node 27.6: the turning of the arc in the wall chart

A tip chart whose physical image lies in the image of a chart `f`, with `f ∘ R` the physical chart and `R` flat over the wall
at `1`. `exists_turn`: the argument of the derivative of `R` which vanishes at the wall, and the number of turns `n` between
the argument normalized at the tip and the one of `f`. The same `n` is the terminal index of the arc in the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N29_1 (connected_turn_constant argOf_product)
open IGBlueprint.Lib.N27_3Fin (Tip)
open IGBlueprint.Lib.N27_3K4 (Arc secant_split strip_turn turn_diag log_read)
open IGBlueprint.Lib.N27_1Fin (isOpen_H convex_H mem_H aC phiL Logs phys FlatAt dd_self exists_pair)

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

/-- The chart `R` between the corridor and the collar. -/
structure Wall (K : Set ℂ) (o : Opening) (G : ℂ → ℂ) (f : ℂ → ℂ) (S : Set ℂ) (R Q : ℂ → ℂ) (x ε : ℝ) : Prop where
  pos : 0 < ε
  mem : ∀ u ∈ H, R u ∈ S ∧ f (R u) = phys K o (G u)
  diff : DifferentiableOn ℂ R H
  flat : FlatAt Q 1 ε
  at1 : Q 1 = x
  eq : EqOn R Q (H ∩ ball 1 ε)

theorem Wall.inj (C : Tip K o G k₀ δ) {f R Q : ℂ → ℂ} {S : Set ℂ} {x ε : ℝ} (h : Wall K o G f S R Q x ε) : InjOn R H :=
  fun u hu w hw he => C.phys_inj hu hw (by
    show phys K o (G u) = phys K o (G w)
    rw [← (h.mem u hu).2, ← (h.mem w hw).2, he])

/-- The argument of `R'`, zero on the wall. -/
theorem Wall.exists_arg (C : Tip K o G k₀ δ) {f R Q : ℂ → ℂ} {S : Set ℂ} {x ε : ℝ} (h : Wall K o G f S R Q x ε) :
    ∃ a : ℂ → ℝ, Lift H R a ∧ ∀ t ∈ Ioo (1 - ε) (1 + ε), Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hI : (Complex.I : ℂ) ∈ H := by rw [mem_H]; simp
  obtain ⟨g, hg, he⟩ := log_on_convex isOpen_H convex_H ⟨_, hI⟩ (h.diff.deriv isOpen_H)
    fun z hz => QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_H h.diff (h.inj C) hz
  obtain ⟨b, hb, hba, hb0⟩ := N27_1Fin.FlatAt.exists_arg (x := 1) (by simpa using h.flat) h.pos
  rw [Complex.ofReal_one] at hb hba
  have hN : IsOpen (H ∩ ball (1 : ℂ) ε) := isOpen_H.inter isOpen_ball
  have hder : ∀ z ∈ H ∩ ball (1 : ℂ) ε, deriv R z = deriv Q z := fun z hz =>
    (eventuallyEq_of_mem (hN.mem_nhds hz) h.eq).deriv_eq
  have hint : ∀ z ∈ H ∩ ball (1 : ℂ) ε, ∃ j : ℤ, (g z).im - b z = j * fullTurn := fun z hz => by
    refine N27_1Fin.argOf_diff (N27_1Fin.argOf_im (he z hz.1)) ?_
    rw [hder z hz]; exact hba z hz.2
  obtain ⟨z₀, hz₀⟩ : (H ∩ ball (1 : ℂ) ε).Nonempty := by
    refine ⟨1 + (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · rw [mem_H]; simp; exact h.pos
    · rw [mem_ball_iff_norm]; simp [abs_of_pos h.pos]; exact h.pos
  obtain ⟨n, hn⟩ := hint z₀ hz₀
  have hdc : ContinuousOn (fun z => (g z).im - b z) (H ∩ ball (1 : ℂ) ε) :=
    (Complex.continuous_im.comp_continuousOn (hg.continuousOn.mono inter_subset_left)).sub (hb.mono inter_subset_right)
  have hcon : ∀ z ∈ H ∩ ball (1 : ℂ) ε, (g z).im + ((-n : ℤ) : ℝ) * fullTurn = b z := fun z hz => by
    have h7 := connected_turn_constant (convex_H.inter (convex_ball (1 : ℂ) ε)).isPreconnected hdc hint hz hz₀
    beta_reduce at h7
    rw [hn] at h7; push_cast; linarith
  refine ⟨fun z => (g z).im + ((-n : ℤ) : ℝ) * fullTurn, ⟨(Complex.continuous_im.comp_continuousOn hg.continuousOn).add
    continuousOn_const, fun z hz => (N29_1.argOf_add_int_mul _).2 (N27_1Fin.argOf_im (he z hz))⟩, fun t ht => ?_⟩
  have htb : (t : ℂ) ∈ ball (1 : ℂ) ε := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : Tendsto b (𝓝[H] (t : ℂ)) (𝓝 0) := by
    have := (hb.continuousAt (isOpen_ball.mem_nhds htb)).tendsto
    rw [hb0 t ht] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)] with z h2 h3
  exact (hcon z ⟨h2, h3⟩).symm

theorem dd_symm (g : ℂ → ℂ) (z w : ℂ) : N4_2.dd g z w = N4_2.dd g w z := by
  unfold N4_2.dd
  by_cases h : z = w
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub (g w), ← neg_sub w, neg_div_neg_eq]

/-- **The number of turns at the wall.** -/
theorem exists_turn (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {f R Q : ℂ → ℂ} {S : Set ℂ} {x ε : ℝ}
    (h : Wall K o G f S R Q x ε) {arg : ℂ → ℝ} {turn : ℂ → ℂ → ℝ} (hl : Lift S f arg)
    (ht : PairLift S f turn) (htd : ∀ z ∈ S, Tendsto (turn z) (𝓝[≠] z) (𝓝 (arg z))) :
    ∃ (a : ℂ → ℝ) (n : ℤ), Lift H R a ∧ (∀ t ∈ Ioo (1 - ε) (1 + ε), Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (∀ u ∈ H, aC K ℓ₁ ℓ₂ ℓ₃ u = arg (R u) + a u + n * fullTurn) ∧
      ∀ {I : Set ℝ} {v q : ℝ → ℂ} {s₀ t₁ : ℝ}, 0 < t₁ → t₁ ∈ Ioo (1 - ε) (1 + ε) → IsOpen I → s₀ ∈ I →
        (∀ s₁ ∈ I, s₀ < s₁ → Arc K o G I v q s₀ s₁) → Tendsto q (late I) (𝓝 (t₁ : ℂ)) →
        (∃ s₂ ∈ I, ∀ r ∈ I, ∀ w ∈ I, s₂ < r → s₂ < w → |(v w - v r).im| < π) →
        ∀ᶠ r in late I, R (q r) ∈ H ∧ Tendsto (fun w => logSecants I v r w + expTurn (v r) (v w) -
          turn (R (q r)) (R (q w))) (late I) (𝓝 ((Q t₁ - R (q r)).arg + n * fullTurn)) := by
  obtain ⟨a, ha, ha0⟩ := h.exists_arg C
  have hRi := h.inj C
  have hI : (Complex.I : ℂ) ∈ H := by rw [mem_H]; simp
  have hRc := h.diff.continuousOn
  have hRm : MapsTo R H S := fun u hu => (h.mem u hu).1
  have hfd : ∀ z ∈ S, DifferentiableAt ℂ f z := fun z hz => by
    by_contra h3
    exact (hl.2 z hz).1 (deriv_zero_of_not_differentiableAt h3)
  -- the two arguments of the physical chart
  have hint : ∀ u ∈ H, ∃ j : ℤ, aC K ℓ₁ ℓ₂ ℓ₃ u - (arg (R u) + a u) = j * fullTurn := fun u hu => by
    refine N27_1Fin.argOf_diff ((C.aC_lift L).2 u hu) ?_
    have h1 := argOf_product (hl.2 _ (hRm hu)) (ha.2 u hu)
    have h2 : deriv (fun u => phys K o (G u)) u = deriv f (R u) * deriv R u := by
      have h3 := (hfd _ (hRm hu)).hasDerivAt.comp u (h.diff.differentiableAt (isOpen_H.mem_nhds hu)).hasDerivAt
      exact (h3.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_H.mem_nhds hu)
        fun w hw => (h.mem w hw).2.symm)).deriv
    rw [h2]; exact h1
  have hcc : ContinuousOn (fun u => aC K ℓ₁ ℓ₂ ℓ₃ u - (arg (R u) + a u)) H :=
    (C.aC_lift L).1.sub ((hl.1.comp hRc hRm).add ha.1)
  obtain ⟨n, hn⟩ := hint _ hI
  have hab : ∀ u ∈ H, aC K ℓ₁ ℓ₂ ℓ₃ u = arg (R u) + a u + n * fullTurn := fun u hu => by
    have h7 := connected_turn_constant convex_H.isPreconnected hcc hint hu hI
    beta_reduce at h7 hn
    rw [hn] at h7; linarith
  refine ⟨a, n, ha, ha0, hab, ?_⟩
  -- the pair arguments
  obtain ⟨Λ, hΛc, hΛa, hΛd, hΛt⟩ := C.pair L
  obtain ⟨M, hMc, hMa, hMd⟩ := exists_pair isOpen_H convex_H ⟨_, hI⟩ C.phys_diff C.phys_inj (C.aC_lift L).1 (C.aC_lift L).2
  obtain ⟨B, hBc, hBa, hBd⟩ := exists_pair isOpen_H convex_H ⟨_, hI⟩ h.diff hRi ha.1 ha.2
  have hBs : ∀ z ∈ H, ∀ w ∈ H, B (z, w) = B (w, z) := fun z hz w hw => by
    have h1 : EqOn B (fun p => B (p.2, p.1)) (H ×ˢ H) := by
      refine secants_eq (ι := ℂ) (l := pure Complex.I) (p₀ := fun z => (z, z)) (c := B (Complex.I, Complex.I))
        (convex_H.prod convex_H).isPreconnected hBc
        (hBc.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨hp.2, hp.1⟩) hBa
        (fun p hp => ?_) (by simpa using hI) (tendsto_pure_nhds _ _) (tendsto_pure_nhds _ _)
      rw [dd_symm]; exact hBa (p.2, p.1) ⟨hp.2, hp.1⟩
    exact h1 (show (z, w) ∈ H ×ˢ H from ⟨hz, hw⟩)
  let t : ℂ → ℂ → ℝ := fun z w => B (z, w) + turn (R z) (R w)
  have hpt : PairLift H (fun u => phys K o (G u)) t := by
    refine ⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩
    · refine ContinuousOn.add (hBc.mono fun p hp => ⟨hp.1, hp.2.1⟩) ?_
      exact ht.1.comp (f := fun p : ℂ × ℂ => (R p.1, R p.2))
        ((hRc.comp continuousOn_fst fun p hp => hp.1).prodMk (hRc.comp continuousOn_snd fun p hp => hp.2.1))
        fun p hp => ⟨hRm hp.1, hRm hp.2.1, hRi.ne hp.1 hp.2.1 hp.2.2⟩
    · have hne := hRi.ne hz hw hzw
      have h1 := argOf_product (ht.2 _ (hRm hz) _ (hRm hw) hne).1 (hBa (z, w) ⟨hz, hw⟩)
      have e : (f (R w) - f (R z)) / (R w - R z) * N4_2.dd R (z, w).1 (z, w).2 =
          (phys K o (G w) - phys K o (G z)) / (w - z) := by
        rw [(h.mem w hw).2, (h.mem z hz).2]
        unfold N4_2.dd
        rw [ite_eq_right hzw, ← neg_sub (R w), ← neg_sub w, neg_div_neg_eq]
        have := sub_ne_zero.2 (Ne.symm hne)
        field_simp
      rw [e, add_comm] at h1
      exact h1
    · show B (z, w) + _ = B (w, z) + _
      rw [hBs z hz w hw, (ht.2 _ (hRm hz) _ (hRm hw) (hRi.ne hz hw hzw)).2]
  have hptd : ∀ z ∈ H, Tendsto (t z) (𝓝[≠] z) (𝓝 (arg (R z) + a z)) := fun z hz => by
    rw [add_comm]
    refine Tendsto.add ?_ ?_
    · have h2 : ContinuousAt B (z, z) := hBc.continuousAt ((isOpen_H.prod isOpen_H).mem_nhds ⟨hz, hz⟩)
      have h3 := h2.tendsto.comp ((by fun_prop : Continuous fun w : ℂ => (z, w)).tendsto z)
      rw [hBd z hz] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · refine (htd _ (hRm hz)).comp (tendsto_nhdsWithin_iff.2 ⟨((hRc.continuousAt (isOpen_H.mem_nhds hz)).tendsto).mono_left
        nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_H.mem_nhds hz)] with w h1 h2
      exact fun he => h1 (hRi h2 hz he)
  intro I v q s₀ t₁ ht0 ht₁ hIo hs₀ harc hq ⟨s₂, hs₂, hstrip⟩
  -- the pair argument near the wall
  have h1b : (t₁ : ℂ) ∈ ball (1 : ℂ) ε := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have hdiag : Tendsto (fun z : ℂ => (z, z)) (𝓝[H] (t₁ : ℂ)) (𝓝 ((t₁ : ℂ), (t₁ : ℂ))) :=
    ((by fun_prop : Continuous fun z : ℂ => (z, z)).tendsto (t₁ : ℂ)).mono_left nhdsWithin_le_nhds
  have hddc : ContinuousAt (fun p : ℂ × ℂ => N4_2.dd Q p.1 p.2) ((t₁ : ℂ), (t₁ : ℂ)) :=
    (N4_2.continuousOn_dd isOpen_ball h.flat.diff).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨h1b, h1b⟩)
  have hQ1 : 0 < (N4_2.dd Q t₁ t₁).re ∧ (N4_2.dd Q t₁ t₁).im = 0 := by
    rw [dd_self]
    have := h.flat.pos t₁ (by simpa using h1b)
    exact ⟨this.2, this.1⟩
  obtain ⟨ε', hε', hε1, hre⟩ : ∃ ε' > 0, ball (t₁ : ℂ) ε' ⊆ ball 1 ε ∧ ∀ z ∈ ball (t₁ : ℂ) ε', ∀ w ∈ ball (t₁ : ℂ) ε', 0 < (N4_2.dd Q z w).re := by
    have h2 : ∀ᶠ p in 𝓝 ((t₁ : ℂ), (t₁ : ℂ)), 0 < (N4_2.dd Q p.1 p.2).re :=
      (Complex.continuous_re.continuousAt.comp hddc).eventually (lt_mem_nhds hQ1.1)
    obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    obtain ⟨e', he', h4⟩ := Metric.isOpen_iff.1 isOpen_ball _ h1b
    refine ⟨min e e', lt_min he he', (ball_subset_ball (min_le_right _ _)).trans h4, fun z hz w hw => h3 (z, w) ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.1 hz).trans_le (min_le_left _ _), (mem_ball.1 hw).trans_le (min_le_left _ _)⟩
  have hNN : ∀ z ∈ H ∩ ball (t₁ : ℂ) ε', ∀ w ∈ H ∩ ball (t₁ : ℂ) ε', B (z, w) = (N4_2.dd Q z w).arg := by
    have hbb : ball (t₁ : ℂ) ε' ⊆ ball 1 ε := hε1
    have hdQ : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd Q p.1 p.2) ((H ∩ ball (t₁ : ℂ) ε') ×ˢ (H ∩ ball (t₁ : ℂ) ε')) :=
      (N4_2.continuousOn_dd isOpen_ball h.flat.diff).mono fun p hp => ⟨hbb hp.1.2, hbb hp.2.2⟩
    have hargA : ∀ z : ℂ, 0 < z.re → ContinuousAt Complex.arg z := fun z hz =>
      Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hz))
    have hnb : (𝓝[H] (t₁ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N27_1Fin.real_closure_H t₁)
    have hde : ∀ p ∈ (H ∩ ball (t₁ : ℂ) ε') ×ˢ (H ∩ ball (t₁ : ℂ) ε'), N4_2.dd R p.1 p.2 = N4_2.dd Q p.1 p.2 := by
      rintro ⟨z, w⟩ ⟨hz, hw⟩
      show N4_2.dd R z w = N4_2.dd Q z w
      by_cases hzw : z = w
      · subst hzw
        rw [dd_self, dd_self]
        exact (eventuallyEq_of_mem ((isOpen_H.inter isOpen_ball).mem_nhds ⟨hz.1, hbb hz.2⟩) h.eq).deriv_eq
      · unfold N4_2.dd
        rw [ite_eq_right hzw, ite_eq_right hzw, h.eq ⟨hz.1, hbb hz.2⟩, h.eq ⟨hw.1, hbb hw.2⟩]
    have h1 : EqOn B (fun p => (N4_2.dd Q p.1 p.2).arg) ((H ∩ ball (t₁ : ℂ) ε') ×ˢ (H ∩ ball (t₁ : ℂ) ε')) := by
      refine secants_eq (ι := ℂ) (l := 𝓝[H] (t₁ : ℂ)) (p₀ := fun z => (z, z)) (c := 0) (B := fun p => N4_2.dd Q p.1 p.2)
        ((convex_H.inter (convex_ball _ _)).prod (convex_H.inter (convex_ball _ _))).isPreconnected
        (hBc.mono fun p hp => ⟨hp.1.1, hp.2.1⟩) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) ?_ ?_ ?_
      · exact (hargA _ (hre _ hp.1.2 _ hp.2.2)).comp_continuousWithinAt (f := fun p : ℂ × ℂ => N4_2.dd Q p.1 p.2) (hdQ p hp)
      · rw [← hde p hp]; exact hBa p ⟨hp.1.1, hp.2.1⟩
      · refine N27_1Fin.argOf_arg fun h0 => ?_
        have := hre _ hp.1.2 _ hp.2.2
        rw [h0] at this; simp at this
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε')] with z h1 h2
        exact ⟨⟨h1, h2⟩, h1, h2⟩
      · have := ha0 t₁ ht₁
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using (hBd z hz).symm
      · have h3 : Tendsto (fun z : ℂ => N4_2.dd Q z z) (𝓝[H] (t₁ : ℂ)) (𝓝 (N4_2.dd Q t₁ t₁)) := hddc.tendsto.comp hdiag
        have h4 := (hargA _ hQ1.1).tendsto.comp h3
        have h5 : (N4_2.dd Q t₁ t₁).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hQ1.1.le, hQ1.2⟩
        rwa [h5] at h4
    exact fun z hz w hw => h1 (show (z, w) ∈ _ from ⟨hz, hw⟩)
  -- the arc
  obtain ⟨s₁, hs₁, h01⟩ : ∃ s₁ ∈ I, s₀ < s₁ := by
    obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.1 hIo s₀ hs₀
    exact ⟨s₀ + e / 2, h1 (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos he)]; linarith), by linarith⟩
  have hlog := (harc s₁ hs₁ h01).log
  have hup : ∀ w ∈ I, s₀ < w → q w ∈ H := fun w hw h1 => (harc w hw h1).up w ⟨h1, le_rfl⟩
  have hqc : ContinuousOn q (I ∩ Ici s₀) := fun w hw => by
    obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.1 hlog.op w hw.1
    have h0w : s₀ ≤ w := hw.2
    have h2 : w + e / 2 ∈ I := h1 (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos he)]; linarith)
    refine ((harc _ h2 (by linarith)).cont w ⟨h0w, by linarith⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show w < w + e / 2 by linarith))]
      with y h3 h4 using ⟨h3.2, le_of_lt h4⟩
  have hqi : InjOn q (I ∩ Ici s₀) := fun w hw y hy he => by
    have hm : max (max w y) s₁ ∈ I := by
      rcases max_choice (max w y) s₁ with h | h <;> rw [h]
      · rcases max_choice w y with h' | h' <;> rw [h']
        exacts [hw.1, hy.1]
      · exact hs₁
    exact (harc _ hm (h01.trans_le (le_max_right _ _))).inj ⟨hw.2, (le_max_left _ _).trans (le_max_left _ _)⟩
      ⟨hy.2, (le_max_right _ _).trans (le_max_left _ _)⟩ he
  obtain ⟨A, hA1, hA2, hA3⟩ := chord_late hlog.op hlog.low hs₀ hqc hqi (harc s₁ hs₁ h01).zero hup ht0 hq
  have hlate : ∀ᶠ r in late I, r ∈ I ∧ s₀ < r ∧ s₂ < r ∧ q r ∈ ball (t₁ : ℂ) ε' := by
    filter_upwards [N25_6Fin.late_mem hs₀, N25_6Fin.late_mem hs₂, hq.eventually (ball_mem_nhds _ hε')] with r h1 h2 h3
    exact ⟨h1.1, h1.2, h2.2, h3⟩
  filter_upwards [hlate] with r ⟨hrI, h0r, h2r, hrb⟩
  have hrH := hup r hrI h0r
  have hrε := hε1 hrb
  have hRQ : R (q r) = Q (q r) := h.eq ⟨hrH, hrε⟩
  have hRup : 0 < (R (q r)).im := by rw [hRQ]; exact h.flat.up _ (by simpa using hrε) hrH
  refine ⟨hRup, ?_⟩
  have h1b' : (t₁ : ℂ) ∈ ball (t₁ : ℂ) ε' := mem_ball_self hε'
  have hQ0 : (Q t₁).im = 0 := h.flat.real t₁ (by simpa using h1b) (Complex.ofReal_im t₁)
  -- the limit
  have hlim : Tendsto (fun w => A r w + (N4_2.dd Q (q r) (q w)).arg + n * fullTurn) (late I)
      (𝓝 ((Q t₁ - R (q r)).arg + n * fullTurn)) := by
    have h3 : ContinuousAt (fun w : ℂ => N4_2.dd Q (q r) w) (t₁ : ℂ) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => N4_2.dd Q p.1 p.2) (f := fun w : ℂ => (q r, w))
        ((N4_2.continuousOn_dd isOpen_ball h.flat.diff).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          (show (q r, (t₁ : ℂ)) ∈ ball (1 : ℂ) ε ×ˢ ball (1 : ℂ) ε from ⟨hrε, h1b⟩))) (by fun_prop)
    have h4 := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre _ hrb _ h1b')))).tendsto.comp
      (h3.tendsto.comp hq)
    have h5 := ((hA3 r hrI h0r).add h4).add_const (n * fullTurn)
    have h6 : N4_2.dd Q (q r) t₁ = (Q t₁ - R (q r)) / (t₁ - q r) := by
      have hne : q r ≠ t₁ := fun h7 => by
        have : 0 < (q r).im := hrH
        rw [h7] at this; simp at this
      unfold N4_2.dd
      rw [ite_eq_right hne, hRQ, ← neg_sub (Q t₁), ← neg_sub (t₁ : ℂ), neg_div_neg_eq]
    have h7 := N27_1Fin.arg_small_sum (A := Q t₁ - R (q r)) (B := t₁ - q r) (by rw [Complex.sub_im, hQ0]; linarith)
      (by have : 0 < (q r).im := hrH
          simpa using this) (by rw [← h6]; exact hre _ hrb _ h1b')
    rw [h6, add_comm ((t₁ : ℂ) - q r).arg, h7] at h5
    exact h5
  refine hlim.congr' ?_
  filter_upwards [hlate, N25_6Fin.late_mem hrI] with w ⟨hwI, h0w, h2w, hwb⟩ hrw
  have hrw : r < w := hrw.2
  have hw := harc w hwI h0w
  have hsub : Icc r w ⊆ Ioc s₀ w := fun y hy => ⟨h0r.trans_le hy.1, hy.2⟩
  have e1 := secant_split C L hw hΛc hΛa (fun y hy => hΛt hw.log (hw.sub (Ioc_subset_Icc_self hy)) hy.1 hw.past
    hw.tip (q y) (hw.up y hy) (log_read C L hw y hy)) (hA1 w hwI h0w) (fun y hy => hA2 y hy.1)
    (hsub ⟨le_rfl, hrw.le⟩) (hsub ⟨hrw.le, le_rfl⟩) hrw
  have hII : ∀ y ∈ Icc r w, y ∈ I ∧ s₂ < y := fun y hy => ⟨hlog.low w hwI hy.2, h2r.trans_le hy.1⟩
  have e2 := strip_turn C L hw hΛc hΛa hΛd hMc hMa hMd (convex_Icc r w) hsub
    (fun y hy z hz => hstrip y (hII y hy).1 z (hII z hz).1 (hII y hy).2 (hII z hz).2) ⟨le_rfl, hrw.le⟩ ⟨hrw.le, le_rfl⟩
  have hwH := hup w hwI h0w
  have hne : q r ≠ q w := fun he => hrw.ne (hqi ⟨hrI, h0r.le⟩ ⟨hwI, h0w.le⟩ he)
  have e3 := turn_diag hMc hMa hMd hpt hptd hab hrH hwH hne
  have e4 : B (q r, q w) = _ := hNN _ ⟨hrH, hrb⟩ _ ⟨hwH, hwb⟩
  have e5 : t (q r) (q w) = B (q r, q w) + turn (R (q r)) (R (q w)) := rfl
  rw [e5, e4] at e3
  linarith

end IGBlueprint.Lib.N27_6Fin
