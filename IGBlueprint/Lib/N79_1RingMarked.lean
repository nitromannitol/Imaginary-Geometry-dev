import IGBlueprint.Lib.N79_1RingCode

/-! A disc chart of the region cut off by two curves, together with a normalized map of the ring onto the region
left by a third curve, gives a point of the Borel graph of the codes, and its right edge is read from that code. -/

namespace IGBlueprint.Lib.N79_1RingMarked

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Edge
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- Rational polynomials approximate any polynomial on the closed unit disc. -/
theorem exists_poly_sum (n : ℕ) : ∀ (u : ℕ → ℂ) (ε : ℝ), 0 < ε → ∃ l : List (ℚ × ℚ),
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ Finset.range n, z ^ k * u k - poly l z‖ ≤ ε := by
  induction n with
  | zero => exact fun u ε hε => ⟨[], fun z _ => by simpa [poly] using hε.le⟩
  | succ n ih =>
    intro u ε hε
    obtain ⟨l, hl⟩ := ih (fun k => u (k + 1)) (ε / 2) (half_pos hε)
    obtain ⟨q1, h1a, h1b⟩ := exists_rat_btwn (show (u 0).re - ε / 4 < (u 0).re + ε / 4 by linarith)
    obtain ⟨q2, h2a, h2b⟩ := exists_rat_btwn (show (u 0).im - ε / 4 < (u 0).im + ε / 4 by linarith)
    refine ⟨(q1, q2) :: l, fun z hz => ?_⟩
    set c : ℂ := ((q1 : ℝ) : ℂ) + ((q2 : ℝ) : ℂ) * Complex.I with hc
    have h0 : ‖u 0 - c‖ ≤ ε / 2 := by
      have h1 : |(u 0 - c).re| ≤ ε / 4 := by
        have : (u 0 - c).re = (u 0).re - q1 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      have h2 : |(u 0 - c).im| ≤ ε / 4 := by
        have : (u 0 - c).im = (u 0).im - q2 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hs : ∑ k ∈ Finset.range (n + 1), z ^ k * u k - poly ((q1, q2) :: l) z
        = (u 0 - c) + z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z) := by
      rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
      have : ∑ k ∈ Finset.range n, z ^ (k + 1) * u (k + 1)
          = ∑ k ∈ Finset.range n, z * (z ^ k * u (k + 1)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [this, poly, pow_zero, one_mul, hc]
      ring
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    have : ‖z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z)‖ ≤ ε / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hl z hz)
    linarith

/-- A function holomorphic in the unit disc is a limit of rational polynomials on each smaller closed disc. -/
theorem exists_poly_approx {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {C : Set ℂ} (hC : IsCompact C)
    (hCb : C ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) : ∃ l : List (ℚ × ℚ), ∀ z ∈ C, ‖g z - poly l z‖ ≤ ε := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], by simp⟩
  obtain ⟨z1, hz1, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : ‖z1‖ < 1 := mem_ball_zero_iff.1 (hCb hz1)
  set ρ : NNReal := ⟨(‖z1‖ + 1) / 2, by positivity⟩ with hρ
  set ρ' : NNReal := ⟨(‖z1‖ + 3) / 4, by positivity⟩ with hρ'
  have hρv : (ρ : ℝ) = (‖z1‖ + 1) / 2 := rfl
  have hρv' : (ρ' : ℝ) = (‖z1‖ + 3) / 4 := rfl
  have hlt : ρ < ρ' := by
    rw [← NNReal.coe_lt_coe, hρv, hρv']
    linarith
  have hρ0 : 0 < ρ' := by
    rw [← NNReal.coe_pos, hρv']
    positivity
  have hd : DifferentiableOn ℂ g (closedBall 0 ρ') :=
    hg.mono fun z hz => by
      rw [mem_closedBall_zero_iff, hρv'] at hz
      rw [mem_ball_zero_iff]
      linarith
  have hp := hd.hasFPowerSeriesOnBall hρ0
  set p := cauchyPowerSeries g 0 ρ' with hpd
  have hu := hp.tendstoUniformlyOn (r' := ρ) (ENNReal.coe_lt_coe.2 hlt)
  have hev := Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨l, hl⟩ := exists_poly_sum n p.coeff (ε / 2) (half_pos hε)
  refine ⟨l, fun z hz => ?_⟩
  have hzn : ‖z‖ ≤ ‖z1‖ := hmax hz
  have hzb : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hρv]
    linarith
  have h2 := hn z hzb
  rw [zero_add, dist_eq_norm] at h2
  have h3 : p.partialSum n z = ∑ k ∈ Finset.range n, z ^ k * p.coeff k := by
    unfold FormalMultilinearSeries.partialSum
    exact Finset.sum_congr rfl fun k _ => by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  rw [h3] at h2
  have h4 := hl z (hzn.trans h1.le)
  have := norm_sub_le_norm_sub_add_norm_sub (g z) (∑ k ∈ Finset.range n, z ^ k * p.coeff k) (poly l z)
  linarith

/-- A continuous bijection of the ring onto the disc without a compact set, holomorphic and tending to 1 at 1,
sends the outer edge to the circle and the inner edge to the compact set. -/
theorem edges {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKb : K ⊆ ball 0 1) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ann r)) (hi : InjOn k (ann r))
    (him : k '' ann r = ball 0 1 \ K) (hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε := by
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hm1 : ‖m‖ < 1 := mem_ball_zero_iff.1 (hKb hm)
  set g := Function.invFunOn k (ann r) with hg
  have hgc : ContinuousOn g (ball 0 1 \ K) :=
    him ▸ (differentiableOn_invFunOn (isOpen_ann r) hk hi).continuousOn
  have hgk : ∀ z ∈ ann r, g (k z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hcomp : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball 0 1 \ K → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ z ∈ ann r, k z ∈ Q → z ∈ mid r δ := by
    intro Q hQ hQs δ₀ hδ₀
    have hc : IsCompact (g '' Q) := hQ.image_of_continuousOn (hgc.mono hQs)
    have hsub : g '' Q ⊆ ann r := by
      rintro _ ⟨w, hw, rfl⟩
      have : w ∈ k '' ann r := him ▸ hQs hw
      exact Function.invFunOn_mem this
    obtain ⟨δ, hδ, hle, h⟩ := subset_mid hr hc hsub hδ₀
    exact ⟨δ, hδ, hle, fun z hz hzQ => h ⟨k z, hzQ, hgk z hz⟩⟩
  have hsplit : ∀ η : ℝ, ‖m‖ < η → η < 1 → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ z ∈ ann r, 1 - δ < ‖z‖ → η < ‖k z‖) ∧ ∀ z ∈ ann r, ‖z‖ < r + δ → ‖k z‖ < η := by
    intro η hmη hη δ₀ hδ₀
    have hη0 : 0 < η := lt_of_le_of_lt (norm_nonneg _) hmη
    have hS : IsCompact (sphere (0 : ℂ) η) := isCompact_sphere _ _
    have hSs : sphere (0 : ℂ) η ⊆ ball 0 1 \ K := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨mem_ball_zero_iff.2 (hw ▸ hη), fun hwK => ?_⟩
      have h1 : ‖w‖ ≤ ‖m‖ := hmax hwK
      linarith
    obtain ⟨δ, hδ, hle, hmid⟩ := hcomp _ hS hSs (min δ₀ ((1 - r) / 3))
      (lt_min hδ₀ (by linarith))
    have hδr : δ ≤ (1 - r) / 3 := hle.trans (min_le_right _ _)
    refine ⟨δ, hδ, hle.trans (min_le_left _ _), ?_⟩
    set Co : Set ℂ := {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1} with hCo
    set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + δ} with hCi
    have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have hsplit' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ ann r → (∀ z ∈ S, z ∉ mid r δ) →
        (∀ z ∈ S, ‖k z‖ < η) ∨ ∀ z ∈ S, η < ‖k z‖ := by
      intro S hS hSA hSm
      have hc : IsPreconnected (k '' S) := hS.image k (hk.continuousOn.mono hSA)
      have hd : Disjoint {w : ℂ | ‖w‖ < η} {w : ℂ | η < ‖w‖} :=
        disjoint_left.2 fun w (h1 : ‖w‖ < η) (h2 : η < ‖w‖) => lt_irrefl _ (h1.trans h2)
      have hcov : k '' S ⊆ {w : ℂ | ‖w‖ < η} ∪ {w : ℂ | η < ‖w‖} := by
        rintro _ ⟨z, hz, rfl⟩
        rcases lt_trichotomy ‖k z‖ η with h | h | h
        · exact Or.inl h
        · exact absurd (hmid z (hSA hz) (mem_sphere_zero_iff_norm.2 h)) (hSm z hz)
        · exact Or.inr h
      rcases hc.subset_or_subset (isOpen_lt continuous_norm continuous_const)
        (isOpen_lt continuous_const continuous_norm) hd hcov with h | h
      · exact Or.inl fun z hz => h ⟨z, hz, rfl⟩
      · exact Or.inr fun z hz => h ⟨z, hz, rfl⟩
    have hout : ∀ z ∈ Co, η < ‖k z‖ := by
      rcases hsplit' Co (isPreconnected_ring (by linarith)) hCoA
        (fun z hz hzm => absurd hz.1 (not_lt.2 hzm.2)) with h | h
      · exfalso
        have := neBot_one hr
        have h1 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
          hbase.norm.eventually (lt_mem_nhds (by rw [norm_one]; exact hη))
        have h2 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - δ < ‖z‖ :=
          eventually_nhdsWithin_of_eventually_nhds
            (continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1 : ℂ)‖ by rw [norm_one]; linarith)))
        obtain ⟨z, ⟨hz1, hz2⟩, hzA⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact absurd hz1 (not_lt.2 (h z ⟨hz2, hzA.2⟩).le)
      · exact h
    have hin : ∀ z ∈ Ci, ‖k z‖ < η := by
      rcases hsplit' Ci (isPreconnected_ring hr0.le) hCiA
        (fun z hz hzm => absurd hz.2 (not_lt.2 hzm.1)) with h | h
      · exact h
      exfalso
      have hc : IsCompact (k '' mid r δ) :=
        (isCompact_mid r δ hδ).image_of_continuousOn (hk.continuousOn.mono (mid_subset hδ))
      have hsub : ball (0 : ℂ) η \ K ⊆ k '' mid r δ := by
        rintro w ⟨hw, hwK⟩
        rw [mem_ball_zero_iff] at hw
        have : w ∈ k '' ann r := him ▸ ⟨mem_ball_zero_iff.2 (hw.trans hη), hwK⟩
        obtain ⟨z, hz, rfl⟩ := this
        refine ⟨z, ?_, rfl⟩
        by_contra hzm
        have h1 : ¬1 - δ < ‖z‖ := fun h1 => absurd (hout z ⟨h1, hz.2⟩) (not_lt.2 hw.le)
        have h2 : ¬‖z‖ < r + δ := fun h2 => absurd (h z ⟨hz.1, h2⟩) (not_lt.2 hw.le)
        exact hzm ⟨not_lt.1 h2, not_lt.1 h1⟩
      obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hpη : ‖p‖ < η := lt_of_le_of_lt (hmax hp) hmη
      have hcl : p ∈ closure (ball (0 : ℂ) η \ K) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set t := min (ε / 2) ((η - ‖p‖) / 2) with ht
        have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
        have ht1 : t ≤ ε / 2 := min_le_left _ _
        have ht2 : t ≤ (η - ‖p‖) / 2 := min_le_right _ _
        have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        refine ⟨p + t, ⟨?_, fun hpK => ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have := norm_add_le p (t : ℂ)
          rw [htn] at this
          linarith
        · have : (p + (t : ℂ)).re ≤ p.re := hpmax hpK
          rw [Complex.add_re, Complex.ofReal_re] at this
          linarith
        · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, htn]
          linarith
      have := closure_minimal hsub hc.isClosed hcl
      obtain ⟨z, hz, rfl⟩ := this
      have : k z ∈ ball 0 1 \ K := him ▸ mem_image_of_mem k (mid_subset hδ hz)
      exact this.2 hp
    exact ⟨fun z hz h => hout z ⟨h, hz.2⟩, fun z hz h => hin z ⟨hz.1, h⟩⟩
  constructor
  · intro ε hε
    set η := max (1 - ε) ((‖m‖ + 1) / 2) with hη
    have h1 : ‖m‖ < η := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : η < 1 := max_lt (by linarith) (by linarith)
    obtain ⟨δ, hδ, -, ho, -⟩ := hsplit η h1 h2 1 one_pos
    exact ⟨δ, hδ, fun z hz h => lt_of_le_of_lt (le_max_left _ _) (ho z hz h)⟩
  · intro ε hε
    set η := (‖m‖ + 1) / 2 with hη
    have h1 : ‖m‖ < η := by rw [hη]; linarith
    have h2 : η < 1 := by rw [hη]; linarith
    set Q : Set ℂ := closedBall 0 η ∩ {w | ∀ p ∈ K, ε ≤ ‖w - p‖} with hQ
    have hQc : IsCompact Q := by
      refine (isCompact_closedBall _ _).inter_right ?_
      have : {w : ℂ | ∀ p ∈ K, ε ≤ ‖w - p‖} = ⋂ p ∈ K, {w : ℂ | ε ≤ ‖w - p‖} := by
        ext w
        simp
      rw [this]
      exact isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hQs : Q ⊆ ball 0 1 \ K := by
      rintro w ⟨hw, hwf⟩
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hw h2), fun hwK => ?_⟩
      have := hwf w hwK
      rw [sub_self, norm_zero] at this
      linarith
    obtain ⟨d, hd, -, hmid⟩ := hcomp Q hQc hQs 1 one_pos
    obtain ⟨δ, hδ, hle, -, hin⟩ := hsplit η h1 h2 d hd
    refine ⟨δ, hδ, fun z hz h => ?_⟩
    by_contra hcon
    have hQz : k z ∈ Q := by
      refine ⟨mem_closedBall_zero_iff.2 (hin z hz h).le, fun p hp => ?_⟩
      exact not_lt.1 fun h' => hcon ⟨p, hp, h'⟩
    exact absurd h (not_lt.2 ((add_le_add_right hle r).trans (hmid z hz hQz).1))

theorem edge_congr {F G : ℂ → ℂ} {s : ℝ} (h : EqOn F G (strip s)) (y : ℝ) : edge F s y = edge G s y := by
  have : lift F s = lift G s := by
    unfold lift
    congr 1
    funext ζ
    have : (∀ w ∈ strip s, Complex.exp (ζ w) = F w) = ∀ w ∈ strip s, Complex.exp (ζ w) = G w :=
      propext (forall₂_congr fun w hw => by rw [h hw])
    rw [this]
  unfold edge
  rw [this]

/-- The data of a marked cut give a point of the graph, and the right edge is read from its code. -/
theorem exists_code_map {X : Type*} (a b c : X → Curve) (s : X → ℝ) (x : X) (D m : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) (hs : 0 < s x)
    (h0 : pt 0 ∈ (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hfill : (connectedComponentIn (c x).traceᶜ pole)ᶜ ⊆ region a b x)
    (hfc : IsCompact (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hm : Extended m (pt '' ann (Real.exp (-s x))) (region a b x \ (connectedComponentIn (c x).traceᶜ pole)ᶜ))
    (hbase : Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
      (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1))
    (hfits : ∀ y ∈ Ioo 0 (2 * π), ∃ a' ∈ Ioo 0 (2 * π),
      Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
        (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 (cis a'))) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s ∧ (∀ y, edgeApprox (sfun κ (s x)) (s x) y =
      edge (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x)))))) (s x) y) ∧
      (∀ w ∈ strip (s x),
        sfun κ (s x) w = localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))) ∧
        m (pt (Complex.exp (w - s x))) = f (ret (sfun κ (s x) w))) ∧
      DifferentiableOn ℂ (sfun κ (s x)) (strip (s x)) ∧ ∀ w ∈ strip (s x), sfun κ (s x) w ≠ 0 := by
  set r := Real.exp (-s x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set U := connectedComponentIn (c x).traceᶜ pole with hU
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  have hstub : (c x).trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  obtain ⟨⟨-, -, hmbij, -, hmd⟩, -⟩ := hm
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  -- the ring map in disc coordinates
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgid
  have hgid' : DifferentiableOn ℂ gi R := hgim ▸ differentiableOn_invFunOn isOpen_ball hgd hgi
  have hgi1 : ∀ w ∈ R, gi w ∈ ball (0 : ℂ) 1 ∧ g (gi w) = w := fun w hw => by
    rw [← hgim] at hw
    exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  set mm : ℂ → ℂ := fun z => value (m (pt z)) with hmm
  set k : ℂ → ℂ := fun z => localCoord (InverseOn D disc) (value (m (pt z))) with hk
  have hmemA : ∀ z ∈ ann r, pt z ∈ pt '' ann r := fun z hz => mem_image_of_mem pt hz
  have hmR : ∀ z ∈ ann r, m (pt z) ∈ region a b x \ Uᶜ := fun z hz => hmbij.mapsTo (hmemA z hz)
  have hptm : ∀ z ∈ ann r, pt (mm z) = m (pt z) := fun z hz => hfinite _ (hmR z hz).1
  have hmmR : ∀ z ∈ ann r, mm z ∈ R := fun z hz => by
    show pt (mm z) ∈ region a b x
    rw [hptm z hz]
    exact (hmR z hz).1
  have hkg : ∀ z ∈ ann r, k z = gi (mm z) := by
    intro z hz
    obtain ⟨hw1, hw2⟩ := hgi1 _ (hmmR z hz)
    have hex : ∃ q, q ∈ disc ∧ D q = m (pt z) :=
      ⟨pt (gi (mm z)), hmemD _ hw1, by rw [← hptg _ hw1, hw2, hptm z hz]⟩
    have hsp : InverseOn D disc (m (pt z)) ∈ disc ∧ D (InverseOn D disc (m (pt z))) = m (pt z) :=
      Classical.epsilon_spec hex
    have he : InverseOn D disc (m (pt z)) = pt (gi (mm z)) :=
      hbij.injOn hsp.1 (hmemD _ hw1) (by rw [hsp.2, ← hptg _ hw1, hw2, hptm z hz])
    show value (InverseOn D disc (pt (mm z))) = gi (mm z)
    rw [hptm z hz, he]
    rfl
  have hkb : ∀ z ∈ ann r, k z ∈ ball (0 : ℂ) 1 := fun z hz => hkg z hz ▸ (hgi1 _ (hmmR z hz)).1
  have hDk : ∀ z ∈ ann r, D (pt (k z)) = m (pt z) := fun z hz => by
    rw [← hptg _ (hkb z hz), hkg z hz, (hgi1 _ (hmmR z hz)).2, hptm z hz]
  have hmmd : DifferentiableOn ℂ mm (ann r) := fun z hz =>
    (hmd z (hmemA z hz) fun h => hpr (h ▸ (hmR z hz).1)).differentiableWithinAt
  have hkd : DifferentiableOn ℂ k (ann r) := (hgid'.comp hmmd hmmR).congr hkg
  have hki : InjOn k (ann r) := by
    intro z hz w hw h
    have : m (pt z) = m (pt w) := by rw [← hDk z hz, ← hDk w hw, h]
    exact OnePoint.coe_injective (hmbij.injOn (hmemA z hz) (hmemA w hw) this)
  set K : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ D (pt z) ∈ Uᶜ} with hKd
  have hKc : IsCompact K := by
    have h1 : IsCompact (pt ⁻¹' Uᶜ) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun q hq => ?_
      exact ⟨value q, hfinite _ (hfill hq)⟩
    have h2 : K = gi '' (pt ⁻¹' Uᶜ) := by
      ext z
      constructor
      · rintro ⟨hz, hzU⟩
        refine ⟨g z, ?_, hgi.leftInvOn_invFunOn hz⟩
        show pt (g z) ∈ Uᶜ
        rwa [hptg z hz]
      · rintro ⟨w, hw, rfl⟩
        have hwR : w ∈ R := hfill hw
        obtain ⟨h3, h4⟩ := hgi1 w hwR
        refine ⟨h3, ?_⟩
        rw [← hptg _ h3, h4]
        exact hw
    rw [h2]
    exact h1.image_of_continuousOn (hgid'.continuousOn.mono fun w hw => hfill hw)
  have hKne : K.Nonempty := ⟨0, mem_ball_self one_pos, by rw [hD0]; exact h0⟩
  have hKb : K ⊆ ball 0 1 := fun z hz => hz.1
  have hkim : k '' ann r = ball 0 1 \ K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hkb z hz, fun h => (hmR z hz).2 ?_⟩
      rw [← hDk z hz]
      exact h.2
    · rintro ⟨hw, hwK⟩
      have : D (pt w) ∈ region a b x \ Uᶜ := ⟨hDR w hw, fun h => hwK ⟨hw, h⟩⟩
      obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hmbij.surjOn this
      refine ⟨z, hz, ?_⟩
      have h1 : D (pt (k z)) = D (pt w) := by rw [hDk z hz, hq]
      exact OnePoint.coe_injective (hbij.injOn (hmemD _ (hkb z hz)) (hmemD w hw) h1)
  -- approach to a point of the outer circle
  have hlim : ∀ (y : ℝ) (v : ℂ),
      Tendsto (fun w : ℂ => k (Complex.exp (w - s x))) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) →
      Tendsto k (𝓝[ann r] (Complex.exp (y * Complex.I))) (𝓝 v) := by
    intro y v h
    set e := Complex.exp (y * Complex.I) with he
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
    set φ : ℂ → ℂ := fun z => (s x : ℂ) + y * Complex.I + Complex.log (z / e) with hφ
    have hφc : Tendsto φ (𝓝 e) (𝓝 ((s x : ℂ) + y * Complex.I)) := by
      have h1 : ContinuousAt (fun z : ℂ => Complex.log (z / e)) e :=
        (continuousAt_id.div_const e).clog (by rw [id, div_self he0]; exact Complex.one_mem_slitPlane)
      have := (h1.tendsto).const_add ((s x : ℂ) + y * Complex.I)
      rwa [div_self he0, Complex.log_one, add_zero] at this
    have hexp : ∀ z : ℂ, z ≠ 0 → Complex.exp (φ z - s x) = z := by
      intro z hz
      have : φ z - s x = y * Complex.I + Complex.log (z / e) := by rw [hφ]; ring
      rw [this, Complex.exp_add, Complex.exp_log (div_ne_zero hz he0), ← he, mul_div_cancel₀ _ he0]
    have hz0 : ∀ z ∈ ann r, z ≠ 0 := fun z hz => ne_zero_of_mem_ann hs hz
    have hφm : ∀ z ∈ ann r, φ z ∈ strip (s x) := by
      intro z hz
      have h1 : (φ z).re = s x + Real.log ‖z‖ := by
        have : ‖z / e‖ = ‖z‖ := by rw [norm_div, hen, div_one]
        simp [hφ, Complex.log_re, hen]
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z hz)
      have h2 : -s x < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzn).2 hz.1
      have h3 : Real.log ‖z‖ < 0 := (Real.log_neg_iff hzn).2 hz.2
      show _ ∈ Ioo 0 (s x)
      rw [h1]
      exact ⟨by linarith, by linarith⟩
    have ht : Tendsto φ (𝓝[ann r] e) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) :=
      tendsto_nhdsWithin_iff.2 ⟨hφc.mono_left nhdsWithin_le_nhds, mem_of_superset self_mem_nhdsWithin hφm⟩
    refine (h.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
    show k (Complex.exp (φ z - s x)) = k z
    rw [hexp z (hz0 z hz)]
  have hk1 : Tendsto k (𝓝[ann r] 1) (𝓝 1) := by
    have h := hlim 0 1 (by simpa using hbase)
    simpa using h
  obtain ⟨hout, hin⟩ := edges hr0 hr1 hKc hKne hKb hkd hki hkim hk1
  -- the code
  have hun : Continuous (unplace (s x)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd)
  have hunA : ∀ p, unplace (s x) p ∈ ann r := fun p => (unplace_spec hs p).1
  set κ : Code := ⟨fun p => k (unplace (s x) p), hkd.continuousOn.comp_continuous hun hunA⟩ with hκ
  have hκv : ∀ p, κ p = k (unplace (s x) p) := fun _ => rfl
  have hkf : EqOn (kfun κ (s x)) k (ann r) := fun z hz => by
    show k (unplace (s x) (place (s x) z)) = k z
    rw [unplace_place hs hz]
  have hsmall : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, (p.1 : ℝ) < 1 / (n + 2) → 1 - δ < ‖unplace (s x) p‖ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / s x from div_pos hδ hs)
    refine ⟨n, fun p hp => ?_⟩
    rw [norm_unplace]
    have h1 : (p.1 : ℝ) < δ / s x :=
      hp.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn)
    rw [lt_div_iff₀ hs] at h1
    have := Real.add_one_le_exp (-s x * p.1)
    linarith
  have hsmall' : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, 1 - 1 / (n + 2) < (p.1 : ℝ) → ‖unplace (s x) p‖ < r + δ := by
    intro δ hδ
    have hc : Tendsto (fun t : ℝ => Real.exp (-s x * (1 - t))) (𝓝 0) (𝓝 r) := by
      have : Continuous fun t : ℝ => Real.exp (-s x * (1 - t)) := by fun_prop
      have h := this.tendsto 0
      rwa [sub_zero, mul_one] at h
    obtain ⟨d, hd, hdb⟩ := Metric.tendsto_nhds_nhds.1 hc δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    refine ⟨n, fun p hp => ?_⟩
    have h2 : (1 : ℝ) / (n + 2) < d :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
    have h3 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have := hdb (x := 1 / (n + 2)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos h3])
    rw [Real.dist_eq] at this
    have h4 := (abs_lt.1 this).2
    rw [norm_unplace]
    have : Real.exp (-s x * p.1) ≤ Real.exp (-s x * (1 - 1 / (n + 2))) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hp.le hs.le
      linarith
    linarith
  have hnear : ∀ p : Dom, ∀ e : ℂ, ‖unplace (s x) p - e‖ ≤ 1 - ‖unplace (s x) p‖ + ‖(p.2 : ℂ) - e‖ := by
    intro p e
    have h1 : ‖unplace (s x) p - (p.2 : ℂ)‖ = 1 - ‖unplace (s x) p‖ := by
      have h2 : ‖unplace (s x) p‖ < 1 := (hunA p).2
      have : unplace (s x) p - (p.2 : ℂ) = ((‖unplace (s x) p‖ - 1 : ℝ) : ℂ) * (p.2 : ℂ) := by
        rw [norm_unplace, unplace]
        push_cast
        ring
      rw [this, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      ring
    have := norm_sub_le_norm_sub_add_norm_sub (unplace (s x) p) (p.2 : ℂ) e
    linarith
  have hfk : ∀ p, f (ret (κ p)) = m (pt (unplace (s x) p)) := by
    intro p
    have h1 : ‖κ p‖ < 1 := by
      rw [hκv]
      exact mem_ball_zero_iff.1 (hkb _ (hunA p))
    rw [hfv, ret_of_mem h1.le, hκv, hDk _ (hunA p)]
  have hann : AnnGood c s x f κ := by
    refine ⟨hs, fun z hz h => hedge z hz (hfill (hstub h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkd.congr hkf
    · intro p q h
      have := hki (hunA p) (hunA q) h
      rw [← (unplace_spec hs p).2, ← (unplace_spec hs q).2, this]
    · intro p
      refine ⟨?_, fun h => ?_⟩
      · rw [hκv]
        exact mem_ball_zero_iff.1 (hkb _ (hunA p))
      · rw [hfk] at h
        exact (hmR _ (hunA p)).2 (hstub h)
    · intro n
      obtain ⟨δ, hδ, h⟩ := hout (1 / (n + 1)) (by positivity)
      obtain ⟨j, hj⟩ := hsmall δ hδ
      exact ⟨j, fun p _ hp => (h _ (hunA p) (hj p hp)).le⟩
    · intro n
      -- near `K` the chart is near the third curve
      have hT : ∃ η > 0, ∀ z ∈ ball (0 : ℂ) 1 \ K, ∀ q ∈ K, ‖z - q‖ < η →
          infDist (D (pt z)) (c x).trace ≤ 1 / (n + 1) := by
        set T : Set Ball := {w | (w : ℂ) ∈ closure (ball (0 : ℂ) 1 \ K) ∧ 1 / (n + 1) ≤ infDist (f w) (c x).trace}
          with hTd
        have hTc : IsCompact T := by
          refine IsClosed.isCompact (IsClosed.inter (isClosed_closure.preimage continuous_subtype_val) ?_)
          exact isClosed_le continuous_const ((continuous_infDist_pt _).comp f.continuous)
        have hTK : ∀ w ∈ T, (w : ℂ) ∉ K := by
          rintro w ⟨hwcl, hwd⟩ hwK
          have hwb : (w : ℂ) ∈ ball (0 : ℂ) 1 := hwK.1
          have hfw : f w = pt (g w) := by rw [hfv, hptg _ hwb]
          have hns : f w ∉ (c x).trace := fun h => by
            rw [infDist_zero_of_mem h] at hwd
            exact absurd hwd (not_le.2 (by positivity))
          have h1 : (pt ⁻¹' (c x).traceᶜ) ∈ 𝓝 (g w) := by
            refine continuous_pt.continuousAt.preimage_mem_nhds ?_
            exact (trace_compact (c x)).1.isClosed.isOpen_compl.mem_nhds (hfw ▸ hns)
          obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.1 h1
          have h2 : ∀ᶠ z in 𝓝 (w : ℂ), g z ∈ ball (g w) d ∧ z ∈ ball (0 : ℂ) 1 := by
            refine Eventually.and ?_ (isOpen_ball.mem_nhds hwb)
            exact (hgd.differentiableAt (isOpen_ball.mem_nhds hwb)).continuousAt.eventually (ball_mem_nhds _ hd)
          obtain ⟨z, hzA, hz2, hz3⟩ := ((mem_closure_iff_frequently.1 hwcl).and_eventually h2).exists
          have hzU : D (pt z) ∈ U := by
            by_contra h
            exact hzA.2 ⟨hz3, h⟩
          have hball : IsPreconnected (pt '' ball (g w) d) :=
            (convex_ball (g w) d).isPreconnected.image _ continuous_pt.continuousOn
          have hsub : pt '' ball (g w) d ⊆ (c x).traceᶜ := by
            rintro _ ⟨v, hv, rfl⟩
            exact hdb hv
          have hzm : D (pt z) ∈ pt '' ball (g w) d := ⟨g z, hz2, hptg z hz3⟩
          have h3 := hball.subset_connectedComponentIn hzm hsub
          rw [← connectedComponentIn_eq hzU] at h3
          have : f w ∈ U := h3 ⟨g w, mem_ball_self hd, hfw.symm⟩
          rw [hfv] at this
          exact hwK.2 this
        rcases T.eq_empty_or_nonempty with he | hne
        · refine ⟨1, one_pos, fun z hz q _ _ => ?_⟩
          have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
          have : (⟨z, hzc⟩ : Ball) ∉ T := by rw [he]; exact notMem_empty _
          exact le_of_lt (not_le.1 fun h => this ⟨subset_closure hz, h⟩)
        have hTv : IsCompact (Subtype.val '' T) := hTc.image continuous_subtype_val
        obtain ⟨η, hη, hηd⟩ : ∃ η > 0, ∀ v ∈ Subtype.val '' T, ∀ q ∈ K, η ≤ ‖v - q‖ := by
          have hpos : ∀ v ∈ Subtype.val '' T, 0 < infDist v K := by
            rintro _ ⟨w, hw, rfl⟩
            exact (hKc.isClosed.notMem_iff_infDist_pos hKne).1 (hTK w hw)
          obtain ⟨v0, hv0, hmin⟩ := hTv.exists_isMinOn (hne.image _) (continuous_infDist_pt K).continuousOn
          refine ⟨_, hpos v0 hv0, fun v hv q hq => ?_⟩
          rw [← dist_eq_norm]
          exact (show infDist v0 K ≤ infDist v K from hmin hv).trans (infDist_le_dist_of_mem hq)
        refine ⟨η, hη, fun z hz q hq hzq => ?_⟩
        have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
        refine le_of_lt (not_le.1 fun h => ?_)
        have hzT : (⟨z, hzc⟩ : Ball) ∈ T := ⟨subset_closure hz, h⟩
        exact absurd hzq (not_lt.2 (hηd z ⟨_, hzT, rfl⟩ q hq))
      obtain ⟨η, hη, hηd⟩ := hT
      obtain ⟨δ, hδ, h⟩ := hin η hη
      obtain ⟨j, hj⟩ := hsmall' δ hδ
      refine ⟨j, fun p _ hp => ?_⟩
      obtain ⟨q, hq, hqd⟩ := h _ (hunA p) (hj p hp)
      have h1 := hηd (k (unplace (s x) p)) (hkim ▸ mem_image_of_mem k (hunA p)) q hq hqd
      rw [hDk _ (hunA p)] at h1
      rwa [hfk]
    · intro n
      have h1 := Metric.tendsto_nhdsWithin_nhds.1 hk1 (1 / (n + 1)) (by positivity)
      obtain ⟨δ, hδ, h⟩ := h1
      obtain ⟨j1, hj1⟩ := hsmall (δ / 2) (half_pos hδ)
      obtain ⟨j2, hj2⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine ⟨max j1 j2, fun p _ hp1 hp2 => ?_⟩
      have hle : ∀ j ≤ max j1 j2, (1 : ℝ) / ((max j1 j2 : ℕ) + 2) ≤ 1 / (j + 2) := fun j hj =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 2)
      have h2 := hj1 p (hp1.trans_le (hle _ (le_max_left _ _)))
      have h3 : ‖(p.2 : ℂ) - 1‖ < δ / 2 :=
        (hp2.trans_le (hle _ (le_max_right _ _))).trans
          (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj2)
      have h4 := hnear p 1
      have h5 : dist (unplace (s x) p) 1 < δ := by
        rw [dist_eq_norm]
        linarith
      have := h (hunA p) h5
      rw [dist_eq_norm] at this
      exact this.le
    · intro j
      by_contra hcon
      push Not at hcon
      choose p _ hp1 hp2 hp3 using fun n : ℕ => hcon n n
      obtain ⟨e, -, φ, hφ, he⟩ := isCompact_univ.tendsto_subseq (x := fun n => ((p n).2 : Circle))
        fun _ => mem_univ _
      have hec : Tendsto (fun n => (((p (φ n)).2 : Circle) : ℂ)) atTop (𝓝 (e : ℂ)) :=
        (continuous_subtype_val.tendsto e).comp he
      have hen : ‖(e : ℂ)‖ = 1 := Circle.norm_coe e
      have he1 : 1 / ((j : ℝ) + 2) ≤ ‖(e : ℂ) - 1‖ :=
        ge_of_tendsto' (hec.sub_const 1).norm fun n => (hp2 (φ n)).le
      have hne1 : (e : ℂ) ≠ 1 := fun h => by
        rw [h, sub_self, norm_zero] at he1
        exact absurd he1 (not_le.2 (by positivity))
      -- the height of `e` on the right edge
      set y := toIocMod Real.two_pi_pos 0 (e : ℂ).arg with hy
      have hye : Complex.exp (y * Complex.I) = e := by
        have h1 : Circle.exp y = e := by
          have : Circle.exp y = Circle.exp (e : ℂ).arg := by
            rw [Circle.exp_eq_exp]
            refine ⟨-toIocDiv Real.two_pi_pos 0 (e : ℂ).arg, ?_⟩
            rw [hy, toIocMod, zsmul_eq_mul]
            push_cast
            ring
          rw [this, Circle.exp_arg]
        rw [← Circle.coe_exp, h1]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h1 := toIocMod_mem_Ioc Real.two_pi_pos 0 (e : ℂ).arg
        rw [zero_add, ← hy] at h1
        refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h => hne1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', ha', hta⟩ := hfits y hyI
      have h1 := hlim y (cis a') hta
      rw [hye] at h1
      have hsn : Tendsto (fun n : ℕ => unplace (s x) (p (φ n))) atTop (𝓝[ann r] (e : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hunA _⟩
        have hu0 : Tendsto (fun n : ℕ => ((p (φ n)).1 : ℝ)) atTop (𝓝 0) :=
          squeeze_zero (fun n => (p (φ n)).1.2.1.le) (fun n => (hp1 (φ n)).le)
            (((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).comp
              hφ.tendsto_atTop |>.congr fun n => by simp only [Function.comp]; push_cast; ring_nf)
        have hr' : Tendsto (fun n : ℕ => ((Real.exp (-s x * (p (φ n)).1) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto (-s x * 0)).comp
            (hu0.const_mul (-s x))
          rw [mul_zero, Function.comp_apply, Real.exp_zero, Complex.ofReal_one] at this
          exact this
        have := hr'.mul hec
        rwa [one_mul] at this
      have h2 : Tendsto (fun n => κ (p (φ n))) atTop (𝓝 1) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => (hp3 (φ n)).le) ?_)
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).congr fun n => rfl
      have h3 : cis a' = 1 := tendsto_nhds_unique (h1.comp hsn) h2
      have h4 : Circle.exp a' = 1 := Circle.ext (by rw [Circle.coe_exp]; exact h3)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h4
      have h5 : (0 : ℝ) < n := by
        have := ha'.1
        rw [hn] at this
        exact pos_of_mul_pos_left this Real.two_pi_pos.le
      have h6 : (n : ℝ) < 1 := by
        have := ha'.2
        rw [hn] at this
        exact lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
      have h7 : (0 : ℤ) < n := by exact_mod_cast h5
      have h8 : n < (1 : ℤ) := by exact_mod_cast h6
      omega
  set F : ℂ → ℂ := fun w => k (Complex.exp (w - s x)) with hF
  have hmemF : ∀ w ∈ strip (s x), Complex.exp (w - s x) ∈ ann r := by
    intro w hw
    have h1 : ‖Complex.exp (w - s x)‖ = Real.exp (w.re - s x) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h1]
      exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
  have heq : EqOn (sfun κ (s x)) F (strip (s x)) := fun w hw => by
    rw [sfun_eq hs]
    exact hkf (hmemF w hw)
  have hFd : DifferentiableOn ℂ F (strip (s x)) :=
    hkd.comp ((differentiableOn_id.sub_const _).cexp) hmemF
  have hF0 : ∀ w ∈ strip (s x), F w ≠ 0 := by
    intro w hw h
    have h1 : k (Complex.exp (w - s x)) ∈ ball (0 : ℂ) 1 \ K := hkim ▸ mem_image_of_mem k (hmemF w hw)
    have h2 : (0 : ℂ) ∈ K := ⟨mem_ball_self one_pos, by rw [hD0]; exact h0⟩
    exact h1.2 (by rw [show k (Complex.exp (w - s x)) = 0 from h]; exact h2)
  refine ⟨f, κ, ⟨hp, hdisk, hann⟩, fun y => ?_, fun w hw => ⟨heq hw, ?_⟩, hFd.congr heq,
    fun w hw => heq hw ▸ hF0 w hw⟩
  swap
  · have hz := hmemF w hw
    rw [heq hw, show f (ret (F w)) = D (pt (F w)) from ?_]
    · exact (hDk _ hz).symm
    have h1 : ‖F w‖ ≤ 1 := (mem_ball_zero_iff.1 (hkb _ hz)).le
    have h2 : (ret (F w) : ℂ) = F w := by
      show F w / (max 1 ‖F w‖ : ℝ) = F w
      rw [max_eq_left h1, Complex.ofReal_one, div_one]
    rw [hfv, h2]
  have hF1 : Tendsto F (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1) := hbase
  have hFl : ∀ y : ℝ, ∃ v : ℂ, v ≠ 0 ∧
      Tendsto F (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) := by
    intro y
    set y0 := toIcoMod Real.two_pi_pos 0 y with hy0
    set n := toIcoDiv Real.two_pi_pos 0 y with hn
    have hy : y = y0 + n * (2 * π) := by
      rw [hy0, hn, toIcoMod, zsmul_eq_mul]
      ring
    have hper : ∀ v : ℂ, Tendsto F (𝓝[strip (s x)] ((s x : ℂ) + y0 * Complex.I)) (𝓝 v) →
        Tendsto F (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) := by
      intro v h
      set T : ℂ := (n : ℂ) * (2 * π * Complex.I) with hT
      have hTre : T.re = 0 := by simp [hT]
      have ht : Tendsto (fun w => w - T) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I))
          (𝓝[strip (s x)] ((s x : ℂ) + y0 * Complex.I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin fun w hw => ?_⟩
        · have e : (s x : ℂ) + y0 * Complex.I = ((s x : ℂ) + y * Complex.I) - T := by
            rw [hy, hT]
            push_cast
            ring
          rw [e]
          exact ((continuous_sub_right T).tendsto _).mono_left nhdsWithin_le_nhds
        · show (w - T).re ∈ Ioo 0 (s x)
          rw [Complex.sub_re, hTre, sub_zero]
          exact hw
      refine (h.comp ht).congr fun w => ?_
      show k (Complex.exp (w - T - s x)) = k (Complex.exp (w - s x))
      rw [show w - T - (s x : ℂ) = (w - s x) - T by ring, Complex.exp_sub, hT,
        Complex.exp_int_mul_two_pi_mul_I, div_one]
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 y
    rw [zero_add, ← hy0] at h1
    rcases h1.1.eq_or_lt with h | h
    · refine ⟨1, one_ne_zero, hper 1 ?_⟩
      rw [← h]
      simpa using hF1
    · obtain ⟨a', -, hta⟩ := hfits y0 ⟨h, h1.2⟩
      exact ⟨cis a', Complex.exp_ne_zero _, hper _ hta⟩
  have hsd : DifferentiableOn ℂ (sfun κ (s x)) (strip (s x)) := hFd.congr heq
  have hcongr : ∀ (v q : ℂ), Tendsto F (𝓝[strip (s x)] q) (𝓝 v) →
      Tendsto (sfun κ (s x)) (𝓝[strip (s x)] q) (𝓝 v) := fun v q h =>
    h.congr' (mem_of_superset self_mem_nhdsWithin fun w hw => (heq hw).symm)
  rw [← edge_eq_approx hs hsd (fun w hw => heq hw ▸ hF0 w hw) (hcongr _ _ hF1)
    (fun y => by
      obtain ⟨v, hv, h⟩ := hFl y
      exact ⟨v, hv, hcongr _ _ h⟩) y]
  exact edge_congr heq y

theorem exists_code {X : Type*} (a b c : X → Curve) (s : X → ℝ) (x : X) (D m : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) (hs : 0 < s x)
    (h0 : pt 0 ∈ (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hfill : (connectedComponentIn (c x).traceᶜ pole)ᶜ ⊆ region a b x)
    (hfc : IsCompact (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hm : Extended m (pt '' ann (Real.exp (-s x))) (region a b x \ (connectedComponentIn (c x).traceᶜ pole)ᶜ))
    (hbase : Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
      (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1))
    (hfits : ∀ y ∈ Ioo 0 (2 * π), ∃ a' ∈ Ioo 0 (2 * π),
      Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
        (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 (cis a'))) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s ∧ ∀ y, edgeApprox (sfun κ (s x)) (s x) y =
      edge (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x)))))) (s x) y := by
  obtain ⟨f, κ, h, he, -⟩ := exists_code_map a b c s x D m hp hD0 hD hre him0 hs h0 hfill hfc hm hbase hfits
  exact ⟨f, κ, h, he⟩


end

end IGBlueprint.Lib.N79_1RingMarked
