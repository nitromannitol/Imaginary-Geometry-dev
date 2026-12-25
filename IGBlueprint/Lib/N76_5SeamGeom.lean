import IGBlueprint.Lib.N8_2ArcFarChart
import IGBlueprint.Lib.N59_2FinCurve
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N42_1FinOrder

/-! Curves identified by univalent maps of large discs.

`A` runs from a finite point to infinity through `1`.  The curves `B j`, on longer and longer
initial parts of `A`, are images of `A` under maps which are univalent on larger and larger discs,
fix `0`, and omit the later part of `B j` from the images of discs which `A` has left.  Then `B j`,
divided by its value at the point corresponding to `1`, converges to `A` in the curve metric. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N76_5Seam

open IGBlueprint
open QuantumZipper.CA.Koebe (koebeGrowthConst koebeGrowthConst_pos)

/-- A univalent function near the identity on a circle covers the slightly smaller disc. -/
theorem ball_subset_image {G : ℂ → ℂ} {ρ R η : ℝ} (hρR : ρ < R) (hη : 0 ≤ η) (hρ : η < ρ)
    (hd : DifferentiableOn ℂ G (ball 0 R)) (hi : InjOn G (ball 0 R)) (h0 : G 0 = 0)
    (hclose : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖G w - w‖ ≤ η) : ball 0 (ρ - η) ⊆ G '' ball 0 ρ := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hη hρ
  have hR0 : 0 < R := hρ0.trans hρR
  have hsub : ball (0:ℂ) ρ ⊆ ball 0 R := ball_subset_ball hρR.le
  have hopen : IsOpen (G '' ball 0 ρ) := by
    rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0:ℂ) R).isPreconnected with ⟨c, hc⟩ | h
    · have h1 : ((R / 2 : ℝ) : ℂ) ∈ ball (0:ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      have h2 := hi h1 (mem_ball_self hR0) (by rw [hc _ h1, hc _ (mem_ball_self hR0)])
      have h3 : R / 2 = 0 := by exact_mod_cast h2
      linarith
    · exact h _ hsub isOpen_ball
  refine (convex_ball (0:ℂ) (ρ - η)).isPreconnected.subset_of_closure_inter_subset hopen
    ⟨0, mem_ball_self (by linarith), 0, mem_ball_self hρ0, h0⟩ ?_
  rintro y ⟨hy, hyS⟩
  have hK : IsCompact (G '' closedBall 0 ρ) := (isCompact_closedBall _ _).image_of_continuousOn
    (hd.continuousOn.mono (closedBall_subset_ball hρR))
  obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hK.isClosed hy
  rw [mem_closedBall_zero_iff] at hw
  refine ⟨w, mem_ball_zero_iff.2 (lt_of_le_of_ne hw fun h => ?_), rfl⟩
  have h1 := hclose w hw
  have h2 := norm_sub_norm_le w (G w)
  rw [norm_sub_rev] at h2
  rw [mem_ball_zero_iff] at hyS
  linarith

/-- **The geometric limit.** -/
theorem tendsto_fd_of_univalent (A : Curve) (hA1 : A.run 1 = pole)
    (hA : ∀ u ∈ Ico (0:ℝ) 1, A.run u ≠ pole) (th : ℝ) (hth : th ∈ Ioo (0:ℝ) 1)
    (h1 : A.run th = pt 1) (B : ℕ → Curve) (φ : ℕ → ℝ → ℝ)
    (hφ : ∀ b < (1:ℝ), ∀ᶠ j in atTop, ContinuousOn (φ j) (Icc 0 b) ∧ StrictMonoOn (φ j) (Icc 0 b) ∧
      φ j 0 = 0 ∧ φ j b < 1)
    (H : ∀ R : ℝ, ∀ b < (1:ℝ), ∀ᶠ j in atTop, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball 0 R) ∧ InjOn F (ball 0 R) ∧ F 0 = 0 ∧
      (∀ u ∈ Icc 0 b, ∀ w, A.run u = pt w → ‖w‖ < R → (B j).run (φ j u) = pt (F w)) ∧
      (∀ M < R, (∀ u ∈ Ico b 1, ∀ w, A.run u = pt w → M ≤ ‖w‖) →
        ∀ s ∈ Icc (φ j b) 1, ∀ w : ℂ, ‖w‖ < M → (B j).run s ≠ pt (F w))) :
    Tendsto (fun j => Curve.fd
      ((B j).map (atInfinity (fun z => z / value ((B j).run (φ j th))))) A) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- a modulus for the sphere distance
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > (0:ℝ), 2 * Real.arcsin δ < ε / 4 := by
    have hc : Tendsto (fun x => 2 * Real.arcsin x) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_arcsin.tendsto 0).const_mul 2
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_lt_const
      (show (0:ℝ) < ε / 4 by linarith))
    refine ⟨d / 2, by linarith, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  set g : ℂ → ℝ := fun z => Real.sqrt (1 + ‖z‖ ^ 2) with hg
  have hg1 : ∀ z, 1 ≤ g z := fun z => by
    rw [hg]; exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg z])
  have hgn : ∀ z, ‖z‖ ≤ g z := fun z => by
    rw [hg]; exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg z])
  have hfin : ∀ z w : ℂ, ‖z - w‖ ≤ δ → sdist (pt z) (pt w) < ε / 4 := by
    intro z w h
    refine lt_of_le_of_lt ?_ hδε
    change 2 * Real.arcsin (‖z - w‖ / (g z * g w)) ≤ 2 * Real.arcsin δ
    refine mul_le_mul_of_nonneg_left (Real.monotone_arcsin ?_) zero_le_two
    refine le_trans (div_le_self (norm_nonneg _) ?_) h
    nlinarith [hg1 z, hg1 w]
  have hfar : ∀ z : ℂ, 1 / δ ≤ ‖z‖ → sdist (pt z) pole < ε / 4 := by
    intro z h
    refine lt_of_le_of_lt ?_ hδε
    change 2 * Real.arcsin (1 / g z) ≤ 2 * Real.arcsin δ
    refine mul_le_mul_of_nonneg_left (Real.monotone_arcsin ?_) zero_le_two
    have h2 := le_trans h (hgn z)
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos (hg1 z))]
    rw [div_le_iff₀ hδ] at h2
    linarith
  set M : ℝ := 1 / δ + 2 with hM
  have hM2 : 2 ≤ M := by
    have : 0 ≤ 1 / δ := by positivity
    linarith
  have hAc : Continuous A.run := N59_2Fin.continuous_run A
  -- the tail of `A`
  obtain ⟨b, hbth, hb1, hbtail⟩ : ∃ b, th ≤ b ∧ b < 1 ∧
      ∀ u ∈ Ico b 1, ∀ w, A.run u = pt w → 2 * M ≤ ‖w‖ := by
    have hopen : {p : Sph | ∀ w, p = pt w → 2 * M < ‖w‖} ∈ 𝓝 (pole : Sph) := by
      have hK : IsCompact (closedBall (0:ℂ) (2 * M)) := isCompact_closedBall _ _
      refine mem_of_superset (OnePoint.isOpen_compl_image_coe.2
        ⟨hK.isClosed, hK⟩ |>.mem_nhds ?_) ?_
      · rintro ⟨x, _, hx⟩
        exact OnePoint.coe_ne_infty x hx
      · intro p hp w hw
        by_contra h
        exact hp ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h), hw.symm⟩
    have h := hAc.continuousAt (x := 1)
    rw [ContinuousAt, hA1] at h
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (h hopen)
    refine ⟨max th (1 - d / 2), le_max_left _ _, max_lt hth.2 (by linarith), fun u hu w hw => ?_⟩
    refine (hball (y := u) ?_ w hw).le
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hu.2])]
    linarith [hu.1, le_max_right th (1 - d / 2)]
  have hb0 : 0 ≤ b := le_trans hth.1.le hbth
  -- the initial part of `A`
  obtain ⟨N, hN, hAN⟩ : ∃ N : ℝ, 2 * M + 1 ≤ N ∧ ∀ u ∈ Icc 0 b, ∃ w, A.run u = pt w ∧ ‖w‖ ≤ N := by
    have hne : ∀ u ∈ Icc 0 b, A.run u = pt (value (A.run u)) := by
      intro u hu
      have := hA u ⟨hu.1, lt_of_le_of_lt hu.2 hb1⟩
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 this
      rw [← hw]; rfl
    have hc : ContinuousOn (fun u => value (A.run u)) (Icc 0 b) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
      exact hAc.continuousOn.congr fun u hu => (hne u hu).symm
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max (2 * M + 1) C, le_max_left _ _, fun u hu =>
      ⟨_, hne u hu, le_trans (hC u hu) (le_max_right _ _)⟩⟩
  -- the radius
  set c : ℝ := 2 * koebeGrowthConst + 2 with hc
  have hc0 : 0 < c := by have := koebeGrowthConst_pos; rw [hc]; linarith
  set η : ℝ := min δ 1 with hη
  have hη0 : 0 < η := lt_min hδ one_pos
  have hN1 : 1 ≤ N := by linarith
  set R : ℝ := 2 * N + 2 * c + 2 * c * (N ^ 2 + N) / η + 1 with hR
  have hq : 0 ≤ 2 * c * (N ^ 2 + N) / η := by positivity
  have hR0 : 0 < R := by rw [hR]; linarith
  have hNR : N < R := by rw [hR]; linarith
  filter_upwards [H R b hb1, hφ b hb1] with j ⟨F, hFd, hFi, hF0, hFA, hFB⟩ ⟨hφc, hφm, hφ0, hφ1⟩
  -- the value at the mark
  have h1R : ‖(1:ℂ)‖ < R := by rw [norm_one]; linarith
  have hmark : (B j).run (φ j th) = pt (F 1) := hFA th ⟨hth.1.le, hbth⟩ 1 h1 h1R
  set v : ℂ := F 1 with hv
  have hv0 : v ≠ 0 := by
    intro h
    have := hFi (mem_ball_zero_iff.2 h1R) (mem_ball_self hR0) (by rw [← hv, h, hF0])
    exact one_ne_zero this
  set G : ℂ → ℂ := fun z => F z / v with hG
  have hGd : DifferentiableOn ℂ G (ball 0 R) := hFd.div_const v
  have hGi : InjOn G (ball 0 R) := fun x hx y hy h => hFi hx hy ((div_left_inj' hv0).1 h)
  have hG0 : G 0 = 0 := by simp [hG, hF0]
  have hG1 : G 1 = 1 := by simp [hG, ← hv, hv0]
  -- `G` is close to the identity
  have hclose : ∀ w : ℂ, ‖w‖ ≤ N → ‖G w - w‖ ≤ η := by
    set a := deriv G 0 with ha
    have hbound : ∀ w : ℂ, ‖w‖ ≤ N → ‖G w - a * w‖ ≤ c * ‖a‖ * ‖w‖ ^ 2 / R := fun w hw =>
      N8_2Arc.koebe_near hR0 hGd hGi hG0 (le_trans hw (by rw [hR]; linarith))
    have hcR : c / R ≤ 1 / 2 := by
      rw [div_le_iff₀ hR0, hR]; linarith
    have h1' := hbound 1 (by rw [norm_one]; exact hN1)
    rw [hG1, mul_one, norm_one, one_pow, mul_one] at h1'
    have ha1 : ‖1 - a‖ ≤ c / R * ‖a‖ := h1'.trans_eq (by ring)
    have ha2 : ‖a‖ ≤ 2 := by
      have h2 : ‖a‖ - 1 ≤ ‖1 - a‖ := by
        rw [norm_sub_rev, ← norm_one (α := ℂ)]; exact norm_sub_norm_le _ _
      nlinarith [norm_nonneg a, mul_le_mul_of_nonneg_right hcR (norm_nonneg a)]
    have ha3 : ‖a - 1‖ ≤ c / R * 2 := by
      rw [norm_sub_rev]
      exact ha1.trans (mul_le_mul_of_nonneg_left ha2 (div_nonneg hc0.le hR0.le))
    intro w hw
    have e : G w - w = (G w - a * w) + (a - 1) * w := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have t1 : ‖G w - a * w‖ ≤ c * 2 * N ^ 2 / R := by
      refine (hbound w hw).trans (div_le_div_of_nonneg_right ?_ hR0.le)
      gcongr
    have t2 : ‖a - 1‖ * ‖w‖ ≤ c / R * 2 * N :=
      mul_le_mul ha3 hw (norm_nonneg _) (by positivity)
    refine (add_le_add t1 t2).trans ?_
    have e2 : c * 2 * N ^ 2 / R + c / R * 2 * N = 2 * c * (N ^ 2 + N) / R := by ring
    rw [e2, div_le_iff₀ hR0]
    have h3 : 2 * c * (N ^ 2 + N) / η ≤ R := by rw [hR]; linarith
    rw [div_le_iff₀ hη0] at h3
    linarith
  -- the tail of `B j` is far
  have hcover : ball (0:ℂ) (2 * M - η) ⊆ G '' ball 0 (2 * M) :=
    ball_subset_image (by linarith) hη0.le (by
      have : η ≤ 1 := min_le_right _ _
      linarith) hGd hGi hG0 (fun w hw => hclose w (by linarith))
  have htail : ∀ s ∈ Icc (φ j b) 1, sdist (atInfinity (fun z => z / v) ((B j).run s)) pole < ε / 4 := by
    intro s hs
    rcases eq_or_ne ((B j).run s) pole with h | h
    · rw [h]
      change sdist pole pole < ε / 4
      have : sdist pole pole = 0 := by
        change 2 * Real.arcsin 0 = 0
        simp
      rw [this]; linarith
    obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 h
    rw [← hp]
    change sdist (pt (p / v)) pole < ε / 4
    refine hfar _ ?_
    have hbig : 2 * M - η ≤ ‖p / v‖ := by
      by_contra hlt
      obtain ⟨w, hw, hwp⟩ := hcover (mem_ball_zero_iff.2 (not_le.1 hlt))
      refine hFB (2 * M) (by linarith) hbtail s hs w (mem_ball_zero_iff.1 hw) ?_
      have : F w = p := (div_left_inj' hv0).1 hwp
      rw [this]; exact hp.symm
    have : η ≤ 1 := min_le_right _ _
    linarith
  -- the change of clock
  set e : unitInterval → ℝ := fun u =>
    if (u:ℝ) ≤ b then φ j u else φ j b + (1 - φ j b) * (((u:ℝ) - b) / (1 - b)) with he
  have hb1' : 0 < 1 - b := by linarith
  have hbI : b ∈ Icc 0 b := ⟨hb0, le_rfl⟩
  have hφnn : ∀ u ∈ Icc 0 b, 0 ≤ φ j u := fun u hu => hφ0 ▸ hφm.monotoneOn ⟨le_rfl, hb0⟩ hu hu.1
  have hφle : ∀ u ∈ Icc 0 b, φ j u ≤ φ j b := fun u hu => hφm.monotoneOn hu hbI hu.2
  have htge : ∀ u : unitInterval, b < u → φ j b < e u := fun u hu => by
    rw [he]
    simp only [if_neg (not_le.2 hu)]
    exact lt_add_of_pos_right _ (mul_pos (by linarith) (div_pos (by linarith) hb1'))
  have hemono : StrictMono e := by
    intro x y hxy
    have hxy' : (x:ℝ) < y := hxy
    by_cases hy : (y:ℝ) ≤ b
    · have hx : (x:ℝ) ≤ b := le_trans hxy'.le hy
      simp only [he, if_pos hx, if_pos hy]
      exact hφm ⟨x.2.1, hx⟩ ⟨y.2.1, hy⟩ hxy'
    · by_cases hx : (x:ℝ) ≤ b
      · refine lt_of_le_of_lt ?_ (htge y (not_le.1 hy))
        simp only [he, if_pos hx]
        exact hφle x ⟨x.2.1, hx⟩
      · simp only [he, if_neg hx, if_neg hy]
        have : 0 < 1 - φ j b := by linarith
        gcongr
  have heI : ∀ u : unitInterval, e u ∈ unitInterval := by
    intro u
    by_cases hu : (u:ℝ) ≤ b
    · simp only [he, if_pos hu]
      exact ⟨hφnn u ⟨u.2.1, hu⟩, le_trans (hφle u ⟨u.2.1, hu⟩) hφ1.le⟩
    · refine ⟨le_trans (hφnn b hbI) (htge u (not_le.1 hu)).le, ?_⟩
      simp only [he, if_neg hu]
      have h2 : ((u:ℝ) - b) / (1 - b) ≤ 1 := by
        rw [div_le_one hb1']; linarith [u.2.2]
      nlinarith
  have hec : Continuous e := by
    refine continuous_if_le continuous_subtype_val continuous_const ?_ (by fun_prop) ?_
    · exact hφc.comp continuous_subtype_val.continuousOn fun u hu => ⟨u.2.1, hu⟩
    · intro u hu
      rw [hu, sub_self, zero_div, mul_zero, add_zero]
  set e' : unitInterval → unitInterval := fun u => ⟨e u, heI u⟩ with he'
  have he'm : StrictMono e' := fun x y h => hemono h
  have he's : Function.Surjective e' := by
    intro t
    have h0 : e 0 = 0 := by
      have : ((0 : unitInterval):ℝ) ≤ b := hb0
      simp only [he, if_pos this]
      exact hφ0
    have h1e : e 1 = 1 := by
      have : ¬ ((1 : unitInterval):ℝ) ≤ b := not_le.2 hb1
      simp only [he, if_neg this]
      rw [show ((1 : unitInterval):ℝ) = 1 from rfl, div_self hb1'.ne']
      ring
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one)
      hec.continuousOn (show (t:ℝ) ∈ Icc (e 0) (e 1) by rw [h0, h1e]; exact t.2)
    exact ⟨u, Subtype.ext hu⟩
  set o : unitInterval ≃o unitInterval := StrictMono.orderIsoOfSurjective e' he'm he's with ho
  -- the two representatives
  have hmc : Continuous (atInfinity (fun z => z / v)) := by
    have h := ((Homeomorph.mulRight₀ v⁻¹ (inv_ne_zero hv0)).onePointCongr).continuous
    exact h
  have hBc : Continuous (B j).run := N59_2Fin.continuous_run (B j)
  set F1 : ℝ → Sph := atInfinity (fun z => z / v) ∘ (B j).run with hF1
  have hF1c : Continuous F1 := hmc.comp hBc
  set p : RawCurve := ⟨fun u => F1 u, hF1c.comp continuous_subtype_val⟩ with hp
  set q : RawCurve := ⟨fun u => A.run u, hAc.comp continuous_subtype_val⟩ with hq'
  have hpeq : (B j).map (atInfinity (fun z => z / value ((B j).run (φ j th)))) = Curve.ofRaw p := by
    rw [hmark]
    exact N17_2Chart.ofFun_eq (F := F1) (p := p) fun _ => rfl
  have hqeq : A = Curve.ofRaw q := by
    conv_lhs => rw [← N42_1Fin.ofFun_run A]
    exact N17_2Chart.ofFun_eq (F := A.run) (p := q) fun _ => rfl
  rw [Real.dist_eq, sub_zero, hpeq]
  conv_lhs => arg 1; arg 2; rw [hqeq]
  rw [CurveBorel.fd_ofRaw]
  have key : ∀ t : unitInterval, sdist (F1 (e t)) (A.run t) ≤ ε / 2 := by
    intro t
    by_cases ht : (t:ℝ) ≤ b
    · have htI : (t:ℝ) ∈ Icc 0 b := ⟨t.2.1, ht⟩
      obtain ⟨w, hw, hwN⟩ := hAN t htI
      have hBw := hFA t htI w hw (lt_of_le_of_lt hwN hNR)
      have e1 : F1 (e t) = pt (G w) := by
        simp only [he, if_pos ht, hF1, Function.comp, hBw]
        rfl
      rw [e1, hw]
      exact (hfin _ _ ((hclose w hwN).trans (min_le_left _ _))).le.trans (by linarith)
    · have h2 : sdist (F1 (e t)) pole < ε / 4 :=
        htail (e t) ⟨(htge t (not_le.1 ht)).le, (heI t).2⟩
      have h3 : sdist pole (A.run t) < ε / 4 := by
        rw [CurveBorel.sdist_comm]
        rcases eq_or_lt_of_le t.2.2 with h1' | h1'
        · rw [h1', hA1, CurveBorel.sdist_self]; linarith
        · have hne := hA t ⟨t.2.1, h1'⟩
          obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
          rw [← hw]
          refine hfar w ?_
          have := hbtail t ⟨(not_le.1 ht).le, h1'⟩ w hw.symm
          linarith
      exact (CurveBorel.sdist_triangle _ pole _).trans (by linarith)
  have hle : matchCost p q ≤ ε / 2 := by
    refine (CurveBorel.matchCost_le_mc p q o.symm).trans (CurveBorel.mc_le _ _ _ fun u => ?_)
    have e1 : p u = F1 (e (o.symm u)) := by
      have : o (o.symm u) = u := o.apply_symm_apply u
      conv_lhs => rw [← this]
      rfl
    rw [e1]
    exact key (o.symm u)
  rw [abs_of_nonneg (CurveBorel.matchCost_nonneg _ _)]
  linarith

end IGBlueprint.Lib.N76_5Seam
