import IGBlueprint.Lib.N72_8FinTlgRun
import IGBlueprint.Lib.N72_8FinRidMrk
import IGBlueprint.Lib.N6_3FinFront
import InteractingSLE.Spec.Sec5.Aux61TwoSReflect

/-!
# Node 72.8, `Tsn.LocalGo`: the start at a common root

`root_germ`: the chart of a `Match` with `Φ 0 = 0` is a real conformal germ at the root, with the logarithm which is zero on the line. `start_go`: with the same weights at the
root the two paths start together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid cap_pts)
open IGBlueprint.Lib.N72_8Fin.Tsn (Match Fol)

variable {C : Set Sample} {k : ℝ} {w v : Word} {X Y : Stage} {g h : HField} {Φ : ℂ → ℂ} {α : ℂ → ℝ} {W : Set ℂ} {J : Set ℝ}

/-- **The germ at the root.** -/
theorem root_germ (M : Match k w v g h Φ α W J) (h0 : (0 : ℝ) ∈ J) :
    ∃ R > 0, ∃ G ϑ : ℂ → ℂ, halfDisk R ⊆ W ∧ Ioo (-R) R ⊆ J ∧ DifferentiableOn ℂ G (ball 0 R) ∧ InjOn G (ball 0 R) ∧ (∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → G z = Φ z) ∧
      DifferentiableOn ℂ ϑ (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, Complex.exp (ϑ z) = deriv G z) ∧ (∀ x : ℝ, |x| < R → (ϑ x).im = 0) ∧ ∀ z ∈ halfDisk R, (ϑ z).im = α z := by
  have hzero : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  obtain ⟨R, hR, D1, D2⟩ := M.nhd 0 h0
  have hset : QuantumZipper.H ∩ ball ((0 : ℝ) : ℂ) R = halfDisk R := by rw [hzero]; rfl
  replace D1 : halfDisk R ⊆ W := by rw [← hset]; exact D1
  rw [zero_sub, zero_add] at D2
  have hbx : ∀ x : ℝ, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) R ↔ |x| < R := fun x => by rw [hzero, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hev : ∀ x : ℝ, |x| < R → ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ halfDisk R := fun x hx => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ((hbx x).2 hx))] with z h1 h2
    rw [← hset]; exact ⟨h1, h2⟩
  have hlim : ∀ x : ℝ, |x| < R → Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (Φ x)) := fun x hx => by
    have h1 := M.cont (x : ℂ) (Or.inr ⟨x, D2 (abs_lt.1 hx), rfl⟩)
    exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds, (hev x hx).mono fun z hz => Or.inl (D1 hz)⟩)
  obtain ⟨G, hG⟩ := InteractingSLE.Sec5.Aux61TwoS.exists_isPosReflect (Ξ := Φ) (v := 0) (ε := R) hR (by rw [hset]; exact M.diff.mono D1) (by rw [hset]; exact fun z hz => M.maps (D1 hz))
    (by rw [hset]; exact M.inj.mono fun z hz => Or.inl (D1 hz)) fun x hx => by
      have h1 := (Complex.continuous_im.tendsto _).comp (hlim x ((hbx x).1 hx))
      rwa [(M.real x (D2 (abs_lt.1 ((hbx x).1 hx)))).1] at h1
  have hGd : DifferentiableOn ℂ G (ball 0 R) := by have := hG.diff; rwa [hzero] at this
  have hGe : ∀ z ∈ halfDisk R, G z = Φ z := fun z hz => hG.eqOn (by rw [hset]; exact hz)
  have hGr : ∀ x : ℝ, |x| < R → (G x).im = 0 := fun x hx => hG.im_eq_zero ((hbx x).2 hx)
  have hGx : ∀ x : ℝ, |x| < R → G x = Φ x := fun x hx => by
    have hne := InteractingSLE.FiniteEndpoint.neBot_nhdsWithin_H (Complex.ofReal_im x)
    have h1 : Tendsto G (𝓝[H] (x : ℂ)) (𝓝 (G x)) := (hG.diff.differentiableAt (isOpen_ball.mem_nhds ((hbx x).2 hx))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 ((hlim x hx).congr' ((hev x hx).mono fun z hz => (hGe z hz).symm))
  have hre : ∀ u : ℂ, ‖u‖ < R → u.im = 0 → ((u.re : ℝ) : ℂ) = u ∧ |u.re| < R := fun u hu h => by
    have e : ((u.re : ℝ) : ℂ) = u := Complex.ext (by simp) (by simp [h])
    refine ⟨e, ?_⟩
    rw [← e, Complex.norm_real, Real.norm_eq_abs] at hu; exact hu
  have hbase : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → G z = Φ z ∧ z ∈ W ∪ Complex.ofReal '' J := fun z h1 h2 => by
    rcases h1.lt_or_eq with h3 | h3
    · have h4 : z ∈ halfDisk R := ⟨h3, mem_ball_zero_iff.2 h2⟩
      exact ⟨hGe z h4, Or.inl (D1 h4)⟩
    · obtain ⟨e, h4⟩ := hre z h2 h3.symm
      rw [← e]; exact ⟨hGx _ h4, Or.inr ⟨_, D2 (abs_lt.1 h4), rfl⟩⟩
  have hinj : InjOn G (ball 0 R) := by
    have h1 := N4_1.injOn_reflection (f := G) (g := G) (x := 0) (δ := R)
      (fun z hz h => by
        rw [hzero] at hz
        have h4 : z ∈ halfDisk R := ⟨h, hz⟩
        rw [hGe z h4]; exact M.maps (D1 h4))
      (fun z hz h => by
        rw [hzero, mem_ball_zero_iff] at hz
        obtain ⟨e, h4⟩ := hre z hz h
        rw [← e]; exact hGr _ h4)
      (fun z hz u hu e => by
        rw [hzero] at hz hu
        obtain ⟨a1, a2⟩ := hbase z hz.2 (mem_ball_zero_iff.1 hz.1)
        obtain ⟨b1, b2⟩ := hbase u hu.2 (mem_ball_zero_iff.1 hu.1)
        rw [a1, b1] at e
        exact M.inj a2 b2 e)
      (fun _ _ _ => rfl) (fun z hz _ => by rw [hG.conj_eq z hz, Complex.conj_conj])
    rwa [hzero] at h1
  obtain ⟨ϑ, t1, t2, t3⟩ := Rid.exists_theta hR hGd hinj fun x hx => by
    have h1 : |x| < R := (hbx x).1 (by rwa [hzero])
    have h2 := hG.deriv_pos ((hbx x).2 h1)
    exact ⟨hGr x h1, Complex.pos_iff.2 ⟨h2.2, h2.1.symm⟩⟩
  have t3' : ∀ x : ℝ, |x| < R → (ϑ x).im = 0 := fun x hx => t3 x (by have := (hbx x).2 hx; rwa [hzero] at this)
  refine ⟨R, hR, G, ϑ, D1, D2, hGd, hinj, fun z h1 h2 => (hbase z h1 h2).1, t1, t2, t3', ?_⟩
  -- no turn
  have hho : IsOpen (halfDisk R) := N26_2.isOpen_halfDisk R
  have hsub : halfDisk R ⊆ ball (0 : ℂ) R := fun z hz => hz.2
  have hDc : ContinuousOn (fun z => (ϑ z).im - α z) (halfDisk R) := (Complex.continuous_im.comp_continuousOn (t1.continuousOn.mono hsub)).sub (M.lift.1.mono D1)
  have hDi : ∀ z ∈ halfDisk R, ∃ j : ℤ, (ϑ z).im - α z = j * fullTurn := fun z hz => by
    have h1 : G =ᶠ[𝓝 z] Φ := by filter_upwards [hho.mem_nhds hz] with u hu using hGe u hu
    refine N27_3Fin.argOf_diff (z := deriv Φ z) ?_ (M.lift.2 z (D1 hz))
    rw [← h1.deriv_eq, ← t2 z (hsub hz)]; exact N49_1Fin.argOf_exp _
  have hpre : IsPreconnected (halfDisk R) := ((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) R)).isPreconnected
  have hR0 : |(0 : ℝ)| < R := by rwa [abs_zero]
  have hne := InteractingSLE.FiniteEndpoint.neBot_nhdsWithin_H (Complex.ofReal_im 0)
  have l1 : Tendsto (fun z => (ϑ z).im - α z) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (0 - 0)) := by
    refine Tendsto.sub ?_ (M.real 0 h0).2.1
    have h1 : ContinuousAt ϑ ((0 : ℝ) : ℂ) := (t1.differentiableAt (isOpen_ball.mem_nhds (by rw [hzero]; exact mem_ball_self hR))).continuousAt
    have h2 := ((Complex.continuous_im.tendsto _).comp h1.tendsto).mono_left (nhdsWithin_le_nhds (s := H))
    rwa [t3' 0 hR0] at h2
  intro z hz
  have l2 : Tendsto (fun u => (ϑ u).im - α u) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 ((ϑ z).im - α z)) :=
    tendsto_const_nhds.congr' ((hev 0 hR0).mono fun u hu => N29_1.connected_turn_constant hpre hDc hDi hz hu)
  have := tendsto_nhds_unique l2 l1
  linarith

/-- **The two paths start together at a common root.** -/
theorem start_go (hR : Rigid k C) (hX : Smp C k w X g) (hY : Smp C k v Y h) (M : Match k w v g h Φ α W J) (h0 : (0 : ℝ) ∈ J) (h00 : Φ 0 = 0)
    (ho : openingWord w = openingWord v) : ∃ o ∈ Ioo (0 : ℝ) 1, ∃ σ, σ 0 = 0 ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc 0 o) := by
  obtain ⟨R, hR0, G, ϑ, D1, D2, g1, g2, g3, t1, t2, t3, t4⟩ := root_germ M h0
  have hreal : ∀ x : ℝ, |x| < R → G x = Φ x := fun x hx => g3 x (by simp) (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hhalf : ∀ z ∈ halfDisk R, G z = Φ z := fun z hz => g3 z (show (0 : ℝ) < z.im from hz.1).le (mem_ball_zero_iff.1 hz.2)
  have hp : points (hCap R) = halfDisk R := cap_pts R
  have hpW : points (win W) = W := M.opn.interior_eq
  have hle : hCap R ≤ win W := by show points _ ⊆ points _; rw [hp, hpW]; exact D1
  have hf : restrictField (hCap R) g = coordField (hCap R) G (fun z => (ϑ z).im) (chi k) h := by
    have h1 := congrArg (restrictField (hCap R)) M.fld
    rw [N21_2.restrictField_trans hle (by show points _ ⊆ points hWin; rw [hpW]; exact M.up) g] at h1
    rw [h1]
    unfold coordField
    rw [N21_2.restrictField_pullAdd hle (by rw [hpW]; exact M.diff) (by rw [hpW]; exact M.inj.mono subset_union_left) (by rw [hpW]; exact fun z hz => M.maps hz)
      (by rw [hpW]; exact continuousOn_const.mul M.lift.1)]
    refine N4_6FieldRead.pullAdd_congr_on h (fun z hz => ?_) fun z hz => ?_
    · rw [hp] at hz; exact (hhalf z hz).symm
    · rw [hp] at hz; show -chi k * α z = -chi k * (ϑ z).im; rw [t4 z hz]
  obtain ⟨t₁, ht₁, σ, s0, s1, s2, s3, s4, -⟩ := hR _ _ _ _ _ _ hX.base.self hY.base.self ho G ϑ R hR0 g1 g2 (by rw [g3 0 (by simp) (by simpa using hR0), h00])
    (fun z hz => by rw [hhalf z hz]; exact M.maps (D1 hz)) t1 t2 (fun x hx => ⟨by rw [hreal x hx]; exact (M.real x (D2 (abs_lt.1 hx))).1, t3 x hx⟩)
    (fun s y hy hyR => by
      by_contra hne
      exact (M.marks y (D2 (abs_lt.1 hyR)) hne).1 (N6_3Fin.sites_marks hy))
    (fun s y hy u hu hyu => by
      by_contra hne
      have hu0 : u ≠ 0 := fun e => hne (by rw [hyu, e, hreal 0 (by rwa [abs_zero]), Complex.ofReal_zero, h00, Complex.zero_re])
      refine (M.marks u (D2 (abs_lt.1 hu)) hu0).2 ?_
      rw [← hreal u hu, ← hyu]; exact N6_3Fin.sites_marks hy) hf (R / 2) ⟨by positivity, by linarith⟩
  refine ⟨t₁, ht₁, σ, s0, s1, s2, s3, fun u hu => ?_⟩
  obtain ⟨z, z1, z2, z3, z4⟩ := s4 u hu
  refine ⟨z, ?_, z3, by rw [z4, g3 z z1 z2]⟩
  rcases z1.lt_or_eq with h3 | h3
  · exact Or.inl (D1 ⟨h3, mem_ball_zero_iff.2 z2⟩)
  · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [← h3])
    refine Or.inr ⟨z.re, D2 (abs_lt.1 ?_), e⟩
    rw [← e, Complex.norm_real, Real.norm_eq_abs] at z2; exact z2

end IGBlueprint.Lib.N72_8Fin.Tlg
