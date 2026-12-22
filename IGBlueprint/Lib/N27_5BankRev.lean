import IGBlueprint.Lib.N27_5BankSame
import IGBlueprint.Lib.N27_5BankSides

/-! 27.5 banks: two lines which traverse one arc in opposite directions. -/

open Set Filter Topology Complex Metric Function MeasureTheory
open InteractingSLE.Orientation InteractingSLE.Foundations.ThetaCurve
open scoped Real ComplexConjugate

local notation "I01" => unitInterval

namespace IGBlueprint.Lib.N27_5

/-- A continuous logarithm on a closed interval. -/
theorem exists_log_Icc {f : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {w : ℂ} (hw : ∀ x ∈ Icc a b, f x ≠ w) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc a b) ∧ ∀ x ∈ Icc a b, exp (L x) = f x - w := by
  have hba : 0 < b - a := by linarith
  have hm : MapsTo (fun s : ℝ => a + (b - a) * s) (Icc 0 1) (Icc a b) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨L, hL, he⟩ := exists_lift (γ := fun s : ℝ => f (a + (b - a) * s)) (w := w)
    (hf.comp (by fun_prop) hm) fun s hs => hw _ (hm hs)
  have hn : MapsTo (fun x : ℝ => (x - a) / (b - a)) (Icc a b) (Icc 0 1) := fun x hx =>
    ⟨div_nonneg (by linarith [hx.1]) hba.le, (div_le_one hba).2 (by linarith [hx.2])⟩
  refine ⟨fun x => L ((x - a) / (b - a)), hL.comp (by fun_prop) hn, fun x hx => ?_⟩
  have h := he _ (hn hx)
  rwa [show a + (b - a) * ((x - a) / (b - a)) = x by
    have := hba.ne'
    field_simp
    ring] at h

/-- A continuous strictly increasing angle along a positively traversed piece of the circle. -/
theorem exists_angle {σ : ℝ → ℂ} (hσc : ContinuousOn σ (Ioo (-1) 1))
    (hσ1 : ∀ x ∈ Ioo (-1 : ℝ) 1, ‖σ x‖ = 1)
    (hσd : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ k : ℝ, 0 < k ∧ HasDerivAt σ (σ x * (k * I)) x)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc (-c) c) ∧ StrictMonoOn θ (Icc (-c) c) ∧
      ∀ x ∈ Icc (-c) c, exp (θ x * I) = σ x := by
  have hsub : Icc (-c) c ⊆ Ioo (-1) 1 := Icc_subset_Ioo (by linarith) hc1
  have hne : ∀ x ∈ Ioo (-1 : ℝ) 1, σ x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 (by rw [hσ1 x hx]; exact one_ne_zero)
  obtain ⟨L, hL, he⟩ := exists_log_Icc (f := σ) (w := 0) (show -c < c by linarith)
    (hσc.mono hsub) fun x hx => hne x (hsub hx)
  set θ : ℝ → ℝ := fun x => (L x).im with hθ
  have hθc : ContinuousOn θ (Icc (-c) c) := continuous_im.comp_continuousOn hL
  have hθe : ∀ x ∈ Icc (-c) c, exp (θ x * I) = σ x := by
    intro x hx
    have h := he x hx
    rw [sub_zero] at h
    have h1 : (L x).re = 0 := by
      have h2 := congrArg norm h
      rw [norm_exp, hσ1 x (hsub hx)] at h2
      exact Real.exp_eq_one_iff _ |>.1 h2
    have h3 : L x = θ x * I := Complex.ext (by simp [h1]) (by simp [hθ])
    rw [← h3, h]
  refine ⟨θ, hθc, ?_, hθe⟩
  have hd : ∀ x ∈ Ioo (-c) c, ∃ k : ℝ, 0 < k ∧ HasDerivAt θ k x := by
    intro x hx
    have hxI : x ∈ Icc (-c) c := Ioo_subset_Icc_self hx
    obtain ⟨k, hk, hσk⟩ := hσd x (hsub hxI)
    have hx0 := hne x (hsub hxI)
    have hr : HasDerivAt (fun y => σ y / σ x) (k * I) x := by
      refine (hσk.div_const (σ x)).congr_deriv ?_
      field_simp
    have h1 : σ x / σ x = 1 := div_self hx0
    have hlog : HasDerivAt (fun y => log (σ y / σ x)) (k * I) x := by
      have h := hr.clog_real (by rw [h1]; exact one_mem_slitPlane)
      rwa [h1, div_one] at h
    have harg : HasDerivAt (fun y => θ x + (log (σ y / σ x)).im) k x := by
      have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hlog).const_add (θ x)
      refine h.congr_deriv ?_
      simp
    refine ⟨k, hk, harg.congr_of_eventuallyEq ?_⟩
    have hcx : ContinuousAt θ x := hθc.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hnear : ∀ᶠ y in 𝓝 x, |θ y - θ x| < π := by
      have h := (hcx.sub_const (θ x)).abs
      have h' : |θ x - θ x| < π := by rw [sub_self, abs_zero]; exact Real.pi_pos
      exact h.eventually (Iio_mem_nhds h')
    filter_upwards [hnear, Ioo_mem_nhds hx.1 hx.2] with y hy hyc
    have h2 : σ y / σ x = exp (((θ y - θ x : ℝ) : ℂ) * I) := by
      rw [← hθe y (Ioo_subset_Icc_self hyc), ← hθe x hxI, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    have h3 : (log (σ y / σ x)).im = θ y - θ x := by
      rw [h2, Complex.log_exp]
      · simp
      · simpa using (abs_lt.1 hy).1
      · simpa using (abs_lt.1 hy).2.le
    rw [h3]; ring
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hθc fun x hx => ?_
  rw [interior_Icc] at hx
  obtain ⟨k, hk, h⟩ := hd x hx
  rw [h.deriv]; exact hk

/-- A homeomorphism of the plane does not take an unbounded set to a bounded one. -/
theorem unbounded_image (F : ℂ ≃ₜ ℂ) {S : Set ℂ} (hS : ¬ Bornology.IsBounded S) :
    ¬ Bornology.IsBounded (F '' S) := by
  intro h
  have h1 : IsCompact (F.symm '' closure (F '' S)) :=
    h.isCompact_closure.image F.symm.continuous
  refine hS (h1.isBounded.subset fun v hv => ?_)
  exact ⟨F v, subset_closure (mem_image_of_mem F hv), F.symm_apply_apply v⟩

theorem unbounded_lower : ¬ Bornology.IsBounded {w : ℂ | w.im < 0} := by
  intro h
  obtain ⟨R, hR⟩ := h.subset_closedBall 0
  have hm : (-((|R| + 1 : ℝ) : ℂ) * I) ∈ {w : ℂ | w.im < 0} := by
    change (-((|R| + 1 : ℝ) : ℂ) * I).im < 0
    simp
    linarith [abs_nonneg R]
  have h1 := mem_closedBall_zero_iff.1 (hR hm)
  rw [norm_mul, norm_neg, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h1
  linarith [le_abs_self R]

/-- The winding numbers of the loop `g` of a half disk around one point inside and one point
of the reflected half disk. -/
theorem winding_two (F : ℂ ≃ₜ ℂ) {δ : ℝ} {g : ℂ → ℂ} (hgc : ContinuousOn g (closedBall 0 1))
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hgb : g '' ball 0 1 = F '' halfBall δ) (hδ : 0 < δ)
    (hgs : g '' sphere 0 1 = F '' frontier (halfBall δ)) {w w' : ℂ}
    (hw : w ∈ F '' halfBall δ) (hw' : w'.im < 0) :
    windNum (fun t : ℝ => g (circleMap 0 1 (2 * π * t))) w = 1 ∧
      windNum (fun t : ℝ => g (circleMap 0 1 (2 * π * t))) (F w') = 0 := by
  constructor
  · rw [← hgb] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact windNum_comp_circleMap_one_eq_one hgc hgd hgi hz
  · have hsph : ∀ t : ℝ, circleMap 0 1 (2 * π * t) ∈ sphere (0 : ℂ) 1 := fun t =>
      circleMap_mem_sphere 0 zero_le_one _
    have hc : Continuous fun t : ℝ => g (circleMap 0 1 (2 * π * t)) :=
      hgc.comp_continuous (by fun_prop) fun t => sphere_subset_closedBall (hsph t)
    refine windNum_eq_zero_of_isPreconnected (S := F '' {v : ℂ | v.im < 0}) hc.continuousOn ?_
      ((convex_halfSpace_im_lt 0).isPreconnected.image _ F.continuous.continuousOn)
      (unbounded_image F unbounded_lower) ?_ (mem_image_of_mem F hw')
    · simp only [mul_zero, mul_one]
      have h := periodic_circleMap 0 1 0
      rw [zero_add] at h
      rw [h]
    · rw [Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨t, -, e⟩
      have h1 : F v ∈ F '' frontier (halfBall δ) := by
        rw [← hgs, ← e]; exact mem_image_of_mem g (hsph t)
      have h2 := F.injective.mem_set_image.1 h1
      exact absurd ((mem_frontier_halfBall hδ v).1 h2).1.1 (not_le.2 hv)

/-- The two sides of the diameter are traversed in opposite directions. -/
theorem opposite_sides (F : ℂ ≃ₜ ℂ) {δ : ℝ} (hδ : 0 < δ) {g g' : ℂ → ℂ}
    (hgc : ContinuousOn g (closedBall 0 1)) (hgd : DifferentiableOn ℂ g (ball 0 1))
    (hgi : InjOn g (closedBall 0 1)) (hgb : g '' ball 0 1 = F '' halfBall δ)
    (hgs : g '' sphere 0 1 = F '' frontier (halfBall δ))
    (hgc' : ContinuousOn g' (closedBall 0 1)) (hgd' : DifferentiableOn ℂ g' (ball 0 1))
    (hgi' : InjOn g' (closedBall 0 1))
    (hgb' : g' '' ball 0 1 = (conjCLE.toHomeomorph.trans F) '' halfBall δ)
    (hgs' : g' '' sphere 0 1 = (conjCLE.toHomeomorph.trans F) '' frontier (halfBall δ))
    {ε ε' : ℝ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hW : ∀ w : ℂ, w ∉ F '' frontier (halfBall δ) → ∀ M N : ℝ → ℂ,
      ContinuousOn M (Icc (-δ) δ) → (∀ x ∈ Icc (-δ) δ, exp (M x) = F (x : ℂ) - w) →
      ContinuousOn N (Icc 0 π) → (∀ ψ ∈ Icc (0 : ℝ) π, exp (N ψ) = F (δ * exp (ψ * I)) - w) →
      (windNum (fun t : ℝ => g (circleMap 0 1 (2 * π * t))) w : ℂ) * (2 * π * I) =
        ε * ((M δ - M (-δ)) + (N π - N 0)))
    (hW' : ∀ w : ℂ, w ∉ (conjCLE.toHomeomorph.trans F) '' frontier (halfBall δ) → ∀ M N : ℝ → ℂ,
      ContinuousOn M (Icc (-δ) δ) →
      (∀ x ∈ Icc (-δ) δ, exp (M x) = (conjCLE.toHomeomorph.trans F) (x : ℂ) - w) →
      ContinuousOn N (Icc 0 π) →
      (∀ ψ ∈ Icc (0 : ℝ) π,
        exp (N ψ) = (conjCLE.toHomeomorph.trans F) (δ * exp (ψ * I)) - w) →
      (windNum (fun t : ℝ => g' (circleMap 0 1 (2 * π * t))) w : ℂ) * (2 * π * I) =
        ε' * ((M δ - M (-δ)) + (N π - N 0))) :
    ε' = -ε := by
  have hπ := Real.pi_pos
  set F' : ℂ ≃ₜ ℂ := conjCLE.toHomeomorph.trans F with hF'
  have hF'a : ∀ v, F' v = F (conj v) := fun v => rfl
  have hF'r : ∀ x : ℝ, F' x = F x := fun x => by rw [hF'a, conj_ofReal]
  set p : ℂ := (δ / 2 : ℝ) * I with hp
  have hpim : p.im = δ / 2 := by simp [hp]
  have hpn : ‖p‖ = δ / 2 := by
    rw [hp, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
  have hpC : p ∈ halfBall δ :=
    ⟨mem_ball_zero_iff.2 (by rw [hpn]; linarith), show 0 < p.im by rw [hpim]; exact half_pos hδ⟩
  have hpim' : (conj p).im < 0 := by rw [conj_im, hpim]; linarith
  have hfr : ∀ v : ℂ, v.im < 0 → v ∉ frontier (halfBall δ) := fun v hv h =>
    absurd ((mem_frontier_halfBall hδ v).1 h).1.1 (not_le.2 hv)
  have hpfr : p ∉ frontier (halfBall δ) := fun h => by
    rw [(isOpen_halfBall δ).frontier_eq] at h
    exact h.2 hpC
  set w1 : ℂ := F p with hw1
  set w2 : ℂ := F (conj p) with hw2
  have hw1f : w1 ∉ F '' frontier (halfBall δ) := fun h => hpfr (F.injective.mem_set_image.1 h)
  have hw2f : w2 ∉ F '' frontier (halfBall δ) := fun h =>
    hfr _ hpim' (F.injective.mem_set_image.1 h)
  have hw1f' : w1 ∉ F' '' frontier (halfBall δ) := by
    rintro ⟨v, hv, e⟩
    rw [hF'a] at e
    have h1 : conj v = p := F.injective e
    have h2 : v = conj p := by rw [← h1, conj_conj]
    exact hfr _ hpim' (h2 ▸ hv)
  have hw2f' : w2 ∉ F' '' frontier (halfBall δ) := by
    rintro ⟨v, hv, e⟩
    rw [hF'a] at e
    have h1 : conj v = conj p := F.injective e
    have h2 : v = p := by rw [← conj_conj v, h1, conj_conj]
    exact hpfr (h2 ▸ hv)
  -- the points of the diameter and of the two semicircles avoid `w1` and `w2`
  have hpn' : ‖conj p‖ = δ / 2 := by rw [RCLike.norm_conj, hpn]
  have hne : ∀ (v q : ℂ), ‖q‖ = δ / 2 → q.im ≠ 0 → (‖v‖ = δ ∨ v.im = 0) → F v ≠ F q := by
    intro v q hq hqi hv h
    have h1 := F.injective h
    rcases hv with hv | hv
    · rw [h1, hq] at hv; linarith
    · rw [h1] at hv; exact hqi hv
  have hpi0 : p.im ≠ 0 := by rw [hpim]; positivity
  have hpi0' : (conj p).im ≠ 0 := hpim'.ne
  have harcn : ∀ ψ : ℝ, ‖(δ : ℂ) * exp (ψ * I)‖ = δ := fun ψ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, norm_exp_ofReal_mul_I,
      mul_one]
  have hlogs : ∀ q : ℂ, ‖q‖ = δ / 2 → q.im ≠ 0 → ∃ M N N' : ℝ → ℂ,
      ContinuousOn M (Icc (-δ) δ) ∧ (∀ x ∈ Icc (-δ) δ, exp (M x) = F (x : ℂ) - F q) ∧
      ContinuousOn N (Icc 0 π) ∧ (∀ ψ ∈ Icc (0 : ℝ) π, exp (N ψ) = F (δ * exp (ψ * I)) - F q) ∧
      ContinuousOn N' (Icc 0 π) ∧
      (∀ ψ ∈ Icc (0 : ℝ) π, exp (N' ψ) = F' (δ * exp (ψ * I)) - F q) := by
    intro q hq hqi
    obtain ⟨M, hMc, hMe⟩ := exists_log_Icc (f := fun x : ℝ => F x) (w := F q)
      (show -δ < δ by linarith) (F.continuous.comp continuous_ofReal).continuousOn
      (fun x _ => hne _ _ hq hqi (Or.inr (ofReal_im x)))
    obtain ⟨N, hNc, hNe⟩ := exists_log_Icc (f := fun ψ : ℝ => F (δ * exp (ψ * I))) (w := F q)
      hπ (F.continuous.comp (by fun_prop)).continuousOn
      (fun ψ _ => hne _ _ hq hqi (Or.inl (harcn ψ)))
    obtain ⟨N', hNc', hNe'⟩ := exists_log_Icc (f := fun ψ : ℝ => F' (δ * exp (ψ * I)))
      (w := F q) hπ (F'.continuous.comp (by fun_prop)).continuousOn
      (fun ψ _ => by
        rw [hF'a]
        exact hne _ _ hq hqi (Or.inl (by rw [RCLike.norm_conj, harcn])))
    exact ⟨M, N, N', hMc, hMe, hNc, hNe, hNc', hNe'⟩
  obtain ⟨M1, N1, N1', hM1c, hM1e, hN1c, hN1e, hN1c', hN1e'⟩ := hlogs p hpn hpi0
  obtain ⟨M2, N2, N2', hM2c, hM2e, hN2c, hN2e, hN2c', hN2e'⟩ := hlogs (conj p) hpn' hpi0'
  obtain ⟨a1, a2⟩ := winding_two F hgc hgd hgi hgb hδ hgs (w := w1) (w' := conj p)
    (mem_image_of_mem F hpC) hpim'
  have hb : windNum (fun t : ℝ => g' (circleMap 0 1 (2 * π * t))) w2 = 1 ∧
      windNum (fun t : ℝ => g' (circleMap 0 1 (2 * π * t))) w1 = 0 := by
    have hw2' : w2 = F' p := by rw [hF'a]
    have hw1' : w1 = F' (conj p) := by rw [hF'a, conj_conj]
    have h := winding_two F' hgc' hgd' hgi' hgb' hδ hgs' (w := w2) (w' := conj p)
      (hw2' ▸ mem_image_of_mem F' hpC) hpim'
    rwa [← hw1'] at h
  obtain ⟨b2, b1⟩ := hb
  have e11 := hW w1 hw1f M1 N1 hM1c hM1e hN1c hN1e
  have e12 := hW w2 hw2f M2 N2 hM2c hM2e hN2c hN2e
  have e21 := hW' w1 hw1f' M1 N1' hM1c (fun x hx => by rw [hF'r]; exact hM1e x hx) hN1c' hN1e'
  have e22 := hW' w2 hw2f' M2 N2' hM2c (fun x hx => by rw [hF'r]; exact hM2e x hx) hN2c' hN2e'
  rw [a1] at e11
  rw [show windNum (fun t : ℝ => g (circleMap 0 1 (2 * π * t))) w2 = 0 from a2] at e12
  rw [b1] at e21
  rw [b2] at e22
  push_cast at e11 e12 e21 e22
  -- the full circle
  have hfull : ∀ (w : ℂ) (M N N' : ℝ → ℂ), ContinuousOn N (Icc 0 π) →
      (∀ ψ ∈ Icc (0 : ℝ) π, exp (N ψ) = F (δ * exp (ψ * I)) - w) → ContinuousOn N' (Icc 0 π) →
      (∀ ψ ∈ Icc (0 : ℝ) π, exp (N' ψ) = F' (δ * exp (ψ * I)) - w) →
      (∀ t : ℝ, F (δ * exp ((2 * π * t : ℝ) * I)) ≠ w) →
      (windNum (fun t : ℝ => F (δ * exp ((2 * π * t : ℝ) * I))) w : ℂ) * (2 * π * I) =
        (N π - N 0) - (N' π - N' 0) := by
    intro w M N N' hNc hNe hNc' hNe' hav
    set Γ : ℝ → ℂ := fun t => F (δ * exp ((2 * π * t : ℝ) * I)) with hΓ
    have hΓc : Continuous Γ := F.continuous.comp (by fun_prop)
    have hmπ : π ∈ Icc (0 : ℝ) π := right_mem_Icc.2 hπ.le
    set L : ℝ → ℂ := fun s => if s ≤ 1 / 2 then N (2 * π * s)
      else N' (2 * π - 2 * π * s) + (N π - N' π) with hL
    have h1 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 2 * π * s ∈ Icc (0 : ℝ) π := fun s hs => by
      have := mul_le_mul_of_nonneg_left hs.2 Real.two_pi_pos.le
      exact ⟨mul_nonneg Real.two_pi_pos.le hs.1, by linarith⟩
    have h2 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, 2 * π - 2 * π * s ∈ Icc (0 : ℝ) π := fun s hs => by
      have h3 := mul_le_mul_of_nonneg_left hs.1 Real.two_pi_pos.le
      have h4 := mul_le_mul_of_nonneg_left hs.2 Real.two_pi_pos.le
      exact ⟨by linarith, by linarith⟩
    have hLc : ContinuousOn L (Icc 0 1) := by
      have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
        (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
      rw [e]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine (hNc.comp (f := fun s => 2 * π * s) (by fun_prop) h1).congr fun s hs => ?_
        simp only [hL, if_pos hs.2, Function.comp]
      · refine ((hNc'.comp (f := fun s => 2 * π - 2 * π * s) (by fun_prop) h2).add
          continuousOn_const (g := fun _ => N π - N' π)).congr fun s hs => ?_
        rcases hs.1.eq_or_lt with h | h
        · have e1 : 2 * π * s = π := by rw [← h]; ring
          have e2 : 2 * π - 2 * π * s = π := by rw [e1]; ring
          simp only [hL, if_pos h.ge, Function.comp, Pi.add_apply, e1, e2,
            show 2 * π - π = π by ring]
          ring
        · simp only [hL, if_neg (not_le.2 h), Function.comp, Pi.add_apply]
    have hone : exp (N π - N' π) = 1 := by
      rw [Complex.exp_sub, hNe π hmπ, hNe' π hmπ, hF'a, exp_pi_mul_I]
      have : conj ((δ : ℂ) * (-1)) = (δ : ℂ) * (-1) := by rw [map_mul, conj_ofReal, map_neg, map_one]
      rw [this, div_self]
      refine sub_ne_zero.2 fun h => ?_
      refine hav (1 / 2) ?_
      rw [show 2 * π * (1 / 2) = π by ring, exp_pi_mul_I]
      exact h
    have hLe : ∀ s ∈ Icc (0 : ℝ) 1, exp (L s) = Γ s - w := by
      intro s hs
      by_cases h : s ≤ 1 / 2
      · simp only [hL, if_pos h]
        exact hNe _ (h1 s ⟨hs.1, h⟩)
      · simp only [hL, if_neg h]
        have hs' : s ∈ Icc (1 / 2 : ℝ) 1 := ⟨(not_le.1 h).le, hs.2⟩
        rw [Complex.exp_add, hone, mul_one, hNe' _ (h2 s hs'), hF'a]
        have : conj ((δ : ℂ) * exp ((2 * π - 2 * π * s : ℝ) * I)) =
            δ * exp ((2 * π * s : ℝ) * I) := by
          rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
          congr 1
          rw [show ((2 * π - 2 * π * s : ℝ) : ℂ) * -I =
              ((2 * π * s : ℝ) : ℂ) * I + -(2 * π * I) by push_cast; ring,
            Complex.exp_add, Complex.exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
        rw [this]
    have hloop : Γ 0 = Γ 1 := by
      simp only [hΓ, mul_zero, mul_one, ofReal_zero, zero_mul, exp_zero]
      rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I, mul_one]
    have hspec := windNum_spec (γ := Γ) (w := w) hΓc.continuousOn (fun t _ => hav t) hloop
      (L := L) hLc hLe
    rw [← hspec]
    have e0 : L 0 = N 0 := by
      simp only [hL, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero]
    have e1 : L 1 = N' 0 + (N π - N' π) := by
      simp only [hL, if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num), mul_one, sub_self]
    rw [e0, e1]; ring
  have hav : ∀ q : ℂ, ‖q‖ = δ / 2 → q.im ≠ 0 → ∀ t : ℝ,
      F (δ * exp ((2 * π * t : ℝ) * I)) ≠ F q := fun q hq hqi t =>
    hne _ _ hq hqi (Or.inl (harcn _))
  have f1 := hfull w1 M1 N1 N1' hN1c hN1e hN1c' hN1e' (hav p hpn hpi0)
  have f2 := hfull w2 M2 N2 N2' hN2c hN2e hN2c' hN2e' (hav _ hpn' hpi0')
  have hsame : windNum (fun t : ℝ => F (δ * exp ((2 * π * t : ℝ) * I))) w1 =
      windNum (fun t : ℝ => F (δ * exp ((2 * π * t : ℝ) * I))) w2 := by
    have hc : Continuous fun t : ℝ => F (δ * exp ((2 * π * t : ℝ) * I)) :=
      F.continuous.comp (by fun_prop)
    refine windNum_eq_of_isPreconnected (S := F '' ball 0 δ) hc.continuousOn ?_
      ((convex_ball (0 : ℂ) δ).isPreconnected.image _ F.continuous.continuousOn) ?_
      (mem_image_of_mem F (mem_ball_zero_iff.2 (by rw [hpn]; linarith)))
      (mem_image_of_mem F (mem_ball_zero_iff.2 (by rw [hpn']; linarith)))
    · simp only [mul_zero, mul_one, ofReal_zero, zero_mul, exp_zero]
      rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I, mul_one]
    · rw [Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨t, -, e⟩
      have h1 := F.injective e
      rw [mem_ball_zero_iff, ← h1, harcn] at hv
      exact lt_irrefl _ hv
  rw [hsame] at f1
  have hkey : (2 * π * I : ℂ) * (ε + ε') = 0 := by
    have hee : (ε : ℂ) * ε = 1 := by
      rcases hε with h | h <;> rw [h] <;> simp
    have hee' : (ε' : ℂ) * ε' = 1 := by
      rcases hε' with h | h <;> rw [h] <;> simp
    have g1 : (N1 π - N1 0) - (N1' π - N1' 0) = ε * (2 * π * I) := by
      have h0 : (ε' : ℂ) ≠ 0 := fun h => by rw [h, zero_mul] at hee'; exact zero_ne_one hee'
      have h3 : (M1 δ - M1 (-δ)) + (N1' π - N1' 0) = 0 :=
        (mul_eq_zero.1 (e21.symm.trans (zero_mul _))).resolve_left h0
      linear_combination (-(ε : ℂ)) * e11 - h3 -
        ((M1 δ - M1 (-δ)) + (N1 π - N1 0)) * hee
    have g2 : (N2 π - N2 0) - (N2' π - N2' 0) = -(ε' * (2 * π * I)) := by
      have h0 : (ε : ℂ) ≠ 0 := fun h => by rw [h, zero_mul] at hee; exact zero_ne_one hee
      have h3 : (M2 δ - M2 (-δ)) + (N2 π - N2 0) = 0 :=
        (mul_eq_zero.1 (e12.symm.trans (zero_mul _))).resolve_left h0
      linear_combination h3 + (ε' : ℂ) * e22 +
        ((M2 δ - M2 (-δ)) + (N2' π - N2' 0)) * hee'
    linear_combination -g1 + g2 - f1 + f2
  have h2 : (ε : ℂ) + ε' = 0 := (mul_eq_zero.1 hkey).resolve_left two_pi_I_ne_zero
  have h3 : ε + ε' = 0 := by exact_mod_cast h2
  linarith

/-! ### The chart of one side -/

/-- A half disk chart of one side of a straightened arc, whose flat side follows the arc near a
prescribed point, with the direction in which it runs along the arc. -/
theorem exists_side_chart {c : ℚ × ℚ} {ρ : ℚ} (hρ : 0 < (ρ : ℝ)) {K : Set ℂ} (hK : IsClosed K)
    (hKc : IsPreconnected K) {z : ℂ} (hzK : z ∈ K) (hzD : z ∉ ball (qpt c) (ρ : ℝ))
    (F : ℂ ≃ₜ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hup : ∀ v ∈ halfBall δ, F v ∈ ball (qpt c) (ρ : ℝ) \ K)
    (hdi : ∀ x : ℝ, |x| < δ → F x ∈ ball (qpt c) (ρ : ℝ) ∧ F x ∈ K)
    {r η : ℝ} (hr : |r| < δ) (hη : 0 < η) :
    ∃ (a : ℚ × ℚ) (rot sc : ℚ), 0 < sc ∧ qpt a ∈ ball (qpt c) (ρ : ℝ) \ K ∧
      F 0 ∈ closure (connectedComponentIn (ball (qpt c) (ρ : ℝ) \ K) (qpt a)) ∧
      bankChart (ball (qpt c) (ρ : ℝ) \ K) 1 (bankMap K ⟨c, ρ, a, rot, sc⟩) ∧
      ∃ (g : ℂ → ℂ) (ε : ℝ) (t : ℝ → ℝ),
        ContinuousOn g (closedBall 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
        InjOn g (closedBall 0 1) ∧ g '' ball 0 1 = F '' halfBall δ ∧
        g '' sphere 0 1 = F '' frontier (halfBall δ) ∧ (ε = 1 ∨ ε = -1) ∧
        (∀ w : ℂ, w ∉ F '' frontier (halfBall δ) → ∀ M N : ℝ → ℂ,
          ContinuousOn M (Icc (-δ) δ) → (∀ x ∈ Icc (-δ) δ, exp (M x) = F (x : ℂ) - w) →
          ContinuousOn N (Icc 0 π) →
          (∀ ψ ∈ Icc (0 : ℝ) π, exp (N ψ) = F (δ * exp (ψ * I)) - w) →
          (windNum (fun t : ℝ => g (circleMap 0 1 (2 * π * t))) w : ℂ) * (2 * π * I) =
            ε * ((M δ - M (-δ)) + (N π - N 0))) ∧
        ContinuousOn t (Ioo (-1) 1) ∧ StrictMonoOn (fun x => ε * t x) (Ioo (-1) 1) ∧
        (∀ x ∈ Ioo (-1 : ℝ) 1, |t x| < δ ∧ |t x - r| < η) ∧
        ∀ x ∈ Ioo (-1 : ℝ) 1,
          Tendsto (bankMap K ⟨c, ρ, a, rot, sc⟩) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (F (t x))) := by
  set D : Set ℂ := ball (qpt c) (ρ : ℝ) with hD
  set C : Set ℂ := halfBall δ with hC
  set W : Set ℂ := F '' C with hW
  have hWD : W ⊆ D \ K := by
    rintro _ ⟨v, hv, rfl⟩
    exact hup v hv
  have hWo : IsOpen W := F.isOpenMap _ (isOpen_halfBall δ)
  have hWc : IsPreconnected W :=
    ((convex_ball (0 : ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      F.continuous.continuousOn
  have hWne : W.Nonempty := by
    refine ⟨F ((δ / 2 : ℝ) * Complex.I), _, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · change 0 < (((δ / 2 : ℝ) : ℂ) * Complex.I).im
      simp; linarith
  obtain ⟨a, haW⟩ := exists_rat_point hWo hWne
  have haD : qpt a ∈ D \ K := hWD haW
  set V : Set ℂ := connectedComponentIn (D \ K) (qpt a) with hV
  have hWV : W ⊆ V := hWc.subset_connectedComponentIn haW hWD
  have hVo : IsOpen V := (isOpen_ball.sdiff hK).connectedComponentIn
  have hVD : V ⊆ D \ K := connectedComponentIn_subset _ _
  have hVne : V ≠ univ := fun h => unbounded_compl_ball (qpt c) ρ <| by
    have : Bornology.IsBounded (univ : Set ℂ) :=
      isBounded_ball.subset (h ▸ hVD.trans sdiff_subset)
    exact this.subset (subset_univ _)
  have hex := exists_diskMap hVo isPreconnected_connectedComponentIn
    (mem_connectedComponentIn haD) hVne
    (fun b hb => pocket_compl hρ hK hKc hzK hzD b hb haD)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = riemannAt V (qpt a) := ⟨_, rfl⟩
  have hφs : DifferentiableOn ℂ φ (ball 0 1) ∧ BijOn φ (ball 0 1) V ∧ φ 0 = qpt a ∧
      0 < (deriv φ 0).re ∧ (deriv φ 0).im = 0 := by
    rw [hφ]
    exact Classical.epsilon_spec (p := fun φ : ℂ → ℂ => DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      BijOn φ (Metric.ball 0 1) V ∧ φ 0 = qpt a ∧ 0 < (deriv φ 0).re ∧ (deriv φ 0).im = 0) hex
  obtain ⟨g, hgc, hgi, hgd, hgb, hgs⟩ := exists_half_domain F hδ
  have hgb' : g '' ball 0 1 = F '' C := hgb
  have hgs' : g '' sphere 0 1 = F '' frontier C := hgs
  have hgm : MapsTo g (ball 0 1) V := fun v hv =>
    hWV (hgb'.subset (mem_image_of_mem g hv) : g v ∈ W)
  obtain ⟨ε, hε, hdir, hwind⟩ := side_direction F hδ hgc hgi hgs'
  have hrf : (r : ℂ) ∈ frontier C := (mem_frontier_halfBall hδ _).2
    ⟨⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact hr.le⟩, Or.inl (ofReal_im r)⟩
  obtain ⟨ζ, hζs, hζ⟩ : F r ∈ g '' sphere 0 1 := hgs' ▸ mem_image_of_mem F hrf
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζs
  set U : Set ℂ := F '' (ball 0 δ ∩ ball (r : ℂ) η) with hU
  set O : Set ℂ := {v | v ∈ closedBall (0 : ℂ) 1 → g v ∈ U} with hO
  have hOn : O ∈ 𝓝 ζ := by
    have h1 : g ζ ∈ U := by
      rw [hζ]
      refine mem_image_of_mem F ⟨mem_ball_zero_iff.2 ?_, mem_ball_self hη⟩
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hr
    exact mem_nhdsWithin_iff_eventually.1
      ((hgc ζ (sphere_subset_closedBall hζs)).preimage_mem_nhdsWithin
        ((F.isOpenMap _ (isOpen_ball.inter isOpen_ball)).mem_nhds h1))
  -- boundary points near `ζ` come from the diameter
  have hflat : ∀ v ∈ O, ‖v‖ = 1 → ∃ y : ℝ, |y| < δ ∧ |y - r| < η ∧ g v = F y := by
    intro v hvO hv
    obtain ⟨u, ⟨hu, hur⟩, e⟩ := hvO (mem_closedBall_zero_iff.2 hv.le)
    have huf : F u ∈ F '' frontier C := by
      rw [e, ← hgs']; exact mem_image_of_mem g (mem_sphere_zero_iff_norm.2 hv)
    have huf' : u ∈ frontier C := F.injective.mem_set_image.1 huf
    have hun : ‖u‖ < δ := mem_ball_zero_iff.1 hu
    have hui : u.im = 0 := ((mem_frontier_halfBall hδ u).1 huf').2.resolve_right hun.ne
    have hur' : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [hui])
    refine ⟨u.re, (Complex.abs_re_le_norm u).trans_lt hun, ?_, by rw [← e, ← hur']⟩
    rw [mem_ball, dist_eq_norm, hur', ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hur
    exact hur
  obtain ⟨rot, sc, hsc, σ, hσc, hσi, hσ, hlim, hσd⟩ := exists_boundary_chart hVo hφs.1 hφs.2.1
    hgc hgi hgd hgm hζ1 hOn (fun v hv h1 h2 => by
      obtain ⟨y, hy, -, e⟩ := hflat v hv h1
      exact (hVD h2).2 (e ▸ (hdi y hy).2))
  have hsc' : (0 : ℝ) < sc := by exact_mod_cast hsc
  have hσS : MapsTo σ (Ioo (-1) 1) (closedBall (0 : ℂ) 1) := fun x hx =>
    mem_closedBall_zero_iff.2 (hσ x hx).2.le
  set t : ℝ → ℝ := fun x => (F.symm (g (σ x))).re with ht
  have htv : ∀ x ∈ Ioo (-1 : ℝ) 1, |t x| < δ ∧ |t x - r| < η ∧ g (σ x) = F (t x) := by
    intro x hx
    obtain ⟨y, hy, hyr, e⟩ := hflat _ (hσ x hx).1 (hσ x hx).2
    have h : t x = y := by simp only [ht, e, F.symm_apply_apply, ofReal_re]
    rw [h]; exact ⟨hy, hyr, e⟩
  have htc : ContinuousOn t (Ioo (-1) 1) :=
    continuous_re.comp_continuousOn (F.symm.continuous.comp_continuousOn (hgc.comp hσc hσS))
  have hmono : StrictMonoOn (fun x => ε * t x) (Ioo (-1) 1) := by
    intro x hx y hy hxy
    obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt (abs_lt.2 hx) (abs_lt.2 hy))
    have hxb : |x| < b := (le_max_left _ _).trans_lt hb1
    have hyb : |y| < b := (le_max_right _ _).trans_lt hb1
    have hb0 : 0 < b := (abs_nonneg x).trans_lt hxb
    obtain ⟨θ, hθc, hθm, hθe⟩ := exists_angle hσc (fun x hx => (hσ x hx).2) hσd hb0 hb2
    have hsub : Icc (-b) b ⊆ Ioo (-1) 1 := Icc_subset_Ioo (by linarith) hb2
    exact hdir (Icc (-b) b) ordConnected_Icc θ t hθc hθm (fun x hx => (htv x (hsub hx)).1)
      (fun x hx => by rw [hθe x hx]; exact (htv x (hsub hx)).2.2)
      ⟨(abs_lt.1 hxb).1.le, (abs_lt.1 hxb).2.le⟩ ⟨(abs_lt.1 hyb).1.le, (abs_lt.1 hyb).2.le⟩ hxy
  have hbm : bankMap K ⟨c, ρ, a, rot, sc⟩ = fun v => φ (halfMob rot sc v) := by
    rw [hφ]; rfl
  have htend : ∀ x ∈ Ioo (-1 : ℝ) 1,
      Tendsto (bankMap K ⟨c, ρ, a, rot, sc⟩) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (F (t x))) := by
    intro x hx
    rw [hbm, ← (htv x hx).2.2]
    exact hlim x hx
  have hmob : MapsTo (halfMob rot sc) (halfDisk 1) (ball 0 1) := fun v hv =>
    halfMob_mem_ball hsc' hv.1
  have hmaps : MapsTo (bankMap K ⟨c, ρ, a, rot, sc⟩) (halfDisk 1) (D \ K) := by
    rw [hbm]
    exact fun v hv => hVD (hφs.2.1.mapsTo (hmob hv))
  have hpcl : F 0 ∈ closure V := by
    have h0 : (0 : ℂ) ∈ closure C := by
      have ht : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
        have h : Continuous fun y : ℝ => (y : ℂ) * Complex.I := by fun_prop
        have h' := h.tendsto 0
        rw [ofReal_zero, zero_mul] at h'
        exact h'.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with y hy
      refine ⟨?_, show 0 < ((y : ℂ) * Complex.I).im by simp [hy.1]⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hy.1]
      exact hy.2
    exact closure_mono hWV
      (image_closure_subset_closure_image F.continuous (mem_image_of_mem F h0))
  refine ⟨a, rot, sc, hsc, haD, hpcl, ⟨one_pos, ?_, ?_, hmaps, ?_⟩, g, ε, t, hgc, hgd, hgi, hgb', hgs',
    hε, hwind, htc, hmono, fun x hx => ⟨(htv x hx).1, (htv x hx).2.1⟩, htend⟩
  · rw [hbm]
    refine hφs.1.comp (fun v hv => ?_) hmob
    exact (halfMob_differentiableAt hsc' (le_of_lt hv.1)).differentiableWithinAt
  · rw [hbm]
    intro v hv v' hv' e
    exact halfMob_injOn hsc' (le_of_lt (show 0 < v.im from hv.1))
      (le_of_lt (show 0 < v'.im from hv'.1)) (hφs.2.1.injOn (hmob hv) (hmob hv') e)
  · intro x hx L hL hLc
    have hK' : F (t x) ∈ K := (hdi _ (htv x hx).1).2
    exact (htend x hx).eventually
      (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 hK')

/-! ### The past near the arc -/

/-- The past of one line, seen in a disk which only the arc `[e1, e2]` visits. -/
theorem past_in_disk {pos : ℝ → ℂ} {D : Set ℂ} {T : Set ℝ} {q e1 e2 ρ0 : ℝ} {p z : ℂ}
    (hc : ContinuousOn pos T) (hl : ∀ t ∈ T, Iic t ⊆ T) (hqJ : q ∈ T) (he2q : e2 < q)
    (hz : Tendsto pos atBot (𝓝 z)) (hDo : IsOpen D) (hDρ : D ⊆ ball p ρ0)
    (hfar : ∀ t ∈ T, t ≤ q → t ∉ Ioo e1 e2 → ρ0 ≤ dist (pos t) p) :
    IsClosed (closure (pos '' (T ∩ Iic q))) ∧ IsPreconnected (closure (pos '' (T ∩ Iic q))) ∧
      z ∈ closure (pos '' (T ∩ Iic q)) ∧ z ∉ D ∧
      closure (pos '' (T ∩ Iic q)) ∩ D = pos '' Icc e1 e2 ∩ D := by
  have hJ : T ∩ Iic q = Iic q := inter_eq_right.2 (hl q hqJ)
  have hqc : ContinuousOn pos (Iic q) := hc.mono (hl q hqJ)
  set far : Set ℂ := pos '' (Iic q \ Ioo e1 e2) with hfar_def
  have hDfar : Disjoint D (closure far) := by
    refine Disjoint.closure_right ?_ hDo
    rw [Set.disjoint_left]
    rintro w hwD ⟨t, ⟨htq, htn⟩, rfl⟩
    exact absurd (mem_ball.1 (hDρ hwD)) (not_lt.2 (hfar t (hl q hqJ htq) htq htn))
  have hzfar : z ∈ closure far := by
    refine mem_closure_of_tendsto hz ?_
    filter_upwards [Iic_mem_atBot (min e1 q)] with t ht
    have ht' : t ≤ min e1 q := ht
    refine mem_image_of_mem _ ⟨le_trans ht' (min_le_right _ _), fun h => ?_⟩
    exact absurd h.1 (not_lt.2 (le_trans ht' (min_le_left _ _)))
  have hfarsub : far ⊆ pos '' Iic q := image_mono sdiff_subset
  have harc : pos '' Icc e1 e2 ⊆ pos '' Iic q := image_mono fun t ht => ht.2.trans he2q.le
  have harcc : IsClosed (pos '' Icc e1 e2) :=
    (isCompact_Icc.image_of_continuousOn (hqc.mono fun t ht => ht.2.trans he2q.le)).isClosed
  rw [hJ]
  refine ⟨isClosed_closure, (isPreconnected_Iic.image _ hqc).closure,
    closure_mono hfarsub hzfar, fun h => Set.disjoint_left.1 hDfar h hzfar, ?_⟩
  apply Subset.antisymm
  · rintro w ⟨hw, hwD⟩
    refine ⟨?_, hwD⟩
    have hsplit : pos '' Iic q ⊆ pos '' Icc e1 e2 ∪ far := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases h : t ∈ Ioo e1 e2
      · exact Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self h))
      · exact Or.inr (mem_image_of_mem _ ⟨ht, h⟩)
    have h := closure_mono hsplit hw
    rw [closure_union, harcc.closure_eq] at h
    exact h.resolve_right fun h' => Set.disjoint_left.1 hDfar hwD h'
  · exact inter_subset_inter_left _ (harc.trans subset_closure)

/-- A time of the short arc at which the line is in the disk is isolated in the past. -/
theorem isolated_of_far {W : Passage} {q d c e1 e2 ρ0 : ℝ} {p : ℂ} {D : Set ℂ} (hDo : IsOpen D)
    (hsub : Icc (c - d) (c + d) ⊆ W.I) (hcont : ContinuousOn W.pos (Icc (c - d) (c + d)))
    (hinj : InjOn W.pos (Icc (c - d) (c + d)))
    (hsec : liftedSecants (Icc (c - d) (c + d)) W.pos W.arg)
    (he1 : c - d < e1) (he2 : e2 < c + d) (he2q : e2 < q) (hDρ : D ⊆ ball p ρ0)
    (hfar : ∀ t ∈ W.I, t ≤ q → t ∉ Ioo e1 e2 → ρ0 ≤ dist (W.pos t) p)
    {r : ℝ} (hr : r ∈ Ioo e1 e2) (hrD : W.pos r ∈ D) : W.isolatedIn (W.I ∩ Iic q) r := by
  set h : ℝ := min (r - (c - d)) (c + d - r) with hh
  have hh0 : 0 < h := lt_min (by linarith [hr.1]) (by linarith [hr.2])
  have hh1 : h ≤ r - (c - d) := min_le_left _ _
  have hh2 : h ≤ c + d - r := min_le_right _ _
  have hcr : c - d < r := he1.trans hr.1
  have hrc : r < c + d := hr.2.trans he2
  have hs : Icc (r - h) (r + h) ⊆ Icc (c - d) (c + d) := Icc_subset_Icc (by linarith) (by linarith)
  have hrI : r ∈ W.I := hsub ⟨hcr.le, hrc.le⟩
  refine ⟨⟨h, hh0, hs.trans hsub, hcont.mono hs, hinj.mono hs, (liftedSecants_mono hs hsec).1,
    (liftedSecants_mono hs hsec).2⟩, ⟨hrI, show r ≤ q from (hr.2.trans he2q).le⟩, fun N hN => ?_⟩
  obtain ⟨N', hN'N, hN'o, hrN'⟩ := _root_.mem_nhds_iff.1 hN
  set K : Set ℝ := Icc (c - d) (c + d) \ N' with hK
  have hKc : IsClosed (W.pos '' K) :=
    ((isCompact_Icc.diff hN'o).image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  have hsplit : W.pos '' ((W.I ∩ Iic q) \ N) ⊆ W.pos '' K ∪ Dᶜ := by
    rintro _ ⟨t, ⟨⟨htI, htq⟩, htN⟩, rfl⟩
    by_cases htd : t ∈ Icc (c - d) (c + d)
    · exact Or.inl (mem_image_of_mem _ ⟨htd, fun h' => htN (hN'N h')⟩)
    · refine Or.inr fun htD => ?_
      have htn : t ∉ Ioo e1 e2 := fun h' => htd ⟨by linarith [h'.1], by linarith [h'.2]⟩
      exact absurd (mem_ball.1 (hDρ htD)) (not_lt.2 (hfar t htI htq htn))
  intro hmem
  have h' := closure_mono hsplit hmem
  rw [closure_union, hKc.closure_eq, hDo.isClosed_compl.closure_eq] at h'
  rcases h' with ⟨t, ht, e⟩ | h'
  · have : t = r := hinj ht.1 ⟨hcr.le, hrc.le⟩ e
    exact ht.2 (this ▸ hrN')
  · exact h' hrD

/-! ### The theorem -/

set_option maxHeartbeats 1000000 in
theorem geometry_rev {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (O : Window)
    (a : View X) (b : View Y) (x : X) (y : Y) (hx : LineReg a x) (hy : LineReg b y)
    (m n : ℤ) (s t i j : ℝ)
    (hf : (a.line x m).freshAt (b.line y n) s t)
    (hO : (a.line x m).pos s ∈ points O)
    (hm : a.l.marked a.b.U (a.γ x) s m) (hn : b.l.marked b.b.U (b.γ y) t n)
    (hsi : s < i) (hjt : j < t) (hi : i ∈ (a.line x m).I) (hj : j ∈ (b.line y n).I)
    (he : (a.line x m).piece s i = (b.line y n).piece t j) :
    ∃ (q1 q1' : ℚ) (i1 : BankIndex) (s0 s1 : ℝ) (τ : ℝ → ℝ) (t0 t1 : ℝ) (τ' : ℝ → ℝ)
      (q2 q2' : ℚ) (i2 : BankIndex) (σ0 σ1 : ℝ) (κ : ℝ → ℝ) (ρ0 ρ1 : ℝ) (κ' : ℝ → ℝ),
      Config a O x q1 i1 m true s0 s1 τ ∧ Config b O y q1' i1 n false t0 t1 τ' ∧
      bankMap (history a x q1) i1 = bankMap (history b y q1') i1 ∧
      Config a O x q2 i2 m false σ0 σ1 κ ∧ Config b O y q2' i2 n true ρ0 ρ1 κ' ∧
      bankMap (history a x q2) i2 = bankMap (history b y q2') i2 ∧
      ∃ z1 ∈ Ioo (-1 : ℝ) 1, ∃ z2 ∈ Ioo (-1 : ℝ) 1, ∃ w1 ∈ Ioo (-1 : ℝ) 1,
        ∃ w2 ∈ Ioo (-1 : ℝ) 1, z1 < z2 ∧ w1 < w2 ∧ τ z1 = κ w2 ∧ τ z2 = κ w1 ∧
          τ' z1 = κ' w2 ∧ τ' z2 = κ' w1 := by
  obtain ⟨hfa, hfb, hst⟩ := hf
  obtain ⟨A⟩ := freshData (z := a.l.z) hfa
  obtain ⟨B⟩ := freshData (z := b.l.z) hfb
  set u : Passage := a.line x m with hu_def
  set v : Passage := b.line y n with hv_def
  have hpu : u.pos = (a.line x 0).pos := pos_deck _ _ _ _ _ m
  have hpv : v.pos = (b.line y 0).pos := pos_deck _ _ _ _ _ n
  have hIu : u.I = (a.line x 0).I := rfl
  have hIv : v.I = (b.line y 0).I := rfl
  have huc : ContinuousOn u.pos u.I := by rw [hpu, hIu]; exact hx.1
  have hvc : ContinuousOn v.pos v.I := by rw [hpv, hIv]; exact hy.1
  have hul : ∀ q ∈ u.I, Iic q ⊆ u.I := hx.2.1
  have hvl : ∀ q ∈ v.I, Iic q ⊆ v.I := hy.2.1
  have huU : MapsTo u.pos u.I (points a.b.U) := by rw [hpu, hIu]; exact hx.2.2.1
  have hvU : MapsTo v.pos v.I (points b.b.U) := by rw [hpv, hIv]; exact hy.2.2.1
  have huz : Tendsto u.pos atBot (𝓝 a.l.z) := by rw [hpu]; exact hx.2.2.2.1
  have hvz : Tendsto v.pos atBot (𝓝 b.l.z) := by rw [hpv]; exact hy.2.2.2.1
  have hsI : s ∈ u.I := A.sub ⟨by linarith [A.d0], by linarith [A.d0]⟩
  have htI : t ∈ v.I := B.sub ⟨by linarith [B.d0], by linarith [B.d0]⟩
  -- the change of time, through the reflected first line
  set f : ℝ → ℂ := fun r => u.pos (2 * s - r) with hf_def
  have hfc : ContinuousOn f (Icc (2 * s - i) s) := by
    refine (huc.mono (hul i hi)).comp (by fun_prop) fun r hr => ?_
    exact show 2 * s - r ≤ i by linarith [hr.1]
  have hfs : f s = v.pos t := by
    simp only [hf_def, show 2 * s - s = s by ring]; exact hst
  have hfi : InjOn f (Icc (s - A.d) s) := by
    intro r hr r' hr' e
    have h := A.inj (x₁ := 2 * s - r) (x₂ := 2 * s - r')
      ⟨by linarith [hr.2, A.d0], by linarith [hr.1]⟩
      ⟨by linarith [hr'.2, A.d0], by linarith [hr'.1]⟩ e
    linarith
  have he' : Curve.ofFun (fun x => pt (f ((2 * s - i) + (s - (2 * s - i)) * x))) =
      Curve.ofFun (fun x => pt (v.pos (j + (t - j) * x))) := by
    have h := congrArg Curve.rev he
    unfold Passage.piece at h
    have hpt : Continuous pt := OnePoint.continuous_coe
    have h1 : ContinuousOn (fun r => pt (u.pos (s + (i - s) * r))) I01 := by
      refine hpt.comp_continuousOn ((huc.mono (hul i hi)).comp (by fun_prop) fun r hr => ?_)
      exact show s + (i - s) * r ≤ i by nlinarith [hr.2]
    have h2 : ContinuousOn (fun r => pt (v.pos (t + (j - t) * r))) I01 := by
      refine hpt.comp_continuousOn ((hvc.mono (hvl t htI)).comp (by fun_prop) fun r hr => ?_)
      exact show t + (j - t) * r ≤ t by nlinarith [hr.1]
    rw [ofFun_reverse h1, ofFun_reverse h2] at h
    have e1 : (fun r => pt (u.pos (s + (i - s) * (1 - r)))) =
        fun x => pt (f ((2 * s - i) + (s - (2 * s - i)) * x)) := by
      funext r
      simp only [hf_def]
      congr 2; ring
    have e2 : (fun r => pt (v.pos (t + (j - t) * (1 - r)))) =
        fun x => pt (v.pos (j + (t - j) * x)) := by
      funext r
      congr 2; ring
    rwa [e1, e2] at h
  obtain ⟨x1, y1, -, hx1s, -, -, ν, hνc, hνm, hνs, hνmap, hν⟩ :=
    exists_time_change (f := f) (g := v.pos) (show 2 * s - i < s by linarith) hjt hfc
      (hvc.mono (Icc_subset_Iic_self.trans (hvl t htI))) A.d0 B.d0 hfi
      (B.inj.mono (Icc_subset_Icc le_rfl (by linarith [B.d0]))) he' hfs
  set μ : ℝ → ℝ := fun r => ν (2 * s - r) with hμ_def
  set xr : ℝ := 2 * s - x1 with hxr
  have hsxr : s < xr := by linarith
  have hrefl : MapsTo (fun r : ℝ => 2 * s - r) (Icc s xr) (Icc x1 s) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hμc : ContinuousOn μ (Icc s xr) := hνc.comp (by fun_prop) hrefl
  have hμa : StrictAntiOn μ (Icc s xr) := fun r hr r' hr' h =>
    hνm (hrefl hr') (hrefl hr) (by linarith)
  have hμs : μ s = t := by simp only [hμ_def, show 2 * s - s = s by ring, hνs]
  have hμ : ∀ r ∈ Icc s xr, v.pos (μ r) = u.pos r := fun r hr => by
    have h := hν _ (hrefl hr)
    simp only [hf_def, show 2 * s - (2 * s - r) = r by ring] at h
    exact h
  -- the windows around the meeting
  have hut : ContinuousAt u.pos s := A.cont.continuousAt
    (Icc_mem_nhds (by linarith [A.d0]) (by linarith [A.d0]))
  have hvt : ContinuousAt v.pos t := B.cont.continuousAt
    (Icc_mem_nhds (by linarith [B.d0]) (by linarith [B.d0]))
  obtain ⟨κ0, hκ0, hκ0s⟩ := Metric.eventually_nhds_iff.1
    ((hut.tendsto.eventually (O.isOpen.mem_nhds hO)).and
      (hut.tendsto.eventually (ball_mem_nhds _ (half_pos A.r0))))
  obtain ⟨κ1, hκ1, hκ1s⟩ := Metric.eventually_nhds_iff.1
    (hvt.tendsto.eventually (ball_mem_nhds _ (half_pos B.r0)))
  have hnearu : ∀ r : ℝ, |r - s| < κ0 → u.pos r ∈ points O ∧ dist (u.pos r) (u.pos s) < A.r / 2 :=
    fun r hr => hκ0s (by rwa [Real.dist_eq])
  have hnearv : ∀ r : ℝ, |r - t| < κ1 → dist (v.pos r) (v.pos t) < B.r / 2 :=
    fun r hr => hκ1s (by rwa [Real.dist_eq])
  -- the time `x0` near `s`
  set hi' : ℝ := min xr (min (s + A.d / 2) (s + κ0)) with hhi
  have hshi : s < hi' := lt_min hsxr (lt_min (by linarith [A.d0]) (by linarith))
  have hμt : Tendsto μ (𝓝[>] s) (𝓝 t) := by
    have h := (hμc s (left_mem_Icc.2 hsxr.le)).tendsto
    rw [hμs] at h
    exact h.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT hsxr))
  have hutr : Tendsto u.pos (𝓝[>] s) (𝓝 (u.pos s)) := hut.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ z in 𝓝[>] s, z ∈ Ioo s hi' ∧ u.pos z ∈ points O ∧
      dist (u.pos z) (u.pos s) < min (A.r / 2) (B.r / 2) ∧
      μ z ∈ Ioi (max (max j (t - B.d)) (t - κ1)) := by
    have h1 : ∀ᶠ z in 𝓝[>] s, z ∈ Ioo s hi' := Ioo_mem_nhdsGT hshi
    have h2 : ∀ᶠ z in 𝓝[>] s, u.pos z ∈ points O := hutr.eventually (O.isOpen.mem_nhds hO)
    have h3 : ∀ᶠ z in 𝓝[>] s, dist (u.pos z) (u.pos s) < min (A.r / 2) (B.r / 2) :=
      hutr.eventually (ball_mem_nhds _ (lt_min (half_pos A.r0) (half_pos B.r0)))
    have h4 : ∀ᶠ z in 𝓝[>] s, μ z ∈ Ioi (max (max j (t - B.d)) (t - κ1)) :=
      hμt.eventually (Ioi_mem_nhds (max_lt (max_lt hjt (by linarith [B.d0])) (by linarith)))
    filter_upwards [h1, h2, h3, h4] with z z1 z2 z3 z4
    exact ⟨z1, z2, z3, z4⟩
  obtain ⟨x0, hx0, hx0O, hx0d, hx0μ⟩ := hev.exists
  have hx0xr : x0 < xr := hx0.2.trans_le (min_le_left _ _)
  have hx0I : x0 ∈ Icc s xr := ⟨hx0.1.le, hx0xr.le⟩
  -- a short interval around `x0`
  have hμx0 : ContinuousAt μ x0 := hμc.continuousAt (Icc_mem_nhds hx0.1 hx0xr)
  have hevz : ∀ᶠ z in 𝓝 x0, z ∈ Ioo s hi' ∧ μ z ∈ Ioi (max (max j (t - B.d)) (t - κ1)) := by
    have h1 : ∀ᶠ z in 𝓝 x0, z ∈ Ioo s hi' := isOpen_Ioo.mem_nhds hx0
    have h2 : ∀ᶠ z in 𝓝 x0, μ z ∈ Ioi (max (max j (t - B.d)) (t - κ1)) :=
      hμx0.tendsto.eventually (Ioi_mem_nhds hx0μ)
    filter_upwards [h1, h2] with z z1 z2 using ⟨z1, z2⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hevz
  set e1 : ℝ := x0 - ε / 2 with he1_def
  set e2 : ℝ := x0 + ε / 2 with he2_def
  have he12 : e1 < e2 := by linarith
  have hx0e : x0 ∈ Ioo e1 e2 := ⟨by linarith, by linarith⟩
  have he1s := hεs (y := e1) (by
    rw [Real.dist_eq, show e1 - x0 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have he2s := hεs (y := e2) (by
    rw [Real.dist_eq, show e2 - x0 = ε / 2 by ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have he1s' : s < e1 := he1s.1.1
  have he2xr : e2 < xr := he2s.1.2.trans_le (min_le_left _ _)
  have he2d : e2 < s + A.d / 2 := he2s.1.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he2κ : e2 < s + κ0 := he2s.1.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsube : Icc e1 e2 ⊆ Icc s xr := Icc_subset_Icc he1s'.le he2xr.le
  have hmapO : MapsTo u.pos (Icc s e2) (points O) := fun r hr =>
    (hnearu r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)).1
  set c1 : ℝ := μ e2 with hc1_def
  set c2 : ℝ := μ e1 with hc2_def
  set y0 : ℝ := μ x0 with hy0_def
  have he1m : e1 ∈ Icc s xr := hsube (left_mem_Icc.2 he12.le)
  have he2m : e2 ∈ Icc s xr := hsube (right_mem_Icc.2 he12.le)
  have hy0c : y0 ∈ Ioo c1 c2 := ⟨hμa hx0I he2m hx0e.2, hμa he1m hx0I hx0e.1⟩
  have hc1j : j < c1 :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) he2s.2
  have hc1d : t - B.d < c1 :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) he2s.2
  have hc1κ : t - κ1 < c1 := lt_of_le_of_lt (le_max_right _ _) he2s.2
  have hc2t : c2 < t := by
    rw [← hμs]; exact hμa (left_mem_Icc.2 hsxr.le) he1m he1s'
  have hc12 : c1 < c2 := hy0c.1.trans hy0c.2
  set p : ℂ := u.pos x0 with hp_def
  have hpv0 : v.pos y0 = p := hμ x0 hx0I
  -- the two rational times
  obtain ⟨q, hq1, hqm⟩ := exists_rat_btwn (show e2 < min (s + A.d) (s + κ0) from
    lt_min (he2d.trans (by linarith [A.d0])) he2κ)
  obtain ⟨q', hq'1, hq'm⟩ := exists_rat_btwn (show t < min (t + B.d) (t + κ1) from
    lt_min (by linarith [B.d0]) (by linarith))
  have hq2 : (q : ℝ) < s + A.d := hqm.trans_le (min_le_left _ _)
  have hqκ : (q : ℝ) < s + κ0 := hqm.trans_le (min_le_right _ _)
  have hq'2 : (q' : ℝ) < t + B.d := hq'm.trans_le (min_le_left _ _)
  have hq'κ : (q' : ℝ) < t + κ1 := hq'm.trans_le (min_le_right _ _)
  have he2q : e2 < q := hq1
  have hsq : s < q := (he1s'.trans he12).trans he2q
  have hqI : (q : ℝ) ∈ u.I := A.sub ⟨by linarith [A.d0, A.d0], hq2.le⟩
  have hq'I : (q' : ℝ) ∈ v.I := B.sub ⟨by linarith [B.d0], hq'2.le⟩
  have he1d : s - A.d < e1 := by linarith [A.d0]
  have he2d' : e2 < s + A.d := he2d.trans (by linarith [A.d0])
  -- the lines stay away from `p` except near `x0`
  obtain ⟨ρa, hρa, hfarA⟩ := A.far (x0 := x0) (e1 := e1) (e2 := e2) hq2 he1d he2d' hx0e
    (hx0d.trans_le (min_le_left _ _))
  obtain ⟨ρb, hρb, hfarB⟩ := B.far (x0 := y0) (e1 := c1) (e2 := c2) hq'2 hc1d
    (hc2t.trans (by linarith [B.d0])) hy0c
    (by rw [hpv0, ← hst]; exact hx0d.trans_le (min_le_right _ _))
  -- the arc
  set w : ℝ → ℂ := fun z => u.pos (e1 + (e2 - e1) * z) with hw_def
  have haff : MapsTo (fun z : ℝ => e1 + (e2 - e1) * z) (Icc 0 1) (Icc e1 e2) := by
    intro z hz
    have h1 := hz.1
    have h2 := hz.2
    constructor <;> nlinarith
  have hIe : Icc e1 e2 ⊆ Icc (s - A.d) (s + A.d) := Icc_subset_Icc he1d.le he2d'.le
  have hwc : ContinuousOn w (Icc 0 1) := (A.cont.mono hIe).comp (by fun_prop) haff
  have hwi : InjOn w (Icc 0 1) := by
    intro z hz z' hz' e
    have h := A.inj (hIe (haff hz)) (hIe (haff hz')) e
    have h' : (e2 - e1) * z = (e2 - e1) * z' := by linarith
    exact mul_left_cancel₀ (by linarith : e2 - e1 ≠ 0) h'
  have hwimg : w '' Icc 0 1 = u.pos '' Icc e1 e2 := by
    have : (fun z : ℝ => e1 + (e2 - e1) * z) '' Icc 0 1 = Icc e1 e2 := by
      apply Subset.antisymm haff.image_subset
      intro z hz
      refine ⟨(z - e1) / (e2 - e1), ⟨div_nonneg (by linarith [hz.1]) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]; linarith [hz.2]
      · have : e2 - e1 ≠ 0 := by linarith
        field_simp
        ring
    rw [← this, image_image]
  have hwint : arcInt w = u.pos '' Ioo e1 e2 := by
    have : (fun z : ℝ => e1 + (e2 - e1) * z) '' Ioo 0 1 = Ioo e1 e2 := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have h1 := hz.1
        have h2 := hz.2
        constructor <;> nlinarith
      · intro z hz
        refine ⟨(z - e1) / (e2 - e1), ⟨div_pos (by linarith [hz.1]) (by linarith), ?_⟩, ?_⟩
        · rw [div_lt_one (by linarith)]; linarith [hz.2]
        · have : e2 - e1 ≠ 0 := by linarith
          field_simp
          ring
    rw [← this, image_image]
    rfl
  have hpw : p ∈ arcInt w := hwint ▸ mem_image_of_mem _ hx0e
  -- the radius
  have hpO : p ∈ points O := hx0O
  have hpUa : p ∈ points a.b.U := huU (A.sub (hIe (Ioo_subset_Icc_self hx0e)))
  have hpUb : p ∈ points b.b.U := by
    rw [← hpv0]
    exact hvU (B.sub ⟨by linarith [hy0c.1], by linarith [hy0c.2, B.d0]⟩)
  have hopen : IsOpen ((points O ∩ points a.b.U ∩ points b.b.U) : Set ℂ) :=
    (O.isOpen.inter a.b.U.isOpen).inter b.b.U.isOpen
  obtain ⟨R0, hR0, hR0s⟩ := Metric.isOpen_iff.1 hopen p ⟨⟨hpO, hpUa⟩, hpUb⟩
  have hends : p ≠ w 0 ∧ p ≠ w 1 := by
    obtain ⟨z, hz, e⟩ := hpw
    rw [← e]
    exact ⟨fun h => hz.1.ne' (hwi (Ioo_subset_Icc_self hz) (by simp) h),
      fun h => hz.2.ne (hwi (Ioo_subset_Icc_self hz) (by simp) h)⟩
  set R : ℝ := min (min R0 (min ρa ρb)) (min (dist p (w 0)) (dist p (w 1))) with hR_def
  have hR : 0 < R := lt_min (lt_min hR0 (lt_min hρa hρb))
    (lt_min (dist_pos.2 hends.1) (dist_pos.2 hends.2))
  obtain ⟨c, ρ, hρ, hpD, hDR⟩ := exists_rat_disk (p := p) hR
  set D : Set ℂ := ball (qpt c) (ρ : ℝ) with hD_def
  have hDR0 : D ⊆ ball p R0 :=
    hDR.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  have hDa : D ⊆ ball p ρa := hDR.trans
    (ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hDb : D ⊆ ball p ρb := hDR.trans
    (ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hDO : D ⊆ points O ∩ points a.b.U ∩ points b.b.U := hDR0.trans hR0s
  have hD0 : w 0 ∉ D := fun h => by
    have := hDR h
    rw [mem_ball, dist_comm] at this
    exact absurd this (not_lt.2 ((min_le_right _ _).trans (min_le_left _ _)))
  have hD1 : w 1 ∉ D := fun h => by
    have := hDR h
    rw [mem_ball, dist_comm] at this
    exact absurd this (not_lt.2 ((min_le_right _ _).trans (min_le_right _ _)))
  have harc : w '' Icc 0 1 ∩ D ⊆ arcInt w := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzD⟩
    refine ⟨z, ⟨lt_of_le_of_ne hz.1 fun h => hD0 (h ▸ hzD),
      lt_of_le_of_ne hz.2 fun h => hD1 (h ▸ hzD)⟩, rfl⟩
  have hpa := past_in_disk (D := D) (p := p) (e1 := e1) huc hul hqI he2q huz isOpen_ball hDa hfarA
  have hpb := past_in_disk (D := D) (p := p) (e1 := c1) hvc hvl hq'I (hc2t.trans hq'1) hvz
    isOpen_ball hDb (fun r hr hrq hrn => by rw [← hpv0]; exact hfarB r hr hrq hrn)
  have hha : history a x q = closure (u.pos '' (u.I ∩ Iic (q : ℝ))) := by
    rw [hpu]; rfl
  have hhb : history b y q' = closure (v.pos '' (v.I ∩ Iic (q' : ℝ))) := by
    rw [hpv]; rfl
  rw [← hha] at hpa
  rw [← hhb] at hpb
  -- both arcs are the same set
  have hμimg : v.pos '' Icc c1 c2 = u.pos '' Icc e1 e2 := by
    have h1 : μ '' Icc e1 e2 = Icc c1 c2 := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨hμa.antitoneOn (hsube hz) he2m hz.2, hμa.antitoneOn he1m (hsube hz) hz.1⟩
      · exact intermediate_value_Icc' he12.le (hμc.mono hsube)
    rw [← h1, image_image]
    exact image_congr fun z hz => hμ z (hsube hz)
  have hKD : history a x q ∩ D = w '' Icc 0 1 ∩ D := by rw [hwimg]; exact hpa.2.2.2.2
  have hKK : D \ history a x q = D \ history b y q' := by
    have h : history a x q ∩ D = history b y q' ∩ D := by
      rw [hpa.2.2.2.2, hpb.2.2.2.2, hμimg]
    rw [← sdiff_self_inter, ← sdiff_self_inter (s := D) (t := history b y q'), inter_comm, h,
      inter_comm]
  have hbm : ∀ i' : BankIndex, i'.disk = D →
      bankMap (history a x q) i' = bankMap (history b y q') i' := by
    intro i' hi'
    have h : i'.disk \ history a x q = i'.disk \ history b y q' := by rw [hi']; exact hKK
    unfold bankMap pocket
    rw [h]
  -- the straightened arc
  obtain ⟨F, hF0, hFarc⟩ := IGBlueprint.Lib.N30_1ArcSphereChart.exists_straighten_simple_arc
    hwc hwi hpw
  have hmem : F ⁻¹' D ∈ 𝓝 (0 : ℂ) :=
    F.continuous.continuousAt.preimage_mem_nhds (by rw [hF0]; exact isOpen_ball.mem_nhds hpD)
  obtain ⟨δ₀, hδ₀, hδs⟩ := Metric.mem_nhds_iff.1 hmem
  set δ : ℝ := min δ₀ (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hFD : ∀ z : ℂ, ‖z‖ < δ → F z ∈ D := fun z h =>
    hδs (mem_ball_zero_iff.2 (h.trans_le (min_le_left _ _)))
  have hreal : ∀ z : ℂ, z.im = 0 → ‖z‖ < δ → F z ∈ arcInt w := by
    intro z hz hz1
    have hz2 : ‖z‖ < 1 := hz1.trans_le ((min_le_right _ _).trans (by norm_num))
    rw [← hFarc]
    refine ⟨z, ⟨z.re, ?_, ?_⟩, rfl⟩
    · exact abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz2)
    · exact Complex.ext (by simp) (by simp [hz])
  have harcK : ∀ z ∈ arcInt w, z ∈ D → z ∈ history a x q := by
    intro z hz hzD
    have : z ∈ w '' Icc 0 1 ∩ D := ⟨image_mono Ioo_subset_Icc_self hz, hzD⟩
    rw [← hKD] at this
    exact this.1
  have hoff : ∀ z : ℂ, z.im ≠ 0 → ‖z‖ < δ → F z ∈ D \ history a x q := by
    intro z hzi hz
    refine ⟨hFD z hz, fun hK => ?_⟩
    have h1 : F z ∈ w '' Icc 0 1 ∩ D := hKD ▸ ⟨hK, hFD z hz⟩
    have h2 := harc h1
    rw [← hFarc] at h2
    obtain ⟨z', ⟨r, -, rfl⟩, e⟩ := h2
    have : (r : ℂ) = z := F.injective e
    rw [← this] at hzi
    exact hzi (ofReal_im r)
  have hdiam : ∀ r : ℝ, |r| < δ → F r ∈ D ∧ F r ∈ history a x q := by
    intro r hr
    have hn : ‖(r : ℂ)‖ < δ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    exact ⟨hFD _ hn, harcK _ (hreal _ (ofReal_im r) hn) (hFD _ hn)⟩
  set F' : ℂ ≃ₜ ℂ := conjCLE.toHomeomorph.trans F with hF'
  have hF'a : ∀ z, F' z = F (conj z) := fun z => rfl
  have hF'r : ∀ r : ℝ, F' r = F r := fun r => by rw [hF'a, conj_ofReal]
  -- the chart of the first side
  obtain ⟨a1, rot1, sc1, hsc1, haD1, hpcl1, hbank1, g1, ε1, t1, g1c, g1d, g1i, g1b, g1s, hε1, hw1, t1c,
    t1m, t1v, t1l⟩ := exists_side_chart (c := c) (ρ := ρ) hρ (K := history a x q) hpa.1 hpa.2.1
      hpa.2.2.1 hpa.2.2.2.1 F hδ
      (fun z hz => hoff z (show 0 < z.im from hz.2).ne' (mem_ball_zero_iff.1 hz.1)) hdiam
      (r := 0) (η := δ) (by rwa [abs_zero]) hδ
  -- the second chart runs along a part of the first one
  have hhalf : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ (-(1 / 2) : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧
      (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num
  obtain ⟨h0J, hmJ, hpJ⟩ := hhalf
  have hε10 : ε1 * ε1 = 1 := by rcases hε1 with h | h <;> rw [h] <;> norm_num
  set r2 : ℝ := t1 0 with hr2
  set η2 : ℝ := min |t1 (1 / 2) - r2| |t1 (-(1 / 2)) - r2| with hη2
  have hstep : ε1 * t1 (-(1 / 2)) < ε1 * r2 ∧ ε1 * r2 < ε1 * t1 (1 / 2) :=
    ⟨t1m hmJ h0J (by norm_num), t1m h0J hpJ (by norm_num)⟩
  have hη20 : 0 < η2 := by
    refine lt_min (abs_pos.2 (sub_ne_zero.2 fun h => ?_)) (abs_pos.2 (sub_ne_zero.2 fun h => ?_))
    · have := hstep.2; rw [h] at this; exact lt_irrefl _ this
    · have := hstep.1; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨a2, rot2, sc2, hsc2, haD2, hpcl2, hbank2, g2, ε2, t2, g2c, g2d, g2i, g2b, g2s, hε2, hw2, t2c,
    t2m, t2v, t2l⟩ := exists_side_chart (c := c) (ρ := ρ) hρ (K := history a x q) hpa.1 hpa.2.1
      hpa.2.2.1 hpa.2.2.2.1 F' hδ
      (fun z hz => by
        rw [hF'a]
        exact hoff _ (by rw [conj_im]; exact neg_ne_zero.2 (show 0 < z.im from hz.2).ne')
          (by rw [RCLike.norm_conj]; exact mem_ball_zero_iff.1 hz.1))
      (fun r hr => by rw [hF'r]; exact hdiam r hr)
      (r := r2) (η := η2) (t1v 0 h0J).1 hη20
  have hp1 : p ∈ closure (connectedComponentIn (D \ history a x q) (qpt a1)) := hF0 ▸ hpcl1
  have hF'0 : F' 0 = p := by rw [hF'a, map_zero, hF0]
  have hp2 : p ∈ closure (connectedComponentIn (D \ history a x q) (qpt a2)) := hF'0 ▸ hpcl2
  have hsc10 : (0 : ℝ) < sc1 := by exact_mod_cast hsc1
  have hsc20 : (0 : ℝ) < sc2 := by exact_mod_cast hsc2
  have hε21 : ε2 = -ε1 := opposite_sides F hδ g1c g1d g1i g1b g1s g2c g2d g2i g2b g2s hε1 hε2
    hw1 hw2
  have t2l' : ∀ z ∈ Ioo (-1 : ℝ) 1,
      Tendsto (bankMap (history a x q) ⟨c, ρ, a2, rot2, sc2⟩) (𝓝[halfDisk 1] (z : ℂ))
        (𝓝 (F (t2 z))) := fun z hz => by rw [← hF'r]; exact t2l z hz
  have h12 : ∀ z ∈ Ioo (-1 : ℝ) 1, ∃ z' ∈ Ioo (-1 : ℝ) 1, t1 z' = t2 z := by
    intro z hz
    have h := (t2v z hz).2
    have hA := abs_lt.1 (h.trans_le (min_le_left _ _))
    have hB := abs_lt.1 (h.trans_le (min_le_right _ _))
    have hsubI : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1) 1 :=
      Icc_subset_Ioo (by norm_num) (by norm_num)
    have hmem : t2 z ∈ uIcc (t1 (-(1 / 2))) (t1 (1 / 2)) := by
      rw [mem_uIcc]
      rcases hε1 with h1 | h1
      · rw [h1, one_mul, one_mul, one_mul] at hstep
        rw [abs_of_pos (by linarith [hstep.2])] at hA
        rw [abs_of_neg (by linarith [hstep.1])] at hB
        exact Or.inl ⟨by linarith [hB.1], by linarith [hA.2]⟩
      · rw [h1, neg_one_mul, neg_one_mul, neg_one_mul] at hstep
        rw [abs_of_neg (by linarith [hstep.2])] at hA
        rw [abs_of_pos (by linarith [hstep.1])] at hB
        exact Or.inr ⟨by linarith [hA.1], by linarith [hB.2]⟩
    obtain ⟨z', hz', e⟩ := intermediate_value_uIcc
      (t1c.mono (by rw [uIcc_of_le (by norm_num)]; exact hsubI)) hmem
    rw [uIcc_of_le (by norm_num)] at hz'
    exact ⟨z', hsubI hz', e⟩
  -- from the diameter to the times of the first line
  set lam' : ℝ → ℝ := fun r => invFunOn u.pos (Icc e1 e2) (F r) with hlam
  have hex : ∀ r : ℝ, |r| < δ → ∃ e ∈ Icc e1 e2, u.pos e = F r := by
    intro r hr
    have hn : ‖(r : ℂ)‖ < δ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have h := hreal _ (ofReal_im r) hn
    rw [hwint] at h
    exact image_mono Ioo_subset_Icc_self h
  have hlm : ∀ r : ℝ, |r| < δ → lam' r ∈ Ioo e1 e2 ∧ u.pos (lam' r) = F r := by
    intro r hr
    have h1 := invFunOn_mem (hex r hr)
    have h2 := invFunOn_eq (hex r hr)
    refine ⟨?_, h2⟩
    have hn : ‖(r : ℂ)‖ < δ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have h := hreal _ (ofReal_im r) hn
    rw [hwint] at h
    obtain ⟨e, he, ee⟩ := h
    have : lam' r = e := A.inj.mono hIe h1 (Ioo_subset_Icc_self he) (by rw [h2, ee])
    rw [this]; exact he
  have huce : ContinuousOn u.pos (Icc e1 e2) := A.cont.mono hIe
  have huie : InjOn u.pos (Icc e1 e2) := A.inj.mono hIe
  have hlc : ContinuousOn lam' (Ioo (-δ) δ) := by
    have : CompactSpace (Icc e1 e2) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hr : Continuous ((Icc e1 e2).domRestrict u.pos) :=
      continuousOn_iff_continuous_domRestrict.1 huce
    have hemb := hr.isClosedEmbedding (fun r r' e => Subtype.ext (huie r.2 r'.2 e))
    have h1 : Continuous fun z : Ioo (-δ) δ =>
        (⟨lam' z, Ioo_subset_Icc_self (hlm z (abs_lt.2 z.2)).1⟩ : Icc e1 e2) := by
      refine hemb.isInducing.continuous_iff.2 ?_
      have : ((Icc e1 e2).domRestrict u.pos ∘ fun z : Ioo (-δ) δ =>
          (⟨lam' z, Ioo_subset_Icc_self (hlm z (abs_lt.2 z.2)).1⟩ : Icc e1 e2)) =
          (Ioo (-δ) δ).domRestrict (fun r : ℝ => F r) :=
        funext fun z => (hlm z (abs_lt.2 z.2)).2
      rw [this]
      exact continuousOn_iff_continuous_domRestrict.1
        (F.continuous.comp continuous_ofReal).continuousOn
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)
  have hli : InjOn lam' (Ioo (-δ) δ) := by
    intro r hr r' hr' e
    have h := (hlm r (abs_lt.2 hr)).2
    rw [e, (hlm r' (abs_lt.2 hr')).2] at h
    exact (ofReal_injective (F.injective h)).symm
  have hlmono := hlc.strictMonoOn_of_injOn_Ioo (show -δ < δ by linarith) hli
  -- the two sets of times
  set τ1 : ℝ → ℝ := fun z => lam' (t1 z) with hτ1
  set τ2 : ℝ → ℝ := fun z => lam' (t2 z) with hτ2
  have ht1m : MapsTo t1 (Ioo (-1) 1) (Ioo (-δ) δ) := fun z hz => abs_lt.1 (t1v z hz).1
  have ht2m : MapsTo t2 (Ioo (-1) 1) (Ioo (-δ) δ) := fun z hz => abs_lt.1 (t2v z hz).1
  have hτ1c : ContinuousOn τ1 (Ioo (-1) 1) := hlc.comp t1c ht1m
  have hτ2c : ContinuousOn τ2 (Ioo (-1) 1) := hlc.comp t2c ht2m
  have hdirs : (StrictMonoOn τ1 (Ioo (-1) 1) ∧ StrictAntiOn τ2 (Ioo (-1) 1)) ∨
      (StrictAntiOn τ1 (Ioo (-1) 1) ∧ StrictMonoOn τ2 (Ioo (-1) 1)) := by
    have h2m : StrictMonoOn (fun z => ε1 * t2 z) (Ioo (-1) 1) →
        False ∨ StrictMonoOn (fun z => ε1 * t2 z) (Ioo (-1) 1) := Or.inr
    have t2a : StrictAntiOn (fun z => ε1 * t2 z) (Ioo (-1) 1) := by
      intro x hx y hy hxy
      have h : ε2 * t2 x < ε2 * t2 y := t2m hx hy hxy
      rw [hε21, neg_mul, neg_mul, neg_lt_neg_iff] at h
      exact h
    rcases hε1 with h1 | h1
    · have a1 : StrictMonoOn t1 (Ioo (-1) 1) := fun x hx y hy hxy => by
        have h : ε1 * t1 x < ε1 * t1 y := t1m hx hy hxy
        simpa [h1] using h
      have a2 : StrictAntiOn t2 (Ioo (-1) 1) := fun x hx y hy hxy => by
        have h : ε1 * t2 y < ε1 * t2 x := t2a hx hy hxy
        simpa [h1] using h
      rcases hlmono with hl' | hl'
      · exact Or.inl ⟨hl'.comp a1 ht1m, hl'.comp_strictAntiOn a2 ht2m⟩
      · exact Or.inr ⟨hl'.comp_strictMonoOn a1 ht1m, hl'.comp a2 ht2m⟩
    · have a1 : StrictAntiOn t1 (Ioo (-1) 1) := fun x hx y hy hxy => by
        have h : ε1 * t1 x < ε1 * t1 y := t1m hx hy hxy
        simpa [h1] using h
      have a2 : StrictMonoOn t2 (Ioo (-1) 1) := fun x hx y hy hxy => by
        have h : ε1 * t2 y < ε1 * t2 x := t2a hx hy hxy
        simpa [h1] using h
      rcases hlmono with hl' | hl'
      · exact Or.inr ⟨hl'.comp_strictAntiOn a1 ht1m, hl'.comp a2 ht2m⟩
      · exact Or.inl ⟨hl'.comp a1 ht1m, hl'.comp_strictMonoOn a2 ht2m⟩
  have hmapv : MapsTo v.pos (Icc c1 t) (points O) := by
    intro r hr
    have h1 : μ '' Icc s e2 = Icc c1 t := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : z ∈ Icc s xr := ⟨hz.1, hz.2.trans he2xr.le⟩
        refine ⟨hμa.antitoneOn hz' he2m hz.2, ?_⟩
        rw [← hμs]
        exact hμa.antitoneOn (left_mem_Icc.2 hsxr.le) hz' hz.1
      · have h := intermediate_value_Icc' (he1s'.trans he12).le
          (hμc.mono (Icc_subset_Icc le_rfl he2xr.le))
        rwa [hμs] at h
    rw [← h1] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    rw [hμ z ⟨hz.1, hz.2.trans he2xr.le⟩]
    exact hmapO hz
  have houter : ∀ (a' : ℚ × ℚ), qpt a' ∈ D \ history a x q →
      p ∈ closure (connectedComponentIn (D \ history a x q) (qpt a')) →
      ¬ Bornology.IsBounded (connectedComponentIn (history a x q)ᶜ (qpt a')) ∧
      ¬ Bornology.IsBounded (connectedComponentIn (history b y q')ᶜ (qpt a')) := by
    intro a' haD hpcl
    set V : Set ℂ := connectedComponentIn (D \ history a x q) (qpt a') with hV
    have haV : qpt a' ∈ V := mem_connectedComponentIn haD
    have hVa : V ⊆ (history a x q)ᶜ :=
      (connectedComponentIn_subset _ _).trans fun w hw => hw.2
    have hVb : V ⊆ (history b y q')ᶜ := by
      refine (connectedComponentIn_subset _ _).trans fun w hw => ?_
      rw [hKK] at hw
      exact hw.2
    have hx0q : x0 < q := hx0e.2.trans he2q
    have hsx0 : s < x0 := hx0.1
    refine ⟨anchor_outer_of_fresh a x hx m u hu_def (s := s) A (q := q) hsq hq2 (x0 := x0)
      ⟨by linarith [A.d0], hx0q⟩ (fun r hr =>
        (hnearu r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)).2)
      isPreconnected_connectedComponentIn hVa hpcl haV, ?_⟩
    have hy0t : y0 < t := hy0c.2.trans hc2t
    exact anchor_outer_of_fresh b y hy n v hv_def (s := t) B (q := q') hq'1 hq'2 (x0 := y0)
      ⟨hc1d.trans hy0c.1, hy0t.trans hq'1⟩ (fun r hr =>
        hnearv r (abs_lt.2 ⟨by linarith [hr.1, hc1κ.trans hy0c.1], by linarith [hr.2]⟩))
      isPreconnected_connectedComponentIn hVb
      (show v.pos y0 ∈ closure V by rw [hpv0]; exact hpcl) haV
  -- the configuration of one chart
  have hcfg : ∀ (a' : ℚ × ℚ) (rot sc : ℚ) (tt : ℝ → ℝ) (dir dir' : Bool),
      qpt a' ∈ D \ history a x q → (0 : ℝ) < sc →
      p ∈ closure (connectedComponentIn (D \ history a x q) (qpt a')) →
      bankChart (D \ history a x q) 1 (bankMap (history a x q) ⟨c, ρ, a', rot, sc⟩) →
      ContinuousOn (fun z => lam' (tt z)) (Ioo (-1) 1) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |tt z| < δ) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, Tendsto (bankMap (history a x q) ⟨c, ρ, a', rot, sc⟩)
        (𝓝[halfDisk 1] (z : ℂ)) (𝓝 (F (tt z)))) →
      (if dir then StrictMonoOn (fun z => lam' (tt z)) (Ioo (-1) 1)
        else StrictAntiOn (fun z => lam' (tt z)) (Ioo (-1) 1)) →
      (if dir' then StrictMonoOn (fun z => μ (lam' (tt z))) (Ioo (-1) 1)
        else StrictAntiOn (fun z => μ (lam' (tt z))) (Ioo (-1) 1)) →
      Config a O x q ⟨c, ρ, a', rot, sc⟩ m dir s e2 (fun z => lam' (tt z)) ∧
      Config b O y q' ⟨c, ρ, a', rot, sc⟩ n dir' c1 t (fun z => μ (lam' (tt z))) := by
    intro a' rot sc tt dir dir' haD hsc0 hpcl hbank hcont htt htend hmono hmono'
    obtain ⟨houtA, houtB⟩ := houter a' haD hpcl
    set i' : BankIndex := ⟨c, ρ, a', rot, sc⟩ with hi'
    have hbm' := hbm i' rfl
    have hτo : ∀ z ∈ Ioo (-1 : ℝ) 1, lam' (tt z) ∈ Ioo e1 e2 := fun z hz => (hlm _ (htt z hz)).1
    have hτp : ∀ z ∈ Ioo (-1 : ℝ) 1, u.pos (lam' (tt z)) = F (tt z) := fun z hz =>
      (hlm _ (htt z hz)).2
    have hFd : ∀ z ∈ Ioo (-1 : ℝ) 1, F (tt z) ∈ D := fun z hz => (hdiam _ (htt z hz)).1
    have hτ'p : ∀ z ∈ Ioo (-1 : ℝ) 1, v.pos (μ (lam' (tt z))) = F (tt z) := fun z hz => by
      rw [hμ _ (hsube (Ioo_subset_Icc_self (hτo z hz))), hτp z hz]
    have hτ'o : ∀ z ∈ Ioo (-1 : ℝ) 1, μ (lam' (tt z)) ∈ Ioo c1 c2 := fun z hz => by
      have h := hτo z hz
      have hm' := hsube (Ioo_subset_Icc_self h)
      exact ⟨hμa hm' he2m h.2, hμa he1m hm' h.1⟩
    have hτ'c : ContinuousOn (fun z => μ (lam' (tt z))) (Ioo (-1) 1) :=
      hμc.comp hcont fun z hz => hsube (Ioo_subset_Icc_self (hτo z hz))
    constructor
    · refine ⟨⟨fun w hw => (hDO hw).1.1, ?_, hqI, haD, hpa.2.2.2.1, hsc0, houtA⟩, ?_, hmapO, s,
        ⟨le_rfl, (he1s'.trans he12).le⟩, hm⟩
      · refine ⟨hbank.1, hbank.2.1, hbank.2.2.1, fun z hz => ⟨(hDO (hbank.2.2.2.1 hz).1).1.2,
          (hbank.2.2.2.1 hz).2⟩, fun z hz L hL hLc => ?_⟩
        exact (htend z hz).eventually
          (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 (hdiam _ (htt z hz)).2)
      · have hsub : Icc s e2 ⊆ Icc (s - A.d) (s + A.d) :=
          Icc_subset_Icc (by linarith [A.d0]) he2d'.le
        refine ⟨he1s'.trans he12, he2q.le, hsub.trans A.sub, A.cont.mono hsub, A.inj.mono hsub,
          liftedSecants_mono hsub A.secants, hcont, hmono,
          fun z hz => ⟨he1s'.trans (hτo z hz).1, (hτo z hz).2⟩, fun z hz => ⟨?_, ?_⟩⟩
        · exact isolated_of_far isOpen_ball A.sub A.cont A.inj A.secants he1d he2d' he2q hDa hfarA
            (hτo z hz) (by rw [hτp z hz]; exact hFd z hz)
        · rw [hτp z hz]; exact htend z hz
    · refine ⟨⟨fun w hw => (hDO hw).1.1, ?_, hq'I, hKK ▸ haD, hpb.2.2.2.1, hsc0, houtB⟩, ?_,
        hmapv, t, ⟨(hc12.trans hc2t).le, le_rfl⟩, hn⟩
      · rw [← hbm']
        refine ⟨hbank.1, hbank.2.1, hbank.2.2.1, fun z hz => ⟨(hDO (hbank.2.2.2.1 hz).1).2,
          (hKK ▸ hbank.2.2.2.1 hz : _ ∈ D \ history b y q').2⟩, fun z hz L hL hLc => ?_⟩
        have hgK : F (tt z) ∈ history b y q' := by
          have h : F (tt z) ∈ history b y q' ∩ D := by
            rw [hpb.2.2.2.2, hμimg]
            rw [← hτp z hz]
            exact ⟨mem_image_of_mem _ (Ioo_subset_Icc_self (hτo z hz)),
              by rw [hτp z hz]; exact hFd z hz⟩
          exact h.1
        exact (htend z hz).eventually
          (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 hgK)
      · have hsub : Icc c1 t ⊆ Icc (t - B.d) (t + B.d) :=
          Icc_subset_Icc hc1d.le (by linarith [B.d0])
        rw [← hbm']
        refine ⟨hc12.trans hc2t, hq'1.le, hsub.trans B.sub, B.cont.mono hsub, B.inj.mono hsub,
          liftedSecants_mono hsub B.secants, hτ'c, hmono',
          fun z hz => ⟨(hτ'o z hz).1, (hτ'o z hz).2.trans hc2t⟩, fun z hz => ⟨?_, ?_⟩⟩
        · exact isolated_of_far isOpen_ball B.sub B.cont B.inj B.secants hc1d
            (hc2t.trans (by linarith [B.d0])) (hc2t.trans hq'1) hDb
            (fun r hr hrq hrn => by rw [← hpv0]; exact hfarB r hr hrq hrn)
            (hτ'o z hz) (by rw [hτ'p z hz]; exact hFd z hz)
        · rw [hτ'p z hz]; exact htend z hz
  have hμτm : ∀ tt : ℝ → ℝ, (∀ z ∈ Ioo (-1 : ℝ) 1, |tt z| < δ) →
      MapsTo (fun z => lam' (tt z)) (Ioo (-1) 1) (Icc s xr) := fun tt htt z hz =>
    hsube (Ioo_subset_Icc_self (hlm _ (htt z hz)).1)
  have h1v : ∀ z ∈ Ioo (-1 : ℝ) 1, |t1 z| < δ := fun z hz => (t1v z hz).1
  have h2v : ∀ z ∈ Ioo (-1 : ℝ) 1, |t2 z| < δ := fun z hz => (t2v z hz).1
  -- two common times
  have hsubI : (-(1 / 2) : ℝ) < 1 / 2 := by norm_num
  obtain ⟨za, hza, eza⟩ := h12 _ hmJ
  obtain ⟨zb, hzb, ezb⟩ := h12 _ hpJ
  have ea : τ1 za = τ2 (-(1 / 2)) := by simp only [hτ1, hτ2, eza]
  have eb : τ1 zb = τ2 (1 / 2) := by simp only [hτ1, hτ2, ezb]
  rcases hdirs with ⟨d1, d2⟩ | ⟨d1, d2⟩
  · obtain ⟨ca1, cb1⟩ := hcfg a1 rot1 sc1 t1 true false haD1 hsc10 hp1 hbank1 hτ1c h1v t1l d1
      (hμa.comp_strictMonoOn d1 (hμτm t1 h1v))
    obtain ⟨ca2, cb2⟩ := hcfg a2 rot2 sc2 t2 false true haD2 hsc20 hp2 hbank2 hτ2c h2v t2l' d2
      (hμa.comp d2 (hμτm t2 h2v))
    have hlt : τ1 zb < τ1 za := by rw [ea, eb]; exact d2 hmJ hpJ hsubI
    have hz : zb < za := (d1.lt_iff_lt hzb hza).1 hlt
    refine ⟨q, q', ⟨c, ρ, a1, rot1, sc1⟩, s, e2, τ1, c1, t, fun z => μ (τ1 z), q, q',
      ⟨c, ρ, a2, rot2, sc2⟩, s, e2, τ2, c1, t, fun z => μ (τ2 z), ca1, cb1, hbm _ rfl, ca2, cb2,
      hbm _ rfl, zb, hzb, za, hza, _, hmJ, _, hpJ, hz, hsubI, eb, ea, ?_, ?_⟩
    · simp only [eb]
    · simp only [ea]
  · obtain ⟨ca1, cb1⟩ := hcfg a1 rot1 sc1 t1 false true haD1 hsc10 hp1 hbank1 hτ1c h1v t1l d1
      (hμa.comp d1 (hμτm t1 h1v))
    obtain ⟨ca2, cb2⟩ := hcfg a2 rot2 sc2 t2 true false haD2 hsc20 hp2 hbank2 hτ2c h2v t2l' d2
      (hμa.comp_strictMonoOn d2 (hμτm t2 h2v))
    have hlt : τ1 za < τ1 zb := by rw [ea, eb]; exact d2 hmJ hpJ hsubI
    have hz : zb < za := (d1.lt_iff_gt hza hzb).1 hlt
    refine ⟨q, q', ⟨c, ρ, a2, rot2, sc2⟩, s, e2, τ2, c1, t, fun z => μ (τ2 z), q, q',
      ⟨c, ρ, a1, rot1, sc1⟩, s, e2, τ1, c1, t, fun z => μ (τ1 z), ca2, cb2, hbm _ rfl, ca1, cb1,
      hbm _ rfl, _, hmJ, _, hpJ, zb, hzb, za, hza, hsubI, hz, ea.symm, eb.symm, ?_, ?_⟩
    · simp only [ea]
    · simp only [eb]

end IGBlueprint.Lib.N27_5
