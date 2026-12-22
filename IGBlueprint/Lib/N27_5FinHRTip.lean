import IGBlueprint.Lib.N27_5FinHRBank
import IGBlueprint.Lib.N27_5FinHRChart
import IGBlueprint.Lib.N27_5FinHRJoint
import IGBlueprint.Lib.N27_5FinChart

/-!
# Node 27.5, the heights read from the field: a chart at a new tip

`bank_port`: near a new tip the complement of the past lies in one component of a disc. `tip_onto`: an anchored
chart covers it by points near the origin. `tipX_of`: an anchored chart into a disc is a tip chart `TipX` at small
scales. `fibre_val`: in almost every fibre of a stopped ray the field, read in this chart, has the boundary value of
the bare word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im
open IGBlueprint.Lib.N27_3K7 (rcd)
open IGBlueprint.Lib.N27_5Fin (TipX tmG chartMap Matched mid points_mid mid_up)
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)

variable {e : PlaneRay} {T τ : ℝ} {p : Seed} {V : Window} {c : ℂ} {ρ : ℝ}

theorem hul_rcd : hul 0 (rcd e τ) = e.trace τ := by rw [N27_3K7.hul_eq]; simp

theorem crv_zero : N27_3K7.crv 0 e τ = e.η τ := by simp [N27_3K7.crv]

/-- **Near a new tip there is one component.** -/
theorem bank_port (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) (hmem : e.η τ ∈ ball c ρ) :
    ∃ s > 0, ∃ δ > 0, ∀ w, ((ball (e.η τ) s \ e.trace τ) ∩ cell c ρ w (e.trace τ)).Nonempty →
      ball (e.η τ) s \ e.trace τ ⊆ cell c ρ w (e.trace τ) ∧
        MapsTo (N27_3Fin.bank 0 (rcd e τ)) (H ∩ ball 0 δ) (cell c ρ w (e.trace τ)) := by
  obtain ⟨s₀, hs₀, hs₀'⟩ := Metric.isOpen_iff.1 isOpen_ball _ hmem
  obtain ⟨r', hr', hm'⟩ := N27_3K7.bank_small hg hτ 0 hs₀
  rw [crv_zero] at hm'
  set r := min r' 1 with hr
  have hr0 : 0 < r := lt_min hr' one_pos
  have hgr : (rcd e τ).2.geometricTo (rcd e τ).1 := N27_3K1.rcd_geo hg hτ
  have hm : MapsTo (N27_3Fin.bank 0 (rcd e τ)) (H ∩ ball 0 r) (ball c ρ \ e.trace τ) := fun u hu =>
    ⟨hs₀' (hm' ⟨hu.1, ball_subset_ball (min_le_left _ _) hu.2⟩), by
      rw [← hul_rcd]; exact N27_3K7.bank_off hg hτ 0 hu.1⟩
  have hbc : ContinuousOn (N27_3Fin.bank 0 (rcd e τ)) (H ∩ ball 0 r) := by
    have h1 := (N27_3K2.bkChart_bank (z := 0) hgr (Ω := (hul 0 (rcd e τ))ᶜ) disjoint_compl_left hr0
      fun u hu => by rw [hul_rcd]; exact (hm hu).2).diff.continuousOn
    rwa [Complex.ofReal_zero, min_eq_left (min_le_right _ _)] at h1
  have hcn : IsPreconnected (N27_3Fin.bank 0 (rcd e τ) '' (H ∩ ball 0 r)) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _ hbc
  obtain ⟨s, hs, hon⟩ := N27_3K7.bank_onto hN hg hτ 0 hr0
  rw [crv_zero, hul_rcd] at hon
  have hsub : ball (e.η τ) s \ e.trace τ ⊆ N27_3Fin.bank 0 (rcd e τ) '' (H ∩ ball 0 r) := fun y hy => by
    obtain ⟨u, hu, he⟩ := hon y hy.1 hy.2
    exact ⟨u, hu, he⟩
  refine ⟨s, hs, r, hr0, fun w ⟨y, hy, hyw⟩ => ?_⟩
  have h1 : N27_3Fin.bank 0 (rcd e τ) '' (H ∩ ball 0 r) ⊆ cell c ρ w (e.trace τ) := by
    unfold cell at hyw ⊢
    rw [connectedComponentIn_eq hyw]
    exact hcn.subset_connectedComponentIn (hsub hy) (image_subset_iff.2 hm)
  exact ⟨hsub.trans h1, image_subset_iff.1 h1⟩

/-- **An anchored chart covers a neighbourhood of the tip by points near the origin.** -/
theorem tip_onto (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) {Φ : ℂ → ℂ} (hA : Anchored Φ 0 (rcd e τ) 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ s > 0, ball (e.η τ) s \ e.trace τ ⊆ Φ '' (H ∩ ball 0 ε) := by
  obtain ⟨κ, δ, hδ, f1, f2, f3⟩ := hA
  have hm0 : 0 < min δ ε := lt_min hδ hε
  obtain ⟨r, hr, k, hk, hkm, hki, -⟩ := (f1.mono (ball_subset_ball (min_le_left δ ε))).inverse hm0
  rw [f2] at hkm hki hk
  rw [Complex.zero_re] at hk
  rw [Complex.ofReal_zero] at hkm f3
  obtain ⟨s, hs, hon⟩ := N27_3K7.bank_onto hN hg hτ 0 hr
  rw [crv_zero, hul_rcd] at hon
  refine ⟨s, hs, fun y hy => ?_⟩
  obtain ⟨u, hu, he⟩ := hon y hy.1 hy.2
  have h1 : k u ∈ H := hk.up u (by rw [Complex.ofReal_zero]; exact hu.2) hu.1
  have h2 := hkm hu.2
  refine ⟨k u, ⟨h1, ball_subset_ball (min_le_right _ _) h2⟩, ?_⟩
  rw [f3 ⟨h1, ball_subset_ball (min_le_left _ _) h2⟩, Function.comp_apply, hki u hu.2, he]

/-- **An anchored chart into a disc is a tip chart at small scales.** -/
theorem tipX_of (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) (hp : p.good)
    (hV : closure (ball c ρ) ⊆ points V) {Φ : ℂ → ℂ} (dΦ : DifferentiableOn ℂ Φ H) (iΦ : InjOn Φ H)
    (hΦ : MapsTo Φ H (ball c ρ \ e.trace τ)) (hA : Anchored Φ 0 (rcd e τ) 0) :
    ∃ (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (D : ℝ),
      TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ 1 D ∧ EqOn (chartMap e τ o G) Φ H := by
  obtain ⟨κ, δ₀, hδ₀, f1, f2, f3⟩ := hA
  have hbk : ∀ u, N27_3Fin.bank 0 (rcd e τ) u = F (e.trace τ) (E (u - (e.U τ : ℂ))) := fun u => by
    rw [N27_3K7.bank_eq, add_zero]
  rw [Complex.ofReal_zero] at f2 f3
  have hb0 : ball ((0 : ℝ) : ℂ) δ₀ = ball (0 : ℂ) δ₀ := by rw [Complex.ofReal_zero]
  obtain ⟨G₁, k₁, δ₁, C₁, e₁⟩ := N27_3K4.exists_tip hg hτ dΦ iΦ (fun u hu => (hΦ hu).2) hδ₀
    (hb0 ▸ f1.diff.continuousOn) (fun u hu => f1.up u (hb0 ▸ hu.2) hu.1)
    (fun t ht => f1.real _ (hb0 ▸ ht) (by simp)) f2 (fun u hu => by rw [f3 hu, Function.comp_apply, hbk])
  have hρ : -2 < p.ρ := hp.2
  obtain ⟨o, o1, o2, o3, c₀, hc₀, o4⟩ := exists_opening (w := -e.U τ) (x := e.X τ) (ρ := p.ρ) hN.X hρ
  have hoz : 0 < o.z.im := (N24_1Fin.geo_of_valid o2).z_pos
  have how : o.a = e.lifted p.ρ τ := by
    rw [o1]; show _ = CircleWord.reciprocal (-e.U τ) (-(e.U τ + e.X τ)) p.ρ
    congr 1; ring
  obtain ⟨G₂, k₂, δ₂, C, e₂⟩ := C₁.change hoz (by rw [o1]; rfl)
  have hkc : ContinuousAt k₂ 0 := by
    have := C.chart.flat.diff.continuousOn
    rw [Complex.ofReal_zero] at this
    exact this.continuousAt (ball_mem_nhds _ C.chart.pos)
  obtain ⟨r₁, hr₁, hsm⟩ := Metric.eventually_nhds_iff_ball.1
    (hkc.norm.eventually_lt continuousAt_const (show ‖k₂ 0‖ < c₀ by rw [C.chart.zero, norm_zero]; exact hc₀))
  set D := min δ₂ r₁ / 2 with hD
  have hD0 : 0 < D := half_pos (lt_min C.chart.pos hr₁)
  have hDd : D < δ₂ := by have := min_le_left δ₂ r₁; have := C.chart.pos; linarith
  have hDr : D < r₁ := by have := min_le_right δ₂ r₁; linarith
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, a3, b3, c3⟩ := C.exists_logs
  have hval : EqOn (chartMap e τ o G₂) Φ H := fun u hu => by
    show phys (e.trace τ) o (G₂ u) = _
    rw [e₂ _ hu, e₁ _ hu]
  refine ⟨o, G₂, k₂, δ₂, ℓ₁, ℓ₂, ℓ₃, D, ⟨C, ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩, one_pos, hD0, hDd, how, o2, o3,
    N27_5Fin.outer_out C one_pos hD0 hDd, ⟨c₀, hc₀, o4, fun z hz => hsm _ (ball_subset_ball hDr.le hz)⟩, ?_⟩, hval⟩
  refine (N27_5Fin.outer_maps C one_pos hD0 hDd isClosed_closure fun u hu => ?_).mono_right hV
  refine subset_closure ?_
  show chartMap e τ o G₂ u ∈ ball c ρ
  rw [hval hu]; exact (hΦ hu).1

/-! ### Reading near the origin -/

/-- The middle cap contains a half-disc. -/
theorem mid_near (D : ℝ) : H ∩ ball (0 : ℂ) (D / 3) ⊆ points (mid 1 D) := fun u hu => by
  rw [points_mid]
  have h1 : 0 < u.im := hu.1
  refine ⟨h1, ?_⟩
  have h2 := mem_ball_zero_iff.1 hu.2
  have h3 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h4 : ‖u‖ ^ 2 < (D / 3) ^ 2 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  nlinarith

theorem mid_le (a D : ℝ) : mid a D ≤ hWin := fun _ hu => mid_up hu

/-- Fields with the same restriction to the middle cap have the same value. -/
theorem val_of_mid {D : ℝ} (hD : 0 < D) {f g : HField} {v : ℝ} (hg : Val g v)
    (h : restrictField (mid 1 D) g = restrictField (mid 1 D) f) : Val f v := by
  have := hg.congr (f := f) (c := 0) (show 0 < D / 3 by positivity) fun φ hφ => ?_
  · rwa [add_zero] at this
  have hs : tsupport φ ⊆ points (mid 1 D) := hφ.trans (mid_near D)
  have h1 := congrArg (fun k => k (asTest (mid 1 D) φ)) h
  beta_reduce at h1
  have h2 : asTest hWin (asTest (mid 1 D) φ) = φ := by
    refine DFunLike.ext _ _ fun z => ?_
    rw [N4_7.asTest_apply (mid_le 1 D), N2_3.coe_asTest φ hs]
  rw [N2_3R.restrictField_apply (mid_le 1 D), N2_3R.restrictField_apply (mid_le 1 D), h2] at h1
  rw [h1]; ring

/-- The restriction of a read field. -/
theorem restrict_pull {U A B : Window} (hAB : A ≤ B) {f : ℂ → ℂ} {b : ℂ → ℝ} (hf : DifferentiableOn ℂ f (points B))
    (hi : InjOn f (points B)) (hm : MapsTo f (points B) (points U)) (hb : ContinuousOn b (points B)) (h : Fld U) :
    restrictField A (pullAdd B f b h) = pullAdd A f b h := by
  rw [← N27_3Fin.pullAdd_self hAB, N4_6FieldCompose.pullAdd_comp (g := fun z => z) (b := fun _ => 0) hf hi hm hb
    differentiableOn_id (injOn_id _) (fun _ hz => hAB hz) continuousOn_const]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun _ _ => add_zero _

/-! ### The value in a fibre -/

theorem tmG_contH {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ) {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}
    (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (p : Seed) : ContinuousOn (tmG p K ℓ₁ ℓ₂ ℓ₃) H := by
  have h1 := (C.phiL_diff L).continuousOn
  exact ((continuousOn_const.mul (C.aC_lift L).1).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))

/-- **The boundary value in a fibre.** -/
theorem fibre_val {U : Window} {o : Opening} {G k₀ : ℂ → ℂ} {δ D : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}
    (X : TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ 1 D) (hVU : V ≤ U) (hp : p.good) (hg : e.geometricTo T) (hτ : τ ≤ T)
    (hm : MapsTo (chartMap e τ o G) H (points U)) {κ : Measure (ExitPair U)} [IsProbabilityMeasure κ]
    (hrec : ∀ᵐ x' ∂κ, x'.1.absolute τ = e.absolute τ ∧ Adm p V x'.1)
    (ht : o.tested (inest G k₀ 1 D) p.q (κ.map (o.fromExit (inest G k₀ 1 D) p τ))) :
    ∀ᵐ x ∂κ, Val (pullAdd hWin (chartMap e τ o G) (tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃) x.2) (val0 p.q) := by
  filter_upwards [X.to_ray hVU hp hg hτ hrec ht (ae_val hp.1)] with x ⟨w, hw, hM⟩
  refine val_of_mid X.hD hw (hM.2.trans ?_)
  exact (restrict_pull (mid_le 1 D) X.C.phys_diff X.C.phys_inj hm (tmG_contH X.C X.L p) x.2).symm

end IGBlueprint.Lib.N27_5FinHR
