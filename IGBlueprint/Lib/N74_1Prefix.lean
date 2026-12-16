import IGBlueprint.Lib.N74_1Kernel

/-!
# Node 74.1: convergence of prefixes

If raw curves `p k` converge to `a` in matching cost, then along a subsequence the prefixes
`p k '' Iic t` converge, in the two-sided (Hausdorff) sense, to a prefix `a '' Iic τ`
(`prefix_tendsto`).

For simple transient rays whose paths converge in `fd`, the traces at cut `0` converge in the
sense used by `N74_1Kernel.recip_tendsto` (`trace_tendsto`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N74_1Prefix

open IGBlueprint IGBlueprint.Lib.N74_1Ray

section Raw

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

theorem dist_le_sdist' (x y : Sph) : dist x y ≤ sdist x y :=
  IGBlueprint.Lib.CurveBorel.dist_le_sdist x y

/-- Matchings realizing the matching costs up to `1/(k+1)`. -/
theorem exists_matchings {p : ℕ → RawCurve} {a : RawCurve}
    (h : Tendsto (fun k => matchCost (p k) a) atTop (𝓝 0)) :
    ∃ (E : ℕ → unitInterval ≃o unitInterval) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ k u, sdist (p k u) (a (E k u)) ≤ ε k := by
  have hex : ∀ k : ℕ, ∃ E : unitInterval ≃o unitInterval,
      IGBlueprint.Lib.CurveBorel.mc (p k) a E < matchCost (p k) a + 1 / ((k : ℝ) + 1) :=
    fun k => IGBlueprint.Lib.CurveBorel.exists_mc_lt (by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith)
  choose E hE using hex
  refine ⟨E, fun k => IGBlueprint.Lib.CurveBorel.mc (p k) a (E k), ?_,
    fun k u => IGBlueprint.Lib.CurveBorel.le_mc _ _ _ u⟩
  have hup : Tendsto (fun k : ℕ => matchCost (p k) a + 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using h.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun k => ?_) (fun k => (hE k).le) hup
  exact (IGBlueprint.Lib.sdist_nonneg _ _).trans (IGBlueprint.Lib.CurveBorel.le_mc _ _ _ 0)

/-- **Convergence of prefixes.** -/
theorem prefix_tendsto {p : ℕ → RawCurve} {a : RawCurve}
    (h : Tendsto (fun k => matchCost (p k) a) atTop (𝓝 0)) (t : unitInterval) :
    ∃ τ : unitInterval, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ y ∉ a '' Iic τ, ∃ r > 0, ∀ᶠ k in atTop, ∀ u ≤ t, r ≤ sdist y (p (φ k) u)) ∧
      (∀ y ∈ a '' Iic τ, ∃ u : ℕ → unitInterval, (∀ k, u k ≤ t) ∧
        Tendsto (fun k => sdist (p (φ k) (u k)) y) atTop (𝓝 0)) := by
  obtain ⟨E, ε, hε, hE⟩ := exists_matchings h
  obtain ⟨τ, -, φ, hφ, hτ⟩ := isCompact_univ.tendsto_subseq (x := fun k => E k t)
    (fun k => mem_univ _)
  have hε' : Tendsto (fun k => ε (φ k)) atTop (𝓝 0) := hε.comp hφ.tendsto_atTop
  have huc := CompactSpace.uniformContinuous_of_continuous a.continuous
  refine ⟨τ, φ, hφ, ?_, ?_⟩
  · intro y hy
    set L := a '' Iic τ with hL
    have hLc : IsClosed L := (isClosed_Iic.isCompact.image a.continuous).isClosed
    have hLne : L.Nonempty := ⟨a τ, τ, mem_Iic.2 le_rfl, rfl⟩
    have hd : 0 < infDist y L := (hLc.notMem_iff_infDist_pos hLne).1 hy
    set d := infDist y L with hdd
    obtain ⟨δ, hδ, hδa⟩ := Metric.uniformContinuous_iff.1 huc (d/4) (by linarith)
    refine ⟨d/2, by linarith, ?_⟩
    have h1 : ∀ᶠ k in atTop, dist (E (φ k) t) τ < δ := (tendsto_iff_dist_tendsto_zero.1 hτ)
      |>.eventually (gt_mem_nhds hδ)
    have h2 : ∀ᶠ k in atTop, ε (φ k) < d/4 := hε'.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with k hk1 hk2 u hu
    set x := p (φ k) u
    set w := E (φ k) u
    have hxw : dist x (a w) < d/4 := (dist_le_sdist' _ _).trans_lt ((hE _ u).trans_lt hk2)
    have hwT : w ≤ E (φ k) t := (E (φ k)).monotone hu
    have hfar : ∃ z ∈ L, dist x z < d/2 := by
      rcases le_total w τ with hw | hw
      · exact ⟨a w, ⟨w, mem_Iic.2 hw, rfl⟩, by linarith⟩
      · refine ⟨a τ, ⟨τ, mem_Iic.2 le_rfl, rfl⟩, ?_⟩
        have hwτ : dist w τ < δ := by
          have e1 : dist w τ = (w : ℝ) - τ := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (show (τ : ℝ) ≤ w from hw))]
          have e2 : dist (E (φ k) t) τ = (E (φ k) t : ℝ) - τ := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (show (τ : ℝ) ≤ E (φ k) t from hw.trans hwT))]
          rw [e1]
          rw [e2] at hk1
          have : (w : ℝ) ≤ E (φ k) t := hwT
          linarith
        have := hδa hwτ
        linarith [dist_triangle x (a w) (a τ)]
    obtain ⟨z, hz, hxz⟩ := hfar
    have h3 : d ≤ dist y z := infDist_le_dist_of_mem hz
    have h4 := dist_triangle y x z
    have := dist_le_sdist' y x
    linarith
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨fun k => (E (φ k)).symm (min v (E (φ k) t)), fun k => ?_, ?_⟩
    · rw [← (E (φ k)).le_iff_le, OrderIso.apply_symm_apply]
      exact min_le_right _ _
    · have hm : Tendsto (fun k => a (min v (E (φ k) t))) atTop (𝓝 (a v)) := by
        have h1 : Tendsto (fun k => min v (E (φ k) t)) atTop (𝓝 (min v τ)) :=
          (tendsto_const_nhds (x := v)).min hτ
        have := (a.continuous.tendsto _).comp h1
        rwa [Function.comp_def, min_eq_left (show v ≤ τ from hv)] at this
      rw [tendsto_iff_dist_tendsto_zero] at hm
      have hm' : Tendsto (fun k => π / 2 * dist (a (min v (E (φ k) t))) (a v)) atTop (𝓝 0) := by
        simpa using hm.const_mul (π / 2)
      refine squeeze_zero (fun k => IGBlueprint.Lib.sdist_nonneg _ _)
        (fun k => IGBlueprint.Lib.CurveBorel.sdist_triangle _ (a (min v (E (φ k) t))) _) ?_
      rw [show (0 : ℝ) = 0 + 0 by simp]
      refine Tendsto.add (squeeze_zero (fun k => IGBlueprint.Lib.sdist_nonneg _ _) (fun k => ?_) hε')
        (squeeze_zero (fun k => IGBlueprint.Lib.sdist_nonneg _ _)
          (fun k => IGBlueprint.Lib.CurveBorel.sdist_le_dist _ _) hm')
      have := hE (φ k) ((E (φ k)).symm (min v (E (φ k) t)))
      rw [OrderIso.apply_symm_apply] at this
      exact this

end Raw

/-! ### Traces of rays -/

/-- The parameter `1/2` (the cut `0` of the logistic clock). -/
def half : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

theorem sig_le_half {s : ℝ} (hs : s ≤ 0) : sig s ≤ 1/2 := by
  unfold sig
  rw [div_le_iff₀ (by positivity)]
  have := Real.exp_le_one_iff.2 hs
  linarith

/-- The trace at cut `0` is the image of the first half of the path. -/
theorem image_half {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) :
    rawPath hg ht '' Iic half = pt '' e.trace 0 := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : (u : ℝ) ≤ 1/2 := hu
    show pathFun e u ∈ _
    unfold pathFun
    by_cases h0 : (u : ℝ) ≤ 0
    · simp only [h0, ↓reduceIte]
      exact mem_image_of_mem _ (zero_mem_trace e 0)
    · have h1 : (u : ℝ) < 1 := by linarith
      simp only [h0, h1, ↓reduceIte]
      refine mem_image_of_mem _ (mem_insert_of_mem _ ⟨_, ?_, rfl⟩)
      push Not at h0
      show Real.log (u / (1 - u)) ≤ 0
      refine Real.log_nonpos (by positivity) ?_
      rw [div_le_one (by linarith)]
      linarith
  · rintro ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · refine ⟨0, ?_, ?_⟩
      · show (0 : ℝ) ≤ 1/2
        norm_num
      · show pathFun e 0 = pt 0
        unfold pathFun
        simp
    · refine ⟨⟨sig s, sig_mem s⟩, sig_le_half hs, ?_⟩
      exact pathFun_sig e s

theorem matchCost_path {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (A : Curve) :
    matchCost (rawPath hg ht) A.rep = e.path.fd A := by
  rw [path_eq_ofRaw hg ht]
  conv_rhs => rw [← N17_2Chart.ofRaw_rep A]
  exact (IGBlueprint.Lib.CurveBorel.fd_ofRaw _ _).symm

theorem sqrt_bounds (x : ℝ) (hx : 0 ≤ x) : 1 ≤ Real.sqrt (1 + x ^ 2) ∧ Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
  constructor
  · have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x ^ 2 by nlinarith)
    rwa [Real.sqrt_one] at this
  · rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩

theorem sarg_pt (z w : ℂ) : IGBlueprint.Lib.CurveBorel.sarg (pt z) (pt w) =
    ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := rfl

theorem sdist_pt_le (z w : ℂ) : sdist (pt z) (pt w) ≤ π * ‖z - w‖ := by
  refine (IGBlueprint.Lib.CurveBorel.sdist_le_pi_mul _ _).trans
    (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  rw [sarg_pt]
  have h1 := (sqrt_bounds ‖z‖ (norm_nonneg z)).1
  have h2 := (sqrt_bounds ‖w‖ (norm_nonneg w)).1
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le h1 h2)

theorem norm_sub_le_sdist (z w : ℂ) :
    ‖z - w‖ ≤ (1 + ‖z‖) * (1 + ‖w‖) * sdist (pt z) (pt w) := by
  have h := IGBlueprint.Lib.CurveBorel.two_sarg_le_sdist (pt z) (pt w)
  rw [sarg_pt] at h
  obtain ⟨a1, a2⟩ := sqrt_bounds ‖z‖ (norm_nonneg z)
  obtain ⟨b1, b2⟩ := sqrt_bounds ‖w‖ (norm_nonneg w)
  set gz := Real.sqrt (1 + ‖z‖ ^ 2)
  set gw := Real.sqrt (1 + ‖w‖ ^ 2)
  have hpos : 0 < gz * gw := by positivity
  have e : ‖z - w‖ = ‖z - w‖ / (gz * gw) * (gz * gw) := by field_simp
  have hq : 0 ≤ ‖z - w‖ / (gz * gw) := by positivity
  have hs : 0 ≤ sdist (pt z) (pt w) := IGBlueprint.Lib.sdist_nonneg _ _
  calc ‖z - w‖ = ‖z - w‖ / (gz * gw) * (gz * gw) := e
    _ ≤ ‖z - w‖ / (gz * gw) * ((1 + ‖z‖) * (1 + ‖w‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul a2 b2 (by linarith) (by positivity)) hq
    _ ≤ sdist (pt z) (pt w) * ((1 + ‖z‖) * (1 + ‖w‖)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (1 + ‖z‖) * (1 + ‖w‖) * sdist (pt z) (pt w) := by ring

/-- **Convergence of the traces at cut `0`.** -/
theorem trace_tendsto {e : ℕ → PlaneRay} (hg : ∀ k, (e k).generated)
    (ht : ∀ k, Tendsto (e k).η atTop (Bornology.cobounded ℂ)) (hs : ∀ k, (e k).path.Simple)
    {A : Curve} (hA : Tendsto (fun k => (e k).path.fd A) atTop (𝓝 0)) :
    ∃ τ : unitInterval, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ z ∉ pt ⁻¹' (A.rep '' Iic τ), ∃ r > 0, ∀ᶠ k in atTop,
        Disjoint (ball z r) ((e (φ k)).trace 0)) ∧
      (∀ z ∈ pt ⁻¹' (A.rep '' Iic τ), ∃ v : ℕ → ℂ, (∀ k, v k ∈ (e (φ k)).trace 0) ∧
        Tendsto v atTop (𝓝 z)) := by
  have h : Tendsto (fun k => matchCost (rawPath (hg k) (ht k)) A.rep) atTop (𝓝 0) := by
    simpa only [matchCost_path] using hA
  obtain ⟨τ, φ, hφ, hup, hlow⟩ := prefix_tendsto h half
  refine ⟨τ, φ, hφ, ?_, ?_⟩
  · intro z hz
    obtain ⟨r, hr, hev⟩ := hup (pt z) hz
    refine ⟨r / π, div_pos hr Real.pi_pos, ?_⟩
    filter_upwards [hev] with k hk
    rw [Set.disjoint_left]
    intro w hw hwK
    have hmem : pt w ∈ rawPath (hg (φ k)) (ht (φ k)) '' Iic half := by
      rw [image_half]
      exact mem_image_of_mem _ hwK
    obtain ⟨u, hu, hue⟩ := hmem
    have h1 := hk u hu
    rw [hue] at h1
    have h2 := sdist_pt_le z w
    have h3 : ‖z - w‖ < r / π := by rw [← dist_eq_norm, dist_comm]; exact mem_ball.1 hw
    have h4 : π * ‖z - w‖ < r := by
      have := mul_lt_mul_of_pos_left h3 Real.pi_pos
      rwa [mul_div_cancel₀ _ Real.pi_pos.ne'] at this
    linarith
  · intro z hz
    obtain ⟨u, hu, hlim⟩ := hlow (pt z) hz
    have hmem : ∀ k, ∃ v ∈ (e (φ k)).trace 0, pt v = rawPath (hg (φ k)) (ht (φ k)) (u k) :=
      fun k => by
        have : rawPath (hg (φ k)) (ht (φ k)) (u k) ∈ pt '' (e (φ k)).trace 0 := by
          rw [← image_half]
          exact mem_image_of_mem _ (hu k)
        obtain ⟨v, hv, hve⟩ := this
        exact ⟨v, hv, hve⟩
    choose v hv hve using hmem
    refine ⟨v, hv, ?_⟩
    set R := Real.exp 0 / QuantumZipper.CA.Koebe.koebeCovConst
    have hvR : ∀ k, ‖v k‖ ≤ R := fun k =>
      mem_closedBall_zero_iff.1 (N74_1Kernel.trace_subset (hg _) (ht _) (hs _) 0 (hv k))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun k => (1 + R) * (1 + ‖z‖) * sdist (pt (v k)) (pt z)) atTop (𝓝 0) := by
      have := hlim.const_mul ((1 + R) * (1 + ‖z‖))
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      rw [hve]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hb
    refine (norm_sub_le_sdist (v k) z).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hvR k])
      (by positivity)) (IGBlueprint.Lib.sdist_nonneg _ _)

/-! ### Properties of a limit set -/

section Limit

variable {K : ℕ → Set ℂ} {K₀ : Set ℂ}
  (hup : ∀ z ∉ K₀, ∃ r > 0, ∀ᶠ k in atTop, Disjoint (ball z r) (K k))
  (hlow : ∀ z ∈ K₀, ∃ v : ℕ → ℂ, (∀ k, v k ∈ K k) ∧ Tendsto v atTop (𝓝 z))

include hup in
theorem mem_limit {z : ℂ} {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {w : ℕ → ℂ}
    (hw : ∀ k, w k ∈ K (ψ k)) (hwz : Tendsto w atTop (𝓝 z)) : z ∈ K₀ := by
  by_contra hz
  obtain ⟨r, hr, hev⟩ := hup z hz
  have h1 := hψ.eventually hev
  have h2 : ∀ᶠ k in atTop, w k ∈ ball z r := hwz.eventually (ball_mem_nhds z hr)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  exact Set.disjoint_left.1 hk1 hk2 (hw k)

include hup in
theorem zero_mem_limit (h0 : ∀ k, (0 : ℂ) ∈ K k) : (0 : ℂ) ∈ K₀ :=
  mem_limit hup tendsto_id (w := fun _ => 0) h0 tendsto_const_nhds

include hlow in
theorem limit_subset {R : ℝ} (hR : ∀ k, K k ⊆ closedBall 0 R) : K₀ ⊆ closedBall 0 R := by
  intro z hz
  obtain ⟨v, hv, hvz⟩ := hlow z hz
  exact isClosed_closedBall.mem_of_tendsto hvz (Eventually.of_forall fun k => hR k (hv k))

include hup hlow in
theorem isClosed_limit : IsClosed K₀ := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  refine ⟨_, (hup z hz).choose_spec.1, fun w hw hwK => ?_⟩
  obtain ⟨v, hv, hvw⟩ := hlow w hwK
  have h1 := (hup z hz).choose_spec.2
  have h2 : ∀ᶠ k in atTop, v k ∈ ball z (hup z hz).choose :=
    hvw.eventually (isOpen_ball.mem_nhds hw)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  exact Set.disjoint_left.1 hk1 hk2 (hv k)

include hup in
theorem exists_far_limit {R ρ : ℝ} (hR : ∀ k, K k ⊆ closedBall 0 R)
    (hfar : ∀ k, ∃ z ∈ K k, ρ ≤ ‖z‖) : ∃ z ∈ K₀, ρ ≤ ‖z‖ := by
  choose w hw hwρ using hfar
  obtain ⟨z, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
    (fun k => hR k (hw k))
  refine ⟨z, mem_limit hup hψ.tendsto_atTop (fun k => hw (ψ k)) hlim, ?_⟩
  exact ge_of_tendsto (continuous_norm.tendsto z |>.comp hlim)
    (Eventually.of_forall fun k => hwρ (ψ k))

end Limit

/-- **The limit hull at cut `0`.** For simple transient rays whose paths converge in `fd`, along
a subsequence the traces at cut `0` converge to a compact `K₀ ∋ 0` reaching distance `1`. -/
theorem trace_limit {e : ℕ → PlaneRay} (hg : ∀ k, (e k).generated)
    (ht : ∀ k, Tendsto (e k).η atTop (Bornology.cobounded ℂ)) (hs : ∀ k, (e k).path.Simple)
    {A : Curve} (hA : Tendsto (fun k => (e k).path.fd A) atTop (𝓝 0)) :
    ∃ τ : unitInterval, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ z ∉ pt ⁻¹' (A.rep '' Iic τ), ∃ r > 0, ∀ᶠ k in atTop,
        Disjoint (ball z r) ((e (φ k)).trace 0)) ∧
      (∀ z ∈ pt ⁻¹' (A.rep '' Iic τ), ∃ v : ℕ → ℂ, (∀ k, v k ∈ (e (φ k)).trace 0) ∧
        Tendsto v atTop (𝓝 z)) ∧
      (0 : ℂ) ∈ pt ⁻¹' (A.rep '' Iic τ) ∧ IsCompact (pt ⁻¹' (A.rep '' Iic τ)) ∧
      (∃ z ∈ pt ⁻¹' (A.rep '' Iic τ), 1 ≤ ‖z‖) := by
  obtain ⟨τ, φ, hφ, hup, hlow⟩ := trace_tendsto hg ht hs hA
  set R := Real.exp 0 / QuantumZipper.CA.Koebe.koebeCovConst
  have hR : ∀ k, (e (φ k)).trace 0 ⊆ closedBall 0 R := fun k =>
    N74_1Kernel.trace_subset (hg _) (ht _) (hs _) 0
  refine ⟨τ, φ, hφ, hup, hlow, zero_mem_limit hup (fun k => zero_mem_trace _ 0), ?_, ?_⟩
  · exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_limit hup hlow)
      (limit_subset hlow hR)
  · have := exists_far_limit hup hR (fun k => N74_1Kernel.exists_far (hg _) (ht _) (hs _) 0)
    simpa only [Real.exp_zero] using this

end IGBlueprint.Lib.N74_1Prefix
