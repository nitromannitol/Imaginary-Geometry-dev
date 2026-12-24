import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N1_2Mark
import QuantumZipper.Proofs.GFF.K3.BubbleHardy
import QuantumZipper.Proofs.Complex.KoebeBasic

/-!
# What the conformal chart of an annular cut gives

The domain of a cut is a simply connected region with a compact piece removed, and it is the image of a
ring. Three facts follow, none of which looks at the cut itself. A window which misses a point of every
small circle about some centre admits its zero-boundary field. A punctured simply connected region is
not the image of a ring, so the removed piece is more than a point and the window admits its field.
An injective holomorphic map of an open set has a holomorphic inverse, so points near the edge of the
ring are sent near the edge of the region.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
open scoped Real ENNReal NNReal Classical
open QuantumZipper QuantumZipper.K3 LQGMetric
namespace IGBlueprint.Lib.N79_1Cut
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N22_1 N30_2MeanAnchor N30_2PlanarSquare

/-! ### Admissibility -/

theorem small_ball_L2 {U : Set ℂ} {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hC : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∃ z, z ∉ U ∧ ‖z‖ = ρ) :
    ∀ f : ℂ→ℝ, f∈zeroSpace U →
      (∫ z in ball 0 r,f z^2)≤4*Real.pi^2*r^2*(∫ z,‖fderiv ℝ f z‖^2) := by
  intro f hf
  let a (n : ℕ) := r/((n:ℝ)+2)
  have ha (n : ℕ) : 0<a n := by unfold a;positivity
  have har (n : ℕ) : a n<r := by
    unfold a
    exact div_lt_self hr (by have h : (0:ℝ)≤n := Nat.cast_nonneg _;linarith)
  let S (n : ℕ) : Set ℂ := {z|a n<‖z‖ ∧ ‖z‖<r}
  have hSm (n : ℕ) : MeasurableSet (S n) := (measurableSet_lt measurable_const continuous_norm.measurable).inter (measurableSet_lt continuous_norm.measurable measurable_const)
  have hSmono : Monotone S := by
    intro n m hnm z hz
    exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 2)) hz.1,hz.2⟩
  have hS : ⋃ n,S n=ball 0 r\{0} := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨mem_ball_zero_iff.2 hn.2,fun hz=>by have hh := hn.1;rw [mem_singleton_iff.1 hz,norm_zero] at hh;exact (not_lt_of_ge (ha n).le) hh⟩
    · intro hz
      have hz0 : 0<‖z‖ := norm_pos_iff.2 hz.2
      obtain ⟨n,hn⟩ := exists_nat_gt (r/‖z‖)
      refine ⟨n,?_,mem_ball_zero_iff.1 hz.1⟩
      exact (div_lt_iff₀ (by positivity)).2 (by
        have h := (div_lt_iff₀ hz0).1 hn
        nlinarith)
  have hfint : Integrable (fun z=>f z^2) := (hf.1.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hf.2.1.mul_left (f:=f))
  have hDint : Integrable (fun z=>‖fderiv ℝ f z‖^2) :=
    (hf.1.continuous_fderiv (by simp)).norm.pow 2 |>.integrable_of_hasCompactSupport (by simpa [pow_two] using (hf.2.1.fderiv ℝ).norm.mul_left (f:=fun z=>‖fderiv ℝ f z‖))
  have hbound (n : ℕ) : (∫ z in S n,f z^2)≤4*Real.pi^2*r^2*(∫ z,‖fderiv ℝ f z‖^2) := by
    have hZ (ρ : ℝ) (hρ : ρ∈Ioo (a n) r) : ∃ z,‖z-0‖=ρ ∧ f z=0 := by
      obtain ⟨z,hz,hz'⟩ := hC ρ ((ha n).trans hρ.1) (hρ.2.trans_le hrR)
      exact ⟨z,by simpa using hz',image_eq_zero_of_notMem_tsupport (fun h=>hz (hf.2.2 h))⟩
    have h := hardy_annulus (hf.1.of_le (by simp)) hf.2.1 0 (ha n) (har n) hZ
    simp only [sub_zero] at h
    have hInt : IntegrableOn (fun z=>f z^2/‖z‖^2) (S n) := by
      refine Integrable.mono' ((hfint.const_mul ((a n)⁻¹^2)).integrableOn)
        ((hf.1.continuous.pow 2).measurable.div (continuous_norm.pow 2).measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hSm n)] with z hz
      change |f z^2/‖z‖^2|≤(a n)⁻¹^2*f z^2
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),mul_comm ((a n)⁻¹^2)]
      rw [div_eq_mul_inv,← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _))
        (inv_anti₀ (ha n) hz.1.le) 2) (sq_nonneg _)
    calc
      (∫ z in S n,f z^2) ≤ ∫ z in S n,r^2*(f z^2/‖z‖^2) := by
        apply integral_mono_ae hfint.integrableOn (hInt.const_mul _)
        filter_upwards [ae_restrict_mem (hSm n)] with z hz
        have hz0 := (ha n).trans hz.1
        rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hz0)]
        rw [mul_comm (r^2) (f z^2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.2.le 2) (sq_nonneg _)
      _ = r^2*(∫ z in S n,f z^2/‖z‖^2) := integral_const_mul ..
      _ ≤ r^2*(4*Real.pi^2*(∫ z in S n,‖fderiv ℝ f z‖^2)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ _ := by
        have hh := setIntegral_le_integral hDint (ae_of_all _ fun z=>sq_nonneg _) (s:=S n)
        calc _≤r^2*(4*Real.pi^2*(∫ z,‖fderiv ℝ f z‖^2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (sq_nonneg _)
             _=_ := by ring
  have hlim : Tendsto (fun n=>∫ z in S n,f z^2) atTop (𝓝 (∫ z in ⋃ n,S n,f z^2)) :=
    tendsto_setIntegral_of_monotone hSm hSmono hfint.integrableOn
  have h := le_of_tendsto' hlim hbound
  rw [hS,setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton (0:ℂ)))] at h
  exact h

theorem dual_finite {U : Set ℂ} {r : ℝ} (hr : 0<r) (hC : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∃ z, z ∉ U ∧ ‖z‖ = ρ)
    (φ : PlaneTest) : dualNormSq U (zeroSpace U) (testMeasPos φ)<⊤ := by
  have hL : ∀ f : ℂ→ℝ, f∈zeroSpace U → (∫ z in ball 0 r,f z^2)≤4*Real.pi^2*r^2*(∫ z,‖fderiv ℝ f z‖^2) :=
    small_ball_L2 hr le_rfl hC
  let D := 8*π^3*r^2
  have hD : 0≤D := by unfold D;positivity
  have hBall (f : ℂ→ℝ) (hf : f∈zeroSpace U) : ∫ z in ball 0 r,f z^2≤D*dirichletEnergyOn U f := by
    have h := hL f hf
    rw [trace_energy_integral hf] at h
    exact h.trans_eq (by unfold D;ring)
  obtain ⟨R,hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0:ℂ)
  let L := max (max R r) 1
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K := meshSquare (-L) (-L) (2*L)
  have hK : ball (0:ℂ) L⊆K := by
    intro z hz
    have hzn : ‖z‖<L := mem_ball_zero_iff.1 hz
    have h1 := Complex.abs_re_le_norm z
    have h2 := Complex.abs_im_le_norm z
    change z.re∈Ioc (-L) (-L+2*L) ∧ z.im∈Ioc (-L) (-L+2*L)
    exact ⟨⟨by linarith [abs_le.1 h1 |>.1],by linarith [abs_le.1 h1 |>.2]⟩,
      ⟨by linarith [abs_le.1 h2 |>.1],by linarith [abs_le.1 h2 |>.2]⟩⟩
  have hφK : tsupport φ⊆K := hR.trans ((ball_subset_ball ((le_max_left R r).trans (le_max_left _ _))).trans hK)
  have hrK : ball (0:ℂ) r⊆K := (ball_subset_ball ((le_max_right R r).trans (le_max_left _ _))).trans hK
  obtain ⟨C,hC,hCE⟩ := local_L2_of_ball hr hD hBall (by positivity : 0<2*L) hrK
  let g (z : ℂ) := max (φ z) 0
  have hg : Continuous g := φ.continuous.max continuous_const
  let B := ∫ z in K,g z^2
  have hB : 0≤B := integral_nonneg fun _=>sq_nonneg _
  have hBfin : IntegrableOn (fun z=>g z^2) K := integrableOn_meshSquare (hg.pow 2) _ _ _
  apply lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r:=B*C))
  unfold dualNormSq
  refine iSup₂_le fun f hf=>?_
  have hE : 0<dirichletEnergyOn U f := hf.2
  have hI : ∫ z,f z∂testMeasPos φ=∫ z in K,g z*f z := by
    rw [integral_testMeasPos_K3 φ.continuous.measurable]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [g,image_eq_zero_of_notMem_tsupport (fun h=>hz (hφK h))]
  have hμ (u : ℂ→ℝ) (hu : Continuous u) : MemLp u 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2
    exact integrableOn_meshSquare (hu.pow 2) _ _ _
  have hbound := sq_integral_mul_le (hμ g hg) (hμ f hf.1.1.continuous)
  rw [hI]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hE).2 ?_)
  exact hbound.trans ((mul_le_mul_of_nonneg_left (hCE f hf.1) hB).trans_eq (by ring))

theorem zbAdmissible_circles_zero {V : Window} {r : ℝ} (hr : 0<r)
    (hC : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∃ z, z ∉ points V ∧ ‖z‖ = ρ) : ZBAdmissible V := by
  intro φ
  let ψ : PlaneTest := LQGMetric.MarkovGerm.extC V φ
  have hψ := LQGMetric.MarkovExt.indicator_extC φ
  have hp := plane_positive_admissible_of_finite V.isOpen ψ (dual_finite hr hC ψ)
  have hn := plane_positive_admissible_of_finite V.isOpen (-ψ) (dual_finite hr hC (-ψ))
  change IsAdmissibleDual V (zeroSpace V) ((testMeasPos ψ).restrict V) at hp
  change IsAdmissibleDual V (zeroSpace V) ((testMeasNeg ψ).restrict V) at hn
  rw [←InteractingSLE.GFF.testMeasPos_indicator V.isOpen.measurableSet,hψ] at hp
  rw [←InteractingSLE.GFF.testMeasNeg_indicator V.isOpen.measurableSet,hψ] at hn
  exact ⟨hp,hn⟩

/-- A window which misses a point of every small circle about one centre is admissible. -/
theorem zbAdmissible_of_circles {V : Window} {z₀ : ℂ} {r : ℝ} (hr : 0<r)
    (hC : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∃ z, z ∉ points V ∧ ‖z-z₀‖ = ρ) : ZBAdmissible V := by
  let U : Window := ⟨(fun w => w+z₀) ⁻¹' (V : Set ℂ), V.isOpen.preimage (continuous_id.add continuous_const)⟩
  have hU : ZBAdmissible U := by
    refine zbAdmissible_circles_zero hr fun ρ h0 h1 => ?_
    obtain ⟨z,hz,hρ⟩ := hC ρ h0 h1
    refine ⟨z-z₀, fun h => hz ?_, hρ⟩
    have h2 : z-z₀+z₀ ∈ (V : Set ℂ) := h
    rwa [sub_add_cancel] at h2
  refine N25_1.zbAdmissible_translate (U := U) (V := V) (-z₀) hU ?_
  ext w
  show w ∈ (V : Set ℂ) ↔ w + -z₀ + z₀ ∈ (V : Set ℂ)
  rw [neg_add_cancel_right]

/-- A window which avoids a curve through two points of the plane is admissible. -/
theorem zbAdmissible_of_curve {V : Window} {c : Curve} (htop : OnePoint.infty ∉ c.trace)
    (hne : ¬c.trace.Subsingleton) (hV : ∀ z ∈ points V, pt z ∉ c.trace) : ZBAdmissible V := by
  rw [Set.not_subsingleton_iff] at hne
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, _, ⟨t₁, ht₁, rfl⟩, h01⟩ := hne
  have hfin : ∀ t ∈ unitInterval, pt (value (c.run t)) = c.run t := fun t ht => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1
      (show c.run t ≠ OnePoint.infty from fun h => htop ⟨t, ht, h⟩)
    rw [← hz]
    rfl
  set w : ℝ → ℂ := fun t => value (c.run t) with hw
  have hwc : ContinuousOn w unitInterval := by
    intro t ht
    have h1 := (IGBlueprint.Lib.N1_2.continuousOn_run c) t ht
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousWithinAt_iff.2 ?_
    refine h1.congr (fun s hs => ?_) ?_
    exacts [hfin s hs, hfin t ht]
  have hxy : w t₀ ≠ w t₁ := fun h => h01 (by rw [← hfin t₀ ht₀, ← hfin t₁ ht₁]; exact congrArg pt h)
  refine zbAdmissible_of_circles (z₀ := w t₀) (r := ‖w t₁ - w t₀‖)
    (norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)) fun ρ h0 h1 => ?_
  have hsub : uIcc t₀ t₁ ⊆ unitInterval := (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset ht₀ ht₁
  have hn : ContinuousOn (fun t => ‖w t - w t₀‖) (uIcc t₀ t₁) :=
    ((hwc.mono hsub).sub continuousOn_const).norm
  have hmem : ρ ∈ uIcc ‖w t₀ - w t₀‖ ‖w t₁ - w t₀‖ := by
    rw [sub_self, norm_zero, uIcc_of_le (norm_nonneg _)]
    exact ⟨h0.le, h1.le⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_uIcc hn hmem
  refine ⟨w t, fun h => hV _ h ?_, he⟩
  rw [hw]
  show pt (value (c.run t)) ∈ c.trace
  rw [hfin t (hsub ht)]
  exact ⟨t, hsub ht, rfl⟩

/-! ### Holomorphic injective maps -/

/-- The image of an open set under an injective holomorphic map is open, and the inverse is holomorphic. -/
theorem isOpen_image_and_inverse {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hi : InjOn g U) : IsOpen (g '' U) ∧ DifferentiableOn ℂ (Function.invFunOn g U) (g '' U) := by
  have key : ∀ z ∈ U, Filter.map g (𝓝 z) = 𝓝 (g z) ∧
      HasDerivAt (Function.invFunOn g U) (deriv g z)⁻¹ (g z) := by
    intro z hz
    have han : AnalyticAt ℂ g z := hg.analyticAt (hU.mem_nhds hz)
    have hd : deriv g z ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hU hg hi hz
    have hs : HasStrictDerivAt g (deriv g z) z := han.hasStrictDerivAt
    have hm : Filter.map g (𝓝 z) = 𝓝 (g z) := hs.map_nhds_eq hd
    have hinv : ∀ᶠ y in 𝓝 z, Function.invFunOn g U (g y) = y := by
      filter_upwards [hU.mem_nhds hz] with y hy using hi.leftInvOn_invFunOn hy
    have hcont : ContinuousAt (Function.invFunOn g U) (g z) := by
      have h1 : Tendsto (Function.invFunOn g U) (Filter.map g (𝓝 z)) (𝓝 z) := by
        rw [tendsto_map'_iff]
        exact tendsto_id.congr' (hinv.mono fun y hy => hy.symm)
      rw [hm] at h1
      rwa [ContinuousAt, hi.leftInvOn_invFunOn hz]
    refine ⟨hm, HasDerivAt.of_local_left_inverse (f := g) hcont ?_ hd ?_⟩
    · rw [hi.leftInvOn_invFunOn hz]
      exact hs.hasDerivAt
    · have h1 : ∀ᶠ y in Filter.map g (𝓝 z), g (Function.invFunOn g U y) = y :=
        eventually_map.2 (hinv.mono fun y hy => by rw [hy])
      rwa [hm] at h1
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [← (key z hz).1]
    exact image_mem_map (hU.mem_nhds hz)
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z hz).2.differentiableAt.differentiableWithinAt

/-- Points of the open set near its edge are sent away from every compact part of the image. -/
theorem eventually_notMem {α : Type*} {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hi : InjOn g U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ g '' U) {l : Filter α} {e : α → ℂ} {x : ℂ}
    (he : Tendsto e l (𝓝 x)) (hx : x ∉ U) (hin : ∀ᶠ a in l, e a ∈ U) : ∀ᶠ a in l, g (e a) ∉ K := by
  have h1 : IsCompact (Function.invFunOn g U '' K) :=
    hK.image_of_continuousOn ((isOpen_image_and_inverse hU hg hi).2.continuousOn.mono hKU)
  have h2 : Function.invFunOn g U '' K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact Function.invFunOn_mem (hKU hy)
  have h3 : x ∉ Function.invFunOn g U '' K := fun h => hx (h2 h)
  filter_upwards [he.eventually (h1.isClosed.isOpen_compl.mem_nhds h3), hin] with a ha haU hK'
  exact ha ⟨g (e a), hK', hi.leftInvOn_invFunOn haU⟩

/-! ### A punctured region is not a ring -/

/-- The ring between the radii `s` and `1`. -/
def shell (s : ℝ) := {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1}

theorem isOpen_shell (s : ℝ) : IsOpen (shell s) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem interior_closure_shell {s : ℝ} (hs : 0 < s) : interior (closure (shell s)) ⊆ shell s := by
  have h1 : closure (shell s) ⊆ closedBall 0 1 ∩ (ball 0 s)ᶜ := by
    refine closure_minimal (fun z hz => ⟨?_, ?_⟩) (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
    · exact mem_closedBall_zero_iff.2 hz.2.le
    · rw [mem_compl_iff, mem_ball_zero_iff]
      exact not_lt.2 hz.1.le
  refine (interior_mono h1).trans ?_
  rw [interior_inter, interior_closedBall _ one_ne_zero, interior_compl, closure_ball _ hs.ne']
  rintro z ⟨h2, h3⟩
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at h3
  exact ⟨h3, mem_ball_zero_iff.1 h2⟩

/-- No injective holomorphic maps of a ring and of the unit disc have the same image up to one point. -/
theorem not_puncture {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {g k : ℂ → ℂ} (hg : DifferentiableOn ℂ g (shell s))
    (hgi : InjOn g (shell s)) (hk : DifferentiableOn ℂ k (ball 0 1)) (hki : InjOn k (ball 0 1))
    {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) (himg : g '' shell s = k '' (ball 0 1 \ {b})) : False := by
  set D : Set ℂ := ball 0 1 with hD
  set A := shell s with hA
  have hAo : IsOpen A := isOpen_shell s
  set h : ℂ → ℂ := Function.invFunOn g A ∘ k with hh
  have hkm : ∀ z ∈ D \ {b}, k z ∈ g '' A := fun z hz => himg ▸ mem_image_of_mem k hz
  have hhm : ∀ z ∈ D \ {b}, h z ∈ A := fun z hz => Function.invFunOn_mem (hkm z hz)
  have hgh : ∀ z ∈ D \ {b}, g (h z) = k z := fun z hz => Function.invFunOn_eq (hkm z hz)
  have hhi : InjOn h (D \ {b}) := fun x hx y hy e =>
    hki hx.1 hy.1 (by rw [← hgh x hx, ← hgh y hy, e])
  have himh : h '' (D \ {b}) = A := by
    refine Subset.antisymm (image_subset_iff.2 hhm) fun a ha => ?_
    obtain ⟨z, hz, e⟩ : g a ∈ k '' (D \ {b}) := himg ▸ mem_image_of_mem g ha
    refine ⟨z, hz, ?_⟩
    show Function.invFunOn g A (k z) = a
    rw [e]
    exact hgi.leftInvOn_invFunOn ha
  have hhd : DifferentiableOn ℂ h (D \ {b}) :=
    (isOpen_image_and_inverse hAo hg hgi).2.comp (hk.mono sdiff_subset) hkm
  have hDb : D ∈ 𝓝 b := isOpen_ball.mem_nhds hb
  set H := Function.update h b (limUnder (𝓝[≠] b) h) with hH
  have hHd : DifferentiableOn ℂ H D := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove hDb hhd ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hhm z hz).2.le
  have hHh : ∀ z ∈ D \ {b}, H z = h z := fun z hz => Function.update_of_ne hz.2 _ _
  have hHcl : ∀ z ∈ D, H z ∈ closure A := by
    intro z hz
    by_cases hzb : z = b
    swap
    · rw [hHh z ⟨hz, hzb⟩]
      exact subset_closure (hhm z ⟨hz, hzb⟩)
    subst hzb
    have hc : ContinuousAt H z := (hHd.differentiableAt hDb).continuousAt
    refine mem_closure_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))) ?_
    filter_upwards [nhdsWithin_le_nhds hDb, self_mem_nhdsWithin] with y hy hyb
    rw [hHh y ⟨hy, hyb⟩]
    exact hhm y ⟨hy, hyb⟩
  have hopen : ∀ W ⊆ D, IsOpen W → IsOpen (H '' W) := by
    have han : AnalyticOnNhd ℂ H D := hHd.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
    swap
    · exact ho
    exfalso
    have h2 : ∀ a ∈ A, a = w := fun a ha => by
      rw [← himh] at ha
      obtain ⟨z, hz, rfl⟩ := ha
      rw [← hHh z hz]
      exact hw z hz.1
    have m1 : (((s+1)/2 : ℝ) : ℂ) ∈ A := by
      show s < ‖(((s+1)/2 : ℝ) : ℂ)‖ ∧ ‖(((s+1)/2 : ℝ) : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      constructor <;> linarith
    have m2 : (-(((s+1)/2 : ℝ) : ℂ)) ∈ A := by
      show s < ‖-(((s+1)/2 : ℝ) : ℂ)‖ ∧ ‖-(((s+1)/2 : ℝ) : ℂ)‖ < 1
      rw [norm_neg]
      exact m1
    have h3 := (h2 _ m1).trans (h2 _ m2).symm
    have h4 := congrArg Complex.re h3
    rw [neg_re, ofReal_re] at h4
    linarith
  have hHb : H b ∈ A := by
    refine interior_closure_shell hs (interior_maximal ?_ (hopen D Subset.rfl isOpen_ball)
      (mem_image_of_mem H hb))
    rintro _ ⟨z, hz, rfl⟩
    exact hHcl z hz
  rw [← himh] at hHb
  obtain ⟨c, hc, hce⟩ := hHb
  obtain ⟨Nb, Nc, hNb, hNc, hbN, hcN, hdis⟩ := t2_separation (Ne.symm hc.2)
  have hWo : IsOpen (H '' (Nc ∩ D)) := hopen _ inter_subset_right (hNc.inter isOpen_ball)
  have hbW : H b ∈ H '' (Nc ∩ D) := ⟨c, ⟨hcN, hc.1⟩, (hHh c hc).trans hce⟩
  have hcont : ContinuousAt H b := (hHd.differentiableAt hDb).continuousAt
  have hev : ∀ᶠ y in 𝓝[≠] b, y ∈ D ∧ y ∈ Nb ∧ H y ∈ H '' (Nc ∩ D) := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hDb, hNb.mem_nhds hbN, hcont.preimage_mem_nhds (hWo.mem_nhds hbW)] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨y, ⟨hyD, hyN, z, ⟨hzN, hzD⟩, hzy⟩, hyb⟩ := (hev.and self_mem_nhdsWithin).exists
  have hzb : z ≠ b := fun e => disjoint_left.1 hdis hbN (e ▸ hzN)
  rw [hHh z ⟨hzD, hzb⟩, hHh y ⟨hyD, hyb⟩] at hzy
  have e := hhi ⟨hzD, hzb⟩ ⟨hyD, hyb⟩ hzy
  exact disjoint_left.1 hdis hyN (e ▸ hzN)

end IGBlueprint.Lib.N79_1Cut
