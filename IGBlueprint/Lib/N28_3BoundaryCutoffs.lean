import IGBlueprint.Lib.N28_3BoundaryUniform
import IGBlueprint.Lib.N28_3ProfileSobolev
import IGBlueprint.Lib.N4_7Inv

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal ContDiff Real
open LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N28_3
open IGBlueprint

/-- A compact rectangular substrip of the half-plane has a normalized
product cutoff which is a positive constant on the entire rectangle. -/
theorem exists_rectangle_product_cutoff (R a : ℝ) (ha : 0 < a) (haR : a < R) :
    ∃ (ζ : HTest) (ψ η : ℝ → ℝ) (M L c : ℝ),
      Continuous ψ ∧ Continuous η ∧ (∀ x, 0 ≤ ψ x) ∧ (∀ y, 0 ≤ η y) ∧
      (∫ x, ψ x) = 1 ∧ (∫ y, η y) = 1 ∧ (∀ x, ψ x ≤ M) ∧ 0 < L ∧
      (∀ y, η y ≠ 0 → 0 < y ∧ y ≤ L) ∧
      (∀ z, ζ z = ψ z.re*η z.im) ∧ 0 < c ∧
      (∀ z : ℂ, |z.re| ≤ R → a ≤ z.im → z.im ≤ R → ζ z = c) := by
  have hR : 0 < R := ha.trans haR
  let b : ContDiffBump (0 : ℝ) := ⟨R,R+1,hR,by linarith⟩
  let B : ContDiffBump R := ⟨R-a/2,R-a/4,by linarith,by linarith⟩
  let ψ := b.normed volume
  let η := B.normed volume
  let f := fun z : ℂ => ψ z.re * η z.im
  let S := {z : ℂ | z.re ∈ closedBall (0 : ℝ) (R+1) ∧ z.im ∈ closedBall R (R-a/4)}
  have hSc : IsCompact S := by
    change IsCompact (Complex.equivRealProdCLM ⁻¹' (closedBall (0 : ℝ) (R+1) ×ˢ closedBall R (R-a/4)))
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 ((isCompact_closedBall (0 : ℝ) (R+1)).prod (isCompact_closedBall R (R-a/4)))
  have hsup : Function.support f ⊆ S := by
    intro z hz
    have hψs : z.re ∈ Function.support ψ := fun h => hz (by simp [f,h])
    have hηs : z.im ∈ Function.support η := fun h => hz (by simp [f,h])
    rw [show Function.support ψ = ball 0 (R+1) from b.support_normed_eq] at hψs
    rw [show Function.support η = ball R (R-a/4) from B.support_normed_eq] at hηs
    exact ⟨ball_subset_closedBall hψs,ball_subset_closedBall hηs⟩
  have hts : tsupport f ⊆ S := closure_minimal hsup hSc.isClosed
  have hH : S ⊆ points hWin := by
    intro z hz
    have him := hz.2
    rw [mem_closedBall,Real.dist_eq,abs_le] at him
    change 0 < z.im
    linarith [him.1]
  let ζ : HTest := ⟨f,
    (b.contDiff_normed.comp Complex.reCLM.contDiff).mul (B.contDiff_normed.comp Complex.imCLM.contDiff),
    hSc.of_isClosed_subset isClosed_closure hts,hts.trans hH⟩
  let c := (∫ u, b u)⁻¹ * (∫ u, B u)⁻¹
  have hb : 0 < ∫ u, b u := b.integral_pos (μ := volume)
  have hB : 0 < ∫ u, B u := B.integral_pos (μ := volume)
  obtain ⟨M,hM⟩ := (b.continuous_normed (μ := volume)).bounded_above_of_compact_support (b.hasCompactSupport_normed (μ := volume))
  refine ⟨ζ,ψ,η,M,2*R,c,b.continuous_normed,B.continuous_normed,b.nonneg_normed,B.nonneg_normed,
    b.integral_normed,B.integral_normed,fun x => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM x),
    by positivity,?_,fun _ => rfl,by positivity,?_⟩
  · intro y hy
    have hy' : y ∈ Function.support η := hy
    rw [show Function.support η = ball R (R-a/4) from B.support_normed_eq] at hy'
    rw [mem_ball,Real.dist_eq,abs_lt] at hy'
    exact ⟨by linarith [hy'.1],by linarith [hy'.2]⟩
  · intro z hz ha' hR'
    have h1 : z.re ∈ closedBall (0 : ℝ) R := by rwa [mem_closedBall,Real.dist_eq,sub_zero]
    have h2 : z.im ∈ closedBall R (R-a/2) := by
      rw [mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith
    change ψ z.re*η z.im = c
    unfold ψ η c ContDiffBump.normed
    rw [b.one_of_mem_closedBall h1,B.one_of_mem_closedBall h2]
    simp only [one_div]

/-- For each field there is a Borel, countably tested criterion for
simultaneously vanishing rescaled test readings on every compact strip.
Its full-measure assertion follows from normalized cutoff products. -/
theorem exists_boundary_good_set :
    ∃ E : Set HField, MeasurableSet E ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω → HField}, IsZeroBoundaryGFF hWin g P → ∀ᵐ sample ∂P, g sample ∈ E) ∧
      ∀ g ∈ E, ∀ (ψ : ℕ → ℂ → ℝ) (hs : ∀ n, ContDiff ℝ ∞ (ψ n))
        (K : Set ℂ) (hK : IsCompact K) (hKH : K ⊆ points hWin)
        (hS : ∀ n, tsupport (ψ n) ⊆ K) (B : ℝ≥0∞), B ≠ ⊤ →
        (∀ n, sobolevSq 2 (ψ n) ≤ B) →
        let φ := fun n => (⟨ψ n,hs n,hK.of_isClosed_subset isClosed_closure (hS n),(hS n).trans hKH⟩ : HTest)
        Tendsto (fun n => transverseRescale ((2 : ℝ)^n) (by positivity) g (φ n)) atTop (𝓝 0) := by
  let R := fun m : ℕ => (m : ℝ)+2
  let a := fun m => (R m)⁻¹
  have hR (m : ℕ) : 1 < R m := by dsimp [R]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have ha (m : ℕ) : 0 < a m := inv_pos.2 (by linarith [hR m])
  have haR (m : ℕ) : a m < R m :=
    (inv_lt_one_of_one_lt₀ (hR m)).trans (hR m)
  choose ζ ψ η M L c hψc hηc hψ hη hψmass hηmass hM hL hηsupp hζ hc hflat using fun m =>
    exists_rectangle_product_cutoff (R m) (a m) (ha m) (haR m)
  let E := {g : HField | ∀ m : ℕ, Tendsto (fun n => negSobolevSq 2
    (transverseRescale ((2 : ℝ)^n) (by positivity) g) (ζ m)) atTop (𝓝 0)}
  refine ⟨E,?_,?_,?_⟩
  · let E' := fun m : ℕ => {g : HField | Tendsto (fun n => negSobolevSq 2
      (transverseRescale ((2 : ℝ)^n) (by positivity) g) (ζ m)) atTop (𝓝 0)}
    have he : E = ⋂ m, E' m := by ext g; simp [E,E']
    rw [he]
    exact MeasurableSet.iInter fun m => measurableSet_tendsto_fun
      (l := atTop) (fun n => (measurable_negSobolevSq 2 (ζ m)).comp (measurable_transverseRescale ((2 : ℝ)^n) (by positivity)))
        measurable_const
  · intro Ω _ P _ g hg
    refine ae_all_iff.2 fun m => ?_
    exact ae_transverse_negSobolev_zero hg (hψc m) (hηc m) (hψ m) (hη m) (hψmass m) (hηmass m)
      (hM m) (hL m) (hηsupp m) (ζ m) (hζ m)
  · intro g hg f hs K hK hKH hS B hB hnorm φ
    have hnc : ∀ n, HasCompactSupport (f n) := fun n => hK.of_isClosed_subset isClosed_closure (hS n)
    have hbox : ∃ m : ℕ, ∀ z ∈ K, |z.re| ≤ R m ∧ a m ≤ z.im ∧ z.im ≤ R m := by
      by_cases hne : K.Nonempty
      · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
        have hzpos : 0 < z.im := hKH hz
        obtain ⟨D,hD⟩ := hK.isBounded.exists_norm_le
        obtain ⟨m,hm⟩ := exists_nat_gt (max D z.im⁻¹)
        refine ⟨m,fun w hw => ⟨?_,?_,?_⟩⟩
        · exact (Complex.abs_re_le_norm w).trans ((hD w hw).trans (by dsimp [R]; linarith [le_max_left D z.im⁻¹]))
        · have hdz : z.im⁻¹ ≤ R m := by dsimp [R]; linarith [le_max_right D z.im⁻¹]
          have h := inv_anti₀ (inv_pos.2 hzpos) hdz
          rw [inv_inv] at h
          exact h.trans (hmin hw)
        · exact (Complex.im_le_norm w).trans ((hD w hw).trans (by dsimp [R]; linarith [le_max_left D z.im⁻¹]))
      · exact ⟨0,fun w hw => (hne ⟨w,hw⟩).elim⟩
    obtain ⟨m,hm⟩ := hbox
    have hEq (n : ℕ) : mulTest (ζ m) (hs n) = c m • φ n := by
      ext z
      change ζ m z*f n z = c m*f n z
      by_cases hz : z ∈ K
      · obtain ⟨h1,h2,h3⟩ := hm z hz
        rw [hflat m z h1 h2 h3]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hS n h)),mul_zero,mul_zero]
    have h := all_bounded_profiles_zero (fun n => transverseRescale (2^n : ℝ) (by positivity) g) (ζ m)
      (hg m) f hs hnc B hB hnorm
    simp_rw [hEq,map_smul,smul_eq_mul] at h
    have h' := h.const_mul (c m)⁻¹
    simp only [mul_zero] at h'
    refine h'.congr fun n => ?_
    rw [← mul_assoc,inv_mul_cancel₀ (hc m).ne',one_mul]

end IGBlueprint.Lib.N28_3
