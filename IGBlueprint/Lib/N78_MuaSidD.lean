import IGBlueprint.Lib.N78_MuaSidC

/-! Node 78.1, the branch of the argument of a chamber chart: two side charts differ by a real affine map; `side_same`.
Taken over from `IGBlueprint/QScratch/SideSame.lean` (commit ae51ffd5, team/w3, l. 874 to 1170) of the other group, text and names unchanged. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3

variable (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
  (D : Chamber) (hD : D ∈ I.disks A second)
include hI hA hD

namespace Piece

omit hD in
/-- A chart of a side domain tends to infinity only at infinity. -/
theorem no_finite_end {w₀ : ℂ} {Φ : ℂ → ℂ} {α : ℂ → ℝ}
    (h : SideChart I (I.pieces A second).1 w₀ Φ α) (x : ℝ) :
    ¬ Tendsto Φ (𝓝[QuantumZipper.H] (x : ℂ)) (cocompact ℂ) := by
  intro hx
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨M, hoff, hcomp⟩ := sep I hI A second hA
  obtain ⟨S, hS⟩ : ∃ S, S = I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace := ⟨_, rfl⟩
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = connectedComponentIn S w₀ := ⟨_, rfl⟩
  have hc := h.1
  rw [← hS, ← hΩ] at hc
  rw [← hS] at hcomp
  have hΩS : Ω ⊆ S := hΩ ▸ connectedComponentIn_subset _ _
  have hΦΩ : ∀ z ∈ QuantumZipper.H, Φ z ∈ Ω := fun z hz => by
    rw [← hc.image_eq]; exact mem_image_of_mem Φ hz
  have hstrip : ∀ w ∈ Ω, 0 < w.re ∧ w.re < I.modulus := fun w hw => by
    have := hΩS hw
    rw [hS] at this
    exact this.1
  have hTS : ∀ w : ℂ, 0 < w.re → w.re < I.modulus → M < |w.im| → w ∈ S := by
    intro w h1 h2 h3
    rw [hS]
    exact ⟨⟨h1, h2⟩, hoff w ⟨h1, h2⟩ h3⟩
  -- Every component through a point of `Ω` is `Ω`.
  have hsame : ∀ q ∈ Ω, Ω = connectedComponentIn S q := by
    intro q hq
    rw [hΩ] at hq ⊢
    exact connectedComponentIn_eq hq
  -- The side domain has a point far from the real axis, since the chart tends to infinity.
  obtain ⟨p, hpΩ, hpM⟩ : ∃ p ∈ Ω, M < |p.im| := by
    have hne : (cocompact ℂ ⊓ 𝓟 QuantumZipper.H).NeBot := by
      rw [inf_principal_neBot_iff]
      intro U hU
      obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 hU
      obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
      refine ⟨((|r| + 1 : ℝ) : ℂ) * Complex.I, hKU fun hmem => ?_, ?_⟩
      · have h1 := hr hmem
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < |r| + 1)] at h1
        linarith [le_abs_self r]
      · show 0 < (((|r| + 1 : ℝ) : ℂ) * Complex.I).im
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, zero_mul, add_zero]
        positivity
    have hK := (isCompact_closedBall (0 : ℂ) (I.modulus + |M| + 1)).compl_mem_cocompact
    have hev1 : Φ ⁻¹' (Metric.closedBall 0 (I.modulus + |M| + 1))ᶜ ∈
        cocompact ℂ ⊓ 𝓟 QuantumZipper.H := h.2.1 hK
    have hev2 : QuantumZipper.H ∈ cocompact ℂ ⊓ 𝓟 QuantumZipper.H :=
      mem_inf_of_right (mem_principal_self _)
    obtain ⟨z, hz1, hz2⟩ := Filter.nonempty_of_mem (inter_mem hev1 hev2)
    refine ⟨Φ z, hΦΩ z hz2, ?_⟩
    have hz1' : ¬ ‖Φ z‖ ≤ I.modulus + |M| + 1 := fun hle =>
      hz1 (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle)
    have hre := hstrip _ (hΦΩ z hz2)
    have := Complex.norm_le_abs_re_add_abs_im (Φ z)
    rw [abs_of_pos hre.1] at this
    linarith [le_abs_self M]
  by_cases htop : ∃ q ∈ Ω, M < q.im
  · -- The side domain reaches the top end, hence lies above `-M` and contains the top part.
    obtain ⟨q, hqΩ, hqM⟩ := htop
    have hlow : ∀ w ∈ Ω, -M ≤ w.im := fun w hw =>
      hcomp q (hΩS hqΩ) hqM w (hsame q hqΩ ▸ hw)
    have hT : {w : ℂ | 0 < w.re} ∩ ({w : ℂ | w.re < I.modulus} ∩ {w : ℂ | M < w.im}) ⊆ Ω := by
      rw [hsame q hqΩ]
      exact ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_re_lt I.modulus).inter
        (convex_halfSpace_im_gt M))).isPreconnected.subset_connectedComponentIn
        ⟨(hstrip q hqΩ).1, (hstrip q hqΩ).2, hqM⟩
        (fun w hw => hTS w hw.1 hw.2.1 (lt_of_lt_of_le hw.2.2 (le_abs_self _)))
    exact top_end hm hc.diffOn hc.injOn
      (fun z hz => ⟨(hstrip _ (hΦΩ z hz)).1, (hstrip _ (hΦΩ z hz)).2, hlow _ (hΦΩ z hz)⟩)
      (fun w h1 h2 h3 => by rw [hc.image_eq]; exact hT ⟨h1, h2, h3⟩) h.2.1 hx
  · -- Otherwise it reaches the bottom end only; reflect the strip by `w ↦ m - w`.
    simp only [not_exists, not_and, not_lt] at htop
    have hpneg : p.im < -M := by
      have := htop p hpΩ
      rcases lt_abs.1 hpM with h1 | h1
      · linarith
      · linarith
    have hT : {w : ℂ | 0 < w.re} ∩ ({w : ℂ | w.re < I.modulus} ∩ {w : ℂ | w.im < -M}) ⊆ Ω := by
      rw [hsame p hpΩ]
      exact ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_re_lt I.modulus).inter
        (convex_halfSpace_im_lt (-M)))).isPreconnected.subset_connectedComponentIn
        ⟨(hstrip p hpΩ).1, (hstrip p hpΩ).2, hpneg⟩
        (fun w hw => hTS w hw.1 hw.2.1 (by
          have : w.im < -M := hw.2.2
          rw [lt_abs]
          right
          linarith))
    refine top_end (M := M) (Ψ := fun z => (I.modulus : ℂ) - Φ z) hm
      ((differentiableOn_const _).sub hc.diffOn)
      (fun a ha b hb e => hc.injOn ha hb (sub_right_inj.1 e)) (fun z hz => ?_)
      (fun w h1 h2 h3 => ?_) (tendsto_sub_left _ h.2.1) (tendsto_sub_left _ hx)
    · have h1 := hstrip _ (hΦΩ z hz)
      have h2 := htop _ (hΦΩ z hz)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
      exact ⟨by linarith [h1.2], by linarith [h1.1], by linarith⟩
    · have hmem : (I.modulus : ℂ) - w ∈
          {w : ℂ | 0 < w.re} ∩ ({w : ℂ | w.re < I.modulus} ∩ {w : ℂ | w.im < -M}) := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
            Complex.ofReal_im] <;> linarith
      have := hT hmem
      rw [← hc.image_eq] at this
      obtain ⟨z, hz, hzw⟩ := this
      refine ⟨z, hz, ?_⟩
      show (I.modulus : ℂ) - Φ z = w
      rw [hzw]
      ring

omit hI hA hD in
/-- Two charts of one domain, where the second tends to infinity at no finite boundary point,
differ by a real affine map. -/
theorem chart_affine {Ω : Set ℂ} {Φ Φ' : ℂ → ℂ}
    (h : QuantumZipper.K3.IsConformalOnto Φ QuantumZipper.H Ω)
    (h' : QuantumZipper.K3.IsConformalOnto Φ' QuantumZipper.H Ω)
    (hinf : Tendsto Φ (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (cocompact ℂ))
    (hend : ∀ x : ℝ, ¬ Tendsto Φ' (𝓝[QuantumZipper.H] (x : ℂ)) (cocompact ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z ∈ QuantumZipper.H, Φ z = Φ' ((a : ℂ) * z + (b : ℂ)) := by
  have hHo : IsOpen QuantumZipper.H := h.isOpen
  have hB : SupercriticalConformalCovariance.IsConformalBijection Φ QuantumZipper.H Ω :=
    ⟨h.diffOn, fun z hz => by rw [← h.image_eq]; exact mem_image_of_mem Φ hz, h.injOn,
      fun w hw => by rw [← h.image_eq] at hw; exact hw⟩
  have hB' : SupercriticalConformalCovariance.IsConformalBijection Φ' QuantumZipper.H Ω :=
    ⟨h'.diffOn, fun z hz => by rw [← h'.image_eq]; exact mem_image_of_mem Φ' hz, h'.injOn,
      fun w hw => by rw [← h'.image_eq] at hw; exact hw⟩
  -- The transition map from the first chart to the second is an automorphism of the half plane.
  have hθ := InteractingSLE.isConformalBijection_comp
    (InteractingSLE.isConformalBijection_invFunOn hHo hB') hB
  have hθeq : ∀ z ∈ QuantumZipper.H, Φ' ((invFunOn Φ' QuantumZipper.H ∘ Φ) z) = Φ z :=
    fun z hz => Function.invFunOn_eq (hB'.2.surjOn (hB.2.mapsTo hz))
  rcases IGBlueprint.Lib.ExtWangWuLevel.aut_cases hθ with ⟨a, b, ha, hθa⟩ | ⟨x₀, a, b, ha, hθm⟩
  · exact ⟨a, b, ha, fun z hz => by rw [← hθeq z hz, hθa z hz]⟩
  -- If the transition map is a Möbius map with a real pole, the second chart would tend to
  -- infinity at a finite boundary point.
  exfalso
  apply hend b
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hwb : ∀ w ∈ QuantumZipper.H, w - (b : ℂ) ≠ 0 := by
    intro w hw h0
    have h1 := congrArg Complex.im h0
    have h2 : (0 : ℝ) < w.im := hw
    simp at h1
    linarith
  set σ : ℂ → ℂ := fun w => (x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹ with hσ
  have hσmem : ∀ w ∈ QuantumZipper.H, σ w ∈ QuantumZipper.H := by
    intro w hw
    have h2 : (0 : ℝ) < w.im := hw
    have hn : 0 < Complex.normSq (w - (b : ℂ)) := Complex.normSq_pos.2 (hwb w hw)
    have key : ((x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹).im =
        a * (w.im / Complex.normSq (w - (b : ℂ))) := by
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.inv_im]
      ring
    show 0 < ((x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹).im
    rw [key]
    exact mul_pos ha (div_pos h2 hn)
  have hθσ : ∀ w ∈ QuantumZipper.H, (invFunOn Φ' QuantumZipper.H ∘ Φ) (σ w) = w := by
    intro w hw
    rw [hθm _ (hσmem w hw)]
    show (a : ℂ) * (-(((x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹) - x₀)⁻¹) + b = w
    have e1 : (x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹ - x₀ = -((a : ℂ) * (w - (b : ℂ))⁻¹) := by ring
    rw [e1, inv_neg, neg_neg, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul,
      sub_add_cancel]
  have hΦ'σ : ∀ w ∈ QuantumZipper.H, Φ' w = Φ (σ w) := fun w hw => by
    rw [← hθeq _ (hσmem w hw), hθσ w hw]
  have hsub : Tendsto (fun w : ℂ => w - (b : ℂ)) (𝓝[QuantumZipper.H] (b : ℂ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hwb w hw⟩
    have := ((continuous_sub_right (b : ℂ)).tendsto (b : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := QuantumZipper.H))
    simpa using this
  have hnorm : Tendsto (fun w => ‖σ w‖) (𝓝[QuantumZipper.H] (b : ℂ)) atTop := by
    have h1 := tendsto_norm_inv_nhdsNE_zero_atTop.comp hsub
    have h2 := (h1.const_mul_atTop ha).atTop_add
      (tendsto_const_nhds (x := -‖(x₀ : ℂ)‖))
    refine tendsto_atTop_mono' _ (eventually_nhdsWithin_of_forall fun w hw => ?_) h2
    show a * ‖(w - (b : ℂ))⁻¹‖ + -‖(x₀ : ℂ)‖ ≤ ‖(x₀ : ℂ) - (a : ℂ) * (w - (b : ℂ))⁻¹‖
    rw [norm_sub_rev]
    have := norm_sub_norm_le ((a : ℂ) * (w - (b : ℂ))⁻¹) (x₀ : ℂ)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at this
    linarith
  have hσT : Tendsto σ (𝓝[QuantumZipper.H] (b : ℂ)) (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (eventually_nhdsWithin_of_forall hσmem)⟩
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 hnorm
  exact (hinf.comp hσT).congr' (eventually_nhdsWithin_of_forall fun w hw => (hΦ'σ w hw).symm)

omit hI hA hD in
/-- The normalised arguments of two side charts which differ by a real affine map agree. -/
theorem arg_affine {J : AnnularCut} {E : Curve} {w₀ : ℂ} {Φ Φ' : ℂ → ℂ} {α α' : ℂ → ℝ}
    (h : SideChart J E w₀ Φ α) (h' : SideChart J E w₀ Φ' α') {a b : ℝ} (ha : 0 < a)
    (hab : ∀ z ∈ QuantumZipper.H, Φ z = Φ' ((a : ℂ) * z + (b : ℂ))) :
    ∀ z ∈ QuantumZipper.H, α z = α' ((a : ℂ) * z + (b : ℂ)) := by
  have hHo : IsOpen QuantumZipper.H := h.1.isOpen
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  -- The affine map and its inverse keep the half plane.
  have hmem : ∀ z ∈ QuantumZipper.H, (a : ℂ) * z + (b : ℂ) ∈ QuantumZipper.H := by
    intro z hz
    show 0 < ((a : ℂ) * z + (b : ℂ)).im
    have : (0 : ℝ) < z.im := hz
    simpa using mul_pos ha this
  have hinvmem : ∀ w ∈ QuantumZipper.H, (w - (b : ℂ)) / (a : ℂ) ∈ QuantumZipper.H := by
    intro w hw
    show 0 < ((w - (b : ℂ)) / (a : ℂ)).im
    have : (0 : ℝ) < w.im := hw
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos this ha
  have haffinv : ∀ w : ℂ, (a : ℂ) * ((w - (b : ℂ)) / (a : ℂ)) + (b : ℂ) = w := by
    intro w
    rw [mul_div_assoc', mul_div_cancel_left₀ _ ha0]
    ring
  have hca : Continuous fun z : ℂ => (a : ℂ) * z + (b : ℂ) := by fun_prop
  have hci : Continuous fun w : ℂ => (w - (b : ℂ)) / (a : ℂ) := by fun_prop
  -- The chain rule: the derivative of the first chart is `a` times that of the second.
  have hder : ∀ z ∈ QuantumZipper.H,
      deriv Φ z = (a : ℂ) * deriv Φ' ((a : ℂ) * z + (b : ℂ)) := by
    intro z hz
    have heq : Φ =ᶠ[𝓝 z] Φ' ∘ fun z : ℂ => (a : ℂ) * z + (b : ℂ) := by
      filter_upwards [hHo.mem_nhds hz] with w hw using hab w hw
    rw [heq.deriv_eq]
    have hd' : HasDerivAt Φ' (deriv Φ' ((a : ℂ) * z + (b : ℂ))) ((a : ℂ) * z + (b : ℂ)) :=
      ((h'.1.diffOn _ (hmem z hz)).differentiableAt (hHo.mem_nhds (hmem z hz))).hasDerivAt
    have haf : HasDerivAt (fun z : ℂ => (a : ℂ) * z + (b : ℂ)) (a : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
    rw [(hd'.comp z haf).deriv]
    ring
  -- Hence the second argument, read through the affine map, is an argument of the first chart.
  have hL : Lift QuantumZipper.H Φ (fun z => α' ((a : ℂ) * z + (b : ℂ))) := by
    refine ⟨h'.2.2.1.1.comp hca.continuousOn (fun z hz => hmem z hz), fun z hz => ?_⟩
    obtain ⟨hne, e⟩ := h'.2.2.1.2 _ (hmem z hz)
    refine ⟨by rw [hder z hz]; exact mul_ne_zero ha0 hne, ?_⟩
    show deriv Φ z = (‖deriv Φ z‖ : ℂ) * cis (α' ((a : ℂ) * z + (b : ℂ)))
    rw [hder z hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    conv_lhs => rw [e]
    push_cast
    ring
  obtain ⟨k, hk⟩ := lift_sub_const h.2.2.1 hL
  -- Both arguments tend to `π/2` at a boundary point sent to the outer edge, so `k = 0`.
  obtain ⟨ξ, y, hy, hlim⟩ := h.2.2.2.1
  have hα := h.2.2.2.2 ξ y hy hlim
  have hinvT : Tendsto (fun w : ℂ => (w - (b : ℂ)) / (a : ℂ))
      (𝓝[QuantumZipper.H] ((a * ξ + b : ℝ) : ℂ)) (𝓝[QuantumZipper.H] (ξ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hinvmem⟩
    have e : (((a * ξ + b : ℝ) : ℂ) - (b : ℂ)) / (a : ℂ) = ξ := by
      rw [div_eq_iff ha0]; push_cast; ring
    have := (hci.tendsto ((a * ξ + b : ℝ) : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := QuantumZipper.H))
    exact this.mono_right (le_of_eq (congrArg 𝓝 e))
  have haffT : Tendsto (fun z : ℂ => (a : ℂ) * z + (b : ℂ))
      (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝[QuantumZipper.H] ((a * ξ + b : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
    have e : (a : ℂ) * (ξ : ℂ) + (b : ℂ) = ((a * ξ + b : ℝ) : ℂ) := by push_cast; ring
    have := (hca.tendsto (ξ : ℂ)).mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H))
    exact this.mono_right (le_of_eq (congrArg 𝓝 e))
  have hΦ' : Tendsto Φ' (𝓝[QuantumZipper.H] ((a * ξ + b : ℝ) : ℂ))
      (𝓝 ((J.modulus : ℂ) + y * Complex.I)) := by
    refine (hlim.comp hinvT).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    show Φ ((w - (b : ℂ)) / (a : ℂ)) = Φ' w
    rw [hab _ (hinvmem w hw), haffinv]
  have hα' := h'.2.2.2.2 (a * ξ + b) y hy hΦ'
  have h1 : Tendsto (fun z => α z + k * (2 * π)) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 (π / 2)) :=
    (hα'.comp haffT).congr' (eventually_nhdsWithin_of_forall fun z hz => hk z hz)
  have h2 : Tendsto (fun z => α z + k * (2 * π)) (𝓝[QuantumZipper.H] (ξ : ℂ))
      (𝓝 (π / 2 + k * (2 * π))) := hα.add_const _
  have : (𝓝[QuantumZipper.H] (ξ : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1
      (by rw [InteractingSLE.closure_H]; exact (Complex.ofReal_im ξ).ge)
  have h3 := tendsto_nhds_unique h2 h1
  have hk0 : (k : ℝ) * (2 * π) = 0 := by linarith
  intro z hz
  have := hk z hz
  rw [hk0, add_zero] at this
  exact this.symm

end Piece

theorem side_same (Φ Φ' : ℂ → ℂ) (α α' : ℂ → ℝ)
    (h : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ α)
    (h' : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ' α') :
    ∀ ζ ∈ QuantumZipper.H, α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)) =
      α' (invFunOn Φ' QuantumZipper.H (localCoord D.chart ζ)) := by
  -- The two charts differ by a real affine map, since the side domain has one end only.
  obtain ⟨a, b, ha, hab⟩ := Piece.chart_affine h.1 h'.1 h.2.1
    (Piece.no_finite_end I hI A second hA h')
  intro ζ hζ
  have hw := Piece.chart_mem I A second D hD ζ hζ
  rw [← h.1.image_eq] at hw
  obtain ⟨z, hz, hzw⟩ := hw
  rw [← hzw]
  have hz' : (a : ℂ) * z + (b : ℂ) ∈ QuantumZipper.H := by
    show 0 < ((a : ℂ) * z + (b : ℂ)).im
    have : (0 : ℝ) < z.im := hz
    simpa using mul_pos ha this
  rw [h.1.injOn.leftInvOn_invFunOn hz, hab z hz, h'.1.injOn.leftInvOn_invFunOn hz']
  exact Piece.arg_affine h h' ha hab z hz

end IGBlueprint.E3
