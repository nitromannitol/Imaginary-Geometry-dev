import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.MathlibAll
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 11.4: the change of charts, up to the boundary

`f` is a chart of the half plane onto a region inside it, `g` a continuous map of the closed half
plane. Where the points of the half plane near `q` are carried by `g` into the region, `f⁻¹ ∘ g`
extends continuously to `q` (`chart_change`). The cluster set of `f⁻¹ ∘ g` at `q` is connected and
lies in the fibre of `f`, and a fibre of `f` contains no interval of the line (reflection), so it is
a point. Nothing is assumed about the boundary of the region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint
namespace Lib.N11_4

/-- A decreasing family of preconnected closed sets in a compact Hausdorff space has a
preconnected intersection. -/
theorem isPreconnected_iInter_directed {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty ι] (C : ι → Set X) (hd : Directed (· ⊇ ·) C) (hc : ∀ i, IsClosed (C i))
    (hp : ∀ i, IsPreconnected (C i)) : IsPreconnected (⋂ i, C i) := by
  have hK : IsClosed (⋂ i, C i) := isClosed_iInter hc
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hK]
  intro u v hu hv hsub huv
  set A := (⋂ i, C i) ∩ u with hA
  set B := (⋂ i, C i) ∩ v with hB
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK.inter hu).isCompact (hK.inter hv).isCompact
      (show Disjoint A B from huv.mono inter_subset_right inter_subset_right)
  have hcov : (⋂ i, C i) ⊆ U ∪ V := fun x hx =>
    (hsub hx).imp (fun h => hAU ⟨hx, h⟩) (fun h => hBV ⟨hx, h⟩)
  obtain ⟨i, hi⟩ : ∃ i, C i ⊆ U ∪ V := by
    have hcomp : IsCompact (U ∪ V)ᶜ := (hU.union hV).isClosed_compl.isCompact
    obtain ⟨i, hi⟩ := hcomp.elim_directed_family_closed C hc
      (by
        exact disjoint_compl_left.mono_right hcov) hd
    exact ⟨i, fun x hx => by
      by_contra h
      exact disjoint_left.1 hi h hx⟩
  have hKC : (⋂ i, C i) ⊆ C i := iInter_subset C i
  rcases (isPreconnected_iff_subset_of_disjoint.1 (hp i)) U V hU hV hi
      (by rw [hUV.inter_eq, inter_empty]) with h | h
  · left
    intro x hx
    rcases hsub hx with h' | h'
    · exact h'
    · exact absurd (hBV ⟨hx, h'⟩) (fun hxV => disjoint_left.1 hUV (h (hKC hx)) hxV)
  · right
    intro x hx
    rcases hsub hx with h' | h'
    · exact absurd (hAU ⟨hx, h'⟩) (fun hxU => disjoint_left.1 hUV hxU (h (hKC hx)))
    · exact h'

theorem isConnected_exterior (R : ℝ) (hR : 0 < R) :
    IsPreconnected (QuantumZipper.H ∩ {z : ℂ | R < ‖z‖}) := by
  have hconv : IsPreconnected (QuantumZipper.H ∩ ball (0 : ℂ) R⁻¹) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hmaps : ∀ z : ℂ, z ∈ QuantumZipper.H → -z⁻¹ ∈ QuantumZipper.H := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz'; simp at hz'
    show 0 < (-z⁻¹).im
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz' (normSq_pos.2 hz0)
  have e : QuantumZipper.H ∩ {z : ℂ | R < ‖z‖} =
      (fun z : ℂ => -z⁻¹) '' (QuantumZipper.H ∩ ball (0 : ℂ) R⁻¹) := by
    ext z
    constructor
    · rintro ⟨hz, hzR⟩
      refine ⟨-z⁻¹, ⟨hmaps z hz, ?_⟩, by simp⟩
      rw [mem_ball_zero_iff, norm_neg, norm_inv]
      exact inv_strictAnti₀ hR hzR
    · rintro ⟨w, ⟨hw, hwR⟩, rfl⟩
      refine ⟨hmaps w hw, ?_⟩
      have hw0 : w ≠ 0 := fun h => by
        rw [h] at hw
        exact lt_irrefl (0 : ℝ) (by simpa [QuantumZipper.H] using hw)
      show R < ‖-w⁻¹‖
      rw [norm_neg, norm_inv]
      rw [mem_ball_zero_iff] at hwR
      exact (lt_inv_comm₀ (norm_pos_iff.2 hw0) hR).1 hwR
  rw [e]
  refine hconv.image _ (ContinuousOn.neg (continuousOn_inv₀.mono fun z hz h => ?_))
  have : (0 : ℝ) < z.im := hz.1
  rw [mem_singleton_iff.1 h] at this
  simp at this

/-- Every point of the closed half plane has small neighbourhoods whose part in the half plane is
preconnected. -/
theorem half_local {q : Sph} {s : Set Sph} (hs : s ∈ 𝓝[half] q) :
    ∃ W ⊆ s, W ∈ 𝓝[half] q ∧ IsPreconnected W ∧ W ⊆ half := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hs
  induction q using OnePoint.rec with
  | coe w =>
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (hpt.continuousAt.preimage_mem_nhds hO)
    refine ⟨pt '' (QuantumZipper.H ∩ ball w r), ?_, ?_, ?_, image_mono inter_subset_left⟩
    · rintro x ⟨z, ⟨hz, hzr⟩, rfl⟩
      exact hOs ⟨hrO hzr, mem_image_of_mem pt hz⟩
    · have hn : pt '' ball w r ∈ 𝓝 (pt w) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
          (mem_image_of_mem _ (mem_ball_self hr))
      refine mem_of_superset (inter_mem_nhdsWithin half hn) ?_
      rintro x ⟨⟨z, hz, rfl⟩, z', hz', e⟩
      exact ⟨z, ⟨hz, OnePoint.coe_injective e ▸ hz'⟩, rfl⟩
    · exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _
        hpt.continuousOn
  | infty =>
    obtain ⟨K, ⟨-, hKc⟩, hKO⟩ := (OnePoint.hasBasis_nhds_infty (X := ℂ)).mem_iff.1 hO
    obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    set R := max R₀ 1 with hR
    have hR0 : 0 < R := lt_max_of_lt_right one_pos
    have hKR : K ⊆ closedBall (0 : ℂ) R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
    refine ⟨pt '' (QuantumZipper.H ∩ {z : ℂ | R < ‖z‖}), ?_, ?_, ?_, image_mono inter_subset_left⟩
    · rintro x ⟨z, ⟨hz, hzR⟩, rfl⟩
      refine hOs ⟨hKO (Or.inl (mem_image_of_mem _ fun hzK => ?_)), mem_image_of_mem pt hz⟩
      exact absurd (mem_closedBall_zero_iff.1 (hKR hzK)) (not_le.2 hzR)
    · have hn : (pt '' (closedBall (0 : ℂ) R)ᶜ ∪ {pole}) ∈ 𝓝 (pole : Sph) :=
        (OnePoint.hasBasis_nhds_infty (X := ℂ)).mem_of_mem
          (i := closedBall (0 : ℂ) R) ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
      refine mem_of_superset (inter_mem_nhdsWithin half hn) ?_
      rintro x ⟨⟨z, hz, rfl⟩, h | h⟩
      · obtain ⟨z', hz', e⟩ := h
        obtain rfl := OnePoint.coe_injective e
        refine ⟨z', ⟨hz, ?_⟩, rfl⟩
        simpa using hz'
      · exact absurd h (OnePoint.coe_ne_infty z)
    · exact (isConnected_exterior R hR0).image _ hpt.continuousOn

/-- The boundary coordinate `q ↦ (q + i)⁻¹`, zero at the pole. -/
def cayInv : Sph → ℂ := fun q => q.elim 0 fun w => (w + I)⁻¹

theorem continuousAt_cayInv {q : Sph} (hq : q ≠ pt (-I)) : ContinuousAt cayInv q := by
  induction q using OnePoint.rec with
  | coe w =>
    refine OnePoint.continuousAt_coe.2 ?_
    show ContinuousAt (fun w : ℂ => (w + I)⁻¹) w
    refine (continuousAt_id.add continuousAt_const).inv₀ fun h => hq ?_
    exact congrArg pt (eq_neg_of_add_eq_zero_left h)
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    show Tendsto (fun w : ℂ => (w + I)⁻¹) (coclosedCompact ℂ) (𝓝 0)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine tendsto_inv₀_cobounded.comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun w : ℂ => ‖w‖ + -1) (Bornology.cobounded ℂ) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
    refine tendsto_atTop_mono (fun w => ?_) h1
    have := norm_sub_norm_le w (-I)
    rw [sub_neg_eq_add, norm_neg, norm_I] at this
    linarith

theorem not_mem_closure_half_negI : pt (-I) ∉ closure half := by
  intro h
  have hsub : half ⊆ pt '' {z : ℂ | 0 ≤ z.im} := image_mono fun z (hz : 0 < z.im) => hz.le
  have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_im continuous_const)
  obtain ⟨x, ⟨z, hz, rfl⟩, hx⟩ := mem_closure_iff.1 h _ hopen
    (mem_image_of_mem _ (show (-I).im < 0 by simp))
  obtain ⟨z', hz', e⟩ := hsub hx
  obtain rfl := OnePoint.coe_injective e
  exact absurd (show z'.im < 0 from hz) (not_lt.2 hz')

/-- **A chart is not constant on an interval of the line.** -/
theorem fibre_no_interval {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half)
    (p : Sph) {x₀ ρ : ℝ} (hρ : 0 < ρ) : ∃ t ∈ Ioo (x₀ - ρ) (x₀ + ρ), f (realPt t) ≠ p := by
  by_contra h
  push Not at h
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hbij := hf.1.2.2.1
  have hbar : ∀ z : ℂ, z ∈ QuantumZipper.Hbar → pt z ∈ closure half := by
    intro z hz
    have : z ∈ closure QuantumZipper.H := by
      rw [show QuantumZipper.H = {z : ℂ | 0 < z.im} from rfl, closure_setOf_lt_im]
      exact hz
    exact image_closure_subset_closure_image hpt (mem_image_of_mem pt this)
  have hfU : ∀ z ∈ QuantumZipper.H, ∃ w ∈ QuantumZipper.H, f (pt z) = pt w := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hU (hbij.mapsTo (mem_image_of_mem pt hz))
    exact ⟨w, hw, e.symm⟩
  have hcl : ∀ z ∈ QuantumZipper.Hbar, f (pt z) ≠ pt (-I) := by
    intro z hz hc
    have : f (pt z) ∈ closure half := by
      have h1 := hf.2.image_closure (mem_image_of_mem f (hbar z hz))
      exact closure_mono (hbij.mapsTo.image_subset.trans hU) h1
    exact not_mem_closure_half_negI (hc ▸ this)
  set F : ℂ → ℂ := fun z => cayInv (f (pt z)) - cayInv p with hF
  have hFc : ContinuousOn F QuantumZipper.Hbar := by
    intro z hz
    refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
    refine ContinuousAt.comp_continuousWithinAt (g := cayInv) (f := fun z => f (pt z))
      (continuousAt_cayInv (hcl z hz)) ?_
    exact (hf.2 _ (hbar z hz)).comp hpt.continuousWithinAt fun v hv => hbar v hv
  have hFd : DifferentiableOn ℂ F QuantumZipper.H := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hfU z hz
    have hdz : DifferentiableAt ℂ (localCoord f) z :=
      hf.1.2.2.2.2 z (mem_image_of_mem pt hz) (by rw [e]; exact OnePoint.coe_ne_infty w)
    have hne : localCoord f z + I ≠ 0 := by
      have : localCoord f z = w := by
        show value (f (pt z)) = w
        rw [e]
        rfl
      rw [this]
      intro h0
      have := congrArg Complex.im h0
      rw [add_im, I_im, zero_im] at this
      have hw' : 0 < w.im := hw
      linarith
    refine (((hdz.add_const I).inv hne).sub_const (cayInv p)).congr_of_eventuallyEq ?_
      |>.differentiableWithinAt
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with y hy
    obtain ⟨w', -, e'⟩ := hfU y hy
    show cayInv (f (pt y)) - cayInv p = (value (f (pt y)) + I)⁻¹ - cayInv p
    rw [e']
    rfl
  have hsub : ball ((x₀ : ℝ) : ℂ) ρ ⊆ ball ((x₀ : ℝ) : ℂ) ρ := Subset.rfl
  have hzero : ∀ z ∈ ball ((x₀ : ℝ) : ℂ) ρ, z.im = 0 → F z = 0 := by
    intro z hz him
    have ez : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    have ht : z.re ∈ Ioo (x₀ - ρ) (x₀ + ρ) := by
      rw [mem_ball, dist_eq_norm] at hz
      have h1 := (abs_re_le_norm (z - (x₀ : ℂ))).trans_lt hz
      rw [sub_re, ofReal_re, abs_lt] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have h2 : f (pt z) = p := by
      rw [ez]
      exact h z.re ht
    simp [hF, h2]
  obtain ⟨G, hGd, hGg, -⟩ := QuantumZipper.CA.exists_reflection_extension
    (hFd.mono (inter_subset_left (t := ball ((x₀ : ℝ) : ℂ) ρ)))
    (hFc.mono inter_subset_left) fun z hz him => by rw [hzero z hz him, zero_im]
  have hfreq : ∃ᶠ z in 𝓝[≠] ((x₀ : ℝ) : ℂ), G z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.1 hV
    set t : ℝ := min ε ρ / 2 with ht
    have ht0 : 0 < t := by positivity
    have htε : t < ε := by
      have := min_le_left ε ρ
      rw [ht]
      linarith
    have htρ : t < ρ := by
      have := min_le_right ε ρ
      rw [ht]
      linarith
    have hn : ‖((x₀ + t : ℝ) : ℂ) - (x₀ : ℂ)‖ = t := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos ht0]
    have hB : ((x₀ + t : ℝ) : ℂ) ∈ ball ((x₀ : ℝ) : ℂ) ρ := by
      rw [mem_ball, dist_eq_norm, hn]
      exact htρ
    refine ⟨((x₀ + t : ℝ) : ℂ), hεV ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, hn]
      exact htε
    · show ((x₀ + t : ℝ) : ℂ) ≠ (x₀ : ℂ)
      rw [Ne, ofReal_inj]
      linarith
    · rw [hGg ⟨(show (0 : ℝ) ≤ (((x₀ + t : ℝ)) : ℂ).im by simp), hB⟩,
        hzero _ hB (ofReal_im _)]
  have hG0 : EqOn G 0 (ball ((x₀ : ℝ) : ℂ) ρ) :=
    (hGd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self hρ) hfreq
  -- two points of the upper half ball have the same image
  have hz : ∀ s : ℝ, 0 < s → s < ρ → (x₀ : ℂ) + s * I ∈ QuantumZipper.H ∧
      cayInv (f (pt ((x₀ : ℂ) + s * I))) = cayInv p := by
    intro s hs hsρ
    have hH : (x₀ : ℂ) + s * I ∈ QuantumZipper.H := by
      show 0 < ((x₀ : ℂ) + s * I).im
      simpa using hs
    have hB : (x₀ : ℂ) + s * I ∈ ball ((x₀ : ℝ) : ℂ) ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_pos hs]
      exact hsρ
    refine ⟨hH, ?_⟩
    have h1 := hG0 hB
    rw [hGg ⟨(show (0 : ℝ) ≤ ((x₀ : ℂ) + s * I).im from le_of_lt hH), hB⟩] at h1
    exact sub_eq_zero.1 h1
  obtain ⟨h1H, h1⟩ := hz (ρ / 2) (by linarith) (by linarith)
  obtain ⟨h2H, h2⟩ := hz (ρ / 3) (by linarith) (by linarith)
  obtain ⟨w1, -, e1⟩ := hfU _ h1H
  obtain ⟨w2, -, e2⟩ := hfU _ h2H
  have hw : w1 = w2 := by
    have h := h1.trans h2.symm
    rw [e1, e2] at h
    exact add_right_cancel (inv_injective (show (w1 + I)⁻¹ = (w2 + I)⁻¹ from h))
  have h3 := hbij.injOn (mem_image_of_mem pt h1H) (mem_image_of_mem pt h2H) (by rw [e1, e2, hw])
  have h4 := congrArg Complex.im (OnePoint.coe_injective h3)
  simp at h4
  linarith

/-- A preconnected part of a fibre of the chart is at most a point. -/
theorem fibre_subsingleton {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half)
    {p : Sph} {T : Set Sph} (hT : IsPreconnected T) (hTc : T ⊆ closure half)
    (hfib : ∀ v ∈ T, f v = p) : T.Subsingleton := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hbij := hf.1.2.2.1
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  -- a point of the fibre inside the half plane is isolated in it
  by_cases hin : ∃ v ∈ T, v ∈ half
  · obtain ⟨v, hvT, hv⟩ := hin
    intro x hx y hy
    have hall : ∀ u ∈ T, u = v := by
      intro u hu
      by_contra hne
      obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 hT {v} (closure half \ half)
        isClosed_singleton (isClosed_closure.sdiff hhalf)
        (fun z hz => by
          by_cases h : z ∈ half
          · exact Or.inl (hbij.injOn h hv ((hfib z hz).trans (hfib v hvT).symm))
          · exact Or.inr ⟨hTc hz, h⟩)
        ⟨v, hvT, rfl⟩
        ⟨u, hu, hTc hu, fun h => hne (hbij.injOn h hv ((hfib u hu).trans (hfib v hvT).symm))⟩
      exact hz.2.2 (mem_singleton_iff.1 hz.1 ▸ hv)
    rw [hall x hx, hall y hy]
  push Not at hin
  intro x hx y hy
  by_contra hxy
  -- one of the two points is finite
  obtain ⟨a, haT, b, hbT, hab, x1, rfl⟩ :
      ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ∃ w : ℂ, a = pt w := by
    induction x using OnePoint.rec with
    | coe w => exact ⟨_, hx, y, hy, hxy, w, rfl⟩
    | infty =>
      induction y using OnePoint.rec with
      | coe w => exact ⟨_, hy, _, hx, Ne.symm hxy, w, rfl⟩
      | infty => exact absurd rfl hxy
  have hreal : ∀ v ∈ T, ∀ w : ℂ, v = pt w → w.im = 0 := by
    intro v hv w e
    have h1 : ¬ 0 < w.im := fun h => hin v hv (e ▸ mem_image_of_mem pt h)
    have h2 : 0 ≤ w.im := by
      by_contra h
      have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_im continuous_const)
      obtain ⟨u, ⟨z, hz, rfl⟩, z', hz', e'⟩ := mem_closure_iff.1 (e ▸ hTc hv) _ hopen
        (mem_image_of_mem _ (not_le.1 h))
      obtain rfl := OnePoint.coe_injective e'
      exact absurd (show 0 < z'.im from hz') (not_lt.2 (le_of_lt hz))
    exact le_antisymm (not_lt.1 h1) h2
  have hx1 : x1.im = 0 := hreal _ haT _ rfl
  -- a radius which separates the two points
  obtain ⟨ρ, hρ, hbρ⟩ : ∃ ρ > 0, b ∉ pt '' closedBall x1 ρ := by
    have h : (pt ⁻¹' {b}ᶜ) ∈ 𝓝 x1 :=
      hpt.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hab)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
    exact ⟨ρ, hρ, fun ⟨z, hz, e⟩ => hsub hz e⟩
  obtain ⟨t1, ht1, h1⟩ := fibre_no_interval hf hU p (x₀ := x1.re + ρ / 2) (half_pos hρ)
  obtain ⟨t2, ht2, h2⟩ := fibre_no_interval hf hU p (x₀ := x1.re - ρ / 2) (half_pos hρ)
  have ht12 : t2 < x1.re ∧ x1.re < t1 ∧ x1.re - ρ < t2 ∧ t1 < x1.re + ρ := by
    obtain ⟨a1, a2⟩ := ht1
    obtain ⟨b1, b2⟩ := ht2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  set c : ℂ := (((t1 + t2) / 2 : ℝ) : ℂ) with hc
  set r : ℝ := (t1 - t2) / 2 with hr
  have hr0 : 0 < r := by
    rw [hr]
    linarith [ht12.1, ht12.2.1]
  have hsub : closedBall c r ⊆ closedBall x1 ρ := by
    have ex : x1 = ((x1.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hx1])
    refine closedBall_subset_closedBall' ?_
    rw [hc]
    conv_lhs => rw [ex]
    rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    have : |(t1 + t2) / 2 - x1.re| ≤ ρ - r := by
      rw [abs_le, hr]
      constructor <;> linarith [ht12.2.2.1, ht12.2.2.2]
    linarith
  have hreal' : ∀ t : ℝ, dist (t : ℂ) c = |t - (t1 + t2) / 2| := by
    intro t
    rw [hc, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  have hO1 : IsOpen (pt '' ball c r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hO2 : IsOpen (pt '' closedBall c r)ᶜ :=
    ((isCompact_closedBall c r).image hpt).isClosed.isOpen_compl
  have hcov : T ⊆ pt '' ball c r ∪ (pt '' closedBall c r)ᶜ := by
    intro v hv
    by_cases h : v ∈ pt '' closedBall c r
    · obtain ⟨w, hw, rfl⟩ := h
      left
      have hw0 := hreal _ hv w rfl
      have ew : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hw0])
      refine ⟨w, ?_, rfl⟩
      rw [mem_closedBall] at hw
      rw [mem_ball]
      refine lt_of_le_of_ne hw fun he => ?_
      rw [ew, hreal', hr] at he
      rcases abs_choice (w.re - (t1 + t2) / 2) with h | h <;> rw [h] at he
      · have : w.re = t1 := by linarith
        exact h1 (show f (pt ((t1 : ℝ) : ℂ)) = p by rw [← this, ← ew]; exact hfib _ hv)
      · have : w.re = t2 := by linarith
        exact h2 (show f (pt ((t2 : ℝ) : ℂ)) = p by rw [← this, ← ew]; exact hfib _ hv)
    · exact Or.inr h
  have hxm : pt x1 ∈ pt '' ball c r := by
    refine mem_image_of_mem pt ?_
    have ex : x1 = ((x1.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hx1])
    rw [mem_ball, ex, hreal', hr, abs_lt]
    constructor <;> linarith [ht12.1, ht12.2.1]
  have hbm : b ∈ (pt '' closedBall c r)ᶜ := fun h => hbρ (image_mono hsub h)
  obtain ⟨z, -, hz1, hz2⟩ := hT _ _ hO1 hO2 hcov ⟨_, haT, hxm⟩ ⟨b, hbT, hbm⟩
  exact hz2 (image_mono ball_subset_closedBall hz1)

/-- **The change of charts.** -/
theorem chart_change {f g : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half)
    (hg : ContinuousOn g (closure half))
    (hgd : ∀ z, pt z ∈ half ∩ g ⁻¹' U → DifferentiableAt ℂ (localCoord g) z)
    {S : Set Sph} (hS : S ⊆ closure half) (hloc : ∀ q ∈ S, ∀ᶠ z in 𝓝[half] q, g z ∈ U) :
    ∃ φ : SphereMap, ContinuousOn φ (S ∪ (half ∩ g ⁻¹' U)) ∧
      EqOn (f ∘ φ) g (S ∪ (half ∩ g ⁻¹' U)) ∧ MapsTo φ (half ∩ g ⁻¹' U) half ∧
      MapsTo φ S (closure half) ∧
      ∀ z, pt z ∈ half ∩ g ⁻¹' U → DifferentiableAt ℂ (localCoord φ) z := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hbij := hf.1.2.2.1
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  set V : Set Sph := half ∩ g ⁻¹' U with hV
  have hVo : IsOpen V := (hg.mono subset_closure).isOpen_inter_preimage hhalf hf.1.2.1.1
  set φ₀ : SphereMap := fun q => Function.invFunOn f half (g q) with hφ₀
  have h0m : MapsTo φ₀ V half := fun q hq => Function.invFunOn_mem (hbij.surjOn hq.2)
  have h0e : ∀ q ∈ V, f (φ₀ q) = g q := fun q hq => Function.invFunOn_eq (hbij.surjOn hq.2)
  -- the inverse of the chart in coordinates
  have hpv : ∀ q ∈ half, pt (value q) = q := by
    rintro q ⟨w, -, rfl⟩
    rfl
  have hF : IsConformalBijection (localCoord f) QuantumZipper.H {w | pt w ∈ U} := by
    have hne : ∀ z ∈ QuantumZipper.H, f (pt z) ∈ half := fun z hz =>
      hU (hbij.mapsTo (mem_image_of_mem pt hz))
    refine ⟨fun z hz => (hf.1.2.2.2.2 z (mem_image_of_mem pt hz) fun h =>
      N17_2Comp.pole_not_mem_half (h ▸ hne z hz)).differentiableWithinAt, ?_, ?_, ?_⟩
    · intro z hz
      show pt (value (f (pt z))) ∈ U
      rw [hpv _ (hne z hz)]
      exact hbij.mapsTo (mem_image_of_mem pt hz)
    · intro z hz w hw h
      have h' : f (pt z) = f (pt w) := by
        rw [← hpv _ (hne z hz), ← hpv _ (hne w hw)]
        exact congrArg pt h
      exact OnePoint.coe_injective
        (hbij.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) h')
    · intro w hw
      obtain ⟨u, ⟨z, hz, rfl⟩, e⟩ := hbij.surjOn hw
      exact ⟨z, hz, show value (f (pt z)) = w by rw [e]; rfl⟩
  have hGF := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hF
  set G := Function.invFunOn (localCoord f) QuantumZipper.H with hG
  have hGo : IsOpen {w : ℂ | pt w ∈ U} := hf.1.2.1.1.preimage hpt
  have h0G : ∀ z, pt z ∈ V → φ₀ (pt z) = pt (G (localCoord g z)) := by
    intro z hz
    have hw : localCoord g z ∈ {w : ℂ | pt w ∈ U} := by
      show pt (value (g (pt z))) ∈ U
      rw [hpv _ (hU hz.2)]
      exact hz.2
    have hGm : G (localCoord g z) ∈ QuantumZipper.H := hGF.2.1 hw
    have hGe : localCoord f (G (localCoord g z)) = localCoord g z :=
      Function.invFunOn_eq (hF.2.2.2 hw)
    refine hbij.injOn (h0m hz) (mem_image_of_mem pt hGm) ?_
    rw [h0e _ hz, ← hpv _ (hU hz.2), ← hpv _ (hU (hbij.mapsTo (mem_image_of_mem pt hGm)))]
    exact congrArg pt hGe.symm
  have h0ev : ∀ z, pt z ∈ V → (fun y => φ₀ (pt y)) =ᶠ[𝓝 z] fun y => pt (G (localCoord g y)) := by
    intro z hz
    filter_upwards [(hVo.preimage hpt).mem_nhds hz] with y hy
    exact h0G y hy
  have hGd : ∀ z, pt z ∈ V → DifferentiableAt ℂ (fun y => G (localCoord g y)) z := by
    intro z hz
    have hw : localCoord g z ∈ {w : ℂ | pt w ∈ U} := by
      show pt (value (g (pt z))) ∈ U
      rw [hpv _ (hU hz.2)]
      exact hz.2
    exact (hGF.1.differentiableAt (hGo.mem_nhds hw)).comp z (hgd z hz)
  have h0c : ContinuousOn φ₀ V := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨z, -, rfl⟩ := hq.1
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := φ₀)).1 ?_
    exact (hpt.continuousAt.comp (hGd z hq).continuousAt).congr (h0ev z hq).symm
  -- the limit at a point of `S`
  have hlim : ∀ q ∈ S, q ∈ closure V ∧ ∃ v, Tendsto φ₀ (𝓝[V] q) (𝓝 v) ∧ v ∈ closure half := by
    intro q hq
    have hne : (𝓝[half] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hS hq)
    have hVn : V ∈ 𝓝[half] q := by
      filter_upwards [self_mem_nhdsWithin, hloc q hq] with z h1 h2 using ⟨h1, h2⟩
    have hVq : 𝓝[V] q = 𝓝[half] q := by
      refine le_antisymm (nhdsWithin_mono q inter_subset_left) ?_
      exact le_inf inf_le_left (le_principal_iff.2 hVn)
    refine ⟨mem_closure_iff_nhdsWithin_neBot.2 (hVq ▸ hne), ?_⟩
    let I : Type := {W : Set Sph // W ∈ 𝓝[half] q ∧ IsPreconnected W ∧ W ⊆ V}
    have hbasis : ∀ s ∈ 𝓝[half] q, ∃ W : I, W.1 ⊆ s := by
      intro s hs
      obtain ⟨W, hWs, hW, hWc, -⟩ := half_local (inter_mem hs hVn)
      exact ⟨⟨W, hW, hWc, hWs.trans inter_subset_right⟩, hWs.trans inter_subset_left⟩
    haveI : Nonempty I := let ⟨W, _⟩ := hbasis _ univ_mem; ⟨W⟩
    set C : I → Set Sph := fun W => closure (φ₀ '' W.1) with hC
    have hdir : Directed (· ⊇ ·) C := by
      intro W1 W2
      obtain ⟨W, hW⟩ := hbasis _ (inter_mem W1.2.1 W2.2.1)
      exact ⟨W, closure_mono (image_mono (hW.trans inter_subset_left)),
        closure_mono (image_mono (hW.trans inter_subset_right))⟩
    have hCne : ∀ W, (C W).Nonempty := by
      intro W
      obtain ⟨z, hz⟩ := hne.nonempty_of_mem W.2.1
      exact ⟨φ₀ z, subset_closure (mem_image_of_mem _ hz)⟩
    have hKne : (⋂ W, C W).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hCne
        (fun _ => isClosed_closure.isCompact) fun _ => isClosed_closure
    have hKp : IsPreconnected (⋂ W, C W) :=
      isPreconnected_iInter_directed C hdir (fun _ => isClosed_closure) fun W =>
        (W.2.2.1.image _ (h0c.mono W.2.2.2)).closure
    have hKsub : (⋂ W, C W) ⊆ closure half := by
      intro v hv
      obtain ⟨W⟩ := (inferInstance : Nonempty I)
      exact closure_mono (h0m.mono_left W.2.2.2).image_subset (mem_iInter.1 hv W)
    have hKfib : ∀ v ∈ ⋂ W, C W, f v = g q := by
      intro v hv
      by_contra h
      obtain ⟨O1, O2, hO1, hO2, hv1, hq2, hd12⟩ := t2_separation h
      have hgt : Tendsto g (𝓝[half] q) (𝓝 (g q)) :=
        (hg q (hS hq)).mono_left (nhdsWithin_mono q subset_closure)
      obtain ⟨W, hW⟩ := hbasis _ (hgt (hO2.mem_nhds hq2))
      have hvc : v ∈ closure half := hKsub hv
      have h1 : f ⁻¹' O1 ∈ 𝓝[closure half] v := hf.2 v hvc (hO1.mem_nhds hv1)
      obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
      obtain ⟨u, huN, z, hz, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hv W) N hN
      have h2 : f (φ₀ z) ∈ O1 := hNs ⟨huN, subset_closure (h0m (W.2.2.2 hz))⟩
      rw [h0e z (W.2.2.2 hz)] at h2
      exact disjoint_left.1 hd12 h2 (hW hz)
    have hsing := fibre_subsingleton hf hU hKp hKsub hKfib
    obtain ⟨v, hv⟩ := hKne
    refine ⟨v, ?_, hKsub hv⟩
    rw [hVq]
    refine tendsto_nhds.2 fun O hO hvO => ?_
    obtain ⟨W, hW⟩ : ∃ W : I, C W ⊆ O := by
      have hK : IsCompact Oᶜ := hO.isClosed_compl.isCompact
      obtain ⟨W, hW⟩ := hK.elim_directed_family_closed C (fun _ => isClosed_closure)
        (disjoint_left.2 fun u hu1 hu2 => hu1 (by rwa [hsing hu2 hv])) hdir
      exact ⟨W, fun u hu => by
        by_contra h
        exact disjoint_left.1 hW h hu⟩
    exact mem_of_superset W.2.1 fun z hz => hW (subset_closure (mem_image_of_mem _ hz))
  -- the extension
  set B := S ∪ V with hB
  have hBV : B ⊆ closure V := union_subset (fun q hq => (hlim q hq).1) subset_closure
  have htend : ∀ q ∈ B, ∃ v, Tendsto φ₀ (𝓝[V] q) (𝓝 v) := by
    rintro q (hq | hq)
    · obtain ⟨v, hv, -⟩ := (hlim q hq).2
      exact ⟨v, hv⟩
    · exact ⟨φ₀ q, (h0c q hq)⟩
  set φ := extendFrom V φ₀ with hφ
  have hφV : ∀ q ∈ V, φ q = φ₀ q := fun q hq =>
    extendFrom_eq (subset_closure hq) (h0c q hq)
  have hφc : ContinuousOn φ B := continuousOn_extendFrom hBV htend
  refine ⟨φ, hφc, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hne : (𝓝[V] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hBV hq)
    have hφt : Tendsto φ₀ (𝓝[V] q) (𝓝 (φ q)) := tendsto_extendFrom (htend q hq)
    have hqc : q ∈ closure half := hq.elim (fun h => hS h) fun h => subset_closure h.1
    have hφq : φ q ∈ closure half := by
      refine mem_closure_of_tendsto hφt ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using h0m hz
    have h1 : Tendsto (fun z => f (φ₀ z)) (𝓝[V] q) (𝓝 (f (φ q))) := by
      refine (hf.2 _ hφq).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hφt, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure (h0m hz)
    have h2 : Tendsto (fun z => f (φ₀ z)) (𝓝[V] q) (𝓝 (g q)) := by
      have h3 : Tendsto g (𝓝[V] q) (𝓝 (g q)) :=
        (hg q hqc).mono_left (nhdsWithin_mono q (inter_subset_left.trans subset_closure))
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using (h0e z hz).symm
    exact tendsto_nhds_unique h1 h2
  · intro q hq
    rw [hφV q hq]
    exact h0m hq
  · intro q hq
    have hne : (𝓝[V] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hlim q hq).1
    refine mem_closure_of_tendsto (tendsto_extendFrom (htend q (Or.inl hq))) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using h0m hz
  · intro z hz
    have e : (localCoord φ) =ᶠ[𝓝 z] fun y => G (localCoord g y) := by
      filter_upwards [(hVo.preimage hpt).mem_nhds hz] with y hy
      show value (φ (pt y)) = _
      rw [hφV _ hy, h0G y hy]
      rfl
    exact (hGd z hz).congr_of_eventuallyEq e

/-- **A boundary point at which the region is locally connected has one preimage.** -/
theorem fibre_unique_of_local {f : SphereMap} {U : Region} (hf : Extended f half U)
    (hU : U ⊆ half) {p : Sph} (hloc : ∀ s ∈ 𝓝[U] p, ∃ W ⊆ s, W ∈ 𝓝[U] p ∧ IsPreconnected W)
    {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (hfu : f u = p)
    (hfv : f v = p) : u = v := by
  have hbij := hf.1.2.2.1
  obtain ⟨φ, hc, he, hm, -, -⟩ := chart_change hf hU (g := id) continuousOn_id
    (fun z _ => (differentiableAt_id : DifferentiableAt ℂ (fun y : ℂ => y) z)) (S := ∅)
    (empty_subset _) (fun q hq => hq.elim)
  have hV : half ∩ id ⁻¹' U = U := by
    rw [preimage_id, inter_eq_right.2 hU]
  rw [empty_union, hV] at hc he
  rw [hV] at hm
  have himg : ∀ W ⊆ U, φ '' W = half ∩ f ⁻¹' W := by
    intro W hW
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨w, hw, rfl⟩
      refine ⟨hm (hW hw), ?_⟩
      show f (φ w) ∈ W
      rw [show f (φ w) = w from he (hW hw)]
      exact hw
    · rintro x ⟨hx, hxW⟩
      refine ⟨f x, hxW, ?_⟩
      have h : f x ∈ U := hW hxW
      exact hbij.injOn (hm h) hx (he h)
  let I : Type := {W : Set Sph // W ∈ 𝓝[U] p ∧ IsPreconnected W ∧ W ⊆ U}
  have hbasis : ∀ s ∈ 𝓝[U] p, ∃ W : I, W.1 ⊆ s := by
    intro s hs
    obtain ⟨W, hWs, hW, hWc⟩ := hloc _ (inter_mem hs self_mem_nhdsWithin)
    exact ⟨⟨W, hW, hWc, hWs.trans inter_subset_right⟩, hWs.trans inter_subset_left⟩
  haveI : Nonempty I := let ⟨W, _⟩ := hbasis _ univ_mem; ⟨W⟩
  set C : I → Set Sph := fun W => closure (half ∩ f ⁻¹' W.1) with hC
  have hdir : Directed (· ⊇ ·) C := by
    intro W1 W2
    obtain ⟨W, hW⟩ := hbasis _ (inter_mem W1.2.1 W2.2.1)
    exact ⟨W, closure_mono (inter_subset_inter_right _ (preimage_mono
        (hW.trans inter_subset_left))),
      closure_mono (inter_subset_inter_right _ (preimage_mono (hW.trans inter_subset_right)))⟩
  have hKp : IsPreconnected (⋂ W, C W) :=
    isPreconnected_iInter_directed C hdir (fun _ => isClosed_closure) fun W => by
      show IsPreconnected (closure (half ∩ f ⁻¹' W.1))
      rw [← himg _ W.2.2.2]
      exact (W.2.2.1.image _ (hc.mono W.2.2.2)).closure
  have hKsub : (⋂ W, C W) ⊆ closure half := by
    intro x hx
    obtain ⟨W⟩ := (inferInstance : Nonempty I)
    exact closure_mono inter_subset_left (mem_iInter.1 hx W)
  have hmem : ∀ x ∈ closure half, f x = p → x ∈ ⋂ W, C W := by
    intro x hx hfx
    refine mem_iInter.2 fun W => ?_
    have hne : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have ht : Tendsto f (𝓝[half] x) (𝓝[U] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact hfx ▸ (hf.2 x hx).mono_left (nhdsWithin_mono x subset_closure)
      · filter_upwards [self_mem_nhdsWithin] with z hz using hbij.mapsTo hz
    exact mem_closure_of_tendsto (f := fun z : Sph => z) (b := 𝓝[half] x)
      (show 𝓝[half] x ≤ 𝓝 x from nhdsWithin_le_nhds)
      (Eventually.and self_mem_nhdsWithin (ht W.2.1))
  have hKfib : ∀ x ∈ ⋂ W, C W, f x = p := by
    intro x hx
    by_contra h
    obtain ⟨O1, O2, hO1, hO2, hx1, hp2, h12⟩ := t2_separation h
    obtain ⟨W, hW⟩ := hbasis _ (mem_nhdsWithin_of_mem_nhds (hO2.mem_nhds hp2))
    have h1 : f ⁻¹' O1 ∈ 𝓝[closure half] x := hf.2 x (hKsub hx) (hO1.mem_nhds hx1)
    obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    obtain ⟨z, hzN, hz, hzW⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hx W) N hN
    exact disjoint_left.1 h12 (hNs ⟨hzN, subset_closure hz⟩) (hW hzW)
  exact fibre_subsingleton hf hU hKp hKsub hKfib (hmem u hu hfu) (hmem v hv hfv)

end Lib.N11_4
end IGBlueprint
