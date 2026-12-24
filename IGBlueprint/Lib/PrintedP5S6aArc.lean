import IGBlueprint.Lib.PrintedP5S6aDefs
import IGBlueprint.Lib.N24_3FinHull
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N30_1ArcSphereChart

/-!
# IG IV, Theorem 1.7: the exterior map of a simple arc and its logarithm

The sphere complement of a simple arc is connected, so the arc has a normalised exterior map, a
translate of the chart of a hull through zero. Its inverse `g` has a logarithm of
`-g / ((z - b) g')` which vanishes at infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

theorem pt_injective : Function.Injective pt := fun _ _ he => OnePoint.coe_injective he

/-- The translation of the sphere by `c`. -/
def sphShift (c : ℂ) : Sph ≃ₜ Sph := (Homeomorph.addRight c).onePointCongr

theorem sphShift_pt (c z : ℂ) : sphShift c (pt z) = pt (z + c) := rfl

theorem sphShift_pole (c : ℂ) : sphShift c pole = pole := rfl

theorem sphShift_image (c : ℂ) (K : Set ℂ) : sphShift c '' (pt '' K) = pt '' ((fun z => z + c) '' K) := by
  rw [image_image, image_image]
  rfl

/-- A translate of the chart of a set is the chart of the translate. -/
theorem reciprocalDisk_shift {K : Set ℂ} {t : ℝ} {f : SphereMap} (c : ℂ)
    (hf : reciprocalDisk K t f) (hK : IsPreconnected (pt '' K)ᶜ)
    (hK' : IsPreconnected (pt '' ((fun z => z + c) '' K))ᶜ) :
    reciprocalDisk ((fun z => z + c) '' K) t (sphShift c ∘ f) := by
  have hcomp : ∀ {L : Set ℂ}, IsPreconnected (pt '' L)ᶜ → unboundedComp L = (pt '' L)ᶜ := by
    intro L hL
    have hp : pole ∈ (pt '' L)ᶜ := fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h
    exact (connectedComponentIn_subset _ _).antisymm (hL.subset_connectedComponentIn hp subset_rfl)
  have himg : sphShift c '' unboundedComp K = unboundedComp ((fun z => z + c) '' K) := by
    rw [hcomp hK, hcomp hK', Set.image_compl_eq (sphShift c).bijective, sphShift_image]
  obtain ⟨⟨⟨hd, hU, hbij, hcont, hdiff⟩, hcl⟩, h0, hder⟩ := hf
  have hbij' : BijOn (sphShift c) (unboundedComp K) (unboundedComp ((fun z => z + c) '' K)) :=
    himg ▸ (sphShift c).injective.injOn.bijOn_image
  refine ⟨⟨⟨hd, ?_, hbij'.comp hbij, (sphShift c).continuous.comp_continuousOn hcont, ?_⟩,
    (sphShift c).continuous.comp_continuousOn hcl⟩, by simp only [Function.comp_apply, h0, sphShift_pole], ?_⟩
  · rw [← himg]
    exact ⟨(sphShift c).isOpenMap _ hU.1, hU.2.image _ (sphShift c).continuous.continuousOn⟩
  · intro z hz hne
    have hne' : f (pt z) ≠ pole := fun h => hne (by
      rw [Function.comp_apply, h, sphShift_pole])
    have hopen : IsOpen (disc : Set Sph) := hd.1
    have hev : ∀ᶠ w in 𝓝 z, pt w ∈ disc ∧ f (pt w) ≠ pole := by
      have h1 : ∀ᶠ w in 𝓝 z, pt w ∈ disc :=
        OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hopen.mem_nhds hz)
      have h2 : ContinuousAt (fun w => f (pt w)) z :=
        (hcont.continuousAt (hopen.mem_nhds hz)).comp OnePoint.continuous_coe.continuousAt
      exact h1.and (h2.eventually_ne hne')
    have heq : localCoord (sphShift c ∘ f) =ᶠ[𝓝 z] fun w => localCoord f w + c := by
      filter_upwards [hev] with w hw
      obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hw.2
      show value (sphShift c (f (pt w))) = value (f (pt w)) + c
      rw [← hu]
      rfl
    exact ((hdiff z hz hne').add_const c).congr_of_eventuallyEq heq
  · set g : ℂ → ℂ := localCoord (invert ∘ f) with hg
    have hg0 : g 0 = 0 := by
      show value (invert (f (pt 0))) = 0
      rw [h0]
      rfl
    have hgd : HasDerivAt g (Real.exp (-t) : ℂ) 0 := by
      have hne : deriv g 0 ≠ 0 := by
        rw [hder]
        exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
      exact hder ▸ (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    have h0D : pt 0 ∈ disc := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    have hf0 : ∀ᶠ w in 𝓝 (0 : ℂ), f (pt w) ≠ pt 0 := by
      have h2 : ContinuousAt (fun w => f (pt w)) 0 :=
        (hcont.continuousAt (hd.1.mem_nhds h0D)).comp OnePoint.continuous_coe.continuousAt
      refine h2.eventually_ne ?_
      show f (pt 0) ≠ pt 0
      rw [h0]
      exact (OnePoint.coe_ne_infty _).symm
    have hden : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + c * g w ≠ 0 := by
      have : ContinuousAt (fun w => 1 + c * g w) 0 :=
        continuousAt_const.add (continuousAt_const.mul hgd.continuousAt)
      exact this.eventually_ne (by simp [hg0])
    have hinv : ∀ v : ℂ, value (invert (pt v)) = v⁻¹ := by
      intro v
      show value (if v = 0 then pole else pt v⁻¹) = v⁻¹
      split_ifs with hv
      · rw [hv, inv_zero]
        rfl
      · rfl
    have heq : localCoord (invert ∘ sphShift c ∘ f) =ᶠ[𝓝 0] fun w => g w / (1 + c * g w) := by
      filter_upwards [hden, hf0] with w hw hw0
      show value (invert (sphShift c (f (pt w)))) = g w / (1 + c * g w)
      have hgw : g w = value (invert (f (pt w))) := rfl
      rcases eq_or_ne (f (pt w)) pole with h | h
      · have : g w = 0 := by
          rw [hgw, h]
          rfl
        rw [h, sphShift_pole, this, zero_div]
        rfl
      · obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 h
        have hu0 : u ≠ 0 := fun h' => hw0 (by rw [← hu, h']; rfl)
        have hgu : g w = u⁻¹ := by
          rw [hgw, ← hu]
          exact hinv u
        rw [← hu]
        show value (invert (pt (u + c))) = g w / (1 + c * g w)
        have h1 : (1 : ℂ) + c * u⁻¹ = (u + c) / u := by field_simp
        rw [hinv, hgu, h1, div_div_eq_mul_div, inv_mul_cancel₀ hu0, one_div]
    have hd2 : HasDerivAt (fun w => g w / (1 + c * g w)) (Real.exp (-t) : ℂ) 0 := by
      refine (hgd.div ((hgd.const_mul c).const_add 1) (by simp [hg0])).congr_deriv ?_
      rw [hg0, mul_zero, add_zero, zero_mul, sub_zero]
      ring
    exact (hd2.congr_of_eventuallyEq heq).deriv

/-! ## The hull of a translated arc -/

/-- The data of a simple arc: the arc moved to start at zero is a hull. -/
structure ArcData (arc : ℝ → ℂ) : Prop where
  cont : ContinuousOn arc (Icc 0 1)
  inj : InjOn arc (Icc 0 1)

/-- The arc moved by `-arc 0`. -/
def baseArc (arc : ℝ → ℂ) : Set ℂ := (fun t => arc t - arc 0) '' Icc 0 1

namespace ArcData
variable {arc : ℝ → ℂ} (h : ArcData arc)
include h

theorem cont_sub : ContinuousOn (fun t => arc t - arc 0) (Icc 0 1) := h.cont.sub continuousOn_const

theorem inj_sub : InjOn (fun t => arc t - arc 0) (Icc 0 1) :=
  fun _ hx _ hy he => h.inj hx hy (sub_left_injective he)

theorem hull : Hull (baseArc arc) := by
  refine ⟨isCompact_Icc.image_of_continuousOn h.cont_sub, ⟨0, ⟨le_rfl, zero_le_one⟩, sub_self _⟩,
    (isConnected_Icc zero_le_one).image _ h.cont_sub, ?_, N30_1AttachedChart.locConn_arc h.cont_sub h.inj_sub⟩
  refine ⟨_, mem_image_of_mem _ (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩),
    _, mem_image_of_mem _ (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩), fun he => ?_⟩
  exact zero_ne_one (h.inj_sub ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he)

omit h in
theorem image_baseArc : (fun z => z + arc 0) '' baseArc arc = arc '' Icc 0 1 := by
  rw [baseArc, image_image]
  simp only [sub_add_cancel]

omit h in
theorem image_arc : (fun z => z + -arc 0) '' (arc '' Icc 0 1) = baseArc arc := by
  rw [baseArc, image_image]
  simp only [sub_eq_add_neg]

theorem preconnected : IsPreconnected (pt '' (arc '' Icc 0 1))ᶜ :=
  (N30_1ArcSphereChart.isConnected_sphere_compl_arc h.cont h.inj).isPreconnected

theorem preconnected_base : IsPreconnected (pt '' baseArc arc)ᶜ :=
  (N30_1ArcSphereChart.isConnected_sphere_compl_arc h.cont_sub h.inj_sub).isPreconnected

theorem exists_arcExterior : ∃ f, arcExterior (arc '' Icc 0 1) f := by
  refine ⟨sphShift (arc 0) ∘ mapOf (baseArc arc), ⟨capOf (baseArc arc), ?_⟩, fun z hz => ?_⟩
  · have := reciprocalDisk_shift (arc 0) h.hull.spec h.preconnected_base
      (by rw [image_baseArc]; exact h.preconnected)
    rwa [image_baseArc] at this
  · rw [Function.comp_apply, h.hull.out z hz, sphShift_pole]

theorem spec : arcExterior (arc '' Icc 0 1) (arcMap (arc '' Icc 0 1)) :=
  Classical.epsilon_spec h.exists_arcExterior

theorem arcMap_eq : arcMap (arc '' Icc 0 1) = sphShift (arc 0) ∘ mapOf (baseArc arc) := by
  obtain ⟨⟨t, ht⟩, ho⟩ := h.spec
  set f := arcMap (arc '' Icc 0 1) with hf
  have hs : reciprocalDisk (baseArc arc) t (sphShift (-arc 0) ∘ f) := by
    have := reciprocalDisk_shift (-arc 0) ht h.preconnected
      (by rw [image_arc]; exact h.preconnected_base)
    rwa [image_arc] at this
  have hcap : capOf (baseArc arc) = t := h.hull.capOf_eq hs
  have hm : mapOf (baseArc arc) = sphShift (-arc 0) ∘ f := by
    rw [mapOf, hcap]
    exact N74_1Scale.exteriorInverse_eq h.hull.zero hs fun x hx => by
      rw [Function.comp_apply, ho x hx, sphShift_pole]
  rw [hm]
  funext y
  simp only [Function.comp_apply]
  generalize f y = x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    show pt x = pt (x + -arc 0 + arc 0)
    rw [neg_add_cancel_right]

theorem arcCoord_eq (z : ℂ) : arcCoord (arc '' Icc 0 1) z = J (baseArc arc) (z - arc 0) := by
  have key : InverseOn (arcMap (arc '' Icc 0 1)) disc (pt z) =
      InverseOn (mapOf (baseArc arc)) disc (pt (z - arc 0)) := by
    have hp : ∀ x : Sph, (x ∈ disc ∧ arcMap (arc '' Icc 0 1) x = pt z) =
        (x ∈ disc ∧ mapOf (baseArc arc) x = pt (z - arc 0)) := by
      intro x
      have hz : pt z = sphShift (arc 0) (pt (z - arc 0)) := by
        rw [sphShift_pt, sub_add_cancel]
      rw [h.arcMap_eq, Function.comp_apply, hz, (sphShift (arc 0)).injective.eq_iff]
    unfold InverseOn
    exact congrArg Classical.epsilon (funext hp)
  show value (InverseOn (arcMap (arc '' Icc 0 1)) disc (pt z)) = _
  rw [key]
  rfl

theorem exterior_eq : pt ⁻¹' unboundedComp (arc '' Icc 0 1) = (arc '' Icc 0 1)ᶜ := by
  have hp : pole ∈ (pt '' (arc '' Icc 0 1))ᶜ := fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he
  have : unboundedComp (arc '' Icc 0 1) = (pt '' (arc '' Icc 0 1))ᶜ :=
    (connectedComponentIn_subset _ _).antisymm (h.preconnected.subset_connectedComponentIn hp subset_rfl)
  rw [this, preimage_compl, preimage_image_eq _ pt_injective]

theorem ext_base : ext (baseArc arc) = (baseArc arc)ᶜ := by
  have hp : pole ∈ (pt '' baseArc arc)ᶜ := fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he
  have : unboundedComp (baseArc arc) = (pt '' baseArc arc)ᶜ :=
    (connectedComponentIn_subset _ _).antisymm (h.preconnected_base.subset_connectedComponentIn hp subset_rfl)
  unfold N24_3Fin.ext
  rw [this, preimage_compl, preimage_image_eq _ pt_injective]

omit h in
theorem sub_mem_base {z : ℂ} : z - arc 0 ∈ baseArc arc ↔ z ∈ arc '' Icc 0 1 := by
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, sub_left_injective he⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩

theorem mem_ext {z : ℂ} (hz : z ∉ arc '' Icc 0 1) : z - arc 0 ∈ ext (baseArc arc) := by
  rw [h.ext_base]
  exact fun hc => hz (sub_mem_base.1 hc)

theorem deriv_arcCoord (z : ℂ) :
    deriv (arcCoord (arc '' Icc 0 1)) z = deriv (J (baseArc arc)) (z - arc 0) := by
  rw [funext h.arcCoord_eq]
  simp only [deriv_comp_sub_const]

/-- The logarithm exists. -/
theorem exists_arcLog : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (pt ⁻¹' unboundedComp (arc '' Icc 0 1)) ∧
    Tendsto G (cocompact ℂ) (𝓝 0) ∧ ∀ z ∈ pt ⁻¹' unboundedComp (arc '' Icc 0 1),
      Complex.exp (G z) = -(arcCoord (arc '' Icc 0 1) z) /
        ((z - arc 0) * deriv (arcCoord (arc '' Icc 0 1)) z) := by
  obtain ⟨e, he⟩ := h.hull.exists_ray
  obtain ⟨h1, h2, h3⟩ := Hull.ray_eq he
  have hf : reciprocalDisk (e.trace (capOf (baseArc arc))) (capOf (baseArc arc))
      (e.inv (capOf (baseArc arc))) := by
    rw [he, h1]
    exact h.hull.spec
  obtain ⟨Q, hQd, hQ0, hQe⟩ := N21_3.exists_extLog_Q hf
  obtain ⟨L, hLd, hL0, hLe⟩ := N21_3.exists_extLog_L hf
  rw [h2, h3] at hQe hLe
  rw [h2] at hQd hLd
  have hsub : MapsTo (fun z => z - arc 0) (arc '' Icc 0 1)ᶜ (ext (baseArc arc)) := fun z hz => h.mem_ext hz
  have hco : Tendsto (fun z : ℂ => z - arc 0) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.subRight (arc 0)).isClosedEmbedding.tendsto_cocompact
  refine ⟨fun z => Q (z - arc 0) - L (z - arc 0), ?_, ?_, fun z hz => ?_⟩
  · rw [h.exterior_eq]
    exact (hQd.comp (differentiableOn_id.sub_const _) hsub).sub
      (hLd.comp (differentiableOn_id.sub_const _) hsub)
  · have := (hQ0.comp hco).sub (hL0.comp hco)
    rwa [sub_zero] at this
  · rw [h.exterior_eq] at hz
    have hu := h.mem_ext hz
    have hu0 : z - arc 0 ≠ 0 := fun h0 => hz (sub_mem_base.1 (h0 ▸ h.hull.zero))
    have hex : (Real.exp (capOf (baseArc arc)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hJ : deriv (J (baseArc arc)) (z - arc 0) ≠ 0 := by
      rw [(h.hull.J_deriv hu).deriv]
      exact inv_ne_zero (h.hull.deriv_F_ne (h.hull.J_mem hu))
    rw [Complex.exp_sub, hQe _ hu, hLe _ hu, h.arcCoord_eq, h.deriv_arcCoord]
    field_simp

end ArcData

theorem p5_S6a_arc (arc : ℝ → ℂ) (hc : ContinuousOn arc (Icc 0 1)) (hi : InjOn arc (Icc 0 1)) :
    let K := arc '' Icc 0 1
    arcExterior K (arcMap K) ∧ pt ⁻¹' unboundedComp K = Kᶜ ∧
      DifferentiableOn ℂ (arcLog K (arc 0)) Kᶜ ∧
      Tendsto (arcLog K (arc 0)) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∉ K, Complex.exp (arcLog K (arc 0) z) =
        -(arcCoord K z) / ((z - arc 0) * deriv (arcCoord K) z) := by
  intro K
  have h : ArcData arc := ⟨hc, hi⟩
  have hL := Classical.epsilon_spec h.exists_arcLog
  refine ⟨h.spec, h.exterior_eq, h.exterior_eq ▸ hL.1, hL.2.1, fun z hz => hL.2.2 z ?_⟩
  rw [h.exterior_eq]
  exact hz

end IGBlueprint.PrintedP5
