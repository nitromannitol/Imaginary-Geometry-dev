import IGBlueprint.Lib.N50_2FinZSqr
import IGBlueprint.Lib.N60_1FinNst

/-!
# Node 50.2, step `LastStep`: null sets of the boundary are a local matter

`null_local`: a compact boundary set `A` of `V` is null in a chart of `V`, if every small subregion of `V` near `A` is in a region for which `A` is null.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half extended_comp isRegion_half')
open IGBlueprint.Lib.N60_1Fin (ang ang_mem T_real ext_symm)

variable {f g F : SphereMap} {U V N A : Region} {x₀ δ : ℝ}

/-- The boundary set in the line and in the circle. -/
theorem null_iff : volume {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) ∈ A} = 0 ↔ volume {x : ℝ | (f ∘ T) (realPt x) ∈ A} = 0 := by
  constructor
  · intro h
    have h1 : volume ((fun θ => Real.tan ((θ - π)/2)) '' (ang '' {x : ℝ | (f ∘ T) (realPt x) ∈ A})) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ (measure_mono_null ?_ h)
      · rintro _ ⟨x, -, rfl⟩
        have h2 : (ang x - π)/2 = Real.arctan x := by unfold ang; ring
        have h3 : DifferentiableAt ℝ Real.tan ((ang x - π)/2) := by
          rw [h2]; exact Real.differentiableAt_tan.2 (Real.cos_arctan_pos x).ne'
        exact (DifferentiableAt.comp (g := Real.tan) (f := fun θ : ℝ => (θ - π)/2) (ang x) h3 (by fun_prop)).differentiableWithinAt
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨Ioo_subset_Icc_self (ang_mem x), by rw [← T_real]; exact hx⟩
    refine measure_mono_null (t := (fun θ => Real.tan ((θ - π)/2)) '' (ang '' {x : ℝ | (f ∘ T) (realPt x) ∈ A})) (fun x hx => ⟨ang x, ⟨x, hx, rfl⟩, ?_⟩) h1
    show Real.tan ((ang x - π)/2) = x
    rw [show (ang x - π)/2 = Real.arctan x by unfold ang; ring, Real.tan_arctan]
  · intro h
    have h1 : volume (ang '' {x : ℝ | (f ∘ T) (realPt x) ∈ A}) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ h
      exact ((Real.differentiable_arctan.const_mul 2).const_add π).differentiableOn
    refine measure_mono_null (t := ang '' {x : ℝ | (f ∘ T) (realPt x) ∈ A} ∪ {0, fullTurn}) ?_
      (measure_union_null h1 ((Set.toFinite _).measure_zero _))
    rintro θ ⟨hθ, h2⟩
    rcases hθ.1.eq_or_lt with h3 | h3
    · exact Or.inr (Or.inl h3.symm)
    rcases hθ.2.eq_or_lt with h4 | h4
    · exact Or.inr (Or.inr h4)
    have h5 : ang (Real.tan ((θ - π) / 2)) = θ := by
      unfold ang
      unfold fullTurn at h4
      rw [Real.arctan_tan (by linarith) (by linarith)]; ring
    refine Or.inl ⟨Real.tan ((θ - π)/2), ?_, h5⟩
    show f (T (realPt _)) ∈ A
    rw [T_real, h5]; exact h2

theorem ext_half (hf : Extended f disc U) : Extended (f ∘ T) half U := by
  refine extended_comp (S := T) hf T_image_half isRegion_half' fun z hz => ?_
  obtain ⟨w, hw, e⟩ := hz
  obtain rfl : w = z := OnePoint.coe_injective e
  have h0 : ∀ v : ℂ, 0 < v.im → v + Complex.I ≠ 0 := fun v hv h => by
    have := congrArg Complex.im h; simp at this; linarith
  refine ⟨_, T_pt (h0 w hw), ?_⟩
  have h1 : DifferentiableAt ℂ QuantumZipper.CA.cayley w := by
    unfold QuantumZipper.CA.cayley
    exact (differentiableAt_id.sub_const _).div (differentiableAt_id.add_const _) (h0 w hw)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with v hv
  show value (T (pt v)) = _
  rw [T_pt (h0 v hv)]; rfl

/-- The small map on the sphere. -/
def bsp (x₀ δ : ℝ) (x : Sph) : Sph := OnePoint.elim x (pt (x₀ + δ)) fun z => pt (bmp x₀ δ z)

theorem bsp_pt (z : ℂ) : bsp x₀ δ (pt z) = pt (bmp x₀ δ z) := rfl

theorem closure_half_pt {z : ℂ} (h : pt z ∈ closure (half : Set Sph)) : 0 ≤ z.im := by
  by_contra hn
  have h2 : pt '' {w : ℂ | w.im < 0} ∈ 𝓝 (pt z) :=
    (OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨z, not_le.1 hn, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, v, hv, e⟩ := mem_closure_iff_nhds.1 h _ h2
  obtain rfl : v = w := OnePoint.coe_injective e
  exact lt_asymm (show v.im < 0 from hw) hv

theorem bsp_cont : ContinuousOn (bsp x₀ δ) (closure (half : Set Sph)) := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    refine ContinuousAt.continuousWithinAt ?_
    rw [OnePoint.continuousAt_infty']
    show Tendsto (fun z : ℂ => pt (bmp x₀ δ z)) (coclosedCompact ℂ) (𝓝 (pt (x₀ + δ)))
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact (OnePoint.continuous_coe.tendsto _).comp bmp_inf
  | coe z =>
    have hz := closure_half_pt hx
    have h1 : ContinuousWithinAt (fun w : ℂ => pt (bmp x₀ δ w)) {w | 0 ≤ w.im} z :=
      (OnePoint.continuous_coe.tendsto _).comp (bmp_cont z hz)
    have h2 : 𝓝[closure (half : Set Sph)] (pt z) ≤ map pt (𝓝[{w | 0 ≤ w.im}] z) := by
      have h0 : map pt (𝓝[{w | 0 ≤ w.im}] z) = 𝓝[pt '' {w | 0 ≤ w.im}] (pt z) := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.map_nhdsWithin_eq _ _
      rw [h0]
      refine nhdsWithin_le_iff.2 ?_
      have h3 : range pt ∈ 𝓝 (pt z) := OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨z, rfl⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with y ⟨w, e⟩ h5
      subst e
      exact ⟨w, closure_half_pt h5, rfl⟩
    show Tendsto (bsp x₀ δ) _ _
    exact Tendsto.mono_left (show Tendsto (bsp x₀ δ) (map pt _) _ from tendsto_map'_iff.2 h1) h2

/-- **The chart of the small region.** -/
theorem ext_small (hF : Extended F half V) (hδ : 0 < δ) (hN : pole ∉ N) (h : ∀ z : ℂ, 0 ≤ z.im → ‖z - x₀‖ ≤ δ → F (pt z) ∈ N) :
    ∃ W ⊆ V ∩ N, Extended (F ∘ bsp x₀ δ) half W := by
  have m1 : MapsTo (bsp x₀ δ) half half := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨bmp x₀ δ z, bmp_im hδ hz, rfl⟩
  have m2 : ∀ z ∈ H, F (pt (bmp x₀ δ z)) ∈ N := fun z hz => h _ (bmp_im hδ hz).le (bmp_near hδ (le_of_lt hz))
  have fin : ∀ x ∈ N, pt (value x) = x := fun x hx => by
    induction x using OnePoint.rec with
    | infty => exact absurd hx hN
    | coe z => rfl
  have hc : ContinuousOn (F ∘ bsp x₀ δ) (closure half) := hF.2.comp bsp_cont fun x hx => m1.closure_of_continuousOn bsp_cont hx
  have hi : InjOn (F ∘ bsp x₀ δ) half := by
    refine hF.1.2.2.1.injOn.comp ?_ m1
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    exact congrArg pt (bmp_inj hδ (le_of_lt hz) (le_of_lt hw) (OnePoint.coe_injective e))
  have hd : ∀ z ∈ H, DifferentiableAt ℂ (localCoord (F ∘ bsp x₀ δ)) z := fun z hz => by
    have h1 : DifferentiableAt ℂ (localCoord F) (bmp x₀ δ z) := hF.1.2.2.2.2 _ (m1 ⟨z, hz, rfl⟩) fun e => hN (e ▸ m2 z hz)
    exact h1.comp z (bmp_diff hz)
  have himg : (F ∘ bsp x₀ δ) '' half = pt '' (localCoord (F ∘ bsp x₀ δ) '' H) := by
    rw [image_image]
    show _ '' (pt '' H) = _
    rw [image_image]
    exact image_congr fun z hz => (fin _ (m2 z hz)).symm
  have hopen : IsOpen ((F ∘ bsp x₀ δ) '' half) := by
    rw [himg]
    refine OnePoint.isOpenMap_coe _ (QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H
      (fun z hz => (hd z hz).differentiableWithinAt) fun z hz w hw e => ?_)
    refine OnePoint.coe_injective (hi ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ?_)
    exact ((fin _ (m2 z hz)).symm.trans (congrArg pt e)).trans (fin _ (m2 w hw))
  refine ⟨(F ∘ bsp x₀ δ) '' half, ?_, ⟨⟨isRegion_half', ⟨hopen, isRegion_half'.2.image _ (hc.mono subset_closure)⟩, hi.bijOn_image, hc.mono subset_closure, ?_⟩, hc⟩⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨hF.1.2.2.1.mapsTo (m1 ⟨z, hz, rfl⟩), m2 z hz⟩
  · rintro z ⟨w, hw, e⟩ -
    obtain rfl : w = z := OnePoint.coe_injective e
    exact hd w hw

/-- **Null sets of the boundary are a local matter.** -/
theorem null_local (hf : Extended f disc V) (hA : IsCompact A) (hN : IsOpen N) (hAN : A ⊆ N) (hp : pole ∉ N)
    (h : ∀ W, IsRegion W → W ⊆ V ∩ N → ∃ V' g q, W ⊆ V' ∧ A ⊆ V'ᶜ ∧ q ∉ V' ∧ Extended g disc V' ∧ volume {θ ∈ Icc (0 : ℝ) fullTurn | g (cpt θ) ∈ A} = 0) :
    volume {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) ∈ A} = 0 := by
  rw [null_iff]
  have hF := ext_half hf
  set F := f ∘ T with hFd
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  have hx₀ : F (realPt x₀) ∈ A := hx₀
  -- a small half-disk
  have hcl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure (half : Set Sph) := fun z hz => by
    have h1 : z ∈ closure H := by
      have : closure {w : ℂ | 0 < w.im} = {w | 0 ≤ w.im} := Complex.closure_setOfPred_lt_im 0
      show z ∈ closure {w : ℂ | 0 < w.im}
      rw [this]; exact hz
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, h1, rfl⟩
  have hc : ContinuousWithinAt (fun z : ℂ => F (pt z)) {z | 0 ≤ z.im} (x₀ : ℂ) :=
    (hF.2 (pt (x₀ : ℂ)) (hcl _ (by simp))).comp OnePoint.continuous_coe.continuousWithinAt fun z hz => hcl z hz
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhdsWithin_iff.1 (hc (hN.mem_nhds (hAN hx₀)))
  obtain ⟨W, hW, hE⟩ := ext_small (x₀ := x₀) (δ := r / 2) hF (half_pos hr) hp fun z hz hd => hrN ⟨by
    rw [mem_ball, dist_eq_norm]; linarith, hz⟩
  obtain ⟨V', g, q, k1, k2, k3, k4, k5⟩ := h W hE.1.2.1 hW
  have h1 := N23_1.volume_null_nested k4 (ext_symm hE) k1 hA k2 k3 k5
  rw [null_iff] at h1
  have h2 : ∀ y : ℝ, (((F ∘ bsp x₀ (r / 2)) ∘ T.symm) ∘ T) (realPt y) = F (bsp x₀ (r / 2) (realPt y)) := fun y => by
    simp only [Function.comp_apply, T.symm_apply_apply]
  refine ⟨_, inter_mem_nhdsWithin _ (Ioo_mem_nhds (show x₀ - r / 2 < x₀ by linarith) (show x₀ < x₀ + r / 2 by linarith)), ?_⟩
  refine measure_mono_null (t := bre x₀ (r / 2) '' ({y : ℝ | F (bsp x₀ (r / 2) (realPt y)) ∈ A} ∩ Ioi 0)) ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun y hy => (bre_diff hy.2).differentiableWithinAt)
      (measure_mono_null (fun y hy => by show _ ∈ A; rw [h2]; exact hy.1) h1))
  rintro x ⟨hx, hxr⟩
  obtain ⟨y, hy, e⟩ := bre_surj (half_pos hr) hxr
  refine ⟨y, ⟨?_, hy⟩, e⟩
  show F (pt (bmp x₀ (r / 2) (y : ℂ))) ∈ A
  rw [bmp_real (le_of_lt hy), e]; exact hx

end IGBlueprint.Lib.N50_2Fin.LastZ
