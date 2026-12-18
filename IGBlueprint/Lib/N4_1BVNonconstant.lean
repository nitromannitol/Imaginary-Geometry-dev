import IGBlueprint.Lib.N4_1BVCluster
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N4_5

/-! A univalent holomorphic collar cannot have a singleton cluster set along an open
real interval. The argument works even when the supposed cluster value is the pole. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N4_1BVNonconstant

open IGBlueprint IGBlueprint.Lib.N4_1BVCluster
open IGBlueprint.Lib.SphereTopology

/-- Uniform inclusion of sufficiently thin strips in neighborhoods of p implies the
boundary limit p at every interior point of the real segment. -/
theorem tendsto_of_thin_strip {X : Type*} [TopologicalSpace X] {f : ℂ → X} {p : X}
    {l r t : ℝ} (ht : t ∈ Ioo l r)
    (h : ∀ U : Set X, IsOpen U → p ∈ U → ∃ ρ > 0, MapsTo f (contactStrip l r ρ) U) :
    Tendsto f (𝓝[H] (t : ℂ)) (𝓝 p) := by
  refine tendsto_def.2 fun V hV => ?_
  obtain ⟨U,hUV,hUo,hUp⟩ := mem_nhds_iff.1 hV
  obtain ⟨ρ,hρ,hmap⟩ := h U hUo hUp
  have hRet : Tendsto Complex.re (𝓝 (t : ℂ)) (𝓝 t) := by
    simpa only [ofReal_re] using continuous_re.tendsto (t : ℂ)
  have hImt : Tendsto Complex.im (𝓝 (t : ℂ)) (𝓝 0) := by
    simpa only [ofReal_im] using continuous_im.tendsto (t : ℂ)
  have hRe : ∀ᶠ z in 𝓝[H] (t : ℂ), z.re ∈ Ioo l r :=
    nhdsWithin_le_nhds (hRet.eventually (Ioo_mem_nhds ht.1 ht.2))
  have hIm : ∀ᶠ z in 𝓝[H] (t : ℂ), z.im < ρ :=
    nhdsWithin_le_nhds (hImt.eventually (Iio_mem_nhds hρ))
  filter_upwards [hRe,hIm,self_mem_nhdsWithin] with z hre him hz
  exact hUV (hmap ⟨hre.1.le,hre.2.le,hz,him⟩)

/-- Boundary value zero on a whole real diameter forces a holomorphic function on
the associated half-ball to vanish throughout that half-ball. -/
theorem eq_zero_of_real_boundary_limit {g : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ g (H ∩ ball (x : ℂ) r))
    (hlim : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0)) :
    EqOn g 0 (H ∩ ball (x : ℂ) r) := by
  let G : ℂ → ℂ := fun z => if 0 < z.im then g z else 0
  have hGd : DifferentiableOn ℂ G (H ∩ ball (x : ℂ) r) := hd.congr fun z hz => if_pos hz.1
  have hGc : ContinuousOn G ({z : ℂ | 0 ≤ z.im} ∩ ball (x : ℂ) r) := by
    intro z hz
    by_cases hzi : 0 < z.im
    · have hg : ContinuousAt g z :=
        (hd.differentiableAt ((isOpen_lt continuous_const continuous_im).inter isOpen_ball |>.mem_nhds ⟨hzi,hz.2⟩)).continuousAt
      have hEq : G =ᶠ[𝓝 z] g := by
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hzi] with w hw
        exact if_pos hw
      exact (hg.congr hEq.symm).continuousWithinAt
    · have hzi' : z.im = 0 := le_antisymm (not_lt.1 hzi) hz.1
      have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using hzi'.symm)
      have ht := hlim z.re (by rw [hzr]; exact hz.2)
      rw [hzr,Metric.tendsto_nhdsWithin_nhds] at ht
      rw [ContinuousWithinAt,show G z = 0 from if_neg hzi,Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ,hδ,hδg⟩ := ht ε hε
      refine ⟨δ,hδ,?_⟩
      intro w hw hwz
      by_cases hwi : 0 < w.im
      · rw [show G w = g w from if_pos hwi]
        exact hδg hwi hwz
      · rw [show G w = 0 from if_neg hwi,dist_self]
        exact hε
  have hreal (z : ℂ) (hz : z ∈ ball (x : ℂ) r) (hz0 : z.im = 0) : (G z).im = 0 := by
    simp [G,hz0]
  have hI (t : ℝ) (ht : t ∈ Ioo (x-r) (x+r)) : (t : ℂ) ∈ ball (x : ℂ) r ∧ G t = 0 := by
    refine ⟨?_,by simp [G]⟩
    rw [mem_ball,Complex.dist_eq,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo hGd hGc hreal
    (by linarith : x-r < x+r) hI
  intro z hz
  have he := h z ⟨(show 0 < z.im from hz.1).le,hz.2⟩
  have hpos : 0 < z.im := hz.1
  simpa only [G,if_pos hpos,Pi.zero_apply] using he

/-- No single point of the sphere contains all the limiting values on an open real
segment of an injective holomorphic contact-strip chart. -/
theorem not_singleton_contact_cluster {f : ℂ → ℂ} {p : Sph} {l r δ : ℝ} (hlr : l < r) (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (contactStrip l r δ)) (hi : InjOn f (contactStrip l r δ)) :
    ¬ (∀ U : Set Sph, IsOpen U → p ∈ U → ∃ ρ > 0, MapsTo (pt ∘ f) (contactStrip l r ρ) U) := by
  intro hcluster
  obtain ⟨M,hMp,hM⟩ := IGBlueprint.Lib.ArcNonconstancy.exists_chart p
  let U := M ⁻¹' (range pt)
  have hU : IsOpen U := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpen_range.preimage M.continuous
  have hp : p ∈ U := by change M p ∈ range pt; rw [hMp]; exact mem_range_self 0
  obtain ⟨ρ,hρ,hfin⟩ := hcluster U hU hp
  let x := (l+r)/2
  let ε := min (min δ ρ) ((r-l)/2) / 2
  have hε : 0 < ε := by positivity
  have hεδ : ε < δ := by
    dsimp [ε]
    have h := min_le_left (min δ ρ) ((r-l)/2)
    linarith [min_le_left δ ρ]
  have hερ : ε < ρ := by
    dsimp [ε]
    have h := min_le_left (min δ ρ) ((r-l)/2)
    linarith [min_le_right δ ρ]
  have hεlr : ε < (r-l)/2 := by
    dsimp [ε]
    linarith [min_le_right (min δ ρ) ((r-l)/2)]
  let D := H ∩ ball (x : ℂ) ε
  have hDo : IsOpen D := (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  have hre (z : ℂ) (hz : z ∈ ball (x : ℂ) ε) : z.re ∈ Ioo l r := by
    have h := abs_re_le_norm (z - x)
    rw [sub_re,ofReal_re] at h
    have h' := abs_lt.1 (h.trans_lt (by simpa only [mem_ball,Complex.dist_eq] using hz))
    exact ⟨by dsimp [x] at h'; linarith [h'.1], by dsimp [x] at h'; linarith [h'.2]⟩
  have him (z : ℂ) (hz : z ∈ ball (x : ℂ) ε) : z.im < ε := by
    have h := abs_im_le_norm (z-x)
    rw [sub_im,ofReal_im,sub_zero] at h
    exact (le_abs_self _).trans_lt (h.trans_lt (by simpa only [mem_ball,Complex.dist_eq] using hz))
  have hsub (z : ℂ) (hz : z ∈ D) : z ∈ contactStrip l r δ :=
    ⟨(hre z hz.2).1.le,(hre z hz.2).2.le,hz.1,(him z hz.2).trans hεδ⟩
  have hsub' (z : ℂ) (hz : z ∈ D) : z ∈ contactStrip l r ρ :=
    ⟨(hre z hz.2).1.le,(hre z hz.2).2.le,hz.1,(him z hz.2).trans hερ⟩
  let G := value ∘ M ∘ pt ∘ f
  have hfinite (z : ℂ) (hz : z ∈ D) : M (pt (f z)) ≠ pole := by
    obtain ⟨w,hw⟩ := hfin (hsub' z hz)
    change pt w = M (pt (f z)) at hw
    rw [← hw]
    exact OnePoint.coe_ne_infty _
  have hGd : DifferentiableOn ℂ G D := by
    intro z hz
    have hfd := (hf.mono hsub).differentiableAt (hDo.mem_nhds hz)
    have hh : DifferentiableAt ℂ (value ∘ M ∘ pt) (f z) := hM (f z) (hfinite z hz)
    exact (DifferentiableAt.comp z hh hfd).differentiableWithinAt
  have hGL (t : ℝ) (ht : (t : ℂ) ∈ ball (x : ℂ) ε) : Tendsto G (𝓝[H] (t : ℂ)) (𝓝 0) := by
    have ht' : t ∈ Ioo l r := by simpa using hre t ht
    have h := tendsto_of_thin_strip ht' hcluster
    have hMlim := (M.continuous.tendsto p).comp h
    rw [hMp] at hMlim
    have hv := (N4_5.continuousAt_value (OnePoint.coe_ne_infty (0 : ℂ))).tendsto.comp hMlim
    exact hv
  have hG0 := eq_zero_of_real_boundary_limit hε hGd hGL
  have hmem {s : ℝ} (hs : 0 < s) (hs' : s < ε) : (x : ℂ) + (s : ℂ)*I ∈ D := by
    refine ⟨by change 0 < ((x : ℂ)+(s : ℂ)*I).im; simpa using hs,?_⟩
    rw [mem_ball,Complex.dist_eq,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact hs'
  let z₁ := (x : ℂ) + ((ε/2 : ℝ) : ℂ)*I
  let z₂ := (x : ℂ) + ((ε/3 : ℝ) : ℂ)*I
  have hz₁ : z₁ ∈ D := hmem (by positivity) (by linarith)
  have hz₂ : z₂ ∈ D := hmem (by positivity) (by linarith)
  have he : G z₁ = G z₂ := (hG0 hz₁).trans (hG0 hz₂).symm
  have he' : M (pt (f z₁)) = M (pt (f z₂)) := by
    rw [← N4_5.pt_value' (hfinite z₁ hz₁), ← N4_5.pt_value' (hfinite z₂ hz₂)]
    exact congrArg pt he
  have hn := hi (hsub z₁ hz₁) (hsub z₂ hz₂) (OnePoint.coe_injective (M.injective he'))
  have him' := congrArg Complex.im hn
  simp [z₁,z₂] at him'
  linarith

end IGBlueprint.Lib.N4_1BVNonconstant
