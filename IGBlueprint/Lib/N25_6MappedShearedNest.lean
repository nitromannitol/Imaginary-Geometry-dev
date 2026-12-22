import IGBlueprint.Lib.N25_6SmoothCapImage
import IGBlueprint.Lib.N4_1CapAnchor
import IGBlueprint.Lib.N5_2MapCapGeometry
import IGBlueprint.Lib.N5_2MappedNest
import IGBlueprint.Lib.N37_3MushParams

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_2 N37_3Mu N6_3Nest QuantumZipper

/-- A sheared cap transports analytically to the reciprocal opening
coordinate while keeping its smooth transverse edge. -/
theorem image_sheared_cap {m ε k ρ : ℝ} (hε : 0<ε) (hρ : 0<ρ) (hm : |m|<ε*ρ)
    {g : ℂ→ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hK : closure (points (tCap m ε k ρ).inside)⊆U)
    (hi : InjOn g (closure (points (tCap m ε k ρ).inside)))
    (hH : MapsTo g H H) (h0 : g 0=0)
    (hreal : ∀ x∈(tCap m ε k ρ).flat,(g x).im=0)
    (hmono : StrictMonoOn (fun x:ℝ=>(g x).re) (tCap m ε k ρ).flat)
    (hd : ∀ x∈(tCap m ε k ρ).flat,∃ d:ℝ,0<d∧deriv g x=d) :
    ∃ ho : IsOpen (g '' points (tCap m ε k ρ).inside),
      let D:=imageCap (tCap m ε k ρ) g ho
      D.valid∧ContinuousOn (atInfinity g) (closure (onSphere (tCap m ε k ρ).inside))∧
      InjOn (atInfinity g) (closure (onSphere (tCap m ε k ρ).inside))∧
      onSphere D.inside=(atInfinity g) '' onSphere (tCap m ε k ρ).inside∧
      D.edge.trace=(atInfinity g) '' (tCap m ε k ρ).edge.trace := by
  let C:=tCap m ε k ρ
  have hC := tCap_valid (k:=k) hε hρ hm
  let γ:=shF m ε k∘arcF ρ
  refine image_smooth_cap_valid hC (γ:=γ) rfl
    (contDiff_shF.comp (contDiff_arcF ρ)) (injOn_shArc hε.ne' hρ)
    ?_ ?_ ?_ ?_ ?_ hU hg hK hi hH h0 hreal hmono hd
  · change shF m ε k (arcF ρ 0)=((m-ε*ρ:ℝ):ℂ)
    rw [arcF_zero,←Complex.ofReal_neg,shF_real]
    congr 1;ring
  · change shF m ε k (arcF ρ 1)=((m+ε*ρ:ℝ):ℂ)
    rw [arcF_one,shF_real]
  · intro t ht
    change 0<(shF m ε k (arcF ρ t)).im
    rw [shF_im]
    exact arcF_im_pos hρ ht
  · rw [deriv_im_shArc ⟨le_rfl,zero_le_one⟩,derivWithin_arcF ρ ⟨le_rfl,zero_le_one⟩,arcF_zero]
    simp [hρ.ne',Real.pi_ne_zero]
  · rw [deriv_im_shArc ⟨zero_le_one,le_rfl⟩,derivWithin_arcF ρ ⟨zero_le_one,le_rfl⟩,arcF_one]
    simp [hρ.ne',Real.pi_ne_zero]

/-- The countable sheared nest retains its strict buffering after
one fixed analytic coordinate transport. -/
theorem image_sheared_nest {m ε k ρ : ℝ} (hε : 0<ε) (hρ : 0<ρ) (hm : |m|<ε*ρ)
    {g : ℂ→ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hK : closure (points (tCap m ε k (ρ+2)).inside)⊆U)
    (hi : InjOn g (closure (points (tCap m ε k (ρ+2)).inside)))
    (hH : MapsTo g H H) (h0 : g 0=0)
    (hreal : ∀ x∈(tCap m ε k (ρ+2)).flat,(g x).im=0)
    (hmono : StrictMonoOn (fun x:ℝ=>(g x).re) (tCap m ε k (ρ+2)).flat)
    (hd : ∀ x∈(tCap m ε k (ρ+2)).flat,∃ d:ℝ,0<d∧deriv g x=d) :
    let N:=tNest m ε k ρ
    ∃ D : Nest,D.valid∧
      (∀ i : Bool, onSphere (if i then D.inner.inside else D.middle.inside)=
        (atInfinity g) '' onSphere (if i then N.inner.inside else N.middle.inside))∧
      onSphere D.outer.inside=(atInfinity g) '' onSphere N.outer.inside∧
      D.inner.edge.trace=(atInfinity g) '' N.inner.edge.trace∧
      D.middle.edge.trace=(atInfinity g) '' N.middle.edge.trace∧
      D.outer.edge.trace=(atInfinity g) '' N.outer.edge.trace∧
      (closure (onSphere D.outer.inside)=(atInfinity g) '' closure (onSphere N.outer.inside))∧
      (fun t:ℝ=>(g t).re) '' N.outer.flat=D.outer.flat := by
  intro N
  have hN:=tNest_valid (k:=k) hε hρ hm
  have hm₁ : |m|<ε*(ρ+1):=by nlinarith [hε]
  have hm₂ : |m|<ε*(ρ+2):=by nlinarith [hε]
  have hio : points N.inner.inside⊆points N.outer.inside :=
    N4_1.inner_subset_outer hN
  have hmo : points N.middle.inside⊆points N.outer.inside :=
    N4_1.middle_subset_outer hN
  have hflat₀ : N.inner.flat⊆N.outer.flat:=fun _ hx=>⟨by linarith [hx.1,hN.2.2.2.1.1,hN.2.2.2.2.1],
    by linarith [hx.2,hN.2.2.2.1.2.1,hN.2.2.2.2.2.1]⟩
  have hflat₁ : N.middle.flat⊆N.outer.flat:=fun _ hx=>⟨by linarith [hx.1,hN.2.2.2.2.1],
    by linarith [hx.2,hN.2.2.2.2.2.1]⟩
  obtain ⟨ho₀,hv₀,hc₀,hi₀,him₀,he₀⟩:=image_sheared_cap hε hρ hm hU hg
    ((closure_mono hio).trans hK) (hi.mono (closure_mono hio)) hH h0
    (fun t ht=>hreal t (hflat₀ ht)) (hmono.mono hflat₀) (fun t ht=>hd t (hflat₀ ht))
  obtain ⟨ho₁,hv₁,hc₁,hi₁,him₁,he₁⟩:=image_sheared_cap hε (show 0<ρ+1 by linarith) hm₁ hU hg
    ((closure_mono hmo).trans hK) (hi.mono (closure_mono hmo)) hH h0
    (fun t ht=>hreal t (hflat₁ ht)) (hmono.mono hflat₁) (fun t ht=>hd t (hflat₁ ht))
  obtain ⟨ho₂,hv₂,hc₂,hi₂,him₂,he₂⟩:=image_sheared_cap hε (show 0<ρ+2 by linarith) hm₂ hU hg
    hK hi hH h0 hreal hmono hd
  let D : Nest:=⟨imageCap N.inner g ho₀,imageCap N.middle g ho₁,imageCap N.outer g ho₂⟩
  have hEnds {A B : Cap} (hA : A.valid) (hB : B.valid) (hAB : A.within B)
      (hAf : A.flat⊆N.outer.flat) (hBf : B.flat⊆N.outer.flat) :
      (g B.l).re<(g A.l).re∧(g A.r).re<(g B.r).re := by
    have hA' : A.l<A.r:=hA.1.trans hA.2.1
    have hB' : B.l<B.r:=hB.1.trans hB.2.1
    exact ⟨hmono (hBf ⟨le_rfl,hB'.le⟩) (hAf ⟨le_rfl,hA'.le⟩) hAB.1,
      hmono (hAf ⟨hA'.le,le_rfl⟩) (hBf ⟨hB'.le,le_rfl⟩) hAB.2.1⟩
  have hE₀:=hEnds hN.1 hN.2.1 hN.2.2.2.1 hflat₀ hflat₁
  have hE₁:=hEnds hN.2.1 hN.2.2.1 hN.2.2.2.2 hflat₁ subset_rfl
  have hD : D.valid := ⟨hv₀,hv₁,hv₂,
    mapped_cap_within hN.2.1 hN.2.2.2.1 hc₁ hi₁ him₀ him₁ he₁ hE₀.1 hE₀.2,
    mapped_cap_within hN.2.2.1 hN.2.2.2.2 hc₂ hi₂ him₁ him₂ he₂ hE₁.1 hE₁.2⟩
  refine ⟨D,hD,fun i=>by cases i <;> assumption,him₂,he₀,he₁,he₂,?_,?_⟩
  · change closure (onSphere (imageCap (tCap m ε k (ρ+2)) g ho₂).inside)=
      atInfinity g '' closure (onSphere (tCap m ε k (ρ+2)).inside)
    rw [him₂]
    exact ((closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn hc₂).isClosed).antisymm hc₂.image_closure)
  · have hrealc : ContinuousOn (fun t:ℝ=>(g t).re) N.outer.flat :=
      continuous_re.comp_continuousOn (hg.continuousOn.comp continuous_ofReal.continuousOn
        (fun t ht=>hK (N4_1.cap_real_mem_closure hN.2.2.1 ht)))
    change (fun t:ℝ=>(g t).re) '' Icc N.outer.l N.outer.r=Icc (g N.outer.l).re (g N.outer.r).re
    exact hrealc.image_Icc_of_monotoneOn (hN.2.2.1.1.trans hN.2.2.1.2.1).le hmono.monotoneOn

end IGBlueprint.Lib.N25_6
