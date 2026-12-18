import IGBlueprint.Lib.N4_6ForwardCoord
import IGBlueprint.Lib.N4_6BoundaryTurn
import IGBlueprint.Lib.N4_1Seg

/-! A conformal half-plane embedding which reflects regularly throughout
an open interval containing a cap's base gives a valid frozen launch on
that cap. Its real coordinate is strictly increasing. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open scoped Classical

namespace IGBlueprint.Lib.N4_6LaunchGeometry

open IGBlueprint IGBlueprint.Lib.N4_6ForwardCoord IGBlueprint.Lib.N4_6BoundaryTurn
open IGBlueprint.Lib.N4_1
open QuantumZipper (Hbar)

/-- No real point of a valid cap closure lies off its flat base. -/
theorem cap_real_mem_flat {C : Cap} (hC : C.valid) {x : ℝ}
    (hx : realPt x ∈ closure (onSphere C.inside)) : x ∈ C.flat := by
  have hnot : realPt x ∉ onSphere C.inside := by
    intro h
    obtain ⟨z,hz,he⟩ := h
    have hH := inside_le_hWin hC hz
    have hz' : z = (x : ℂ) := OnePoint.coe_injective he
    rw [hz'] at hH
    change 0 < (x : ℂ).im at hH
    simp at hH
  have hf : realPt x ∈ frontier (onSphere C.inside) := ⟨hx,fun hi => hnot (interior_subset hi)⟩
  rw [frontier_of_valid hC] at hf
  rcases hf with hEdge | hflat
  · have hcut := hC.2.2.1.1
    obtain ⟨t,ht,he⟩ := hEdge
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    rcases ht0.eq_or_lt with h | h
    · have e : realPt x = realPt C.l := by rw [← he,← h]; exact hC.2.2.2.1
      have e' : x = C.l := Complex.ofReal_injective (OnePoint.coe_injective e)
      rw [e']
      exact ⟨le_rfl,hC.1.le.trans hC.2.1.le⟩
    · rcases ht1.eq_or_lt with h' | h'
      · have e : realPt x = realPt C.r := by rw [← he,h']; exact hC.2.2.2.2.1
        have e' : x = C.r := Complex.ofReal_injective (OnePoint.coe_injective e)
        rw [e']
        exact ⟨hC.1.le.trans hC.2.1.le,le_rfl⟩
      · have hH := hcut.2.1 ⟨t,⟨h,h'⟩,he⟩
        obtain ⟨z,hz,hze⟩ := hH
        have hz' : z = (x : ℂ) := OnePoint.coe_injective hze
        rw [hz'] at hz
        change 0 < (x : ℂ).im at hz
        simp at hz
  · obtain ⟨y,hy,he⟩ := hflat
    exact Complex.ofReal_injective (OnePoint.coe_injective he) ▸ hy

/-- Extend a candidate holomorphic embedding to its real upper limits. -/
def closedValue (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ QuantumZipper.H then F z else limUnder (𝓝[QuantumZipper.H] z) F

theorem closedValue_eq_extension {F G : ℂ → ℂ} {x r : ℝ}
    (hc : ContinuousOn G (ball (x : ℂ) r))
    (he : EqOn G F (ball (x : ℂ) r ∩ QuantumZipper.H))
    {z : ℂ} (hz : z ∈ ball (x : ℂ) r ∩ Hbar) : closedValue F z = G z := by
  by_cases hzH : z ∈ QuantumZipper.H
  · rw [closedValue,if_pos hzH,he ⟨hz.1,hzH⟩]
  · have hzero : z.im = 0 := le_antisymm (not_lt.1 hzH) hz.2
    have hzreal : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzero])
    rw [closedValue,if_neg hzH]
    have ht := (realValue_eq hc he (show (z.re : ℂ) ∈ ball (x : ℂ) r by rw [← hzreal]; exact hz.1)).1
    rw [← hzreal] at ht
    have hcl : z ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; exact hz.2
    haveI : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact Tendsto.limUnder_eq ht

/-- A reflected launch is continuous on the upper half-plane together with
its chosen open real interval. -/
theorem continuousOn_closedValue {F : ℂ → ℂ} (hF : ContinuousOn F QuantumZipper.H)
    {l r : ℝ} (hext : ∀ x ∈ Ioo l r, ∃ δ > 0, ∃ G : ℂ → ℂ,
      ContinuousOn G (ball (x : ℂ) δ) ∧ EqOn G F (ball (x : ℂ) δ ∩ QuantumZipper.H)) :
    ContinuousOn (closedValue F) (QuantumZipper.H ∪ Complex.ofReal '' Ioo l r) := by
  let D := QuantumZipper.H ∪ Complex.ofReal '' Ioo l r
  have hD : D ⊆ Hbar := by
    rintro z (hz | ⟨y,hy,rfl⟩)
    · exact le_of_lt (show 0 < z.im from hz)
    · simp [Hbar]
  intro z hz
  change ContinuousWithinAt (closedValue F) D z
  by_cases hzH : z ∈ QuantumZipper.H
  · rw [ContinuousWithinAt,closedValue,if_pos hzH]
    refine (((hF.continuousAt (QuantumZipper.isOpen_H.mem_nhds hzH)).tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (QuantumZipper.isOpen_H.mem_nhds hzH)] with u hu
    exact (if_pos hu).symm
  · obtain ⟨y,hy,rfl⟩ := (show z ∈ D from hz).resolve_left hzH
    obtain ⟨δ,hδ,G,hGc,hGe⟩ := hext y hy
    have hEq := closedValue_eq_extension hGc hGe ⟨mem_ball_self hδ,by simp [Hbar]⟩
    rw [ContinuousWithinAt,hEq]
    refine (((hGc _ (mem_ball_self hδ)).continuousAt (ball_mem_nhds _ hδ)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (y : ℂ) hδ),self_mem_nhdsWithin] with u hu huD
    exact (closedValue_eq_extension hGc hGe ⟨hu,hD huD⟩).symm

/-- The resulting compact launch is valid and its flat wall is the real
boundary value of the half-plane embedding. -/
theorem reflected_launch_valid {N : Nest} (hN : N.valid) {F : ℂ → ℂ} {a : ℂ → ℝ}
    (hFd : DifferentiableOn ℂ F QuantumZipper.H)
    (hFi : InjOn F QuantumZipper.H) (hFm : MapsTo F QuantumZipper.H QuantumZipper.H)
    (hL : Lift QuantumZipper.H F a)
    {l r : ℝ} (hbase : N.outer.flat ⊆ Ioo l r)
    (hext : ∀ x ∈ Ioo l r, ∃ δ > 0, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball (x : ℂ) δ) ∧ EqOn G F (ball (x : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (G z).im = 0) ∧
      MapsTo G (ball (x : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H ∧
      InjOn G (ball (x : ℂ) δ ∩ QuantumZipper.H))
    (hF0 : Tendsto F (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 0))
    {w : Word} (hw : w.ready) :
    let L : Launch := ⟨w,atInfinity (closedValue F),a⟩
    L.valid N ∧ EqOn (localCoord L.embed) F QuantumZipper.H ∧
      (∀ x ∈ N.outer.flat, L.wall x = realValue F x) ∧
      (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
        Tendsto (fun u => pt (F u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) := by
  let L : Launch := ⟨w,atInfinity (closedValue F),a⟩
  let K := closure (onSphere N.outer.inside)
  let D := QuantumZipper.H ∪ Complex.ofReal '' Ioo l r
  have hC := hN.2.2.1
  have hKhalf : K ⊆ closure half := closure_mono (by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,inside_le_hWin hC hz,rfl⟩)
  have hvD : MapsTo value K D := by
    intro z hz
    have hfinite : z ≠ pole := fun he => hC.2.2.2.2.2.2.2 (he ▸ hz)
    have hpt := N4_5.pt_value' hfinite
    have hbar := IGBlueprint.Lib.N1_1.mem_closure_half (show pt (value z) ∈ closure half by rw [hpt]; exact hKhalf hz)
    rcases (show 0 ≤ (value z).im from hbar).eq_or_lt with he | he
    · have heq : value z = ((value z).re : ℂ) := Complex.ext rfl (by simp [he.symm])
      have hreal : realPt (value z).re ∈ K := by rw [show realPt (value z).re = z from (congrArg pt heq.symm).trans hpt]; exact hz
      exact Or.inr ⟨_,hbase (cap_real_mem_flat hC hreal),heq.symm⟩
    · exact Or.inl he
  have hFbar : ContinuousOn (closedValue F) D := continuousOn_closedValue hFd.continuousOn fun x hx => by
    obtain ⟨δ,hδ,G,hGd,hGe,-⟩ := hext x hx
    exact ⟨δ,hδ,G,hGd.continuousOn,hGe⟩
  have hreal (x : ℝ) (hx : x ∈ Ioo l r) : closedValue F x = (realValue F x : ℂ) := by
    obtain ⟨δ,hδ,G,hGd,hGe,hGr,-⟩ := hext x hx
    have he := closedValue_eq_extension hGd.continuousOn hGe ⟨mem_ball_self hδ,by simp [Hbar]⟩
    have hre := (realValue_eq hGd.continuousOn hGe (mem_ball_self hδ : (x : ℂ) ∈ ball (x : ℂ) δ)).2
    rw [he,hre]
    exact Complex.ext rfl (by simp [hGr _ (mem_ball_self hδ) (by simp)])
  have hmono := (forward_real_mono hext).2
  have hvC : ContinuousOn value K := fun z hz => (N4_5.continuousAt_value (fun he => hC.2.2.2.2.2.2.2 (he ▸ hz))).continuousWithinAt
  have hEmbed : EqOn L.embed (pt ∘ closedValue F ∘ value) K := by
    intro z hz
    have hpt := N4_5.pt_value' (fun he => hC.2.2.2.2.2.2.2 (he ▸ hz))
    rw [← hpt]
    rfl
  have hEc : ContinuousOn L.embed K :=
    (OnePoint.continuous_coe.continuousOn.comp (hFbar.comp hvC hvD) (mapsTo_univ _ _)).congr hEmbed
  have hinj : InjOn (closedValue F) D := by
    intro z hz u hu he
    rcases hz with hz | ⟨x,hx,rfl⟩ <;> rcases hu with hu | ⟨y,hy,rfl⟩
    · exact hFi hz hu (by simpa [closedValue,hz,hu] using he)
    · rw [closedValue,if_pos hz,hreal y hy] at he
      have h := hFm hz
      change 0 < (F z).im at h
      rw [he,ofReal_im] at h
      exact (lt_irrefl _ h).elim
    · rw [hreal x hx,show closedValue F u = F u from if_pos hu] at he
      have h := hFm hu
      change 0 < (F u).im at h
      rw [← he,ofReal_im] at h
      exact (lt_irrefl _ h).elim
    · rw [hreal x hx,hreal y hy] at he
      exact congrArg ofReal (hmono.injOn hx hy (Complex.ofReal_injective he))
  have hEi : InjOn L.embed K := by
    intro z hz u hu he
    have hh := hinj (hvD hz) (hvD hu) (OnePoint.coe_injective (show pt (closedValue F (value z)) = pt (closedValue F (value u)) by
      have hh := hEmbed hz
      have hh' := hEmbed hu
      change L.embed z = pt (closedValue F (value z)) at hh
      change L.embed u = pt (closedValue F (value u)) at hh'
      exact hh.symm.trans (he.trans hh')))
    have hz' := N4_5.pt_value' (fun he => hC.2.2.2.2.2.2.2 (he ▸ hz))
    have hu' := N4_5.pt_value' (fun he => hC.2.2.2.2.2.2.2 (he ▸ hu))
    exact hz'.symm.trans ((congrArg pt hh).trans hu')
  have hEq : EqOn (localCoord L.embed) F QuantumZipper.H := by
    intro z hz
    change closedValue F z = F z
    exact if_pos hz
  have hwall (x : ℝ) (hx : x ∈ N.outer.flat) : L.wall x = realValue F x := by
    change (closedValue F x).re = _
    rw [hreal x (hbase hx),ofReal_re]
  have hzero : L.embed (pt 0) = pt 0 := by
    haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := by
      exact IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot 0
    change pt (closedValue F 0) = pt 0
    rw [closedValue,if_neg (by change ¬ 0 < (0 : ℂ).im; simp),Tendsto.limUnder_eq hF0]
  have hs : points N.outer.inside ⊆ QuantumZipper.H := inside_le_hWin hC
  refine ⟨⟨hw,hzero,hEc,hEi,?_,?_,(hFd.mono hs).congr (hEq.mono hs),?_,?_,?_⟩,hEq,hwall,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨F z,hFm (hs hz),by change pt (F z) = pt (closedValue F z); rw [closedValue,if_pos (hs hz)]⟩
  · rintro ⟨z,hz,he⟩
    exact OnePoint.coe_ne_infty _ ((hEmbed hz).symm.trans he)
  · refine ⟨hL.1.mono hs,fun z hz => ?_⟩
    rw [(hEq.mono hs).deriv N.outer.inside.isOpen hz]
    exact hL.2 z (hs hz)
  · intro x hx y hy hxy
    rw [hwall x hx,hwall y hy]
    exact hmono (hbase hx) (hbase hy) hxy
  · intro x hx
    change pt (closedValue F x) = realPt (L.wall x)
    rw [hwall x hx,hreal x (hbase hx)]
    rfl
  · intro z hz
    have hfinite : z ≠ pole := fun he => hC.2.2.2.2.2.2.2 (he ▸ hz)
    have hpt := N4_5.pt_value' hfinite
    have hh := hvD hz
    rcases hh with hh | ⟨y,hy,he⟩
    · refine ⟨le_of_lt (show 0 < (value z).im from hh),?_⟩
      have h : Tendsto F (𝓝[QuantumZipper.H] (value z)) (𝓝 (F (value z))) :=
        ((hFd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hh)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      rw [hEmbed hz,Function.comp_apply,Function.comp_apply,closedValue,if_pos hh]
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp h
    · obtain ⟨δ,hδ,G,hGd,hGe,-⟩ := hext y hy
      rw [← he]
      refine ⟨by simp [Hbar],?_⟩
      have ht := (realValue_eq hGd.continuousOn hGe (mem_ball_self hδ : (y : ℂ) ∈ ball (y : ℂ) δ)).1
      have hval := closedValue_eq_extension hGd.continuousOn hGe ⟨mem_ball_self hδ,by simp [Hbar]⟩
      rw [hEmbed hz,Function.comp_apply,Function.comp_apply,← he,hval]
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp ht

end IGBlueprint.Lib.N4_6LaunchGeometry
