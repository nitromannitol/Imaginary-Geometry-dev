import IGBlueprint.Lib.N4_6LaunchGeometry
import IGBlueprint.Lib.N4_6LaunchPrefix
import IGBlueprint.Lib.N4_6PostForward

/-! The common physical inverse needs only continuous extension on the
closed half-plane, including the opposite access to the incoming slit.
The resulting compact physical map composes exactly with each launch
and its ambient zipping map. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PhysicalClosed

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6LaunchGeometry
open IGBlueprint.Lib.N4_6LaunchPrefix IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_1
open QuantumZipper (Hbar fwdHull)

/-- A continuous extension on the closed half-ball recovers the upper
boundary limit at every point of its real diameter. -/
theorem closedValue_eq_half_extension {F G : ℂ → ℂ} {x r : ℝ}
    (hc : ContinuousOn G (ball (x : ℂ) r ∩ Hbar))
    (he : EqOn G F (ball (x : ℂ) r ∩ QuantumZipper.H))
    {z : ℂ} (hz : z ∈ ball (x : ℂ) r ∩ Hbar) : closedValue F z = G z := by
  by_cases hzH : z ∈ QuantumZipper.H
  · rw [closedValue,if_pos hzH,he ⟨hz.1,hzH⟩]
  · have hwithin : ∀ᶠ u in 𝓝[QuantumZipper.H] z, u ∈ ball (x : ℂ) r ∩ Hbar := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.1),self_mem_nhdsWithin] with u hu huH
      exact ⟨hu,le_of_lt (show 0 < u.im from huH)⟩
    have ht : Tendsto F (𝓝[QuantumZipper.H] z) (𝓝 (G z)) := by
      refine ((hc z hz).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hwithin))).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.1),self_mem_nhdsWithin] with u hu huH
      exact he ⟨hu,huH⟩
    haveI : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (show z ∈ closure QuantumZipper.H by rw [InteractingSLE.closure_H]; exact hz.2)
    rw [closedValue,if_neg hzH,Tendsto.limUnder_eq ht]

/-- A continuous half-plane inverse is continuous up to any real interval
covered by closed-half-ball extensions. -/
theorem continuousOn_partial_closed {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUH : U ⊆ QuantumZipper.H) (hF : ContinuousOn F U)
    {J : Set ℝ} (hext : ∀ x ∈ J, ∃ δ > 0, ∃ G : ℂ → ℂ,
      ContinuousOn G (ball (x : ℂ) δ ∩ Hbar) ∧ EqOn G F (ball (x : ℂ) δ ∩ QuantumZipper.H)) :
    ContinuousOn (closedValue F) (U ∪ Complex.ofReal '' J) := by
  let D := U ∪ Complex.ofReal '' J
  have hD : D ⊆ Hbar := by
    rintro z (hz | ⟨y,hy,rfl⟩)
    · exact le_of_lt (show 0 < z.im from hUH hz)
    · simp [Hbar]
  intro z hz
  change ContinuousWithinAt (closedValue F) D z
  by_cases hzU : z ∈ U
  · have hzH := hUH hzU
    rw [ContinuousWithinAt,closedValue,if_pos hzH]
    refine ((hF.continuousAt (hU.mem_nhds hzU)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (QuantumZipper.isOpen_H.mem_nhds hzH)] with u hu
    exact (if_pos hu).symm
  · obtain ⟨y,hy,rfl⟩ := (show z ∈ D from hz).resolve_left hzU
    obtain ⟨δ,hδ,G,hGc,hGe⟩ := hext y hy
    have hEq := closedValue_eq_half_extension hGc hGe ⟨mem_ball_self hδ,by simp [Hbar]⟩
    have hwithin : ∀ᶠ u in 𝓝[D] (y : ℂ), u ∈ ball (y : ℂ) δ ∩ Hbar := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hδ),self_mem_nhdsWithin] with u hu huD
      exact ⟨hu,hD huD⟩
    rw [ContinuousWithinAt,hEq]
    refine ((hGc _ ⟨mem_ball_self hδ,by simp [Hbar]⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hwithin))).congr' ?_
    exact hwithin.mono fun u hu => (closedValue_eq_half_extension hGc hGe hu).symm

/-- Specialization to the entire upper half-plane and one real interval. -/
theorem continuousOn_physical_closed {F : ℂ → ℂ} (hF : ContinuousOn F QuantumZipper.H)
    {l r : ℝ} (hext : ∀ x ∈ Ioo l r, ∃ δ > 0, ∃ G : ℂ → ℂ,
      ContinuousOn G (ball (x : ℂ) δ ∩ Hbar) ∧ EqOn G F (ball (x : ℂ) δ ∩ QuantumZipper.H)) :
    ContinuousOn (closedValue F) (QuantumZipper.H ∪ Complex.ofReal '' Ioo l r) :=
  continuousOn_partial_closed QuantumZipper.isOpen_H subset_rfl hF hext

/-- The common physical map is continuous on a compact receiving cap and
takes values in the original physical closed cap. -/
theorem physical_cap_map {C : Cap} {N : Nest} (hN : N.valid) {P : ℂ → ℂ}
    (hPc : ContinuousOn P QuantumZipper.H)
    (hPm : MapsTo P QuantumZipper.H (points C.inside))
    {l r : ℝ} (hbase : N.outer.flat ⊆ Ioo l r)
    (hext : ∀ x ∈ Ioo l r, ∃ δ > 0, ∃ G : ℂ → ℂ,
      ContinuousOn G (ball (x : ℂ) δ ∩ Hbar) ∧ EqOn G P (ball (x : ℂ) δ ∩ QuantumZipper.H)) :
    let K := closure (onSphere N.outer.inside)
    let P₀ := atInfinity (closedValue P)
    ContinuousOn P₀ K ∧ MapsTo P₀ K (closure (onSphere C.inside)) := by
  let K := closure (onSphere N.outer.inside)
  let P₀ := atInfinity (closedValue P)
  let D := QuantumZipper.H ∪ Complex.ofReal '' Ioo l r
  have hC := hN.2.2.1
  have hKhalf : K ⊆ closure half := closure_mono (by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,inside_le_hWin hC hz,rfl⟩)
  have hval : MapsTo value K D := by
    intro z hz
    have hfinite : z ≠ pole := fun he => hC.2.2.2.2.2.2.2 (he ▸ hz)
    have hpt := N4_5.pt_value' hfinite
    have hbar := IGBlueprint.Lib.N1_1.mem_closure_half (show pt (value z) ∈ closure half by rw [hpt]; exact hKhalf hz)
    rcases (show 0 ≤ (value z).im from hbar).eq_or_lt with he | he
    · have heq : value z = ((value z).re : ℂ) := Complex.ext rfl (by simp [he.symm])
      have hzreal : realPt (value z).re ∈ K := by rw [show realPt (value z).re = z from (congrArg pt heq.symm).trans hpt]; exact hz
      exact Or.inr ⟨_,hbase (cap_real_mem_flat hC hzreal),heq.symm⟩
    · exact Or.inl he
  have hvc : ContinuousOn value K := fun z hz => (N4_5.continuousAt_value (fun he => hC.2.2.2.2.2.2.2 (he ▸ hz))).continuousWithinAt
  have hF := continuousOn_physical_closed hPc hext
  have hEq : EqOn P₀ (pt ∘ closedValue P ∘ value) K := by
    intro z hz
    have hpt := N4_5.pt_value' (fun he => hC.2.2.2.2.2.2.2 (he ▸ hz))
    rw [← hpt]
    rfl
  refine ⟨(OnePoint.continuous_coe.continuousOn.comp (hF.comp hvc hval) (mapsTo_univ _ _)).congr hEq,?_⟩
  intro z hz
  have hzD := hval hz
  change P₀ z ∈ closure (onSphere C.inside)
  rw [hEq hz]
  change pt (closedValue P (value z)) ∈ closure (onSphere C.inside)
  rcases hzD with hzH | ⟨y,hy,he⟩
  · rw [closedValue,if_pos hzH]
    exact subset_closure ⟨_,hPm hzH,rfl⟩
  · rw [← he]
    obtain ⟨δ,hδ,G,hGc,hGe⟩ := hext y hy
    have hev : ∀ᶠ u in 𝓝[QuantumZipper.H] (y : ℂ), u ∈ ball (y : ℂ) δ ∩ Hbar := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hδ),self_mem_nhdsWithin] with u hu huH
      exact ⟨hu,le_of_lt (show 0 < u.im from huH)⟩
    have ht : Tendsto P (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (G y)) := by
      refine ((hGc _ ⟨mem_ball_self hδ,by simp [Hbar]⟩).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hev))).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hδ),self_mem_nhdsWithin] with u hu huH
      exact hGe ⟨hu,huH⟩
    have hlim := OnePoint.continuous_coe.continuousAt.tendsto.comp ht
    haveI : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
    rw [closedValue_eq_half_extension hGc hGe ⟨mem_ball_self hδ,by simp [Hbar]⟩]
    exact isClosed_closure.mem_of_tendsto hlim ((show ∀ᶠ u in 𝓝[QuantumZipper.H] (y : ℂ), u ∈ QuantumZipper.H from self_mem_nhdsWithin).mono fun u hu => subset_closure ⟨_,hPm hu,rfl⟩)

/-- Equality of the actual zipping and physical maps on the open receiving
domain extends to the entire compact launch closure. -/
theorem zip_launch_closed {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {N : Nest} (hN : N.valid) {L : Launch} (hL : L.valid N)
    {a : Stage} {t : ℝ≥0} (hW : Continuous a.W) (h0 : a.W 0 = 0) {P : ℂ → ℂ}
    (hPc : ContinuousOn (atInfinity (closedValue P)) (closure (onSphere N.outer.inside)))
    (hPm : MapsTo (atInfinity (closedValue P)) (closure (onSphere N.outer.inside)) (closure (onSphere C.inside)))
    (hPin : MapsTo P QuantumZipper.H (points C.inside))
    (hLive : MapsTo (localCoord A.f ∘ P) QuantumZipper.H (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    (hEq : EqOn (localCoord L.embed) (postForward A a t ∘ P) QuantumZipper.H)
    (hZc : ContinuousOn (a.zipChart t) (closure half))
    (hZ : ∀ z ∈ QuantumZipper.H, a.zipChart t (pt z) = pt (a.unzip t z)) :
    EqOn (a.zipChart t ∘ L.embed) (A.f ∘ atInfinity (closedValue P)) (closure (onSphere N.outer.inside)) := by
  let K := closure (onSphere N.outer.inside)
  let P₀ := atInfinity (closedValue P)
  have hc₁ : ContinuousOn (a.zipChart t ∘ L.embed) K :=
    hZc.comp hL.2.2.1 (embed_closed_half hL)
  have hc₂ : ContinuousOn (A.f ∘ P₀) K := hA.2.1.comp hPc hPm
  have he : EqOn (a.zipChart t ∘ L.embed) (A.f ∘ P₀) (onSphere N.outer.inside) := by
    rintro _ ⟨z,hz,rfl⟩
    have hzH : z ∈ QuantumZipper.H := inside_le_hWin hN.2.2.1 hz
    obtain ⟨hpt,hH⟩ := embed_pt hL hz
    have hzP := hPin hzH
    have hAp : A.f (pt (P z)) = pt (localCoord A.f (P z)) :=
      (N4_5.pt_value' (fun he => hA.2.2.2.2.1 ⟨_,subset_closure ⟨_,hzP,rfl⟩,he⟩)).symm
    change a.zipChart t (L.embed (pt z)) = A.f (pt (closedValue P z))
    rw [hpt,hZ _ hH,hEq hzH,Function.comp_apply,unzip_postForward hW h0 (hLive hzH),
      closedValue,if_pos hzH,hAp]
  intro z hz
  haveI : (𝓝[onSphere N.outer.inside] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have ht₁ := ((hc₁ z hz).mono subset_closure).tendsto
  have ht₂ := ((hc₂ z hz).mono subset_closure).tendsto
  exact tendsto_nhds_unique ht₁ (ht₂.congr' ((show ∀ᶠ u in 𝓝[onSphere N.outer.inside] z, u ∈ onSphere N.outer.inside from self_mem_nhdsWithin).mono fun u hu => (he hu).symm))

end IGBlueprint.Lib.N4_6PhysicalClosed
