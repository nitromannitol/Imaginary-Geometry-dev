import IGBlueprint.Geometry
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N27_1_HalfFiber
import IGBlueprint.Lib.N27_4_MapArc

/-!
# Node 11.4: shields — a front inside the window is lifted from one chart to the other

Two cuts which agree on an open set `W`; a curve which the first chart maps into `W`, meeting the
second region, is the image of a curve under the second chart, and the first chart is injective along it.
-/

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F.Shield

namespace Piece

/-- A half-plane chart, read on the disc through the Cayley map, is a disc chart. -/
theorem ext_disc {F : SphereMap} {U : Set Sph} (hf : Extended F half U) :
    Extended (F ∘ HydroBdry.T.symm) disc U := by
  have hT : HydroBdry.T.symm '' disc = half := by
    rw [← HydroBdry.T_image_half]
    exact HydroBdry.T.toEquiv.symm_image_image half
  refine HydroBdry.extended_comp hf hT SphereRiemann.isRegion_disc ?_
  intro z hz
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by
    obtain ⟨z', hz', e⟩ := hz
    rw [← OnePoint.coe_injective e]
    exact hz'
  refine ⟨QuantumZipper.CA.cayleyInv z, N15_3Ret.T_symm_pt hzb, ?_⟩
  have hev : (value ∘ HydroBdry.T.symm ∘ pt) =ᶠ[𝓝 z] QuantumZipper.CA.cayleyInv := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzb] with y hy
    simp only [Function.comp_apply, N15_3Ret.T_symm_pt hy]
    rfl
  exact (QuantumZipper.CA.differentiableAt_cayleyInv
    (N15_3Ret.ne_one_of_mem_ball hzb)).congr_of_eventuallyEq hev

/-- A chart of a component of the complement of a closed set sends the boundary of the
half-plane into that closed set. -/
theorem bdry_mem {F U : Set Sph} (hF : IsClosed F) (hU : IsComp Fᶜ U) {f : SphereMap}
    (hf : Extended f half U) {v : Sph} (hv : v ∈ closure half) (hv' : v ∉ half) : f v ∈ F := by
  have h3 : HydroBdry.T v ∈ closure disc := by
    rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure]
    exact mem_image_of_mem _ hv
  obtain ⟨z, hz, h4⟩ := SphereRiemann.closure_disc_subset h3
  have hc : HydroBdry.T v ∈ unitCircle := by
    refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz)
      (not_lt.1 fun h5 => ?_)), h4⟩
    have h6 : HydroBdry.T v ∈ HydroBdry.T '' half := by
      rw [HydroBdry.T_image_half, ← h4]
      exact ⟨z, mem_ball_zero_iff.2 h5, rfl⟩
    obtain ⟨p', hp', h7⟩ := h6
    exact hv' (HydroBdry.T.injective h7 ▸ hp')
  have h8 := ArcNonconstancy.mapsTo_of_isComp hF hU (ext_disc hf) hc
  rwa [Function.comp_apply, Homeomorph.symm_apply_apply] at h8

/-- A chart of a component of the complement of a closed set `F` containing the lower half-plane
takes each value at most once on the closed half-plane, provided that the value, when it lies on
`F`, does not disconnect `F`. -/
theorem uniq {F U : Set Sph} (hF : IsClosed F) (hh : halfᶜ ⊆ F) (hU : IsComp Fᶜ U)
    {f : SphereMap} (hf : Extended f half U) {v w : Sph} (hv : v ∈ closure half)
    (hw : w ∈ closure half) (he : f v = f w) (hc : f v ∈ F → IsPreconnected (F \ {f v})) :
    v = w := by
  by_cases hp : f v ∈ F
  · have hne : (F \ {f v}).Nonempty := by
      by_cases h : f v = pole
      · exact ⟨pt (-1), hh (N15_3Acc.mem_compl_half (z := -1) |>.2 (by simp)),
          fun h' => OnePoint.coe_ne_infty (-1 : ℂ) ((mem_singleton_iff.1 h').trans h)⟩
      · exact ⟨pole, hh N15_3Acc.pole_mem_compl_half, fun h' => h (mem_singleton_iff.1 h').symm⟩
    exact N27_1.HalfFiber hF hU hf hp ⟨hne, hc hp⟩ v hv w hw rfl he.symm
  · have hv' : v ∈ half := by
      by_contra h
      exact hp (bdry_mem hF hU hf hv h)
    have hw' : w ∈ half := by
      by_contra h
      exact hp (he ▸ bdry_mem hF hU hf hw h)
    exact hf.1.2.2.1.injOn hv' hw' he

/-- Near each point of the closed half-plane there are small open sets whose part in the open
half-plane is connected. -/
theorem near_half {q : Sph} (hq : q ∈ closure half) {O : Set Sph} (hO : IsOpen O) (hqO : q ∈ O) :
    ∃ V, IsOpen V ∧ q ∈ V ∧ V ⊆ O ∧ IsPreconnected (V ∩ half) := by
  have h3 : HydroBdry.T q ∈ closure disc := by
    rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure]
    exact mem_image_of_mem _ hq
  obtain ⟨z, -, hz⟩ := SphereRiemann.closure_disc_subset h3
  have h1 : IsOpen (pt ⁻¹' (HydroBdry.T.symm ⁻¹' O)) :=
    (hO.preimage HydroBdry.T.symm.continuous).preimage OnePoint.continuous_coe
  have hzO : z ∈ pt ⁻¹' (HydroBdry.T.symm ⁻¹' O) := by
    show HydroBdry.T.symm (pt z) ∈ O
    rw [hz, Homeomorph.symm_apply_apply]
    exact hqO
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h1 z hzO
  refine ⟨HydroBdry.T ⁻¹' (pt '' Metric.ball z δ),
    (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).preimage HydroBdry.T.continuous, ?_, ?_, ?_⟩
  · show HydroBdry.T q ∈ pt '' Metric.ball z δ
    rw [← hz]
    exact ⟨z, Metric.mem_ball_self hδ, rfl⟩
  · rintro w ⟨v, hv, he⟩
    have h := hb hv
    simp only [mem_preimage] at h
    rwa [he, Homeomorph.symm_apply_apply] at h
  · have e1 : half = HydroBdry.T ⁻¹' disc := by
      rw [← HydroBdry.T_image_half, HydroBdry.T.preimage_image]
    have e2 : HydroBdry.T ⁻¹' (pt '' Metric.ball z δ) ∩ half =
        HydroBdry.T.symm '' (pt '' (Metric.ball z δ ∩ D)) := by
      rw [e1, ← preimage_inter, ← HydroBdry.T.image_symm,
        image_inter SphereRiemann.pt_injective]
      rfl
    rw [e2]
    exact ((((convex_ball z δ).inter (convex_ball 0 1)).isPreconnected).image _
      OnePoint.continuous_coe.continuousOn).image _ HydroBdry.T.symm.continuous.continuousOn

end Piece

theorem lift_through_window {C₁ C₂ U₁ U₂ W : Set Sph} (h1 : IsClosed C₁) (h2 : IsClosed C₂)
    (hh1 : halfᶜ ⊆ C₁) (hh2 : halfᶜ ⊆ C₂) (hU1 : IsComp C₁ᶜ U₁) (hU2 : IsComp C₂ᶜ U₂)
    (hW : IsOpen W) (hag : C₁ ∩ W = C₂ ∩ W)
    (hp1 : ∀ p ∈ C₁ ∩ W ∩ closure half, IsPreconnected (C₁ \ {p}))
    (hp2 : ∀ p ∈ C₂ ∩ W ∩ closure half, IsPreconnected (C₂ \ {p}))
    {f g : SphereMap} (hf : Extended f half U₁) (hg : Extended g half U₂)
    (h0 : g (pt 0) = f (pt 0)) {c : Curve} (hc : c.Simple) (hc0 : c.start = pt 0)
    (hch : c.trace ⊆ closure half) (hcW : f '' c.trace ⊆ W) (hmeet : ∃ u ∈ c.trace, f u ∈ U₂) :
    (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧ c'.map g = c.map f ∧
      f '' c.trace ⊆ g '' c'.trace) ∧
    ∀ u ∈ c.trace, ∀ v ∈ closure half, f v = f u → v = u := by
  have hK : IsCompact c.trace := isCompact_Icc.image (N17_2Window.continuous_run c)
  have hKc : IsPreconnected c.trace :=
    isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn
  have hL : IsCompact (closure half) := isClosed_closure.isCompact
  have hfc : ContinuousOn f (closure half) := hf.2
  have hgc : ContinuousOn g (closure half) := hg.2
  have hU1s : U₁ ⊆ C₁ᶜ := SphereTopology.isComp_subset hU1
  have hU2s : U₂ ⊆ C₂ᶜ := SphereTopology.isComp_subset hU2
  have hU1h : U₁ ⊆ half := fun y hy => by
    by_contra h
    exact hU1s hy (hh1 h)
  -- The values of `f` along the curve lie in the closed half-plane.
  have hfK : ∀ u ∈ c.trace, f u ∈ closure half := fun u hu =>
    closure_mono hU1h (by
      rw [← hf.1.2.2.1.image_eq]
      exact hfc.image_closure ⟨u, hch hu, rfl⟩)
  -- The first chart is injective along the curve: no point of the cut in the window separates it.
  have hA : ∀ u ∈ c.trace, ∀ v ∈ closure half, f v = f u → v = u := by
    intro u hu v hv he
    refine Piece.uniq h1 hh1 hU1 hf hv (hch hu) he fun hp => hp1 _ ⟨⟨hp, ?_⟩, ?_⟩
    · rw [he]; exact hcW ⟨u, hu, rfl⟩
    · rw [he]; exact hfK u hu
  -- Near each point of the curve the image of the half-plane lies in one component of `C₂ᶜ`.
  have hdich : ∀ x ∈ c.trace, ∃ V, IsOpen V ∧ x ∈ V ∧
      (f '' (V ∩ half) ⊆ U₂ ∨ Disjoint (f '' (V ∩ half)) U₂) := by
    intro x hx
    have hxW : W ∈ 𝓝 (f x) := hW.mem_nhds (hcW ⟨x, hx, rfl⟩)
    obtain ⟨O, hO, hxO, hOs⟩ :=
      mem_nhdsWithin.1 ((hfc x (hch hx)).preimage_mem_nhdsWithin hxW)
    obtain ⟨V, hV, hxV, hVO, hVc⟩ := Piece.near_half (hch hx) hO hxO
    refine ⟨V, hV, hxV, ?_⟩
    have hS : IsPreconnected (f '' (V ∩ half)) :=
      hVc.image _ (hfc.mono fun y hy => subset_closure hy.2)
    have hSs : f '' (V ∩ half) ⊆ C₂ᶜ := by
      rintro _ ⟨y, ⟨hyV, hyh⟩, rfl⟩ hy2
      have hyW : f y ∈ W := hOs ⟨hVO hyV, subset_closure hyh⟩
      have h9 : f y ∈ C₁ ∩ W := by rw [hag]; exact ⟨hy2, hyW⟩
      exact hU1s (hf.1.2.2.1.mapsTo hyh) h9.1
    by_cases hm : (f '' (V ∩ half) ∩ U₂).Nonempty
    · left
      obtain ⟨z, -, rfl⟩ := hU2
      obtain ⟨y, hyS, hyU⟩ := hm
      rw [connectedComponentIn_eq hyU]
      exact hS.subset_connectedComponentIn hyS hSs
    · right
      exact Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hm)
  set Good : Set Sph := ⋃₀ {V | IsOpen V ∧ f '' (V ∩ half) ⊆ U₂} with hGood
  set Bad : Set Sph := ⋃₀ {V | IsOpen V ∧ Disjoint (f '' (V ∩ half)) U₂} with hBad
  have hGo : IsOpen Good := isOpen_sUnion fun V hV => hV.1
  have hBo : IsOpen Bad := isOpen_sUnion fun V hV => hV.1
  have hnot : ∀ x ∈ closure half, x ∈ Good → x ∈ Bad → False := by
    rintro x hx ⟨V₁, ⟨hV₁, hs₁⟩, hx₁⟩ ⟨V₂, ⟨hV₂, hs₂⟩, hx₂⟩
    obtain ⟨y, ⟨hy1, hy2⟩, hyh⟩ := mem_closure_iff.1 hx (V₁ ∩ V₂) (hV₁.inter hV₂) ⟨hx₁, hx₂⟩
    exact Set.disjoint_left.1 hs₂ ⟨y, ⟨hy2, hyh⟩, rfl⟩ (hs₁ ⟨y, ⟨hy1, hyh⟩, rfl⟩)
  -- The point where the curve meets `U₂` is in the open half-plane, hence good.
  obtain ⟨u₀, hu₀, hfu₀⟩ := hmeet
  have hu₀h : u₀ ∈ half := by
    by_contra h
    have h5 := Piece.bdry_mem h1 hU1 hf (hch hu₀) h
    have h6 : f u₀ ∈ C₂ ∩ W := by rw [← hag]; exact ⟨h5, hcW ⟨u₀, hu₀, rfl⟩⟩
    exact hU2s hfu₀ h6.1
  have hcov : c.trace ⊆ Good ∪ Bad := fun x hx => by
    obtain ⟨V, hV, hxV, hcase⟩ := hdich x hx
    rcases hcase with h | h
    · exact Or.inl ⟨V, ⟨hV, h⟩, hxV⟩
    · exact Or.inr ⟨V, ⟨hV, h⟩, hxV⟩
  have hgood0 : u₀ ∈ Good := by
    rcases hcov hu₀ with h | ⟨V, ⟨-, hV⟩, hxV⟩
    · exact h
    · exact absurd hfu₀ (Set.disjoint_left.1 hV ⟨u₀, ⟨hxV, hu₀h⟩, rfl⟩)
  -- By connectedness of the trace every point of the curve is good.
  have hall : ∀ x ∈ c.trace, x ∈ Good := by
    intro x hx
    rcases hcov hx with h | h
    · exact h
    · exfalso
      obtain ⟨y, hy, hyG, hyB⟩ := hKc Good Bad hGo hBo hcov ⟨u₀, hu₀, hgood0⟩ ⟨x, hx, h⟩
      exact hnot y (hch hy) hyG hyB
  have hcl : ∀ x ∈ c.trace, f x ∈ closure U₂ := by
    intro x hx
    obtain ⟨V, ⟨hV, hs⟩, hxV⟩ := hall x hx
    have h7 : x ∈ closure (V ∩ half) := hV.inter_closure ⟨hxV, hch hx⟩
    exact closure_mono hs
      (((hfc x (hch hx)).mono fun y hy => subset_closure hy.2).mem_closure_image h7)
  -- Each value of `f` along the curve is taken by `g` on the closed half-plane, exactly once.
  have hex : ∀ x ∈ c.trace, ∃ v ∈ closure half, g v = f x := by
    intro x hx
    have h8 : closure U₂ ⊆ g '' closure half := by
      refine closure_minimal ?_ (hL.image_of_continuousOn hgc).isClosed
      rw [← hg.1.2.2.1.image_eq]
      exact image_mono subset_closure
    obtain ⟨v, hv, he⟩ := h8 (hcl x hx)
    exact ⟨v, hv, he⟩
  have huq : ∀ x ∈ c.trace, ∀ v ∈ closure half, ∀ w ∈ closure half,
      g v = f x → g w = f x → v = w := by
    intro x hx v hv w hw hvx hwx
    refine Piece.uniq h2 hh2 hU2 hg hv hw (hvx.trans hwx.symm) fun hp => hp2 _ ⟨⟨hp, ?_⟩, ?_⟩
    · rw [hvx]; exact hcW ⟨x, hx, rfl⟩
    · rw [hvx]; exact hfK x hx
  choose! ℓ hℓm hℓe using hex
  -- The lift is continuous along the trace: preimages of closed sets are closed.
  have hℓc : ContinuousOn ℓ c.trace := by
    rw [continuousOn_iff_isClosed]
    intro Z hZ
    refine ⟨c.trace ∩ f ⁻¹' (g '' (Z ∩ closure half)), ?_, ?_⟩
    · exact (hfc.mono hch).preimage_isClosed_of_isClosed hK.isClosed
        ((hL.inter_left hZ).image_of_continuousOn (hgc.mono inter_subset_right)).isClosed
    · ext x
      constructor
      · rintro ⟨hxZ, hx⟩
        exact ⟨⟨hx, ⟨ℓ x, ⟨hxZ, hℓm x hx⟩, hℓe x hx⟩⟩, hx⟩
      · rintro ⟨⟨hx, ⟨v, ⟨hvZ, hv⟩, hve⟩⟩, -⟩
        refine ⟨?_, hx⟩
        have h10 := huq x hx v hv (ℓ x) (hℓm x hx) hve (hℓe x hx)
        show ℓ x ∈ Z
        rw [← h10]
        exact hvZ
  have hℓi : InjOn ℓ c.trace := fun x hx y hy he => by
    have h11 : f x = f y := by rw [← hℓe x hx, ← hℓe y hy, he]
    exact hA y hy x (hch hx) h11
  have hs0 : pt 0 ∈ c.trace := by
    rw [← hc0]
    exact ⟨0, unitInterval.zero_mem, rfl⟩
  have hstart : ℓ (pt 0) = pt 0 :=
    huq (pt 0) hs0 _ (hℓm _ hs0) _ N17_2Chart.pt_zero_mem (hℓe _ hs0) h0
  obtain ⟨hsim, htr⟩ := N27_4.map_simple_trace hK subset_rfl hℓc hℓi hc
  refine ⟨⟨c.map ℓ, hsim, ?_, ?_, ?_, ?_⟩, hA⟩
  · rw [N27_4.start_map_eq hK subset_rfl hℓc, hc0, hstart]
  · rw [htr]
    rintro _ ⟨x, hx, rfl⟩
    exact hℓm x hx
  · rw [N17_2Chart.map_map hK hL subset_rfl hℓc (fun x hx => hℓm x hx) hgc]
    exact N17_2Chart.map_congr subset_rfl fun x hx => hℓe x hx
  · rw [htr]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ℓ x, ⟨x, hx, rfl⟩, hℓe x hx⟩

end Lib.N11_4F.Shield
end IGBlueprint
#print axioms IGBlueprint.Lib.N11_4F.Shield.lift_through_window
