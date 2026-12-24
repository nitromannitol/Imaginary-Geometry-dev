import IGBlueprint.Lib.N78_MypCrv
import IGBlueprint.Lib.N78_MypPrb
import IGBlueprint.Lib.N78_MypPic
import IGBlueprint.Lib.N27_1FinDsA
import IGBlueprint.Lib.N27_1FinRdB

/-!
# Node 78.1: `SameStep`

The head chart `f₁` and the chart `f` at the tip have the transition map `φ` (`f₁ ∘ φ = f`), an edge map on the interval of the real points where `f` is off the edge. The boundary values in the two
charts show that its inverse is a launch for the opening `w₁` in each nest whose outer cap lies in the image. Node 4.1 identifies the two curves nest by nest; countably many nests exhaust the image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myp

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxw
open IGBlueprint.Lib.N7_1N (fw)
open IGBlueprint.Lib.N78_Myp.Pic (Z)

attribute [-instance] IGBlueprint.curveTopology

/-- A chart of a part of the half plane, in the plane. -/
theorem chart_facts {f : SphereMap} {V : Set Sph} (hV : V ⊆ half) (e : Extended f half V) :
    DifferentiableOn ℂ (localCoord f) H ∧ InjOn (localCoord f) H ∧ MapsTo (localCoord f) H H ∧ ∀ u ∈ H, pt (localCoord f u) = f (pt u) := by
  have hp : pole ∉ V := fun h => pole_off (hV h)
  have c := N13_1Fin.cc_conformal hp (⟨e, rfl, rfl⟩ : ChordChart f V _ _)
  refine ⟨c.1, c.2.injOn, fun u hu => ?_, fun u hu => (N13_1Fin.cc_pt hp (⟨e, rfl, rfl⟩ : ChordChart f V _ _) hu).symm⟩
  obtain ⟨z, hz, e'⟩ := hV (c.2.mapsTo hu)
  rw [← OnePoint.coe_injective e']; exact hz

/-- **`SameStep`.** The rest of the line in the head chart and the flow line in the chart at the tip agree up to the edge. -/
theorem sameStep : SameStep := by
  obtain ⟨𝒩, hNc, hNv, hNe⟩ := exists_nests
  refine ⟨𝒩, hNc, hNv, ?_⟩
  intro q hq w w₁ v y zm zh k E f₁ f a₁ a g _ _ _ hlh hE hgo hok hyE hh hv hop hf0 hfp hcomp ha hrep hbv κ hκp hκ c hc hdec
  obtain ⟨D, V, P, hVr⟩ := pic_of hlh hE hgo hok hyE hh hf0 hfp hcomp
  obtain ⟨-, -, -, hw₁, hop₁, -, -, -, ha₁⟩ := hh
  obtain ⟨φ, b, T⟩ := P.exists_Tr
  have VT := T.toVal
  obtain ⟨d₁, i₁, m₁, p₁⟩ := chart_facts P.dh P.e₁
  obtain ⟨d, i, m, p⟩ := chart_facts P.vh P.e
  have hFφ : ∀ u ∈ H, localCoord f₁ (φ u) = localCoord f u := fun u hu => congrArg value (T.tr u hu)
  -- the turning of the transition
  set ω : ℂ → ℝ := fun u => a u - a₁ (φ u) with hω
  have hωc : ContinuousOn ω H := ha.1.sub (ha₁.1.comp VT.ed.diff.continuousOn VT.ed.maps)
  have hωa : ∀ u ∈ H, ArgOf (ω u) (deriv φ u) := fun u hu => by
    have h1 := N27_1Fin.argOf_div' (ha.2 u hu) (ha₁.2 _ (VT.ed.maps hu))
    have h2 : deriv (localCoord f) u = deriv (localCoord f₁) (φ u) * deriv φ u := by
      have b1 := (d₁.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (VT.ed.maps hu))).hasDerivAt
      have b2 := (VT.ed.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hu)).hasDerivAt
      refine ((b1.comp u b2).congr_of_eventuallyEq ?_).deriv
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hu] with z hz using (hFφ z hz).symm
    rwa [h2, mul_div_cancel_left₀ _ (ha₁.2 _ (VT.ed.maps hu)).1] at h1
  -- the boundary values
  have hm : ∀ t ∈ Z E f, Tendsto (fun u => v.mean q u + chi q * ω u - w₁.mean q (φ u)) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
    have h1 := VT.opn (Or.inr ⟨t, ht, rfl⟩ : (t : ℂ) ∈ Wh (Z E f)) one_pos
    rw [ext_real] at h1
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 := (hbv (b t) r hr fun z hz hzr => ?_).comp (VT.lim t ht)
    · refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [Function.comp_apply, hFφ u hu, hrep u hu]
      show _ = _ + chi q * (a u - a₁ (φ u)) - _
      ring
    · obtain ⟨u, ⟨-, hu⟩, rfl⟩ := h2 z (mem_ball_iff_norm.2 hzr) (show 0 < z.im from hz).le
      have hu' : u ∈ H := VT.im_pos hu hz
      rw [VT.up hu', hFφ u hu']
      obtain ⟨z', ⟨-, h5⟩, e⟩ := hVr (P.e.1.2.2.1.mapsTo ⟨u, hu', rfl⟩)
      rw [← p u hu'] at e
      rwa [← OnePoint.coe_injective e]
  have hcum : ∀ s, v.cum s 0 = w₁.cum s 0 := fun s => (hop s).trans (hop₁ s).symm
  obtain ⟨hω0, hht⟩ := VT.turn T.z T.b0 hq hv.1 hw₁.1 hcum hωc hωa hm
  have hht' := VT.turn_fw T.z T.b0 hq hv.1 hw₁.1 hcum hωc hωa hm
  -- the launches
  set α : ℂ → ℝ := fun u => -ω u with hα
  have hαc : ContinuousOn α H := hωc.neg
  have hB : ∀ N ∈ 𝒩, closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f) → (bl φ (Z E f) b (fw q v) α).valid N := fun N hN hcl =>
    bl_valid VT T.z T.b0 (hNv N hN) hcl (N11_1FinWord.ready_norm hq.1 hv) hαc fun u hu => N27_1Fin.argOf_inv' (hωa u hu)
  have hY : Measurable (inFrame q f a) := N27_1Fin.coord_meas (U := hWin) (A := hWin) (chi q) d i m ha.1
  have hseg : ∀ᵐ h ∂κ, ∀ N ∈ 𝒩, closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f) →
      (c h).through N.inner.edge.trace = (bl φ (Z E f) b (fw q v) α).segment N (graphPath q v (inFrame q f a h)) := by
    rw [ae_ball_iff hNc]
    intro N hN
    by_cases hcl : closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f)
    swap
    · exact Eventually.of_forall fun h hc => absurd hc hcl
    obtain ⟨G, hG, hGc⟩ := hdec N hN
    have hmt := bl_matches (α := α) VT T.z T.b0 (hNv N hN) hcl hq.1 hv.1 hw₁.1 (fun t ht => by simpa using (hω0 t ht).neg) hht hht'
    refine (nest_ae hq (hNv N hN) hv hw₁ rfl (hB N hN hcl) hmt hY hκ (fun h => ?_) hG hGc).mono fun h hh _ => hh
    exact bl_field VT (hNv N hN) hcl d i m ha d₁ i₁ m₁ ha₁ hαc hFφ (fun u _ => by show a u + -(a u - a₁ (φ u)) = _; ring) h
  -- the flow line starts at 0 in the closed half plane
  have hX : ∀ᵐ h ∂κ, (graphPath q v (inFrame q f a h)).start = pt 0 ∧ (graphPath q v (inFrame q f a h)).trace ⊆ closure half := by
    have hpath : AEMeasurable (fun g => (graphPath q v g, g)) (v.field q) ∧ (v.field q).map (fun g => (graphPath q v g, g)) = paired q v :=
      N14_1.pathOf_graphPath hq.1 hv.1 (N14_1.hasLawOn_id (v.field q))
    have h1 := N79_1PosSta.ae_chord hq hv
    rw [← hpath.2] at h1
    have h2 := ae_of_ae_map hpath.1 h1
    rw [← hκ] at h2
    exact ae_of_ae_map hY.aemeasurable h2
  filter_upwards [hc, hX, hseg] with h ⟨c1, c2⟩ ⟨x1, x2⟩ hs
  exact same_through T P c1 c2 x1 x2 hNv (hNe φ (Z E f) b VT.ed T.z T.b0 fun x hx => (VT.lim x hx).mono_right nhdsWithin_le_nhds) hB hs

end IGBlueprint.Lib.N78_Myp
