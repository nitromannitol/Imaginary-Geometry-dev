import IGBlueprint.Lib.N29_7FinScale

/-!
# Node 29.8, proper domains: a lens on another sheet

`shL l c` is the lens `l` translated by `-c` in the log plane. For a bounded lens it is valid
(`valid_shL`), and for a full number of turns it has the same projection to the plane.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-- The translation in compactified coordinates. -/
def shp (c : ℂ) (x : Sph) : Sph := pt (pk (unpack x - c))

/-- The lens translated by `-c`. -/
def shL (l : Lens) (c : ℂ) : Lens :=
  ⟨⟨(· + c) ⁻¹' points l.dom, l.dom.isOpen.preimage (continuous_id.add continuous_const)⟩,
    fun x => shp c (l.chart x), l.turn⟩

theorem shp_pk (c w : ℂ) : shp c (pt (pk w)) = pt (pk (w - c)) := by unfold shp; rw [unpack_pk]

variable {l : Lens} {c : ℂ}

theorem mem_shL {w : ℂ} : w ∈ points (shL l c).dom ↔ w + c ∈ points l.dom := Iff.rfl

theorem dom_shL (l : Lens) (c : ℂ) : points (shL l c).dom = (fun w => w - c) '' points l.dom := by
  ext w
  exact ⟨fun h => ⟨w + c, h, by simp⟩, by rintro ⟨v, hv, rfl⟩; show v - c + c ∈ points l.dom; simpa using hv⟩

theorem closure_shL (l : Lens) (c : ℂ) :
    closure (points (shL l c).dom) = (fun w => w - c) '' closure (points l.dom) := by
  rw [dom_shL]
  exact ((Homeomorph.subRight c).image_closure _).symm

theorem compact_shL (hK : IsCompact (closure (points l.dom))) :
    IsCompact (closure (points (shL l c).dom)) := by
  rw [closure_shL]; exact hK.image (by fun_prop)

theorem liftMap_shL (l : Lens) (c z : ℂ) : (shL l c).liftMap z = l.liftMap z - c := by
  show unpack (shp c (l.chart (pt z))) = _
  unfold shp; rw [unpack_pk]; rfl

theorem exp_shL (hc : cexp c = 1) (w : ℂ) : cexp (w - c) = cexp w := by
  rw [Complex.exp_sub, hc, div_one]

theorem project_shL (l : Lens) (hc : cexp c = 1) : (shL l c).project = l.project := by
  funext z
  show cexp ((shL l c).liftMap z) = cexp (l.liftMap z)
  rw [liftMap_shL, exp_shL hc]

theorem physical_shL (l : Lens) (hc : cexp c = 1) : (shL l c).physical = l.physical := by
  show cexp '' points (shL l c).dom = cexp '' points l.dom
  rw [dom_shL, image_image]
  exact image_congr fun w _ => exp_shL hc w

theorem scaled_shL (hc : cexp c = 1) : (shL l c).scaled ↔ l.scaled := by
  unfold Lens.scaled
  rw [project_shL l hc, physical_shL l hc]

theorem inj_shL (h : InjOn cexp (points l.dom)) :
    InjOn cexp (points (shL l c).dom) := by
  intro w hw v hv he
  have := h (mem_shL.1 hw) (mem_shL.1 hv) (by rw [Complex.exp_add, Complex.exp_add, he])
  exact add_right_cancel this

/-! ### The compactified lens -/

theorem closure_room (hK : IsCompact (closure (points l.dom))) :
    closure l.room = (fun w => pt (pk w)) '' closure (points l.dom) := by
  have hc : Continuous fun w : ℂ => pt (pk w) := OnePoint.continuous_coe.comp continuous_pk
  refine Subset.antisymm ?_ (image_closure_subset_closure_image hc)
  exact closure_minimal (image_mono subset_closure) (hK.image hc).isClosed

/-- Every value of the chart of a bounded lens is a point of the log plane. -/
theorem chart_eq (hv : l.valid) (hK : IsCompact (closure (points l.dom))) {x : Sph}
    (hx : x ∈ closure half) :
    unpack (l.chart x) ∈ closure (points l.dom) ∧ l.chart x = pt (pk (unpack (l.chart x))) := by
  have h1 := hv.2.2.2.1.mapsTo hx
  rw [closure_room hK] at h1
  obtain ⟨w, hw, he⟩ := h1
  have he' : l.chart x = pt (pk w) := he.symm
  rw [he', unpack_pk]; exact ⟨hw, rfl⟩

theorem shL_chart (l : Lens) (c : ℂ) (x : Sph) :
    (shL l c).chart x = pt (pk (unpack (l.chart x) - c)) := rfl

theorem isRegion_shL {S : Set ℂ} (h : IsRegion (pt '' S)) (hS : IsOpen S) (c : ℂ) :
    IsRegion (pt '' ((fun w => w - c) '' S)) := by
  have h1 : IsConnected S := ⟨image_nonempty.1 h.2.nonempty,
    (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h.2.isPreconnected⟩
  exact ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ ((Homeomorph.subRight c).isOpenMap _ hS),
    (h1.image _ (by fun_prop : Continuous fun w : ℂ => w - c).continuousOn).image _
      OnePoint.continuous_coe.continuousOn⟩

theorem valid_shL (hv : l.valid) (hK : IsCompact (closure (points l.dom))) (c : ℂ) :
    (shL l c).valid := by
  have hce := fun {x} (hx : x ∈ closure half) => chart_eq hv hK hx
  have hcr := closure_room (l := shL l c) (compact_shL hK)
  obtain ⟨⟨hH, hU, hbij, hcont, hdiff⟩, h2, h3, h4, h5⟩ := hv
  have hunp : ContinuousOn (fun x => unpack (l.chart x)) (closure half) := by
    have h6 : ContinuousOn (fun x => unpk (value (l.chart x))) (closure half) := by
      have h7 : ContinuousOn (fun x => value (l.chart x)) (closure half) := by
        intro x hx
        obtain ⟨-, he⟩ := hce hx
        have h8 : ContinuousAt value (l.chart x) := by
          rw [he]
          exact (OnePoint.continuousAt_coe.2 (by
            show ContinuousAt (fun w : ℂ => value (pt w)) _
            exact continuousAt_id))
        exact h8.comp_continuousWithinAt (h3 x hx)
      refine continuousOn_unpk.comp h7 fun x hx => ?_
      obtain ⟨-, he⟩ := hce hx
      show value (l.chart x) ∈ Diam
      rw [he]; exact pk_mem _
    refine h6.congr fun x hx => ?_
    obtain ⟨-, he⟩ := hce hx
    show unpack (l.chart x) = unpk (value (l.chart x))
    conv_rhs => rw [he]
    exact (unpk_pk _).symm
  have hfe : (pt ∘ unpack ∘ (shL l c).chart) = fun x => pt (unpack (l.chart x) - c) := by
    funext x
    show pt (unpack (pt (pk (unpack (l.chart x) - c)))) = _
    rw [unpack_pk]
  have hinj : ∀ {x y : Sph}, x ∈ closure half → y ∈ closure half →
      unpack (l.chart x) = unpack (l.chart y) → x = y := fun hx hy he =>
    h4.injOn hx hy (by rw [(hce hx).2, (hce hy).2, he])
  have hon : onSphere (shL l c).dom = pt '' ((fun w => w - c) '' points l.dom) := by
    unfold onSphere; rw [dom_shL]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfe, hon]
    refine ⟨hH, isRegion_shL hU l.dom.isOpen c, ⟨fun x hx => ?_, fun x hx y hy he => ?_, ?_⟩, ?_, ?_⟩
    · obtain ⟨w, hw, he⟩ := hbij.mapsTo hx
      have he' : w = unpack (l.chart x) := OnePoint.coe_injective he
      exact ⟨_, ⟨w, hw, rfl⟩, by rw [he']⟩
    · have := OnePoint.coe_injective he
      exact hinj (subset_closure hx) (subset_closure hy) (sub_left_injective this)
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨x, hx, he⟩ := hbij.surjOn ⟨w, hw, rfl⟩
      have he' : unpack (l.chart x) = w := OnePoint.coe_injective he
      exact ⟨x, hx, by show pt (unpack (l.chart x) - c) = _; rw [he']⟩
    · exact OnePoint.continuous_coe.comp_continuousOn
        ((hunp.mono subset_closure).sub continuousOn_const)
    · intro z hz _
      have h6 := hdiff z hz (OnePoint.coe_ne_infty _)
      have h7 : DifferentiableAt ℂ (fun z : ℂ => unpack (l.chart (pt z))) z := h6
      exact h7.sub_const c
  · intro x hx
    obtain ⟨w, hw, he⟩ := h2 hx
    refine ⟨w - c, ?_, ?_⟩
    · show w - c + c ∈ points l.dom; simpa using hw
    · show pt (pk (w - c)) = shp c (l.chart x)
      rw [← he]; exact (shp_pk c w).symm
  · exact OnePoint.continuous_coe.comp_continuousOn
      (continuous_pk.comp_continuousOn (hunp.sub continuousOn_const))
  · rw [hcr, closure_shL, image_image]
    refine ⟨fun x hx => ⟨_, (hce hx).1, rfl⟩, fun x hx y hy he => ?_, ?_⟩
    · have := pk_injective (OnePoint.coe_injective he)
      exact hinj hx hy (sub_left_injective this)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, hx, he⟩ := h4.surjOn (by rw [closure_room hK]; exact ⟨w, hw, rfl⟩)
      refine ⟨x, hx, ?_⟩
      show shp c (l.chart x) = _
      rw [he]; exact shp_pk c w
  · have e : (shL l c).liftMap = fun z => l.liftMap z - c := funext fun z => liftMap_shL l c z
    rw [e]
    refine ⟨h5.1, fun z hz w hw hzw => ?_⟩
    have h6 := h5.2 z hz w hw hzw
    rwa [sub_sub_sub_cancel_right]

/-! ### The inverse of the chart -/

theorem inverse_shL (hv : l.valid) (hK : IsCompact (closure (points l.dom))) (w : ℂ) :
    InverseOn (shL l c).chart (closure half) (pt (pk (w - c))) =
      InverseOn l.chart (closure half) (pt (pk w)) := by
  unfold InverseOn
  congr 1
  funext x
  refine propext (and_congr_right fun hx => ?_)
  obtain ⟨-, he⟩ := chart_eq hv hK hx
  rw [shL_chart]
  constructor
  · intro h
    rw [he, sub_left_injective (pk_injective (OnePoint.coe_injective h))]
  · intro h
    rw [h, unpack_pk]

end IGBlueprint.Lib.N29_8Prop
