import IGBlueprint.Lib.N11_4WlkLib
import IGBlueprint.Lib.S2_N11_4DepartureDesign
import IGBlueprint.Lib.S2_N11_4Access
import IGBlueprint.Lib.N11_4SideMatch

/-!
# Node 11.4, the departure of a walk: the region of the chord

Copies of `isComp_depCut`, `depFlank_banks`, `depChord_localAt_launch` for `Chd`; the last one reads the flanks from `FlankFacts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open Metric SupercriticalConformalCovariance

theorem comp_depCut {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : Chd J x r N₀ B₀) : IsComp (depCut J .redraw x)ᶜ (x.zoomed J .redraw).region := by
  set h := depShift J .redraw x with hh
  have e0 : (half \ ⋃ t, (x.c t).trace) = (halfᶜ ∪ ⋃ t, (x.c t).trace)ᶜ := by
    rw [compl_union, compl_compl, Set.sdiff_eq]
  obtain ⟨z, hz, e⟩ := e0 ▸ ok.region
  have hcompl : h '' (halfᶜ ∪ ⋃ t, (x.c t).trace)ᶜ = (depCut J .redraw x)ᶜ :=
    image_compl_eq h.bijective
  refine ⟨h z, hcompl ▸ mem_image_of_mem h hz, ?_⟩
  have hreg : (x.zoomed J .redraw).region = h '' x.d.region := by
    show (h ∘ x.d.f) '' half = h '' (x.d.f '' half)
    rw [image_comp]
  rw [hreg, e, h.image_connectedComponentIn hz, hcompl]

theorem flank_banks {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : Chd J x r N₀ B₀) (s : Side) (u : ℝ) (hu : u ∈ s.ray) :
    (x.zoomed J .redraw).f (realPt u) ∈ depFlank J .redraw x s := by
  show depShift J .redraw x (x.d.f (realPt u)) ∈ _
  exact mem_image_of_mem _ (ok.banks s (mem_image_of_mem _ (mem_image_of_mem _ hu)))

/-- The region of a walk is locally connected at its launch. -/
theorem local_launch {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (ok : Chd J x r N₀ B₀) {P : Set Sph} (hf : FlankFacts J P x) :
    LocalAt (x.zoomed J .redraw).region (x.zoomed J .redraw).launch := by
  set a : ℝ := Real.exp (-(J.e.sign * x.height J .redraw)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  set h := dilationHomeo ha0.ne' with hh
  have hzf : (x.zoomed J .redraw).f = h ∘ x.d.f := rfl
  have hE : Extended (x.zoomed J .redraw).f half (x.zoomed J .redraw).region := ok.good.2.1
  have hfc : ContinuousOn x.d.f (closure half) := by
    have h1 := h.symm.continuous.comp_continuousOn hE.2
    refine h1.congr fun z _ => ?_
    rw [Function.comp_apply, hzf, Function.comp_apply, h.symm_apply_apply]
  set p := x.d.f (pt 0) with hp
  have hfix : ∀ q : Sph, q = pt 0 ∨ q = pole → h q = q := by
    rintro q (rfl | rfl)
    · exact dilationHomeo_zero ha0.ne'
    · exact dilationHomeo_pole ha0.ne'
  have hpt : p = J.e.turn (pt 0) := by
    refine h.injective ?_
    rw [hfix _ (turn_zero J.e)]
    exact ok.launch
  have hp01 : p = pt 0 ∨ p = pole := hpt ▸ turn_zero J.e
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hph : p ∉ half := by
    rcases hp01 with e | e <;> rw [e]
    · rintro ⟨w, hw, e'⟩
      obtain rfl := OnePoint.coe_injective e'
      exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
    · rintro ⟨w, -, e'⟩
      exact OnePoint.coe_ne_infty w e'
  have hplow : p ∉ pt '' {z : ℂ | z.im < 0} := by
    rcases hp01 with e | e <;> rw [e]
    · rintro ⟨w, hw, e'⟩
      rw [mem_setOf_eq, OnePoint.coe_injective e', zero_im] at hw
      exact lt_irrefl _ hw
    · rintro ⟨w, -, e'⟩
      exact OnePoint.coe_ne_infty w e'
  set F : Set Sph := halfᶜ ∪ ⋃ t, (x.c t).trace with hF
  have htc : ∀ t, IsCompact (x.c t).trace := fun t =>
    isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)
  have hfinS : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have hFc : IsClosed F :=
    hhalf.isClosed_compl.union (isClosed_iUnion_of_finite fun t => (htc t).isClosed)
  have hUF : IsComp Fᶜ x.d.region := by
    have e : Fᶜ = half \ ⋃ t, (x.c t).trace := by
      rw [hF, compl_union, compl_compl, Set.sdiff_eq]
    rw [e]
    exact ok.region
  have hmem : ∀ t, p ∈ (x.c t).trace := by
    intro t
    set s := departSide J.e t with hs
    have hsub : s.physicalRay ⊆ closure half := by
      rintro _ ⟨y, -, rfl⟩
      refine image_closure_subset_closure_image OnePoint.continuous_coe
        (mem_image_of_mem pt ?_)
      change (y : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      show (0 : ℝ) ≤ (y : ℂ).im
      rw [ofReal_im]
    have h0 : pt 0 ∈ closure s.physicalRay := by
      have h1 : (0 : ℝ) ∈ closure s.ray := by
        have e : s.ray = Ioi 0 ∨ s.ray = Iio 0 := by
          cases s
          · right
            ext y
            simp [Side.ray, Side.sign]
          · left
            ext y
            simp [Side.ray, Side.sign]
        rcases e with e | e <;> rw [e]
        · rw [closure_Ioi]
          exact self_mem_Ici
        · rw [closure_Iio]
          exact self_mem_Iic
      have h2 : Continuous realPt := OnePoint.continuous_coe.comp continuous_ofReal
      exact image_closure_subset_closure_image h2 (mem_image_of_mem realPt h1)
    have h3 : p ∈ closure (x.d.f '' s.physicalRay) :=
      ((hfc (pt 0) zero_mem_closure_half).mono hsub).mem_closure_image h0
    have h4 := closure_minimal (ok.banks s) (htc _).isClosed h3
    rwa [hs, departSide_departSide] at h4
  have hreach : ∀ t, Reach p (x.c t).trace := by
    intro t
    by_cases h0 : J.e.wallValue (J.p.wall t) = 0
    · refine reach_near (hmem t) ?_
      have hn := near_mem_nhds J.e (x.height J .redraw - 20 * J.L)
      rw [← hpt] at hn
      filter_upwards [hn] with z hz hzc hzh
      rw [sub_eq_add_neg] at hz
      have h1 := (hf.wall t h0).1 ⟨mem_image_of_mem _ hzc, (zoom_mem_near J.e (x.height J .redraw) (-(20 * J.L)) z).2 hz⟩
      exact physicalRay_compl_half t h1 ((dilationHomeo_mem_half ha0 z).2 hzh)
    · obtain ⟨hst, hfin, -⟩ := ok.chord t h0
      refine reach_simple (hf.arc t h0).1 ?_
      rcases hp01 with e | e
      · refine Or.inl ⟨hst.trans e.symm, ?_⟩
        rw [hfin]
        rintro ⟨w, -, e'⟩
        exact OnePoint.coe_ne_infty w e'
      · refine Or.inr ⟨hfin.trans e.symm, ?_⟩
        rw [hst]
        rintro ⟨w, hw, e'⟩
        obtain rfl := OnePoint.coe_injective e'
        exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  have hFp : IsPreconnected (F \ {p}) := punctured_preconnected hplow _ hreach
  -- the same in the coordinates of the box
  have hhp : h '' halfᶜ = halfᶜ := by
    ext z
    rw [h.image_eq_preimage_symm, mem_preimage, mem_compl_iff, mem_compl_iff,
      ← dilationHomeo_mem_half ha0 (h.symm z)]
    exact not_congr (by rw [← hh, h.apply_symm_apply])
  have hF' : IsClosed (h '' F) := h.isClosedMap _ hFc
  have hU' : IsComp (h '' F)ᶜ (x.zoomed J .redraw).region := by
    obtain ⟨z, hz, e⟩ := hUF
    have hcompl : h '' Fᶜ = (h '' F)ᶜ := image_compl_eq h.bijective
    refine ⟨h z, hcompl ▸ mem_image_of_mem h hz, ?_⟩
    have hreg : (x.zoomed J .redraw).region = h '' x.d.region := by
      show (h ∘ x.d.f) '' half = h '' (x.d.f '' half)
      rw [image_comp]
    rw [hreg, e, h.image_connectedComponentIn hz, hcompl]
  have hFp' : IsPreconnected (h '' F \ {h p}) := by
    rw [← image_singleton, ← image_sdiff h.injective]
    exact hFp.image _ h.continuous.continuousOn
  have hpF : h p ∈ h '' F := mem_image_of_mem h (Or.inl hph)
  refine localAt_of_unique hE zero_mem_closure_half fun u hu e => ?_
  exact preimage_unique hF' hU' hE hpF hFp' hu zero_mem_closure_half e rfl

end Lib.N11_4Wlk
end IGBlueprint
