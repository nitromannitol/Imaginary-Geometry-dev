import IGBlueprint.Lib.N11_4ArwDefs

/-!
# Node 11.4, the arrival: the region of a chord and its tip, from the clauses of `ChdA`

Copies of `isComp_arrCut`, `arrChord_localAt_launch` and what they need (`S2_N11_4ArrivalDesign`); the proofs use only these clauses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

theorem chd_isComp_base {J : Junction} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : ChdA J x r N₀ B₀) : IsComp (arrBase x)ᶜ x.d.region := by
  have e : (arrBase x)ᶜ = half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    rw [arrBase, compl_union, compl_compl, Set.sdiff_eq]
  rw [e]
  exact ok.region

theorem chd_isComp {J : Junction} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : ChdA J x r N₀ B₀) : IsComp (arrCut J .redraw x)ᶜ (x.zoomed J .redraw).region := by
  set h := arrShift J .redraw x with hh
  obtain ⟨z, hz, e⟩ := chd_isComp_base ok
  have hcompl : h '' (arrBase x)ᶜ = (arrCut J .redraw x)ᶜ := image_compl_eq h.bijective
  refine ⟨h z, hcompl ▸ mem_image_of_mem h hz, ?_⟩
  have hreg : (x.zoomed J .redraw).region = h '' x.d.region := by
    show (h ∘ x.d.f) '' half = h '' (x.d.f '' half)
    rw [image_comp]
  rw [hreg, e, h.image_connectedComponentIn hz, hcompl]

theorem chd_continuousOn {J : Junction} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (ok : ChdA J x r N₀ B₀) : ContinuousOn x.d.f (closure half) := by
  have h1 := (arrShift J .redraw x).symm.continuous.comp_continuousOn ok.good.2.1.2
  refine h1.congr fun z _ => ?_
  exact ((arrShift J .redraw x).symm_apply_apply (x.d.f z)).symm

theorem chd_goal_mem {J : Junction} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : ChdA J x r N₀ B₀) :
    x.d.f pole = J.e.turn (pt 0) ∧ ∀ t, x.d.f pole ∈ (x.c t).trace := by
  have ha0 : 0 < Real.exp (-(J.e.sign * x.height J .redraw)) := Real.exp_pos _
  have hfix : arrShift J .redraw x (J.e.turn (pt 0)) = J.e.turn (pt 0) := by
    rcases turn_zero J.e with e | e <;> rw [e]
    · exact dilationHomeo_zero ha0.ne'
    · exact dilationHomeo_pole ha0.ne'
  refine ⟨(arrShift J .redraw x).injective (by rw [hfix]; exact ok.goal), fun t => ?_⟩
  set s := arriveSide J.e t with hs
  have hsub : s.physicalRay ⊆ closure half := by
    rintro _ ⟨y, -, rfl⟩
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt ?_)
    change (y : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im]
    show (0 : ℝ) ≤ (y : ℂ).im
    rw [ofReal_im]
  have h3 : x.d.f pole ∈ closure (x.d.f '' s.physicalRay) :=
    ((chd_continuousOn ok pole pole_mem_closure_half).mono hsub).mem_closure_image
      (pole_mem_closure_physicalRay s)
  have h4 := closure_minimal (ok.banks s) ((isClosed_trace _).union (isClosed_trace _)) h3
  rw [hs, arriveSide_arriveSide] at h4
  exact h4.resolve_right ok.far_off

theorem chd_localAt {J : Junction} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : ChdA J x r N₀ B₀) {v : Sph} (hv : v ∈ closure half) (hmem : x.d.f v ∈ arrBase x)
    (hp : IsPreconnected (arrBase x \ {x.d.f v})) :
    LocalAt (x.zoomed J .redraw).region ((x.zoomed J .redraw).f v) := by
  set h := arrShift J .redraw x with hh
  have hE : Extended (x.zoomed J .redraw).f half (x.zoomed J .redraw).region := ok.good.2.1
  have hF' : IsClosed (arrCut J .redraw x) := h.isClosedMap _ (isClosed_arrBase x)
  have hFp' : IsPreconnected (arrCut J .redraw x \ {h (x.d.f v)}) := by
    have : arrCut J .redraw x \ {h (x.d.f v)} = h '' (arrBase x \ {x.d.f v}) := by
      rw [image_sdiff h.injective, image_singleton]
      rfl
    rw [this]
    exact hp.image _ h.continuous.continuousOn
  have hpF : h (x.d.f v) ∈ arrCut J .redraw x := mem_image_of_mem h hmem
  refine localAt_of_unique hE hv fun u hu e => ?_
  exact preimage_unique hF' (chd_isComp ok) hE hpF hFp' hu hv e rfl

theorem chd_localAt_launch {J : Junction} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (ok : ChdA J x r N₀ B₀) :
    LocalAt (x.zoomed J .redraw).region (x.zoomed J .redraw).launch := by
  have htip : x.d.f (pt 0) = x.P.finish := ok.tip
  have hfin : x.P.finish ∈ x.P.trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  have hcl : x.P.finish ∈ closure half := by
    rw [← htip]
    exact closure_mono ok.good.2.1.1.2.2.1.mapsTo.image_subset
        ((ok.good.2.1.2 (pt 0) zero_mem_closure_half).mono subset_closure
          |>.mem_closure_image zero_mem_closure_half) |> fun h => by
      have h' : (arrShift J .redraw x) (x.d.f (pt 0)) ∈ closure half := by
        have hsub : (x.zoomed J .redraw).f '' half ⊆ half := by
          rintro _ ⟨z, hz, rfl⟩
          have hz' : x.d.f z ∈ (arrBase x)ᶜ := by
            obtain ⟨w, -, e⟩ := chd_isComp_base ok
            refine connectedComponentIn_subset (arrBase x)ᶜ w ?_
            rw [← e]
            refine (arrShift J .redraw x).injective.mem_set_image.1 ?_
            have hm := ok.good.2.1.1.2.2.1.mapsTo hz
            have hreg : (x.zoomed J .redraw).region = arrShift J .redraw x '' x.d.region := by
              show (arrShift J .redraw x ∘ x.d.f) '' half = arrShift J .redraw x '' (x.d.f '' half)
              rw [image_comp]
            rw [← hreg]
            exact mem_image_of_mem _ hz
          have hzh : x.d.f z ∈ half := by
            by_contra hc
            exact hz' (Or.inl hc)
          exact (dilationHomeo_mem_half (Real.exp_pos _) _).2 hzh
        exact closure_mono hsub ((ok.good.2.1.2 (pt 0) zero_mem_closure_half).mono subset_closure
          |>.mem_closure_image zero_mem_closure_half)
      have hpre : (arrShift J .redraw x) ⁻¹' closure half = closure half := by
        rw [Homeomorph.preimage_closure]
        congr 1
        ext z
        exact dilationHomeo_mem_half (Real.exp_pos _) z
      exact hpre ▸ h'
  have hplow : x.P.finish ∉ pt '' {z : ℂ | z.im < 0} := by
    rintro ⟨w, hw, e⟩
    rw [← e] at hcl
    have hsub : closure half ⊆ (pt '' {z : ℂ | z.im < 0})ᶜ := by
      refine closure_minimal ?_ (OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_lt continuous_im continuous_const)).isClosed_compl
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e'⟩
      rw [OnePoint.coe_injective e'] at hb
      exact lt_asymm (show a.im < 0 from hb) ha
    exact hsub hcl (mem_image_of_mem pt hw)
  have hFp : IsPreconnected (arrBase x \ {x.P.finish}) := by
    have := finite_side
    have e : arrBase x = halfᶜ ∪ ⋃ i : Option Side,
        i.elim x.P.trace fun t => (x.c t).trace := by
      simp only [arrBase, iUnion_option, Option.elim]
      rw [union_comm x.P.trace]
    rw [e]
    refine punctured_preconnected hplow _ fun i => ?_
    rcases i with _ | t
    · exact reach_simple ok.path_simple (Or.inr ⟨rfl, ok.path_base⟩)
    · intro y hy hne
      refine ⟨(x.c t).trace, fun z hz => ⟨hz, fun e => ok.tip_off t (mem_singleton_iff.1 e ▸ hz)⟩,
        (isConnected_Icc zero_le_one).isPreconnected.image _ (N1_2.continuousOn_run _), hy,
        x.d.f pole, (chd_goal_mem ok).2 t, ?_⟩
      rw [(chd_goal_mem ok).1]
      rcases turn_zero J.e with e | e <;> rw [e]
      · rintro ⟨w, hw, e'⟩
        obtain rfl := OnePoint.coe_injective e'
        exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
      · rintro ⟨w, -, e'⟩
        exact OnePoint.coe_ne_infty w e'
  exact chd_localAt ok zero_mem_closure_half (htip ▸ Or.inr (Or.inr hfin)) (htip ▸ hFp)

end Lib.N11_4Arw
end IGBlueprint
