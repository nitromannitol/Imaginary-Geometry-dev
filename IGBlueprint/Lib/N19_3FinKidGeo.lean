import IGBlueprint.Lib.N19_3FinDefs
import IGBlueprint.Lib.N15_8FinStrip

/-!
# Node 19.3: the single gap of the arc and its reflection

`gap_ends_one`: an arc which avoids the ray has one gap, from `∞` to `0`. `piece_all`: the piece of the past in it is the
whole past. `refl_strip`: the reflected chart. `gap_mirror`: the reflected gap is the domain of the reflected arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.N19_1Rep
open IGBlueprint.Lib.N17_1Fin (land_of gap_half)
open IGBlueprint.Lib.N17_3Fin (gap_ends pos pos_pole pos_real smH chart_spec)

attribute [-instance] curveTopology

variable {A p q : Curve} {C : Chamber} {f : SphereMap} {U : Region} {x y : Sph}

/-- **The ends of the gap of an arc which avoids the ray.** -/
theorem gap_ends_one (hl : landed A) (hpos : ∀ y > 0, realPt y ∉ A.trace) (hC : C ∈ gaps A) :
    C.enter = pole ∧ C.leave = pt 0 := by
  obtain ⟨y, hy, hf, hL⟩ := land_of hl
  obtain ⟨h1, h2, h3⟩ := gap_ends hC
  have hend : ∀ z ∈ (escaping A).trace, z ∈ (alongRay .right).trace → z = pt 0 ∨ z = pole := by
    intro z hz hr
    obtain ⟨t, rfl⟩ := ray_emb hr
    by_cases ht : t = ⊤
    · right; unfold emb; rw [ite_eq_left ht]
    · left
      have e : emb t = realPt t.toReal := by unfold emb; rw [ite_eq_right ht]
      rw [e] at hz ⊢
      rw [esc_trace hL] at hz
      rcases hz with hz | hz | ⟨r, hr, he⟩
      · rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | h0
        · rw [← h0]; rfl
        · exact absurd hz (hpos _ h0)
      · exact absurd hz (OnePoint.coe_ne_infty _)
      · have := N9_8.realPt_injective he
        have hr : r ≤ y := hr
        have := ENNReal.toReal_nonneg (a := t)
        linarith
  have p0 : pos (pt 0) = -(1 / 2) := by
    rw [show pt 0 = realPt 0 from rfl, pos_real]; norm_num
  rcases hend _ hC.2.2.1.1 h2 with e | e <;> rcases hend _ hC.2.2.1.2.1 h1 with e' | e'
  · rw [e, e'] at h3; exact (lt_irrefl _ h3).elim
  · exact ⟨e', e⟩
  · rw [e, e', p0, pos_pole] at h3; exfalso; norm_num at h3
  · rw [e, e'] at h3; exact (lt_irrefl _ h3).elim

/-- **The piece in the only gap is the whole path.** -/
theorem piece_all (g : Geo A p) (hC : gaps A = {C}) : C.piece p = p := by
  have ht := g.order.2.2.2.2.2.2.2.1.2.2
  have hu : p.firstTime {C.enter} ∈ unitInterval := N15_4Fin.ft_mem _ _
  have hv : p.firstTime {C.leave} ∈ unitInterval := N15_4Fin.ft_mem _ _
  have hin : ∀ D ∈ {D : Chamber | D.gap (escaping A) (alongRay .right)}, D = C := fun D hD => by
    have : D ∈ gaps A := hD
    rw [hC] at this; exact this
  have e0 : p.firstTime {C.enter} = 0 := by
    by_contra h
    obtain ⟨D, hD, z, hz, hz'⟩ := ht 0 _ le_rfl (lt_of_le_of_ne hu.1 (Ne.symm h)) hu.2
    rw [hin D hD] at hz'
    have h1 : p.firstTime {C.enter} < z := hz'.1
    linarith [hz.2]
  have e1 : p.firstTime {C.leave} = 1 := by
    by_contra h
    obtain ⟨D, hD, z, hz, hz'⟩ := ht _ 1 hv.1 (lt_of_le_of_ne hv.2 h) le_rfl
    rw [hin D hD] at hz'
    have h1 : z < p.firstTime {C.leave} := hz'.2
    linarith [hz.1]
  show p.part (p.firstTime {C.enter}) (p.firstTime {C.leave}) = p
  rw [e0, e1, StrongMarkov.part_zero_one']

/-- **The reflected chart.** -/
theorem refl_strip (h : StripChart f U x y) (hU : U ⊆ half) :
    StripChart (refl f) (stripMirror '' U) (stripMirror y) (stripMirror x) := by
  have h1 := up_strip (DefectA03.stripChart_exchange h) hU
  have hU1 : up '' U ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact up_half (hU hz)
  have h2 := N17_2Comp.stripChart_comp not_pole_half
    (DefectA03.stripChart_exchange N17_2Close.stripChart_id) h1 hU1
  have hU2 : (id ∘ exchange) '' (up '' U) ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact N17_2Raw.mapsTo_exchange_half (hU1 hz)
  have h3 := strip_mirror h2 fun h => not_pole_half (hU2 h)
  have hU3 : mirror '' ((id ∘ exchange) '' (up '' U)) ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact (N5_4.mirror_mem_half_iff z).2 (hU2 hz)
  have h4 := N17_2Comp.stripChart_comp not_pole_half strip_down h3 hU3
  have e : down '' (mirror '' ((id ∘ exchange) '' (up '' U))) = stripMirror '' U := by
    simp only [image_image]
    exact image_congr fun z _ => (congrFun sm_eq z).symm
  have e2 : down ∘ (mirror ∘ ((id ∘ exchange) ∘ (up ∘ (f ∘ exchange))) ∘ mirror) = refl f := by
    funext z
    show down (mirror (exchange (up (f (exchange (mirror z)))))) = stripMirror (f (antiExchange z))
    rw [N17_3Fin.anti_comm, sm_eq]; rfl
  rw [e, e2] at h4
  have e3 : ∀ z, down (mirror ((id ∘ exchange) (up z))) = stripMirror z := fun z => (congrFun sm_eq z).symm
  rw [e3, e3] at h4
  exact h4

theorem sm_mem {z : Sph} : stripMirror z ∈ half ↔ z ∈ half :=
  ⟨fun h => by rw [← sm_invol z]; exact sm_half h, sm_half⟩

/-- **The reflected gap is the domain of the reflected arc.** -/
theorem gap_mirror (hl : landed A) (hl' : landed (A.map stripMirror)) (hC : C ∈ gaps A) (he : C.enter = pole) :
    stripMirror '' C.U = dom (A.map stripMirror) := by
  have hi : ∀ T : Set Sph, stripMirror '' T = smH '' T := fun _ => rfl
  have ht : (A.map stripMirror).trace = smH '' A.trace := N6_3Fin.map_trace_of sm_cont _
  have hh : smH '' half = half := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact sm_half hw
    · intro hz; exact ⟨stripMirror z, sm_half hz, sm_invol z⟩
  have hc : IsComp (half \ (A.map stripMirror).trace) (stripMirror '' C.U) := by
    obtain ⟨z, hz, hU⟩ := gap_comp hl hC
    have e : smH '' (half \ A.trace) = half \ (A.map stripMirror).trace := by
      rw [image_sdiff smH.injective, hh, ht]
    refine ⟨smH z, e ▸ mem_image_of_mem _ hz, ?_⟩
    rw [hi, hU, smH.image_connectedComponentIn hz, e]
  obtain ⟨y, hy, hf, hL⟩ := land_of hl'
  have hoff : realPt (-1) ∉ (A.map stripMirror).trace := hL.not_mem_trace (by norm_num) (by linarith)
  have hcl : realPt (-1) ∈ closure (stripMirror '' C.U) := by
    have hs := chart_spec hC.1
    have h1 : pole ∈ closure C.U := by
      have h2 := hs.1.1.2.image_closure (mem_image_of_mem _ (N9_8.realPt_mem_closure_half 0))
      rw [hs.1.1.1.2.2.1.image_eq] at h2
      rw [← he, ← hs.1.2.1]; exact h2
    rw [← sm_pole]
    exact image_closure_subset_closure_image sm_cont (mem_image_of_mem _ h1)
  obtain ⟨N, hN, hm, hs⟩ := near_real hc hoff hcl
  obtain ⟨N', hN', hm', hs'⟩ := near_real (dom_comp hl') hoff (dom_mark hl')
  obtain ⟨z, hz, hzh⟩ := mem_closure_iff.1 (N9_8.realPt_mem_closure_half (-1)) _ (hN.inter hN') ⟨hm, hm'⟩
  exact comp_eq hc (dom_comp hl') ⟨z, hs ⟨hz.1, hzh⟩, hs' ⟨hz.2, hzh⟩⟩

end IGBlueprint.Lib.N19_3Fin
