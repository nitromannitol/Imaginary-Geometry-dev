import IGBlueprint.Lib.N47_4FinOne

/-!
# Node 47.4: the start of the piece of the whole path

`Near.start_eq`: if the nearby cell draws the piece of the stopped path, then the piece of the whole path up to the image of the arc is the image of the curve that
the map of node 4.1 reads from the field of the first cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_3Nest (semiNest cdisk)

variable {K : ℝ} {w : Word} {u : ℂ} {y : BankPair} {t : Sph} {R Q : RoundCell} {T T' : Chamber} {r m : ℝ}

theorem trace_mapOn {c : Curve} {f : SphereMap} (hf : ContinuousOn f c.trace) : (c.map f).trace = f '' c.trace := N54_1Fin.trace_map_on hf

theorem exch_half : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange

theorem fx_cont {f : SphereMap} (hf : ContinuousOn f (closure half)) : ContinuousOn (f ∘ exchange) (closure half) :=
  hf.comp N17_2Rev.continuous_exchange.continuousOn exch_half

theorem fx_inj {f : SphereMap} (hf : InjOn f (closure half)) : InjOn (f ∘ exchange) (closure half) := fun a ha b hb e => by
  have h1 := congrArg exchange (hf (exch_half ha) (exch_half hb) e)
  rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at h1

/-- The two charts agree at the entry. -/
theorem Near.enter (N : Near K w u y t R T' Q r m) (hR : ContinuousOn R.f (closure half)) (hQ : ContinuousOn Q.f (closure half)) : R.f pole = Q.f pole := by
  set F := cocompact ℂ ⊓ 𝓟 (closure H) with eF
  have ha : Tendsto (fun n : ℕ => ((n : ℝ) : ℂ) * Complex.I) atTop F := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun n => clH.2 (by simp))⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_natCast_atTop_atTop.congr fun n => ?_
    simp
  have hne : F.NeBot := ha.neBot
  have hev : ∀ᶠ z in F, z ∈ Ann r := by
    have h1 : ∀ᶠ z in cocompact ℂ, r < ‖z‖ := tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop r)
    filter_upwards [h1.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)] with z hz hz' using ⟨hz', hz⟩
  have hp : Tendsto IGBlueprint.pt F (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [eF, ← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty.mono_left inf_le_left
    · filter_upwards [mem_inf_of_right (mem_principal_self (closure H))] with z hz using N47_2FinLaw.pt_cl hz
  have hφ : Tendsto (chg R.f Q.f) F F := tendsto_inf.2 ⟨N.tail.tr.far, tendsto_principal.2 (hev.mono fun z hz => N.tail.tr.cl hz)⟩
  have h1 := (hR pole N17_2Chart.pole_mem).tendsto.comp hp
  have h2 := (hQ pole N17_2Chart.pole_mem).tendsto.comp (hp.comp hφ)
  exact tendsto_nhds_unique (h1.congr' (hev.mono fun z hz => N.fac z hz)) h2

/-- The image of the arc. -/
def Arc (R : RoundCell) (ρ : ℝ) : Set Sph := (R.f ∘ exchange) '' arcS ρ

variable (N : Near K w u y t R T' Q r m)
include N

/-- The two charts along the launch. -/
theorem Near.along (he : R.f pole = Q.f pole) {ρ : ℝ} (h3 : 3 * ρ < m⁻¹) : ∀ x ∈ IGBlueprint.pt '' cdisk (3 * ρ), (Q.f ∘ exchange) ((mate K R Q).embed x) = (R.f ∘ exchange) x := by
  rintro _ ⟨z, hz, rfl⟩
  show Q.f (exchange (IGBlueprint.pt (Inv' (chg R.f Q.f) z))) = R.f (exchange (IGBlueprint.pt z))
  by_cases h0 : z = 0
  · rw [h0, inv_zero, N33_1Fin.exchange_zero, he]
  · have hzA : Jn z ∈ Ann r := N.mem_ann ⟨Jn_cl (clH.2 hz.1), N.big h0 (hz.2.trans_lt h3)⟩
    rw [inv_eq h0, N33_1Fin.exchange_pt h0, N33_1Fin.exchange_pt (Jn_ne (N.tail.tr.nz _ hzA))]
    have h1 := N.fac _ hzA
    show Q.f (IGBlueprint.pt (Jn (Jn _))) = R.f (IGBlueprint.pt (Jn z))
    rw [Jn_Jn, h1]

/-- **The start of the piece of the whole path.** -/
theorem Near.start_eq (hR : Crt R u) (hQ : Crt Q u) (hw : (Q.b.innerWord K).ready) {ρ : ℝ} (hρ : 0 < ρ) (h3 : 3 * ρ < m⁻¹) {X J c : Curve} {s : ℝ}
    (hRc : ContinuousOn R.f (closure half)) (hQc : ContinuousOn Q.f (closure half)) (hQi : InjOn Q.f (closure half)) (he : T'.enter = T.enter) (hs : s ∈ Icc (0 : ℝ) 1)
    (hT : T.covered X) (hT' : T'.covered (X.part 0 s)) (hl : T.leave ∉ (T'.piece (X.part 0 s)).trace)
    (hJ : Gph J) (hc : c = (mate K R Q).segment (semiNest ρ) J) (hd : T'.piece (X.part 0 s) = J.map (Q.f ∘ exchange)) :
    (T.piece X).through (Arc R ρ) = c.map (R.f ∘ exchange) ∧ c.trace ⊆ closure half := by
  have hN := N6_3Nest.semiNest_valid hρ
  have hB : (mate K R Q).valid (semiNest ρ) := N.launch hR hQ hw hρ h3
  have h30 : 0 < 3 * ρ := by linarith
  have hC : closure (onSphere (semiNest ρ).outer.inside) = IGBlueprint.pt '' cdisk (3 * ρ) := (congrArg closure (N6_3Nest.onSphere_hCap _)).trans (N6_3Nest.closure_semi h30)
  have hCh : closure (onSphere (semiNest ρ).outer.inside) ⊆ closure half := closure_mono (by
    rw [show onSphere (semiNest ρ).outer.inside = IGBlueprint.pt '' halfDisk (3 * ρ) from N6_3Nest.onSphere_hCap _]
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩)
  have hal := N.along (K := K) (N.enter hRc hQc) h3
  rw [← hC] at hal
  obtain ⟨g1, g2⟩ := N4_1.launch_segment_map_spec hN hB hJ.start hJ.half
  rw [← hc] at g1 g2
  set A := mate K R Q with eA
  set E := A.embed '' (semiNest ρ).inner.edge.trace with eE
  have hEc : IsClosed E := N4_1.isClosed_E hN hB
  have hedge : (semiNest ρ).inner.edge.trace ⊆ closure (onSphere (semiNest ρ).outer.inside) := by
    refine Subset.trans ?_ (N4_1.closure_inner_subset hN)
    refine Subset.trans ?_ frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact subset_union_left
  have hemb : MapsTo A.embed (closure (onSphere (semiNest ρ).outer.inside)) (closure half) := fun x hx =>
    closure_mono (mapsTo_iff_image_subset.1 hB.2.2.2.2.1) (hB.2.2.1.image_closure (mem_image_of_mem _ hx))
  have hEh : E ⊆ closure half := by rintro _ ⟨x, hx, rfl⟩; exact hemb (hedge hx)
  have hQc' := fx_cont hQc
  have hQi' := fx_inj hQi
  have hAE : Arc R ρ = (Q.f ∘ exchange) '' E := by
    rw [eE, ← image_comp]
    exact image_congr fun x hx => (hal x (hedge hx)).symm
  have hAc : IsClosed (Arc R ρ) := by
    rw [hAE]; exact (hEc.isCompact.image_of_continuousOn (hQc'.mono hEh)).isClosed
  -- the graph meets the arc
  have hhit : ∃ v ∈ Icc (0 : ℝ) 1, J.run v ∈ E := by
    by_contra hno
    push Not at hno
    have h1 : J.firstTime E = 1 := by
      rcases first_or hEc J with h | h
      · exact absurd h (hno _ (N4_1.firstTime_mem _ _))
      · exact h.1
    have h2 : J.through E = J := by unfold Curve.through; rw [h1]; exact N60_4Fin.part_all J
    have h4 := N4_1.segment_trace_subset hN hB hJ.start hJ.half
    rw [h2] at h4
    obtain ⟨x, hx, hxe⟩ := h4 ⟨1, ⟨zero_le_one, le_rfl⟩, hJ.one⟩
    exact hB.2.2.2.2.2.1 ⟨x, N4_1.closure_inner_subset hN hx, hxe⟩
  have h5 : (T'.piece (X.part 0 s)).through (Arc R ρ) = c.map (R.f ∘ exchange) := by
    rw [hd, hAE, through_img hEc (hQc'.mono hJ.half) (fun y hy ⟨x, hx, hxe⟩ => (hQi' (hEh hx) (hJ.half hy) hxe) ▸ hx) (by rw [← hAE]; exact hAc), ← g2,
      N60_4Fin.map_comp (hB.2.2.1.mono g1) (hQc'.mono (by rintro _ ⟨x, hx, rfl⟩; exact hemb (g1 hx)))]
    exact N60_4Fin.map_congr fun x hx => hal x (g1 hx)
  refine ⟨?_, g1.trans hCh⟩
  rw [← h5]
  refine (piece_cut hs hT hT' he hl hAc ?_).symm
  obtain ⟨v, hv, hvE⟩ := hhit
  rw [hd, trace_mapOn (hQc'.mono hJ.half), hAE]
  exact ⟨_, mem_image_of_mem _ ⟨v, hv, rfl⟩, mem_image_of_mem _ hvE⟩

end IGBlueprint.Lib.N47_4Fin
