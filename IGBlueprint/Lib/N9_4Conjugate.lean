import IGBlueprint.Lib.N9_4Defs
import IGBlueprint.Lib.N3_2Left
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N7_1Core
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4SideKernel
import IGBlueprint.Lib.N7_4ShieldUniq
import IGBlueprint.Lib.N7_4ShieldGeom
import IGBlueprint.Lib.N7_4PassChart
import IGBlueprint.Lib.N7_4Stationary
import IGBlueprint.Lib.N7_4RemainingBridge
import IGBlueprint.Lib.N6_5Word
import IGBlueprint.Lib.N6_5Exchange
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.StageLaw

/-!
# Node 9.4, piece `conjugate`

Conjugating a stationary law of a two wall profile by `changeEnds` gives a stationary law of the
turned profile.  The turned update applied to `changeEnds M` is the conjugate of the update of
`p` applied to `M`: the shields are exchanged by `EachSide`, and redrawing between exchanged
shields is the reversal of redrawing between the old ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_4

local instance : BorelSpace Sph := ⟨rfl⟩

theorem conj_setLIntegral_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {g : α → β} {f : β → ℝ≥0∞} {t : Set β} (ht : MeasurableSet t) (hf : AEMeasurable f (μ.map g))
    (hg : AEMeasurable g μ) : ∫⁻ y in t, f y ∂μ.map g = ∫⁻ x in g ⁻¹' t, f (g x) ∂μ := by
  have h := Measure.restrict_map_of_aemeasurable hg ht
  have hf' : AEMeasurable f ((μ.restrict (g ⁻¹' t)).map g) := h ▸ hf.restrict
  rw [h, lintegral_map' hf' hg.restrict]

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4 Side

variable {k : ℝ}

theorem conj_adjReversal (hk : ordinary k) {a : ℝ} (ha : -2 < a) : AdjacentReversal k a a := by
  rcases lt_or_eq_of_le hk.2 with h | h
  · exact N3_2.adjacentReversal_of_invariance hk.1 (N3_2.reversed_adjacent ⟨hk.1, h⟩ ha ha)
  · subst h
    exact (N7_1.n7_1_of N7_1R.core_reversal_four).1 a a ha ha

theorem conj_avoid_gt (hk : ordinary k) : -2 < avoid k := by
  unfold avoid
  linarith [hk.1]

set_option maxHeartbeats 1000000 in
/-- The walk draws depend measurably on the middle curve, for every law of good middle curves. -/
theorem conj_aemeasurable_walks (hk : ordinary k) {u : Wall} (hu : u.valid) {s : Side}
    (h73 : N7_3At k) {ν : Measure Curve}
    (hM_good : ∀ᵐ M ∂ν, M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray) :
    AEMeasurable (bufferedWalks k s u) ν := by
  have hsamp : Sampler sampleStage := (h73 s u hu).1
  let K_up : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 s (u, M),
      (measurable_upWalkCode hk.1 s hsamp).comp measurable_prodMk_left⟩
  let K_dn : Kernel (Curve × Curve) Curve :=
    ⟨fun MU => downWalkCode k hk.1 s (u) MU.1 MU.2,
      measurable_downWalkCode_pair hk.1 s hsamp (u)⟩
  haveI : IsMarkovKernel K_up := ⟨fun M => isProbabilityMeasure_upWalkCode hk.1 s hsamp _⟩
  haveI : IsMarkovKernel K_dn :=
    ⟨fun MU => isProbabilityMeasure_downWalkCode hk.1 s hsamp (u) MU.1 MU.2⟩
  let K_M : Curve → Kernel Curve Curve := fun M =>
    ⟨fun U => downWalkCode k hk.1 s (u) M U,
      measurable_downWalkCode_right hk.1 s hsamp (u) M⟩
  haveI : ∀ M, IsMarkovKernel (K_M M) := fun M =>
    ⟨fun U => isProbabilityMeasure_downWalkCode hk.1 s hsamp (u) M U⟩
  have hfull : Measurable fun M : Curve => (K_up M) ⊗ₘ (K_M M) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have hE' : MeasurableSet {q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ E} :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hE
    have hin : Measurable fun MU : Curve × Curve =>
        K_dn MU (Prod.mk MU ⁻¹' {q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ E}) :=
      Kernel.measurable_kernel_prodMk_left hE'
    have heq : (fun M : Curve => ((K_up M) ⊗ₘ (K_M M)) E) = fun M => ∫⁻ U,
        K_dn (M, U) (Prod.mk (M, U) ⁻¹' {q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ E}) ∂K_up M :=
      funext fun M => Measure.compProd_apply hE
    rw [heq]
    exact hin.lintegral_kernel_prod_right'
  refine hfull.aemeasurable.congr ?_
  filter_upwards [hM_good] with M hM
  exact (bufferedWalks_characterization hk hu h73 hM.1 hM.2.1 hM.2.2).2.2.2.2.symm

/-- The pairs of shields between which a curve can be redrawn. -/
def SafeShields (S : Shields) : Prop :=
  S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
  S.2.Simple ∧ halfChord S.2 ∧
  S.2.trace ⊆ closure (onSphere (incident S.1 1).dom) ∧
  Disjoint S.1.openTrace S.2.openTrace

theorem safeShields_of_walks {M : Curve} (hl : FreeChord .left M) (hr : FreeChord .right M)
    {W : Walks} (hL : SafeWalks .left M W.1) (hR : SafeWalks .right M W.2) :
    SafeShields (shields W) := by
  obtain ⟨cL, hcL, eL⟩ := (inPocket_iff hl).1 (inPocket_of_safeWalks hl hL)
  obtain ⟨cR, hcR, eR⟩ := (inPocket_iff hr).1 (inPocket_of_safeWalks hr hR)
  have hcL' : FreeChord .right cL := hcL
  have hcR' : FreeChord .left cR := hcR
  have hL1 := freeChord_pocket_any hl hcL'
  have hR1 := freeChord_pocket_any hr hcR'
  obtain ⟨hsub, hdis⟩ := opposite_pockets_separated hl hr hcL' hcR'
  rw [eL] at hL1 hsub hdis
  rw [eR] at hR1 hsub hdis
  exact ⟨hL1.1, hL1.2.1, hL1.2.2, hR1.1, hR1.2.1, hsub, hdis⟩

theorem conj_middle {p : Profile} (hn : p.one = none) {M : Curve} (h : p.isMiddle M) :
    FreeChord .left M ∧ FreeChord .right M ∧ Middle M := by
  have hl : p.required .left := Or.inl hn
  have hr : p.required .right := Or.inl hn
  refine ⟨freeChord_of_middle h hl, freeChord_of_middle h hr, h.1, h.2.1, ?_⟩
  rintro q ⟨t, ht, rfl⟩
  have htI : t ∈ unitInterval := Ioo_subset_Icc_self ht
  have htr : M.run t ∈ M.trace := ⟨t, htI, rfl⟩
  rcases mem_closure_half_cases .left (h.1.2.2 htr) with h1 | h1 | h1 | h1 | h1
  · exact h1
  · exact absurd (h.2.1 htI ⟨le_rfl, zero_le_one⟩ (h1.trans h.1.1.symm)) (ne_of_gt ht.1)
  · exact absurd (h.2.1 htI ⟨zero_le_one, le_rfl⟩ (h1.trans h.1.2.1.symm)) (ne_of_lt ht.2)
  · exact absurd h1 (disjoint_left.1 (h.2.2.2 .left hl) htr)
  · exact absurd h1 (disjoint_left.1 (h.2.2.2 .right hr) htr)

theorem conj_isMiddle {p : Profile} (hn : p.one = none) {M : Curve} (h : p.isMiddle M) :
    p.turned.isMiddle (changeEnds M) := by
  obtain ⟨-, -, hM⟩ := conj_middle hn h
  have hc := N6_5.halfChord_changeEnds h.1
  refine ⟨hc, N6_6Pocket.simple_changeEnds h.2.1, hc.2.1, fun s _ => ?_⟩
  have hd : Disjoint M.trace s.opp.physicalRay := h.2.2.2 s.opp (Or.inl hn)
  rw [N6_6Pocket.trace_changeEnds]
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ hr
  have h1 : exchange (exchange z) ∈ exchange '' s.physicalRay := ⟨_, hr, rfl⟩
  rw [N3_2.exchange_exchange, N7_4.exchange_physicalRay] at h1
  exact disjoint_left.1 hd hz h1

/-- Exchange of the two shields together with the change of ends. -/
def swapCE (S : Shields) : Shields := (changeEnds S.2, changeEnds S.1)

theorem measurable_swapCE : Measurable swapCE :=
  (N17_2Rev.measurable_changeEnds.comp measurable_snd).prodMk
    (N17_2Rev.measurable_changeEnds.comp measurable_fst)

/-- Redrawing between the exchanged shields is the reversal of redrawing between the old ones. -/
theorem conj_redraw (hk : ordinary k) {p : Profile} (hn : p.one = none) {S : Shields}
    (hS : SafeShields S) : p.turned.redraw k (swapCE S) = reverseLaw (p.redraw k S) := by
  obtain ⟨hLs, hLh, hLfree, hRs, hRh, hRsub, hdisj⟩ := hS
  have hw : ∀ s, p.redrawWeight k s = avoid k := fun s => by
    unfold Profile.redrawWeight
    exact if_pos (Or.inl hn)
  have hw' : ∀ s, p.turned.redrawWeight k s = avoid k := fun s => by
    have hn' : p.turned.one = none := by simp [Profile.turned, hn]
    unfold Profile.redrawWeight
    exact if_pos (Or.inl hn')
  have ha : -2 < avoid k := conj_avoid_gt hk
  unfold Profile.redraw
  rw [hw, hw, hw', hw']
  set μ0 := adjLaw k (avoid k) (avoid k) with hμ0
  have hrev : reverseLaw μ0 = μ0 := N6_5.reverseLaw_adjLaw (conj_adjReversal hk ha)
  obtain ⟨-, -, hBet⟩ := isBetween_composite hLs hLh hLfree hRs hRh hRsub hdisj
  set q₁ := incident S.1 1 with hq₁
  set S_R' := S.2.map (InverseOn q₁.chart (closure half))
  set q₂ := incident S_R' (-1)
  set U := q₁.chart '' onSphere q₂.dom with hU
  set f := q₁.chart ∘ q₂.chart with hf
  have hUsub : U ⊆ half := by
    obtain ⟨hFL, hFR', -⟩ := isBetween_composite hLs hLh hLfree hRs hRh hRsub hdisj
    have hq1 : q₁.ofChord S.1 := hFL.spec.1
    have hq2 : q₂.ofChord S_R' := hFR'.spec.1
    have h1 : onSphere q₁.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
      hwe ▸ ⟨w, (N9_8.dom_subset hq1 hw).1, rfl⟩
    have h2 : onSphere q₂.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
      hwe ▸ ⟨w, (N9_8.dom_subset hq2 hw).1, rfl⟩
    exact (image_mono h2).trans ((N9_8.image_half hq1).subset.trans h1)
  have hfc : ContinuousOn f (closure half) := hBet.1.1.1.2
  have hfbij : BijOn f half U := hBet.1.1.1.1.2.2.1
  have hmaps : MapsTo f (closure half) (closure half) := fun x hx =>
    (closure_mono hUsub) ((closure_mono hfbij.mapsTo.image_subset) (hfc.image_closure ⟨x, hx, rfl⟩))
  have hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) μ0 = μ0 :=
    ChartChoice.adjLaw_dil hk.1 _ _
  have htr : ∀ᵐ c ∂μ0, c.trace ⊆ closure half := N3_2.ae_trace hk.1 (N3_2.ordered_adj _ _)
  have h1 : betweenLaw S.1 S.2 μ0 = inChart f μ0 :=
    betweenLaw_eq_inChart hLh.1 hLh.2.1 hBet hdil htr
  have hBet' := isBetween_of_exchange hLs hLh hRs hRh hUsub hBet
  have hce : halfChord (changeEnds S.2) := N6_5.halfChord_changeEnds hRh
  have h2 : betweenLaw (changeEnds S.2) (changeEnds S.1) μ0 = inChart (exchange ∘ f ∘ exchange) μ0 :=
    betweenLaw_eq_inChart hce.1 hce.2.1 hBet' hdil htr
  show betweenLaw (changeEnds S.2) (changeEnds S.1) μ0 = reverseLaw (betweenLaw S.1 S.2 μ0)
  rw [h2, h1]
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hcont : ContinuousOn (exchange ∘ f ∘ exchange) (closure half) :=
    N17_2Rev.continuous_exchange.comp_continuousOn
      (hfc.comp hex N3_2.mapsTo_exchange)
  have haem : ∀ g : SphereMap, ContinuousOn g (closure half) →
      AEMeasurable (fun c : Curve => c.map g) μ0 := fun g hg =>
    N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj _ _) hg
  calc inChart (exchange ∘ f ∘ exchange) μ0
      = inChart (exchange ∘ f ∘ exchange) (reverseLaw μ0) := by rw [hrev]
    _ = μ0.map (fun c => (changeEnds c).map (exchange ∘ f ∘ exchange)) := by
        unfold inChart reverseLaw
        refine AEMeasurable.map_map_of_aemeasurable ?_ N17_2Rev.measurable_changeEnds.aemeasurable
        have := haem _ hcont
        rw [← hrev] at this
        exact this
    _ = μ0.map (fun c => changeEnds (c.map f)) := by
        refine Measure.map_congr ?_
        filter_upwards [htr] with c hc
        have hrc : c.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hc
        have h3 : (changeEnds c).map (exchange ∘ f ∘ exchange) =
            c.rev.map (exchange ∘ f) := by
          unfold changeEnds
          rw [N17_2Chart.map_map hK hK hrc hex N3_2.mapsTo_exchange hcont]
          refine N17_2Chart.map_congr hrc fun x _ => ?_
          simp only [Function.comp_apply, N3_2.exchange_exchange]
        have h4 : changeEnds (c.map f) = c.rev.map (exchange ∘ f) := by
          unfold changeEnds
          rw [N3_2.rev_map hK hc hfc, N17_2Chart.map_map hK hK hrc hfc hmaps hex]
        rw [h3, h4]
    _ = reverseLaw (inChart f μ0) := by
        unfold inChart reverseLaw
        exact (AEMeasurable.map_map_of_aemeasurable
          N17_2Rev.measurable_changeEnds.aemeasurable (haem f hfc)).symm

/-- Both walk draws are safe for a middle curve of a two wall profile. -/
theorem conj_K (hk : ordinary k) {q : Profile} (hq : q.valid) (hn : q.one = none) {M : Curve}
    (hM : q.isMiddle M) :
    q.K k M = (bufferedWalks k .left (q.wall .left) M).prod
        (bufferedWalks k .right (q.wall .right) M) ∧
      IsProbabilityMeasure (bufferedWalks k .left (q.wall .left) M) ∧
      IsProbabilityMeasure (bufferedWalks k .right (q.wall .right) M) ∧
      (∀ᵐ W ∂bufferedWalks k .left (q.wall .left) M, SafeWalks .left M W) ∧
      (∀ᵐ W ∂bufferedWalks k .right (q.wall .right) M, SafeWalks .right M W) := by
  have h73 : N7_3At k := fun s u hu => N7_3.n7_3_strict k s u hk hu
  have hr : ∀ s, q.required s := fun s => Or.inl hn
  obtain ⟨hl, hrr, -⟩ := conj_middle hn hM
  have hL := bufferedWalks_characterization hk (hq.1 .left) h73 hl.1 hl.2.1 hl.2.2
  have hR := bufferedWalks_characterization hk (hq.1 .right) h73 hrr.1 hrr.2.1 hrr.2.2
  refine ⟨?_, hL.1, hR.1, hL.2.1, hR.2.1⟩
  unfold Profile.K Profile.sideKernel
  rw [if_pos (hr .left), if_pos (hr .right)]

theorem conj_aemeasurable_K (hk : ordinary k) {q : Profile} (hq : q.valid) (hn : q.one = none)
    {ν : Measure Curve} (hmid : ∀ᵐ x ∂ν, q.isMiddle x) : AEMeasurable (q.K k) ν := by
  have h73 : N7_3At k := fun s u hu => N7_3.n7_3_strict k s u hk hu
  have hgood : ∀ s : Side, ∀ᵐ M ∂ν, M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray := by
    intro s
    filter_upwards [hmid] with M hM
    obtain ⟨hl, hr, -⟩ := conj_middle hn hM
    cases s
    · exact ⟨hl.1, hl.2.1, hl.2.2⟩
    · exact ⟨hr.1, hr.2.1, hr.2.2⟩
  have hL := conj_aemeasurable_walks hk (hq.1 .left) (s := .left) h73 (hgood .left)
  have hR := conj_aemeasurable_walks hk (hq.1 .right) (s := .right) h73 (hgood .right)
  obtain ⟨KL, hKL, eL⟩ := exists_markov_kernel_ae hL
    (hmid.mono fun M h => (conj_K hk hq hn h).2.1)
  obtain ⟨KR, hKR, eR⟩ := exists_markov_kernel_ae hR
    (hmid.mono fun M h => (conj_K hk hq hn h).2.2.1)
  haveI := hKL
  haveI := hKR
  refine (KL.prod KR).measurable.aemeasurable.congr ?_
  filter_upwards [hmid, eL, eR] with M hM a b
  rw [(conj_K hk hq hn hM).1, Kernel.prod_apply, a, b]

theorem conj_measurableSet_halfChord : MeasurableSet {c : Curve | halfChord c} :=
  (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
    ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)

theorem conj_measurableSet_disjoint (s : Side) :
    MeasurableSet {c : Curve | Disjoint c.realTrace s.ray} := by
  have heq : {c : Curve | Disjoint c.realTrace s.ray} =
      {c : Curve | Disjoint c.trace s.physicalRay} := by
    ext c
    simp only [mem_setOf_eq, Set.disjoint_left]
    constructor
    · rintro h _ hc ⟨x, hx, rfl⟩
      exact h hc hx
    · intro h x hx hxr
      exact h hx ⟨x, hxr, rfl⟩
  rw [heq]
  exact measurableSet_disjoint_ray s

theorem conj_measurableSet_middle (q : Profile) : MeasurableSet {c : Curve | q.isMiddle c} := by
  have h1 : ∀ s : Side, MeasurableSet {c : Curve | q.required s → Disjoint c.trace s.physicalRay} := by
    intro s
    by_cases h : q.required s
    · simp only [h, forall_const]
      exact measurableSet_disjoint_ray s
    · simp [h]
  have e : {c : Curve | q.isMiddle c} = {c : Curve | halfChord c} ∩ ({c : Curve | c.Simple} ∩
      ({c : Curve | c.finish = pole} ∩
        ({c : Curve | q.required .left → Disjoint c.trace Side.left.physicalRay} ∩
          {c : Curve | q.required .right → Disjoint c.trace Side.right.physicalRay}))) := by
    ext c
    simp only [Profile.isMiddle, Profile.avoids, mem_setOf_eq, mem_inter_iff]
    exact ⟨fun ⟨a, b, d, f⟩ => ⟨a, b, d, f .left, f .right⟩,
      fun ⟨a, b, d, f, g⟩ => ⟨a, b, d, fun s => by cases s <;> assumption⟩⟩
  rw [e]
  exact conj_measurableSet_halfChord.inter (N4_5I.measurableSet_simple.inter
    ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter ((h1 .left).inter (h1 .right))))

/-- Safety of a pair of shields is a measurable condition. -/
theorem conj_measurableSet_safe : MeasurableSet {S : Shields | SafeShields S} := by
  have hm_hc := conj_measurableSet_halfChord
  have hm_disj := conj_measurableSet_disjoint
  let M_safe : Set Shields :=
    {S : Shields | S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
      S.2.Simple ∧ halfChord S.2 ∧
      N3_2.joinRight (S.1, readRight S) = S.2 ∧
      (readRight S).Simple ∧ halfChord (readRight S) ∧
      Disjoint (readRight S).realTrace Side.left.ray}
  have hMsafe_m : MeasurableSet M_safe := by
    have hms_eq : M_safe =
        (Prod.fst ⁻¹' ({c : Curve | c.Simple} ∩ ({c : Curve | halfChord c} ∩
          {c : Curve | Disjoint c.realTrace Side.right.ray}))) ∩
        ((Prod.snd ⁻¹' ({c : Curve | c.Simple} ∩ {c : Curve | halfChord c})) ∩
          ({S : Shields | N3_2.joinRight (S.1, readRight S) = S.2} ∩
            (readRight ⁻¹' ({c : Curve | c.Simple} ∩ ({c : Curve | halfChord c} ∩
              {c : Curve | Disjoint c.realTrace Side.left.ray}))))) := by
      ext S; simp [M_safe, and_assoc]
    rw [hms_eq]
    exact ((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj .right))).preimage
        measurable_fst).inter
      (((N4_5I.measurableSet_simple.inter hm_hc).preimage measurable_snd).inter
        ((measurableSet_eq_fun (N3_2.measurable_joinRight.comp
            (measurable_fst.prodMk measurable_readRight)) measurable_snd).inter
          ((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj .left))).preimage
            measurable_readRight)))
  have h1 : ∀ S ∈ M_safe, SafeShields S := by
    rintro S ⟨hLs, hLh, hLfree, hRs, hRh, hj_eq, hR's, hR'h, hR'free⟩
    have hFL : N3_2.Free S.1 := ⟨hLs, hLh, hLfree⟩
    have hq₁ := hFL.spec
    have hq₁_side : (incident S.1 1).side = .right :=
      N6_6.side_eq_of_sign (N6_6.ispec_sign hq₁) (by norm_num [Side.sign])
    have hq₁_fl := N14_1.first_last hLs hLh.1 hLh.2.1 hq₁.1 (hq₁_side ▸ hLfree)
    have hS2_eq : S.2 = (readRight S).map (incident S.1 1).chart :=
      hj_eq.symm.trans (N3_2.joinRight_eq hq₁ hR'h)
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hq₁_pc := hq₁.1.2.2.2.2.1.1.1.2
    have hsub : S.2.trace ⊆ closure (onSphere (incident S.1 1).dom) := by
      rw [hS2_eq, N17_2Chart.map_eq hK hR'h.2.2 hq₁_pc, N19_2.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      exact ChartChoice.chart_mem_closure hq₁.1.2.2.2.2.1 (hR'h.2.2 (N17_2Chart.rep_mem_trace _ u))
    have hdisj : Disjoint S.1.openTrace S.2.openTrace := by
      obtain ⟨-, -, -, hop⟩ :=
        map_ends_and_openTrace hK hR'h.2.2 hq₁_pc hq₁.1.2.2.2.2.1.2 hR's
      rw [hS2_eq, hop]
      have hbankL : bank (incident S.1 1).chart .left = S.1.openTrace := by
        have hb := hq₁.1.2.2.2.2.2.2.2.1; rw [hq₁_side] at hb
        simpa [Side.opp, Pocket.arc, hq₁_fl.1, hq₁_fl.2, N1_1.part_zero_one] using hb
      rw [← hbankL]
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨x, hxL, rfl⟩, rfl⟩ ⟨w, hwR', hwe⟩
      have hwcl : w ∈ closure half :=
        hR'h.2.2 (by obtain ⟨t, ht, rfl⟩ := hwR'; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
      have hwx : w = realPt x :=
        hq₁.1.2.2.2.2.1.2 hwcl (N9_8.realPt_mem_closure_half x) hwe
      rw [hwx] at hwR'
      have hxtr : x ∈ (readRight S).realTrace := by
        obtain ⟨t, ht, htr⟩ := hwR'; exact ⟨t, Ioo_subset_Icc_self ht, htr⟩
      exact disjoint_left.1 hR'free hxtr hxL
    exact ⟨hLs, hLh, hLfree, hRs, hRh, hsub, hdisj⟩
  have h2 : ∀ S, SafeShields S → S ∈ M_safe := by
    intro S ⟨hLs, hLh, hLfree, hRs, hRh, hRsub, hdisj⟩
    obtain ⟨hFL, hFR', -⟩ := isBetween_composite hLs hLh hLfree hRs hRh hRsub hdisj
    have hq₁ := hFL.spec
    have hq₁_pc := hq₁.1.2.2.2.2.1.1.1.2
    have hq₁_pi := hq₁.1.2.2.2.2.1.2
    have hcl_dom1 : closure (onSphere (incident S.1 1).dom) =
        (incident S.1 1).chart '' closure half := (N6_6Branch.closed_image hq₁.1).symm
    have hRsub' : S.2.trace ⊆ (incident S.1 1).chart '' closure half := hcl_dom1 ▸ hRsub
    set S_R' := S.2.map (InverseOn (incident S.1 1).chart (closure half))
    have hR'_inside : N3_2.Inside S.2 (incident S.1 1).chart S_R' := by
      refine ⟨hFR'.1, hFR'.2.1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hK1 : IsCompact ((incident S.1 1).chart '' closure half) :=
        isClosed_closure.isCompact.image_of_continuousOn hq₁_pc
      have hinv_c := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hq₁_pc hq₁_pi
      dsimp only [S_R'] at hz
      rw [N17_2Chart.map_eq hK1 hRsub' hinv_c, N19_2.trace_ofRaw] at hz
      obtain ⟨u, rfl⟩ := hz
      obtain ⟨y, hycl, hy⟩ := hRsub' (N17_2Chart.rep_mem_trace S.2 u)
      change (incident S.1 1).chart
        (InverseOn (incident S.1 1).chart (closure half) (S.2.rep u)) ∈ S.2.trace
      rw [← hy, N6_6Branch.inverse_at hq₁.1 hycl, hy]
      exact N17_2Chart.rep_mem_trace S.2 u
    have hread : readRight S = S_R' := readRight_eq hq₁ hRs hR'_inside
    have hj_eq : N3_2.joinRight (S.1, S_R') = S.2 := by
      rw [N3_2.joinRight_eq hq₁ hFR'.2.1]
      have hK1 : IsCompact ((incident S.1 1).chart '' closure half) :=
        isClosed_closure.isCompact.image_of_continuousOn hq₁_pc
      have hinv_c := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hq₁_pc hq₁_pi
      have hinv_maps : MapsTo (InverseOn (incident S.1 1).chart (closure half))
          ((incident S.1 1).chart '' closure half) (closure half) := by
        rintro _ ⟨w, hw, rfl⟩; rw [N6_6Branch.inverse_at hq₁.1 hw]; exact hw
      rw [N17_2Chart.map_map hK1 isClosed_closure.isCompact hRsub' hinv_c hinv_maps hq₁_pc]
      have hid : EqOn ((incident S.1 1).chart ∘ InverseOn (incident S.1 1).chart (closure half)) id
          ((incident S.1 1).chart '' closure half) := by
        rintro _ ⟨w, hw, rfl⟩; simp [N6_6Branch.inverse_at hq₁.1 hw]
      rw [N17_2Chart.map_congr hRsub' hid, N1_1.map_id]
    exact ⟨hLs, hLh, hLfree, hRs, hRh, hread ▸ hj_eq, hread ▸ hFR'.1, hread ▸ hFR'.2.1,
      hread ▸ hFR'.2.2⟩
  have e : {S : Shields | SafeShields S} = M_safe := Set.ext fun S => ⟨h2 S, h1 S⟩
  rw [e]
  exact hMsafe_m

/-- The shields drawn from a law of middle curves are safe. -/
theorem conj_ae_safe (hk : ordinary k) {q : Profile} (hq : q.valid) (hn : q.one = none)
    {ν : Measure Curve} [IsProbabilityMeasure ν] (hmid : ∀ᵐ x ∂ν, q.isMiddle x)
    {K1 : Kernel Curve Walks} [IsMarkovKernel K1] (hK1 : ∀ᵐ x ∂ν, K1 x = q.K k x) :
    ∀ᵐ S ∂((ν ⊗ₘ K1).map Prod.snd).map shields, SafeShields S := by
  have hsh : Measurable shields := measurable_shields
  refine (ae_map_iff hsh.aemeasurable conj_measurableSet_safe).2 ?_
  refine (ae_map_iff measurable_snd.aemeasurable
    (conj_measurableSet_safe.preimage hsh)).2 ?_
  refine (Measure.ae_compProd_iff ((conj_measurableSet_safe.preimage hsh).preimage
    measurable_snd)).2 ?_
  filter_upwards [hmid, hK1] with M hM e
  obtain ⟨hl, hr, -⟩ := conj_middle hn hM
  obtain ⟨e', P1, P2, S1, S2⟩ := conj_K hk hq hn hM
  haveI := P1
  haveI := P2
  rw [e, e']
  have h1 : ∀ᵐ W ∂(bufferedWalks k .left (q.wall .left) M).prod
      (bufferedWalks k .right (q.wall .right) M), SafeWalks .left M W.1 :=
    Measure.quasiMeasurePreserving_fst.ae S1
  have h2 : ∀ᵐ W ∂(bufferedWalks k .left (q.wall .left) M).prod
      (bufferedWalks k .right (q.wall .right) M), SafeWalks .right M W.2 :=
    Measure.quasiMeasurePreserving_snd.ae S2
  filter_upwards [h1, h2] with W a b
  exact safeShields_of_walks hl hr a b

theorem conj_redraw_prob (hk : ordinary k) {q : Profile} (hn : q.one = none) {S : Shields}
    (hS : SafeShields S) : IsProbabilityMeasure (q.redraw k S) := by
  obtain ⟨hLs, hLh, hLfree, hRs, hRh, hRsub, hdisj⟩ := hS
  have hw : ∀ s, q.redrawWeight k s = avoid k := fun s => by
    unfold Profile.redrawWeight
    exact if_pos (Or.inl hn)
  have ha : -2 < avoid k := conj_avoid_gt hk
  unfold Profile.redraw
  rw [hw, hw]
  obtain ⟨-, -, hBet⟩ := isBetween_composite hLs hLh hLfree hRs hRh hRsub hdisj
  have hfc := hBet.1.1.1.2
  have hdil : ∀ a : ℝ, 0 < a →
      inChart (dilation a) (adjLaw k (avoid k) (avoid k)) = adjLaw k (avoid k) (avoid k) :=
    ChartChoice.adjLaw_dil hk.1 _ _
  have htr : ∀ᵐ c ∂adjLaw k (avoid k) (avoid k), c.trace ⊆ closure half :=
    N3_2.ae_trace hk.1 (N3_2.ordered_adj _ _)
  rw [betweenLaw_eq_inChart hLh.1 hLh.2.1 hBet hdil htr]
  haveI : IsProbabilityMeasure (adjLaw k (avoid k) (avoid k)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj _ _)
  exact (Measure.isProbabilityMeasure_map_iff
    (N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj _ _) hfc)).2 ‹_›

/-- The update of the turned profile started from the conjugate curve conjugates the update. -/
theorem conj_stationary (hk : ordinary k) (hs : EachSide k) {p : Profile} (hp : p.valid)
    (hn : p.one = none) {μ : Measure Curve} (hμ : p.stationary k μ) :
    p.turned.stationary k (reverseLaw μ) := by
  obtain ⟨J, hJ, hJnew⟩ := hμ
  obtain ⟨hJP, hJold, hmid, hG1, hG2⟩ := hJ
  haveI := hJP
  have hdm : AEMeasurable Update.draws J := hG1.2.1
  have hom : AEMeasurable Update.old J := hG1.1
  haveI : IsProbabilityMeasure μ := by
    rw [← hJold]; exact (Measure.isProbabilityMeasure_map_iff hom).2 hJP
  have hce := N17_2Rev.measurable_changeEnds
  have hshm : Measurable shields := measurable_shields
  have hn' : p.turned.one = none := by simp [Profile.turned, hn]
  have hp' : p.turned.valid :=
    ⟨fun s => N7_2Algebra.Wall.valid_flip (hp.1 s.opp), fun h => absurd hn' h⟩
  -- a measurable form of the draws of `p`
  have haemK : AEMeasurable (p.K k) μ := hJold ▸ hG1.2.2.1
  obtain ⟨K0, hK0M, hK0⟩ := exists_markov_kernel_ae haemK (by
    have h := hG1.2.2.2.1
    rwa [hJold] at h)
  haveI := hK0M
  have hpair : J.map (fun u => (u.old, u.draws)) = μ ⊗ₘ K0 := by
    have hmm : AEMeasurable (fun u : Update => (u.old, u.draws)) J := hom.prodMk hdm
    haveI : IsProbabilityMeasure (J.map (fun u => (u.old, u.draws))) :=
      (Measure.isProbabilityMeasure_map_iff hmm).2 hJP
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply_of_aemeasurable hmm (hA.prod hB), Measure.compProd_apply_prod hA hB]
    refine (hG1.2.2.2.2 A B hA hB).trans ?_
    have hf : AEMeasurable (fun M => p.K k M B) (J.map Update.old) :=
      (Measure.measurable_coe hB).comp_aemeasurable hG1.2.2.1
    rw [← conj_setLIntegral_map hA hf hom, hJold]
    exact lintegral_congr_ae (ae_restrict_of_ae (hK0.mono fun M h => by simp only [h]))
  set ρ : Measure Walks := (μ ⊗ₘ K0).map Prod.snd with hρ
  have hρJ : ρ = J.map Update.draws := by
    rw [hρ, ← hpair, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (show AEMeasurable (fun u : Update => (u.old, u.draws)) J from hom.prodMk hdm)]
    rfl
  have hsafeρ : ∀ᵐ S ∂ρ.map shields, SafeShields S := conj_ae_safe hk hp hn hmid hK0
  have hred : AEMeasurable (p.redraw k) (ρ.map shields) :=
    aemeasurable_redraw_twoWalls hk hp hsafeρ
  have hnewB : ∀ B : Set Curve, MeasurableSet B →
      μ B = ∫⁻ S, p.redraw k S B ∂(ρ.map shields) := by
    intro B hB
    have hnm : AEMeasurable Update.new J := hG2.2.1
    have h1 := hG2.2.2.2.2 univ B MeasurableSet.univ hB
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h1
    have h2 : ρ.map shields = J.map (fun u => shields u.draws) := by
      rw [hρJ, AEMeasurable.map_map_of_aemeasurable hshm.aemeasurable hdm]
      rfl
    have h3 : AEMeasurable (fun S => p.redraw k S B) (J.map (fun u => shields u.draws)) :=
      h2 ▸ (Measure.measurable_coe hB).comp_aemeasurable hred
    conv_lhs => rw [← hJnew]
    rw [Measure.map_apply_of_aemeasurable hnm hB, h2,
      lintegral_map' h3 (hshm.comp_aemeasurable hdm)]
    exact h1
  -- the turned chain
  set ν : Measure Curve := reverseLaw μ with hν
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hce.aemeasurable).2 ‹_›
  have hmid' : ∀ᵐ x ∂ν, p.turned.isMiddle x :=
    (ae_map_iff hce.aemeasurable (conj_measurableSet_middle _)).2
      (hmid.mono fun M h => conj_isMiddle hn h)
  have haemK' : AEMeasurable (p.turned.K k) ν := conj_aemeasurable_K hk hp' hn' hmid'
  have hKprob' : ∀ᵐ x ∂ν, IsProbabilityMeasure (p.turned.K k x) := by
    filter_upwards [hmid'] with x hx
    obtain ⟨e, P1, P2, -, -⟩ := conj_K hk hp' hn' hx
    haveI := P1
    haveI := P2
    rw [e]
    infer_instance
  obtain ⟨K1, hK1M, hK1⟩ := exists_markov_kernel_ae haemK' hKprob'
  haveI := hK1M
  set ρ' : Measure Walks := (ν ⊗ₘ K1).map Prod.snd with hρ'
  have hsafeρ' : ∀ᵐ S ∂ρ'.map shields, SafeShields S := conj_ae_safe hk hp' hn' hmid' hK1
  have hred' : AEMeasurable (p.turned.redraw k) (ρ'.map shields) :=
    aemeasurable_redraw_twoWalls hk hp' hsafeρ'
  -- the turned draws are the exchanged draws
  have hKturn : ∀ᵐ M ∂μ, (p.turned.K k (changeEnds M)).map shields =
      ((p.K k M).map shields).map swapCE := by
    filter_upwards [hmid] with M hM
    obtain ⟨-, -, hMid⟩ := conj_middle hn hM
    obtain ⟨e, P1, P2, -, -⟩ := conj_K hk hp hn hM
    obtain ⟨e', Q1, Q2, -, -⟩ := conj_K hk hp' hn' (conj_isMiddle hn hM)
    haveI := P1
    haveI := P2
    haveI := Q1
    haveI := Q2
    have hsh : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
    have hsplit : ∀ (a b : Measure WalkPair) [IsProbabilityMeasure a] [IsProbabilityMeasure b],
        (a.prod b).map shields = (a.map shield).prod (b.map shield) := fun a b _ _ =>
      (Measure.map_prod_map a b hsh hsh).symm
    have hR : (shieldLaw k .left (p.turned.wall .left) (changeEnds M)) =
        (shieldLaw k .right (p.wall .right) M).map changeEnds :=
      (hs .right (p.wall .right) (hp.1 .right) M hMid).symm
    have hL : (shieldLaw k .right (p.turned.wall .right) (changeEnds M)) =
        (shieldLaw k .left (p.wall .left) M).map changeEnds :=
      (hs .left (p.wall .left) (hp.1 .left) M hMid).symm
    rw [e, e', hsplit, hsplit]
    change (shieldLaw k .left (p.turned.wall .left) (changeEnds M)).prod
        (shieldLaw k .right (p.turned.wall .right) (changeEnds M)) =
      Measure.map swapCE ((shieldLaw k .left (p.wall .left) M).prod
        (shieldLaw k .right (p.wall .right) M))
    rw [hR, hL]
    haveI : IsProbabilityMeasure (shieldLaw k .left (p.wall .left) M) :=
      (Measure.isProbabilityMeasure_map_iff hsh.aemeasurable).2 P1
    haveI : IsProbabilityMeasure (shieldLaw k .right (p.wall .right) M) :=
      (Measure.isProbabilityMeasure_map_iff hsh.aemeasurable).2 P2
    rw [Measure.map_prod_map _ _ hce hce, ← Measure.prod_swap,
      Measure.map_map (hce.prodMap hce) measurable_swap]
    rfl
  have hdraw : ∀ (lam : Measure Curve) (K : Kernel Curve Walks) [IsMarkovKernel K] [SFinite lam]
      (A : Set Shields), MeasurableSet A →
      (((lam ⊗ₘ K).map Prod.snd).map shields) A = ∫⁻ x, K x (shields ⁻¹' A) ∂lam := by
    intro lam K _ _ A hA
    rw [Measure.map_apply hshm hA, Measure.map_apply measurable_snd (hA.preimage hshm),
      Measure.compProd_apply (measurable_snd (hA.preimage hshm))]
    rfl
  have hshield : ρ'.map shields = (ρ.map shields).map swapCE := by
    refine Measure.ext fun A hA => ?_
    have hAm := hA.preimage hshm
    have h1 : AEMeasurable (fun x => p.turned.K k x (shields ⁻¹' A)) ν :=
      (Measure.measurable_coe hAm).comp_aemeasurable haemK'
    rw [Measure.map_apply measurable_swapCE hA, hdraw ν K1 A hA,
      hdraw μ K0 _ (measurable_swapCE hA)]
    calc ∫⁻ x, K1 x (shields ⁻¹' A) ∂ν = ∫⁻ x, p.turned.K k x (shields ⁻¹' A) ∂ν :=
          lintegral_congr_ae (hK1.mono fun x h => by simp only [h])
      _ = ∫⁻ M, p.turned.K k (changeEnds M) (shields ⁻¹' A) ∂μ := by
          rw [hν]
          exact lintegral_map' h1 hce.aemeasurable
      _ = ∫⁻ M, K0 M (shields ⁻¹' (swapCE ⁻¹' A)) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hKturn, hK0] with M h e
          have h2 := congrArg (fun m : Measure Shields => m A) h
          rw [Measure.map_apply hshm hA, Measure.map_apply measurable_swapCE hA,
            Measure.map_apply hshm (measurable_swapCE hA)] at h2
          rw [e]
          exact h2
  have hredprob' : ∀ᵐ S ∂ρ'.map shields, IsProbabilityMeasure (p.turned.redraw k S) :=
    hsafeρ'.mono fun S h => conj_redraw_prob hk hn' h
  obtain ⟨R1, hR1M, hR1⟩ := exists_markov_kernel_ae hred' hredprob'
  haveI := hR1M
  let R2 : Kernel (Curve × Walks) Curve := R1.comap (fun z => shields z.2) (hshm.comp measurable_snd)
  haveI : IsMarkovKernel R2 := by dsimp only [R2]; infer_instance
  have hmapsh : (ν ⊗ₘ K1).map (fun z => shields z.2) = ρ'.map shields := by
    rw [hρ', Measure.map_map hshm measurable_snd]
    rfl
  have hR2 : ∀ᵐ z ∂ν ⊗ₘ K1, R2 z = p.turned.redraw k (shields z.2) := by
    have h1 : ∀ᵐ S ∂(ν ⊗ₘ K1).map (fun z => shields z.2), R1 S = p.turned.redraw k S :=
      hmapsh ▸ hR1
    exact ae_of_ae_map (hshm.comp measurable_snd).aemeasurable h1
  let toUpd : (Curve × Walks) × Curve → Update := fun z => (z.1.1, z.1.2, z.2)
  have htoUpd : Measurable toUpd :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  set J' : Measure Update := ((ν ⊗ₘ K1) ⊗ₘ R2).map toUpd with hJ'
  haveI : IsProbabilityMeasure J' :=
    (Measure.isProbabilityMeasure_map_iff htoUpd.aemeasurable).2 inferInstance
  have hmold : Measurable Update.old := measurable_fst
  have hmdraws : Measurable Update.draws := measurable_fst.comp measurable_snd
  have hmnew : Measurable Update.new := measurable_snd.comp measurable_snd
  have hmpair : Measurable fun u : Update => (u.old, u.draws) := hmold.prodMk hmdraws
  have hpair' : J'.map (fun u => (u.old, u.draws)) = ν ⊗ₘ K1 := by
    rw [hJ', Measure.map_map hmpair htoUpd]
    change ((ν ⊗ₘ K1) ⊗ₘ R2).fst = ν ⊗ₘ K1
    exact Measure.fst_compProd _ _
  have hold' : J'.map Update.old = ν := by
    have h1 : J'.map Update.old = (J'.map (fun u => (u.old, u.draws))).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst hmpair]
      rfl
    rw [h1, hpair', Measure.fst_compProd]
  have hG1' : Given J' Update.old Update.draws (p.turned.K k) := by
    refine ⟨hmold.aemeasurable, hmdraws.aemeasurable, hold'.symm ▸ haemK',
      hold'.symm ▸ hKprob', fun A B hA hB => ?_⟩
    have h1 : J' {u | u.old ∈ A ∧ u.draws ∈ B} = (ν ⊗ₘ K1) (A ×ˢ B) := by
      rw [← hpair', Measure.map_apply hmpair (hA.prod hB)]
      rfl
    have h2 : AEMeasurable (fun x => p.turned.K k x B) (J'.map Update.old) :=
      hold'.symm ▸ (Measure.measurable_coe hB).comp_aemeasurable haemK'
    rw [h1, Measure.compProd_apply_prod hA hB,
      ← conj_setLIntegral_map hA h2 hmold.aemeasurable, hold']
    exact lintegral_congr_ae (ae_restrict_of_ae (hK1.mono fun x h => by simp only [h]))
  have hG2' : Given J' (fun u => (u.old, u.draws)) Update.new
      (fun xs => p.turned.redraw k (shields xs.2)) := by
    have hfm : AEMeasurable (fun xs : Curve × Walks => p.turned.redraw k (shields xs.2))
        (ν ⊗ₘ K1) :=
      (hmapsh.symm ▸ hred' : AEMeasurable (p.turned.redraw k)
        ((ν ⊗ₘ K1).map (fun z => shields z.2))).comp_aemeasurable
          (hshm.comp measurable_snd).aemeasurable
    refine ⟨hmpair.aemeasurable, hmnew.aemeasurable, hpair'.symm ▸ hfm, ?_, fun A B hA hB => ?_⟩
    · rw [hpair']
      have h1 : ∀ᵐ S ∂(ν ⊗ₘ K1).map (fun z => shields z.2),
          IsProbabilityMeasure (p.turned.redraw k S) := hmapsh.symm ▸ hredprob'
      exact ae_of_ae_map (hshm.comp measurable_snd).aemeasurable h1
    have h1 : J' {u | (u.old, u.draws) ∈ A ∧ u.new ∈ B} = ((ν ⊗ₘ K1) ⊗ₘ R2) (A ×ˢ B) := by
      have h0 : MeasurableSet {u : Update | (u.old, u.draws) ∈ A ∧ u.new ∈ B} :=
        (hmpair hA).inter (hmnew hB)
      rw [hJ', Measure.map_apply htoUpd h0]
      rfl
    have h2 : AEMeasurable (fun xs : Curve × Walks => p.turned.redraw k (shields xs.2) B)
        (J'.map (fun u => (u.old, u.draws))) :=
      hpair'.symm ▸ (Measure.measurable_coe hB).comp_aemeasurable hfm
    rw [h1, Measure.compProd_apply_prod hA hB,
      ← conj_setLIntegral_map hA h2 hmpair.aemeasurable, hpair']
    exact lintegral_congr_ae (ae_restrict_of_ae (hR2.mono fun z h => by simp only [h]))
  have hnew' : J'.map Update.new = ν := by
    refine Measure.ext fun B hB => ?_
    have h1 : J'.map Update.new B = ∫⁻ z, R2 z B ∂(ν ⊗ₘ K1) := by
      rw [hJ', Measure.map_map hmnew htoUpd]
      change ((ν ⊗ₘ K1) ⊗ₘ R2).snd B = _
      rw [Measure.snd_apply hB, Measure.compProd_apply (measurable_snd hB)]
      rfl
    have h2 : AEMeasurable (fun S => p.turned.redraw k S B)
        ((ν ⊗ₘ K1).map (fun z => shields z.2)) :=
      (Measure.measurable_coe hB).comp_aemeasurable (hmapsh.symm ▸ hred')
    have h3 : AEMeasurable (fun S => p.turned.redraw k S B) ((ρ.map shields).map swapCE) :=
      hshield ▸ (Measure.measurable_coe hB).comp_aemeasurable hred'
    have h4 : ν B = μ (changeEnds ⁻¹' B) := Measure.map_apply hce hB
    rw [h1, h4, hnewB _ (hce hB)]
    calc ∫⁻ z, R2 z B ∂(ν ⊗ₘ K1) = ∫⁻ z, p.turned.redraw k (shields z.2) B ∂(ν ⊗ₘ K1) :=
          lintegral_congr_ae (hR2.mono fun z h => by simp only [h])
      _ = ∫⁻ S, p.turned.redraw k S B ∂((ν ⊗ₘ K1).map (fun z => shields z.2)) :=
          (lintegral_map' h2 (hshm.comp measurable_snd).aemeasurable).symm
      _ = ∫⁻ S, p.turned.redraw k (swapCE S) B ∂(ρ.map shields) := by
          rw [hmapsh, hshield]
          exact lintegral_map' h3 measurable_swapCE.aemeasurable
      _ = ∫⁻ S, p.redraw k S (changeEnds ⁻¹' B) ∂(ρ.map shields) := by
          refine lintegral_congr_ae (hsafeρ.mono fun S h => ?_)
          change p.turned.redraw k (swapCE S) B = p.redraw k S (changeEnds ⁻¹' B)
          rw [conj_redraw hk hn h]
          exact Measure.map_apply hce hB
  exact ⟨J', ⟨inferInstance, hold', hmid', hG1', hG2'⟩, hnew'⟩

/-- Piece `conjugate` of node 9.4. -/
theorem conjugate (hk : ordinary k) (hs : EachSide k)
    (p : Profile) (hp : p.valid) (hn : p.one = none) :
    BijOn reverseLaw {μ | p.stationary k μ} {ν | p.turned.stationary k ν} := by
  have hflip : ∀ q : Profile, q.valid → q.turned.turned = q := by
    intro q hq
    have h1 : ∀ s : Side, (q.turned.turned).wall s = q.wall s := fun s => by
      have h2 : s.opp.opp = s := by cases s <;> rfl
      show ((q.wall s.opp.opp).flip).flip = q.wall s
      rw [h2]
      exact Wall.flip_flip (hq.1 s)
    have h3 : (q.turned.turned).one = q.one := by
      show (q.one.map Side.opp).map Side.opp = q.one
      cases q.one with
      | none => rfl
      | some s => cases s <;> rfl
    cases q
    simp only [Profile.turned, Profile.mk.injEq] at h1 h3 ⊢
    exact ⟨funext h1, h3, trivial⟩
  have hn' : p.turned.one = none := by simp [Profile.turned, hn]
  have hp' : p.turned.valid :=
    ⟨fun s => N7_2Algebra.Wall.valid_flip (hp.1 s.opp), fun h => absurd hn' h⟩
  refine ⟨fun μ hμ => conj_stationary hk hs hp hn hμ,
    fun μ _ ν _ h => ?_, fun ν hν => ?_⟩
  · have := congrArg reverseLaw h
    rwa [N6_5.reverseLaw_reverseLaw, N6_5.reverseLaw_reverseLaw] at this
  · have h := conj_stationary hk hs hp' hn' hν
    rw [hflip p hp] at h
    exact ⟨reverseLaw ν, h, N6_5.reverseLaw_reverseLaw ν⟩

end IGBlueprint.Lib.N9_4
