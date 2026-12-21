import IGBlueprint.Lib.N27_3BankOpening
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N27_3GateComplete
import IGBlueprint.Lib.N4_6Restart
import IGBlueprint.Lib.N4_6FlaredNest
import IGBlueprint.Lib.N22_1ForwardAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1ExitSeamSetup

/-!
# Node 27.3 — Universal Local Graph, Fiberwise Disintegration & Proper-to-Plane AC Transfer (`N27_3LocalGraph`)

Strict standard-only helper module (zero `sorry`s) providing the universal local-graph
and measure-theoretic transport theorems used by BOTH Persistence (`matchedIn → matchedOut`)
and First-Contact Localization (`firstAt → rule`):

1. `ae_bareGraph_of_launch`: generalizes `N4_6Restart.atOpening_transfer` to ANY valid
   `A : Launch` matching `idLaunch .bare` on a valid `Nest N`: the SINGLE FIXED bare-SLE
   graph function `G₀ : Fld N.middle.inside → Curve` (`atOpening N k .bare G₀` from `n4_6`
   conjunct 1) recovers `A.segment N p.1` from `A.localField N k p.2` for `paired k A.word`-a.e. `p`.
2. `through_through_of_firstTime_le` & `ae_bareGraph_of_opening_reference`: pushes
   `ae_bareGraph_of_launch` down through `o.reference k`, showing that for EVERY `A : Launch`
   with `A.word = o.word` whose inner cap lies inside `pt '' ball 0 o.R`, `G₀` recovers
   `A.segment N c` from `coordField N.middle.inside (localCoord A.embed) A.arg (chi k) h`
   for `o.reference k`-a.e. `(c, h)`.
3. `ae_of_given_ae_joint` & `map_ac_of_given_ac`: exact fiberwise disintegration transfer
   for `Given P F G K` (turning fiberwise a.e. conclusions on `K x` into unconditional `P`-a.e.
   conclusions for arbitrary jointly measurable predicates `S ⊆ X × Y`).
4. `exitJoint_local_ac_absolute`: for ANY proper domain `(U, m)` (`properData U m`),
   `exitWindow V U`, and compact window `O` (`insideCompactly O U`, `closure (points V) ⊆ points O`),
   uses `N22_1` (`exists_absolute_exit_with_source` + seam tilt + `h22 : N25_1.N22_1Hyp`
   uniqueness of `ExitPrescription`) to prove that `(exitJoint p m V U).map (fun x => (x.1, restrictField O x.2))`
   is absolutely continuous with respect to `(Q.prod Measure.count).map (fun x => ((absoluteSampler p F x).1.exitRay V, restrictField O (absoluteSampler p F x).2))`
   where `Q.map (entranceJoin p) = entrance p`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib N4_6 N4_6Restart N22_1 N20_0 N21_2 N25_2

/-! ## Section 1: Universal bare-SLE local graph on any matching `Launch` -/

/-- **Universal bare-SLE local graph on any matching `Launch` `A`**:
Given a valid `Nest N`, ANY bare-SLE opening graph `G₀ : Fld N.middle.inside → Curve`
(`atOpening N k .bare G₀`, supplied by `n4_6` conjunct 1), and ANY `A : Launch`
with `A.valid N` and `(idLaunch .bare).matchesOn N k A`, the SAME fixed function `G₀`
recovers `A.segment N p.1` from `A.localField N k p.2` for `paired k A.word`-a.e. `p`! -/
theorem ae_bareGraph_of_launch {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {A : Launch} (hA : A.valid N) (hmatch : (idLaunch .bare).matchesOn N k A)
    {G₀ : Fld N.middle.inside → Curve} (hG₀ : atOpening N k .bare G₀) :
    ∀ᵐ p ∂paired k A.word, G₀ (A.localField N k p.2) = A.segment N p.1 := by
  obtain ⟨hE, G', hG'm, hB_ag, hA_ag⟩ :=
    (n4_1 k hk.1).1 N (idLaunch .bare) A hN (idLaunch_valid hN ready_bare) hA hmatch
  let D : Set (Curve × Fld N.middle.inside) := {y | G₀ y.2 = G' y.2}
  have hDm : MeasurableSet D :=
    measurableSet_eq_fun (hG₀.1.comp measurable_snd) (hG'm.comp measurable_snd)
  have hexp_B : AEMeasurable (fun x : Curve × HField =>
      ((idLaunch .bare).segment N x.1, (idLaunch .bare).localField N k x.2)) (paired k .bare) :=
    ((aemeasurable_segment_curve hk.1 hN (idLaunch_valid hN ready_bare)).comp_measurable
      measurable_fst).prodMk
      ((measurable_localField hN (idLaunch_valid hN ready_bare) k).comp measurable_snd).aemeasurable
  have hexp_A : AEMeasurable (fun x : Curve × HField =>
      (A.segment N x.1, A.localField N k x.2)) (paired k A.word) :=
    ((aemeasurable_segment_curve hk.1 hN hA).comp_measurable measurable_fst).prodMk
      ((measurable_localField hN hA k).comp measurable_snd).aemeasurable
  have h1 : ∀ᵐ y ∂(idLaunch .bare).experiment N k, y ∈ D := by
    refine (ae_map_iff hexp_B hDm).2 ?_
    filter_upwards [hG₀.2, hB_ag.1, ae_paired_geom hk.1 ready_bare.1] with x hx hx' hg
    show G₀ ((idLaunch .bare).localField N k x.2) = G' ((idLaunch .bare).localField N k x.2)
    rw [hx', localField_id hN k .bare, hx, segment_id hN ready_bare hg.1 hg.2]
  have h2 : ∀ᵐ y ∂A.experiment N k, y ∈ D := hE.2.ae_le h1
  have h2' := (ae_map_iff hexp_A hDm).1 h2
  filter_upwards [h2', hA_ag.1] with x hx hx'
  exact hx.trans hx'

/-- Stopping a curve at `E₂` and then at `E₁` equals stopping at `E₁` whenever
`c.firstTime E₁ ≤ c.firstTime E₂` and `0 < c.firstTime E₂`. -/
theorem through_through_of_firstTime_le {c : Curve} {E₁ E₂ : Set Sph}
    (hE₁ : IsClosed E₁) (hE₂ : IsClosed E₂)
    (hle : c.firstTime E₁ ≤ c.firstTime E₂)
    (hpos : 0 < c.firstTime E₂) :
    (c.through E₂).through E₁ = c.through E₁ := by
  set τ₁ := c.firstTime E₁
  set τ₂ := c.firstTime E₂
  have hτ₁ : τ₁ ∈ unitInterval := N15_3G1Cut.firstTime_mem c E₁
  have hτ₂ : τ₂ ∈ unitInterval := N15_3G1Cut.firstTime_mem c E₂
  have hratio_mem : τ₁ / τ₂ ∈ unitInterval := ⟨div_nonneg hτ₁.1 hpos.le, (div_le_one hpos).2 hle⟩
  have hft : (c.through E₂).firstTime E₁ = τ₁ / τ₂ := by
    unfold Curve.firstTime
    by_cases hhit : ∃ t ∈ unitInterval, c.run t ∈ E₁
    · have hnonempty : {t ∈ unitInterval | c.run t ∈ E₁}.Nonempty := hhit
      have hτ₁_hit : c.run τ₁ ∈ E₁ := N4_6ClosedHit.first_hits hE₁ (by
        obtain ⟨t, ht, hE⟩ := hhit
        exact Set.not_disjoint_iff.2 ⟨c.run t, ⟨t, ht, rfl⟩, hE⟩)
      have hmem : τ₁ / τ₂ ∈ insert (1 : ℝ) {t ∈ unitInterval | (c.through E₂).run t ∈ E₁} := by
        refine Or.inr ⟨hratio_mem, ?_⟩
        unfold Curve.through
        rw [N1_1.part_run c hτ₂ hratio_mem, mul_div_cancel₀ _ hpos.ne']
        exact hτ₁_hit
      refine le_antisymm (csInf_le ⟨0, fun t ht => by
        rcases ht with rfl | ht; exact zero_le_one; exact ht.1.1⟩ hmem) ?_
      refine le_csInf ⟨1, Or.inl rfl⟩ fun t ht => ?_
      rcases ht with rfl | ⟨htI, htE⟩
      · exact hratio_mem.2
      · unfold Curve.through at htE
        rw [N1_1.part_run c hτ₂ htI] at htE
        have hτ₂t_I : τ₂ * t ∈ unitInterval := ⟨mul_nonneg hτ₂.1 htI.1, mul_le_one₀ hτ₂.2 htI.1 htI.2⟩
        have hle' : τ₁ ≤ τ₂ * t := csInf_le ⟨0, fun s hs => by
          rcases hs with rfl | hs; exact zero_le_one; exact hs.1.1⟩ (Or.inr ⟨hτ₂t_I, htE⟩)
        exact (div_le_iff₀' hpos).2 hle'
    · push_neg at hhit
      have hempty₁ : {t ∈ unitInterval | c.run t ∈ E₁} = ∅ := by
        ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        exact hhit t
      have hτ₁_one : τ₁ = 1 := by
        change sInf (insert 1 {t ∈ unitInterval | c.run t ∈ E₁}) = 1
        rw [hempty₁, insert_empty_eq, csInf_singleton]
      have hτ₂_one : τ₂ = 1 := le_antisymm hτ₂.2 (hτ₁_one ▸ hle)
      have hempty₂ : {t ∈ unitInterval | (c.through E₂).run t ∈ E₁} = ∅ := by
        ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro ht
        unfold Curve.through
        rw [N1_1.part_run c hτ₂ ht]
        exact hhit (τ₂ * t) ⟨mul_nonneg hτ₂.1 ht.1, mul_le_one₀ hτ₂.2 ht.1 ht.2⟩
      rw [hempty₂, insert_empty_eq, csInf_singleton, hτ₁_one, hτ₂_one, div_one]
  unfold Curve.through
  rw [hft, part_part_sub' c hτ₂ ⟨le_rfl, zero_le_one⟩ hratio_mem, mul_zero,
    mul_div_cancel₀ _ hpos.ne']

/-- **Universal bare-SLE local graph directly on `o.reference k`**:
For any `o : Opening` (`0 < o.R`) and any `A : Launch` with `A.word = o.word`, `A.valid N`,
`(idLaunch .bare).matchesOn N k A`, `MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * o.R)))`,
and `A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) o.R`,
the SINGLE FIXED bare-SLE graph function `G₀` (`atOpening N k .bare G₀`) satisfies:
for `o.reference k`-a.e. `(c, h)`:
`G₀ (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) h) = A.segment N c`! -/
theorem ae_bareGraph_of_opening_reference {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {o : Opening} (hoR : 0 < o.R)
    {A : Launch} (hAw : A.word = o.word) (hA : A.valid N)
    (hmatch : (idLaunch .bare).matchesOn N k A)
    (hmaps : MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * o.R))))
    (hinner : A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) o.R)
    {G₀ : Fld N.middle.inside → Curve} (hG₀ : atOpening N k .bare G₀)
    (hπ_m : AEMeasurable (fun x : Curve × HField =>
      (x.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) x.2)) (paired k o.word)) :
    ∀ᵐ p ∂o.reference k,
      G₀ (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) p.2) =
        A.segment N p.1 := by
  have hbase := ae_bareGraph_of_launch hk hN hA hmatch hG₀
  rw [hAw] at hbase
  have hcap_le : hCap (2 * o.R) ≤ hWin := fun w hw => (interior_subset hw).1
  have hA_mid_sub : points N.middle.inside ⊆ points N.outer.inside := fun z hz => by
    have := hN.2.2.2.2.2.2.1 ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwe⟩ := this
    exact OnePoint.coe_injective hwe ▸ hw
  have hA_inj_mid : InjOn (localCoord A.embed) (points N.middle.inside) := fun x hx y hy hxy => by
    have hx' : A.embed (pt x) ≠ pole := fun h =>
      hA.2.2.2.2.2.1 ⟨pt x, subset_closure ⟨x, hA_mid_sub hx, rfl⟩, h⟩
    have hy' : A.embed (pt y) ≠ pole := fun h =>
      hA.2.2.2.2.2.1 ⟨pt y, subset_closure ⟨y, hA_mid_sub hy, rfl⟩, h⟩
    have hpe : A.embed (pt x) = A.embed (pt y) :=
      (pt_value_eq_self hx').symm.trans ((congrArg pt hxy).trans (pt_value_eq_self hy'))
    exact pt_injective (hA.2.2.2.1 (subset_closure ⟨x, hA_mid_sub hx, rfl⟩)
      (subset_closure ⟨y, hA_mid_sub hy, rfl⟩) hpe)
  have hA_diff_mid : DifferentiableOn ℂ (localCoord A.embed) (points N.middle.inside) :=
    hA.2.2.2.2.2.2.1.mono hA_mid_sub
  have hA_cont_mid : ContinuousOn A.arg (points N.middle.inside) :=
    hA.2.2.2.2.2.2.2.1.1.mono hA_mid_sub
  have hE₁_cl : IsClosed (A.embed '' N.inner.edge.trace) := by
    have hcomp : IsCompact N.inner.edge.trace := N19_2.isCompact_trace N.inner.edge
    have hsub : N.inner.edge.trace ⊆ closure (onSphere N.outer.inside) :=
      ((subset_union_left.trans (hN.1.2.2.2.2.2.1.symm.subset.trans frontier_subset_closure)).trans
        (N4_1.closure_inner_subset hN))
    exact (hcomp.image_of_continuousOn (hA.2.2.1.mono hsub)).isClosed
  have hE₂_cl : IsClosed (outerCircle o.R) := isClosed_outerCircle o.R
  have hdisj : Disjoint (A.embed '' closure (onSphere N.inner.inside)) (outerCircle o.R) :=
    Set.disjoint_compl_right.mono_left hinner
  unfold Opening.reference
  refine ae_map_of_ae hπ_m ?_
  filter_upwards [hbase, ae_paired_geom hk.1 (hAw ▸ hA.1).1] with x hx hg
  -- 1. Field restriction identity:
  have hfld : coordField N.middle.inside (localCoord A.embed) A.arg (chi k)
      (restrictField (hCap (2 * o.R)) x.2) = A.localField N k x.2 :=
    coordField_restrict_ambient' hcap_le (chi k) hA_diff_mid hA_inj_mid hmaps hA_cont_mid x.2
  -- 2. Curve stopping identity: `x.1.firstTime (A.embed '' N.inner.edge.trace) ≤ x.1.firstTime (outerCircle o.R)`:
  have hsub_tr : (x.1.through (A.embed '' N.inner.edge.trace)).trace ⊆
      A.embed '' closure (onSphere N.inner.inside) :=
    N4_1.segment_trace_subset hN hA hg.1 hg.2
  have hdisj_Icc : Disjoint (x.1.run '' Icc 0 (x.1.firstTime (A.embed '' N.inner.edge.trace)))
      (outerCircle o.R) := by
    refine hdisj.mono_left ?_
    rintro _ ⟨t, ht, rfl⟩
    have hτ₁ := N15_3G1Cut.firstTime_mem x.1 (A.embed '' N.inner.edge.trace)
    by_cases h0 : x.1.firstTime (A.embed '' N.inner.edge.trace) = 0
    · have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
      rw [ht0, ← N1_1J.part_start x.1 0 (x.1.firstTime (A.embed '' N.inner.edge.trace))]
      exact hsub_tr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · have hpos : 0 < x.1.firstTime (A.embed '' N.inner.edge.trace) := lt_of_le_of_ne hτ₁.1 (Ne.symm h0)
      have hu_I : t / x.1.firstTime (A.embed '' N.inner.edge.trace) ∈ unitInterval :=
        ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).2 ht.2⟩
      have hrun : (x.1.through (A.embed '' N.inner.edge.trace)).run
          (t / x.1.firstTime (A.embed '' N.inner.edge.trace)) = x.1.run t := by
        unfold Curve.through
        rw [N1_1.part_run x.1 hτ₁ hu_I, mul_div_cancel₀ _ hpos.ne']
      exact hsub_tr ⟨t / x.1.firstTime (A.embed '' N.inner.edge.trace), hu_I, hrun⟩
  have hle_ft : x.1.firstTime (A.embed '' N.inner.edge.trace) ≤ x.1.firstTime (outerCircle o.R) :=
    le_firstTime_of_disjoint_Icc hE₂_cl (N15_3G1Cut.firstTime_mem x.1 _).2
      (N15_3G1Cut.firstTime_mem x.1 _).1 hdisj_Icc
  have hpos_ft₂ : 0 < x.1.firstTime (outerCircle o.R) := by
    have h0_mem : x.1.run 0 ∈ pt '' Metric.ball (0 : ℂ) o.R := by
      change x.1.start ∈ pt '' Metric.ball (0 : ℂ) o.R
      rw [hg.1]; exact ⟨0, Metric.mem_ball_self hoR, rfl⟩
    have hnot : x.1.run 0 ∉ outerCircle o.R := fun h => h h0_mem
    have hτ₂ := N15_3G1Cut.firstTime_mem x.1 (outerCircle o.R)
    refine lt_of_le_of_ne hτ₂.1 fun h0 => ?_
    have hhit : x.1.run (x.1.firstTime (outerCircle o.R)) ∈ outerCircle o.R := by
      by_contra hmiss
      have hdisj_all : Disjoint x.1.trace (outerCircle o.R) := by
        by_contra hnotd; exact hmiss (N4_6ClosedHit.first_hits hE₂_cl hnotd)
      have h1 : x.1.firstTime (outerCircle o.R) = 1 := by
        unfold Curve.firstTime
        have he : {t ∈ unitInterval | x.1.run t ∈ outerCircle o.R} = ∅ := by
          ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro ht hE; exact Set.disjoint_left.1 hdisj_all ⟨t, ht, rfl⟩ hE
        rw [he, insert_empty_eq, csInf_singleton]
      linarith
    rw [← h0] at hhit; exact hnot hhit
  have hseg : A.segment N (x.1.through (outerCircle o.R)) = A.segment N x.1 := by
    unfold Launch.segment
    rw [through_through_of_firstTime_le hE₁_cl hE₂_cl hle_ft hpos_ft₂]
  rw [hfld, hseg]
  exact hx

/-! ## Section 2: Fiberwise disintegration transfer for `Given` -/

/-- If `Given P F G K` holds on a probability space `P`, and `S ⊆ X × Y` is a measurable
joint event such that for `(P.map F)`-a.e. `x`, `K x`-a.e. `y` satisfies `(x, y) ∈ S`,
then `P`-a.e. `ω` satisfies `(F ω, G ω) ∈ S`! -/
theorem ae_of_given_ae_joint {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {S : Set (X × Y)} (hSm : MeasurableSet S)
    (hfib : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, (x, y) ∈ S) :
    ∀ᵐ ω ∂P, (F ω, G ω) ∈ S := by
  obtain ⟨hFm, hGm, hKm, hKprob, hRect⟩ := hG
  -- Replace `K` by a genuine Markov kernel `κ : Kernel X Y` equal to `K` `(P.map F)`-a.e.!
  let μX : Measure X := P.map F
  haveI : IsProbabilityMeasure μX := Measure.isProbabilityMeasure_map hFm
  let K' : X → Measure Y := fun x =>
    if IsProbabilityMeasure (hKm.mk K x) then hKm.mk K x else P.map G
  haveI : IsProbabilityMeasure (P.map G) := Measure.isProbabilityMeasure_map hGm
  have hK'_m : Measurable K' := by
    refine Measurable.ite ?_ hKm.measurable_mk measurable_const
    have hset : {x : X | IsProbabilityMeasure (hKm.mk K x)} =
        (fun x => hKm.mk K x univ) ⁻¹' {1} := by
      ext x; simp only [mem_setOf_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
    rw [hset]
    exact (Measure.measurable_coe MeasurableSet.univ).comp hKm.measurable_mk (measurableSet_singleton 1)
  have hK'_ae : K' =ᵐ[μX] K := by
    filter_upwards [hKm.ae_eq_mk, hKprob] with x hmk hpr
    have hpr' : IsProbabilityMeasure (hKm.mk K x) := hmk ▸ hpr
    simp [K', hpr', hmk]
  let κ : Kernel X Y := ⟨K', hK'_m⟩
  haveI : IsMarkovKernel κ := ⟨fun x => by
    change IsProbabilityMeasure (K' x)
    dsimp only [K']; split_ifs with h; exact h; exact inferInstance⟩
  -- Prove `P.map (fun ω => (F ω, G ω)) = μX ⊗ₘ κ` via `Measure.ext_prod`!
  have hjoint : P.map (fun ω => (F ω, G ω)) = μX ⊗ₘ κ := by
    refine Measure.ext_prod fun A B hAm hBm => ?_
    rw [Measure.map_apply_of_aemeasurable (hFm.prodMk hGm) (hAm.prod hBm),
      Measure.compProd_apply_prod hAm hBm]
    have hpre : (fun ω => (F ω, G ω)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ B} := rfl
    rw [hpre, hRect A B hAm hBm]
    rw [← setLIntegral_map_of_aemeasurable hAm ((Measure.measurable_coe hBm).comp hK'_m) hFm]
    refine setLIntegral_congr_fun_ae (hFm.nullMeasurableSet_preimage hAm) ?_
    filter_upwards [ae_of_ae_map hFm hK'_ae] with ω hω _
    exact (congrArg (fun ν : Measure Y => ν B) hω).symm
  -- Evaluate `P.map (F, G) Sᶜ = (μX ⊗ₘ κ) Sᶜ = ∫⁻ x, κ x {y | (x, y) ∉ S} ∂μX = 0`!
  have hnull : P.map (fun ω => (F ω, G ω)) Sᶜ = 0 := by
    rw [hjoint, Measure.compProd_apply hSm.compl]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hSm.compl)).2 ?_
    filter_upwards [hfib, hK'_ae] with x hxf hxK
    have hEq : κ x = K x := hxK
    rw [hEq]
    exact ae_iff.1 hxf
  have hcompl := ae_iff.2 (show P ((fun ω => (F ω, G ω)) ⁻¹' Sᶜ) = 0 by
    rwa [← Measure.map_apply_of_aemeasurable (hFm.prodMk hGm) hSm.compl])
  exact hcompl

/-- Special case: if `Given P F G K` and `K x ≪ μ₀` for `(P.map F)`-a.e. `x` (with a fixed `μ₀`),
then unconditionally `P.map G ≪ μ₀`! -/
theorem map_ac_of_given_ac {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} {μ₀ : Measure Y}
    (hG : Given P F G K) (hac : ∀ᵐ x ∂P.map F, K x ≪ μ₀) :
    P.map G ≪ μ₀ := by
  intro B hB
  obtain ⟨B', hBB', hB'm, hμB'⟩ := exists_measurable_superset_of_null hB
  refine measure_mono_null hBB' ?_
  have hfib : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, (x, y) ∈ (univ ×ˢ B'ᶜ) := by
    filter_upwards [hac] with x hx
    have h0 : K x B' = 0 := hx hμB'
    exact (ae_iff.2 (by simpa using h0)).mono fun y hy => ⟨trivial, hy⟩
  have hae := ae_of_given_ae_joint hG (MeasurableSet.univ.prod hB'm.compl) hfib
  rw [Measure.map_apply_of_aemeasurable hG.2.1 hB'm]
  exact ae_iff.1 (hae.mono fun ω hω => hω.2)

/-! ## Section 3: Local absolute continuity of proper `exitJoint` w.r.t. whole-plane `entrance p` -/

/-- **Proper-to-plane local AC transfer (`exitJoint` → `entrance p`)**:
For ANY proper domain `(U, m)` (`properData U m`), ANY `exitWindow V U`, and ANY compact window `O`
with `insideCompactly O U` and `closure (points V) ⊆ points O`, using `h22 : N25_1.N22_1Hyp`
(uniqueness of `ExitPrescription p m V`), there exist a probability space `(EntranceSample, Q)`
and measurable `F : EntranceSample → PlaneField` with `Q.map (entranceJoin p) = entrance p` and
`∀ᵐ x ∂Q, reduceField p.r (F x) = reduceField p.r x.2` such that:
`(exitJoint p m V U).map (fun x => (x.1, restrictField O x.2))` is **absolutely continuous**
with respect to `(Q.prod Measure.count).map (fun x => ((absoluteSampler p F x).1.exitRay V, restrictField O (absoluteSampler p F x).2))`! -/
theorem exitJoint_local_ac_absolute {p : Seed} (hp : p.good) {U V O : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hV : exitWindow V U)
    (hOU : insideCompactly O U) (hVO : closure (points V) ⊆ points O)
    (h22 : N25_1.N22_1Hyp) :
    ∃ (Q : Measure N21_2.EntranceSample) (_ : IsProbabilityMeasure Q)
      (F : N21_2.EntranceSample → PlaneField),
      Measurable F ∧ Q.map (entranceJoin p) = entrance p ∧
      (∀ᵐ x ∂Q, reduceField p.r (F x) = reduceField p.r x.2) ∧
      (exitJoint p m V U).map (fun x => (x.1, restrictField O x.2)) ≪
        (Q.prod (Measure.count : Measure ℤ)).map (fun x =>
          ((absoluteSampler p F x).1.exitRay V, restrictField O (absoluteSampler p F x).2)) := by
  have hUne : (points U).Nonempty := ⟨0, hU.2.2.1⟩
  have hKne : (closure (points V)).Nonempty := ⟨0, subset_closure hV.1⟩
  have hOU_le : O ≤ U := fun z hz => hOU.2 (subset_closure hz)
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 hKne hVO hOU_le
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP₀
  let h_norm := GermSplit.gsRec h₀
  have hh_norm : IsNormalizedWPGFF h_norm P₀ := GermSplit.isNormalized_gsRec hh₀
  obtain ⟨Q, hQ, F, hF, hJoin, hRed, hS, hField⟩ :=
    exists_absolute_exit_with_source p hp hV hh_norm.1
  letI := hQ
  let S_base := Q.prod (Measure.count : Measure ℤ)
  let S_sc := ENNReal.ofReal p.r • S_base
  let I_abs := absoluteSampler p F
  let S : Measure (PlaneRay × PlaneField) := S_sc.map (fun x => ((I_abs x).1.exitRay V, (I_abs x).2))
  -- Build the tilted proper exit law `J` from `S` (exact construction of `forward_absolute_exit_graph`),
  -- verify `ExitPrescription p m V J`, and extract `J.map (·.1, restrictDist G.A ·.2) ≪ S.map (·.1, restrictDist G.A ·.2)`!
  haveI : SigmaFinite S := hS.1
  have hSc : ∀ᵐ x ∂S, x.1 ∈ planeCont := hS.2.1.mono fun x hx => continuous_stopped_plane hx.1 hx.2.1
  obtain ⟨Lw, hLw, Lp, hLp, hLwG, hLpG⟩ := exists_fixed_seam_kernels hh_norm.1 G hU.1.2 hU.2.2.2.2
  letI := hLw; letI := hLp
  let W₀ := (P₀.prod volume).map (model 1 h_norm)
  let P_prop := gffLaw U m
  have hm_loc : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  letI : IsProbabilityMeasure P_prop := isProbabilityMeasure_gffLaw hU.1.2 hm_loc
  let W := W₀.map (restrictDist G.A)
  let Q_prop := P_prop.map (restrictDist G.A)
  haveI : SigmaFinite W := sigmaFinite_local_unpinned hh_norm.1.measurable (G.A_nonempty hKne)
  have hWne : (points G.W).Nonempty := (G.A_nonempty hKne).mono G.A_W
  have hEq₁ := proper_equiv_ref hU.1.2 hU.2.2.2.2
    (fun z hz => G.WU.2 (subset_closure hz)) G.AW.1 G.AW.2 hWne
  have hEq₂ := unpinned_local_equiv G.Wbounded hWne G.AW hh_norm.1
  change Equivalent ((gffLaw U m).map (restrictField G.A)) ((gffLaw G.W (fun _ => 0)).map (restrictField G.A)) at hEq₁
  rw [show (restrictField (U := U) G.A) = restrictDist G.A from funext (restrictField_eq G.A_U),
      show (restrictField (U := G.W) G.A) = restrictDist G.A from funext (restrictField_eq G.A_W)] at hEq₁
  have hEq : Equivalent Q_prop W := ⟨hEq₁.1.trans hEq₂.2, hEq₂.1.trans hEq₁.2⟩
  let d : Fld G.A → ℝ≥0∞ :=
    ((Q_prop.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y))) ∘ restrictDist G.Y
  have hd : Measurable d := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist _)
  let E (x : PlaneRay × PlaneField) : PlaneCode × PlaneField := (encodePlane x.1, x.2)
  let D (x : PlaneCode × PlaneField) : PlaneRay × PlaneField := (decodePlane x.1, x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := S.map E
  have hBD : B.map D = S := by
    have hDE : D ∘ E =ᵐ[S] id := hSc.mono fun x hx =>
      Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE, Measure.map_congr hDE, Measure.map_id]
  haveI : SigmaFinite B := by apply SigmaFinite.of_map _ hD.aemeasurable; rw [hBD]; infer_instance
  let R (z : PlaneCode × PlaneField) := (D z).1
  let FA (z : PlaneCode × PlaneField) := restrictDist G.A (D z).2
  have hR : Measurable R := measurable_fst.comp hD
  have hFA : Measurable FA := (measurable_restrictDist G.A).comp (measurable_snd.comp hD)
  have hBc : ∀ᵐ z ∂B, R z ∈ planeCont := ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hSc)
  have hObs : B.map FA = W := by
    change B.map ((restrictDist G.A ∘ Prod.snd) ∘ D) = W
    rw [← Measure.map_map ((measurable_restrictDist G.A).comp measurable_snd) hD, hBD,
      ← Measure.map_map (measurable_restrictDist G.A) measurable_snd, hField]
  let τ₀ (e : PlaneRay) := min 0 (e.exitTime V)
  have hBRay : B.map R = S.map Prod.fst := by
    change B.map (Prod.fst ∘ D) = _; rw [← Measure.map_map measurable_fst hD, hBD]
  have hRayGeom : ∀ᵐ e ∂S.map Prod.fst, e ∈ planeCont ∧ e.stoppedAt V := by
    rw [← hBRay]
    exact ae_map_continuous_ray_sigmaFinite hR.aemeasurable hBc
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hSc.and (hS.2.1.mono fun x hx => hx.1))))
  have hτ₀ := exit_clock_recordStop hRayGeom 0
  have hCert₀ := forward_exit_certificates hh_norm G hV hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hS hτ₀
    (ae_of_all _ fun x => min_le_right _ _)
  have hSnonzero : S ≠ 0 := by
    intro h0
    have hW0 : W₀ = 0 := by
      change (P₀.prod volume).map (model 1 h_norm) = 0; rw [← hField, h0, Measure.map_zero]
    obtain ⟨α, hα⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor
      (show (points (⊤ : Window)).Nonempty from univ_nonempty)
    have hUnit := unpinned_mass_one (P := P₀) hh_norm.1.measurable hα
    rw [show (P₀.prod volume).map (model 1 h_norm) = W₀ from rfl, hW0, Measure.map_zero] at hUnit
    have he := congrArg (fun μ : Measure ℝ => μ (Icc 0 1)) hUnit
    rw [Real.volume_Icc] at he; norm_num at he
  haveI : NeZero S := ⟨hSnonzero⟩
  obtain ⟨_, K₀, hK₀, hK₀G, hCertificates⟩ := hCert₀
  obtain ⟨x₀, hx₀⟩ := hCertificates.exists
  have hLpFull : Given P_prop (restrictDist G.A) id (G.properGlue Lp) := hx₀.2.1
  have hRN : Q_prop.rnDeriv W =ᵐ[W] d := hx₀.2.2.2.1
  have hDensity : d ∘ FA =ᵐ[B] Q_prop.rnDeriv W ∘ FA :=
    ae_of_ae_map hFA.aemeasurable (hObs.symm ▸ hRN.symm)
  haveI : SigmaFinite (B.map FA) := hObs.symm ▸ inferInstance
  haveI : IsProbabilityMeasure Q_prop :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist G.A).aemeasurable).2 inferInstance
  let T := B.withDensity (d ∘ FA)
  have hTeq : T = B.withDensity (Q_prop.rnDeriv W ∘ FA) := withDensity_congr_ae hDensity
  obtain ⟨hT, hTmap, hTac⟩ := tilt_to_observation hFA (show Q_prop ≪ B.map FA from hObs.symm ▸ hEq.1)
  rw [hObs, ← hTeq] at hT hTmap hTac
  letI := hT
  have hTRev : B ≪ T := by
    rw [hTeq]
    have hPos : ∀ᵐ y ∂B.map FA, Q_prop.rnDeriv W y ≠ 0 :=
      hObs.symm ▸ (Measure.rnDeriv_pos' hEq.2).mono fun _ hz => hz.ne'
    exact withDensity_absolutelyContinuous' ((Measure.measurable_rnDeriv Q_prop W).comp hFA).aemeasurable
      (ae_of_ae_map hFA.aemeasurable hPos)
  let Jraw := T ⊗ₘ (G.properGlue Lp).comap FA hFA
  let I_emb (z : (PlaneCode × PlaneField) × Fld U) : ExitPair U := (R z.1, z.2)
  let J := Jraw.map I_emb
  have hIm : Measurable I_emb := (hR.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure Jraw := inferInstance
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hIm.aemeasurable).2 inferInstance
  have hJfield : J.map Prod.snd = P_prop := by
    rw [Measure.map_map measurable_snd hIm]
    exact given_resample_marginal hFA (measurable_restrictDist G.A) (G.properGlue Lp) hLpFull hTmap
  have hJfst : Jraw.map Prod.fst = T := Measure.fst_compProd _ _
  have hJRay : J.map Prod.fst = T.map R := by
    rw [Measure.map_map measurable_fst hIm]
    change Jraw.map (R ∘ Prod.fst) = _
    rw [← Measure.map_map hR measurable_fst, hJfst]
  have hSRayAC : S.map Prod.fst ≪ J.map Prod.fst := by rw [← hBRay, hJRay]; exact hTRev.map hR
  have hLift : ∀ {q : PlaneRay × PlaneField → Prop}, (∀ᵐ x ∂S, q x) → ∀ᵐ z ∂Jraw, q (D z.1) :=
    fun hq => ae_of_ae_map measurable_fst.aemeasurable
      (hJfst.symm ▸ hTac.ae_le (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hq)))
  have hIc : ∀ᵐ z ∂Jraw, (I_emb z).1 ∈ planeCont := hLift hSc
  have hJgeo : ∀ᵐ x ∂J, x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ = 0 → x.1.passiveTo (x.1.exitTime V)) :=
    ae_map_continuous_pair_sigmaFinite hIm.aemeasurable hIc (hLift hS.2.1)
  have hJ_pres : ExitPrescription p m V J := by
    refine ⟨?_, hJgeo, ?_⟩
    · apply (gff_iff hm_loc).2
      refine ⟨inferInstance, measurable_snd, ?_⟩
      apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq (isZeroBoundaryGFF_gffLaw hU.1.2 hm_loc)
        ((measurable_sub_fld _).comp measurable_snd)
      rw [← Measure.map_map (measurable_sub_fld _) measurable_snd, hJfield]
    · intro τ hτ
      have hRayBound : ∀ᵐ e ∂J.map Prod.fst, τ e ≤ e.exitTime V := by
        rw [Measure.map_map measurable_fst hIm]
        exact ae_map_continuous_ray_sigmaFinite (hR.comp measurable_fst).aemeasurable hIc
          (ae_of_ae_map hIm.aemeasurable hτ.2)
      have hSbound : ∀ᵐ x ∂S, τ x.1 ≤ x.1.exitTime V :=
        ae_of_ae_map measurable_fst.aemeasurable (hSRayAC.ae_le hRayBound)
      obtain ⟨hFin, K, hK, hGiven, hCert⟩ :=
        forward_exit_certificates hh_norm G hV hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hS
          (recordStop_mono_ac hSRayAC hτ.1) hSbound
      letI := hK
      let H₀ := markedObservation τ
      let Hraw := H₀ ∘ D
      have hHraw : AEMeasurable Hraw B := (hBD.symm ▸ hGiven.1).comp_measurable hD
      let H := hHraw.mk Hraw
      have hHm := hHraw.measurable_mk
      have hHlaw : B.map H = S.map H₀ := by
        rw [Measure.map_congr hHraw.ae_eq_mk.symm,
          ← AEMeasurable.map_map_of_aemeasurable (hBD.symm ▸ hGiven.1) hD.aemeasurable, hBD]
      letI : SigmaFinite (B.map H) := hHlaw.symm ▸ hFin
      have hGivenB := given_pull_ae hD K (hBD.symm ▸ hGiven)
      let K' := K.map (restrictDist G.A)
      letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ (measurable_restrictDist G.A)
      have hGivenB' := N20_0.given_kernel_congr
        (N29_2.given_comp_output hGivenB (measurable_restrictDist G.A))
        (ae_of_all _ fun z => (Kernel.map_apply K (measurable_restrictDist G.A) z).symm)
      have hGivenH : Given B H FA K' := RMk.given_congr hGivenB' hHraw.ae_eq_mk EventuallyEq.rfl
      have hObsH : H =ᵐ[B] fun x => (τ (R x), (R x).absolute (τ (R x))) := hHraw.ae_eq_mk.symm
      have hPath : ∀ᵐ x ∂B, ∃ Q₁ : Measure (Fld U), IsProbabilityMeasure Q₁ ∧
          Given Q₁ (restrictDist G.A) id (G.properGlue Lp) ∧
          (∃ M : Fld U, (R x).grounded p m (τ (R x)) M ∧ ∀ φ : Test U,
            0 ≤ greenCov (points U \ (R x).trace (τ (R x))) φ φ ∧
            Q₁.map (fun g => g φ) = gaussianReal (M φ) (greenCov (points U \ (R x).trace (τ (R x))) φ φ).toNNReal) ∧
          ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ (K' (H x)).withDensity d = c • Q₁.map (restrictDist G.A) := by
        filter_upwards [ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hCert), hObsH,
          ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hS.2.1), ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hSbound)]
          with x hx hr hg hb
        obtain ⟨_, _, _, _, Q₁, hQ₁, hL₁, ⟨M, hM, hEval⟩, c, hc, hSeam⟩ := hx
        have hGeo := N30_1PastGeometry.geometricTo_mono hg.2.1.1 hb
        let D' : Window := ⟨points U \ (R x).trace (τ (R x)),
          U.isOpen.sdiff (isClosed_trace (R x) _ hGeo.1 hGeo.2.2.1)⟩
        have hDV : D' ≤ U := sdiff_subset
        have hnon (φ : Test U) : 0 ≤ greenCov (points U \ (R x).trace (τ (R x))) φ φ := by
          rw [← show points D' = points U \ (R x).trace (τ (R x)) from rfl]
          change 0 ≤ QuantumZipper.zeroGFFTestCov D' φ φ
          rw [N30_2AmbientCov.ambient_cov_eq_inner hU.1.2 hDV]
          exact real_inner_self_nonneg
        refine ⟨Q₁, hQ₁, hL₁, ⟨M, hM, fun φ => ⟨hnon φ, hEval φ⟩⟩, ENNReal.ofReal c,
          ENNReal.ofReal_ne_zero_iff.2 hc, ENNReal.ofReal_ne_top, ?_⟩
        change H x = H₀ (D x) at hr
        rw [show K' = K.map (restrictDist G.A) from rfl, Kernel.map_apply _ (measurable_restrictDist G.A), hr]
        exact hSeam
      exact forward_exit_given_of_seam hR hBc hFA hHm hGivenH (G.properGlue Lp) hd hObsH hPath hT hτ.1.1
  -- By `h22` uniqueness of `ExitPrescription p m V`, `J = exitJoint p m V U`!
  have huniq := (h22 p U m hp hU).1 V hV |>.1
  have hJ_eq : J = exitJoint p m V U :=
    huniq.unique hJ_pres (Classical.epsilon_spec huniq.exists)
  -- Now extract `J.map (·.1, restrictDist G.A ·.2) ≪ S.map (·.1, restrictDist G.A ·.2)`!
  have hRet : ∀ᵐ z ∂Jraw, restrictDist G.A z.2 = FA z.1 :=
    resample_retains_observation hFA (measurable_restrictDist G.A) hTmap (G.properGlue Lp) hLpFull
  have hprojA_m : Measurable (fun x : ExitPair U => (x.1, restrictDist G.A x.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hprojA_S_m : Measurable (fun x : PlaneRay × PlaneField => (x.1, restrictDist G.A x.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hJ_mapA : J.map (fun x => (x.1, restrictDist G.A x.2)) = T.map (fun z => (R z, FA z)) := by
    rw [show J = Jraw.map I_emb from rfl, Measure.map_map hprojA_m hIm]
    have hcongr : (fun z : (PlaneCode × PlaneField) × Fld U => (R z.1, restrictDist G.A z.2)) =ᵐ[Jraw]
        (fun z => (R z.1, FA z.1)) := hRet.mono fun z hz => Prod.ext rfl hz
    rw [Measure.map_congr hcongr]
    change Jraw.map ((fun z => (R z, FA z)) ∘ Prod.fst) = _
    rw [← Measure.map_map (hR.prodMk hFA) measurable_fst, hJfst]
  have hS_mapA : B.map (fun z => (R z, FA z)) = S.map (fun x => (x.1, restrictDist G.A x.2)) := by
    change B.map ((fun x : PlaneRay × PlaneField => (x.1, restrictDist G.A x.2)) ∘ D) = _
    rw [← Measure.map_map hprojA_S_m hD, hBD]
  have hAC_A : J.map (fun x => (x.1, restrictDist G.A x.2)) ≪
      S.map (fun x => (x.1, restrictDist G.A x.2)) := by
    rw [hJ_mapA, ← hS_mapA]
    exact hTac.map (hR.prodMk hFA)
  -- Restrict from `G.A` to `O` (`G.OA : O ≤ G.A`) and drop the positive scalar `ENNReal.ofReal p.r`!
  have hres_OA : Measurable (fun x : PlaneRay × Fld G.A => (x.1, restrictField O x.2)) :=
    measurable_fst.prodMk ((N25_2.measurable_restrictField G.OA).comp measurable_snd)
  have hJ_O : J.map (fun x => (x.1, restrictField O x.2)) =
      (J.map (fun x => (x.1, restrictDist G.A x.2))).map (fun x => (x.1, restrictField O x.2)) := by
    rw [Measure.map_map hres_OA hprojA_m]
    congr 1; funext x; refine Prod.ext rfl ?_
    rw [← restrictField_eq G.A_U]
    exact N25_2.fld_ext fun φ => by
      rw [N4_7.restrictField_apply hOU_le, N4_7.restrictField_apply G.OA,
        N4_7.restrictField_apply G.A_U]
      congr 1; ext z; simp [TestFunction.monoCLM_apply]
  have hS_O : S.map (fun x => (x.1, restrictField O x.2)) =
      (S.map (fun x => (x.1, restrictDist G.A x.2))).map (fun x => (x.1, restrictField O x.2)) := by
    rw [Measure.map_map hres_OA hprojA_S_m]
    congr 1; funext x; refine Prod.ext rfl ?_
    rw [← restrictField_eq (fun _ _ => trivial : G.A ≤ ⊤)]
    exact N25_2.fld_ext fun φ => by
      rw [N4_7.restrictField_apply (fun _ _ => trivial : O ≤ ⊤), N4_7.restrictField_apply G.OA,
        N4_7.restrictField_apply (fun _ _ => trivial : G.A ≤ ⊤)]
      congr 1; ext z; simp [TestFunction.monoCLM_apply]
  have hAC_O : J.map (fun x => (x.1, restrictField O x.2)) ≪ S.map (fun x => (x.1, restrictField O x.2)) := by
    rw [hJ_O, hS_O]; exact hAC_A.map hres_OA
  -- Finally, unfold `S = (ENNReal.ofReal p.r • S_base).map ...`:
  have hI_m : Measurable I_abs := measurable_absoluteSampler p hF
  have hc_S : ∀ᵐ x ∂S_sc, (I_abs x).1 ∈ planeCont :=
    ae_of_all _ fun x => liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  have hMap_S : AEMeasurable (fun x => ((I_abs x).1.exitRay V, (I_abs x).2)) S_sc :=
    (aemeasurable_exitRay (measurable_fst.comp hI_m) hc_S V).prodMk (measurable_snd.comp hI_m).aemeasurable
  have hO_m : Measurable (fun x : PlaneRay × PlaneField => (x.1, restrictField O x.2)) :=
    measurable_fst.prodMk ((N25_2.measurable_restrictField (fun _ _ => trivial : O ≤ ⊤)).comp measurable_snd)
  have hS_eq_base : S.map (fun x => (x.1, restrictField O x.2)) =
      ENNReal.ofReal p.r • S_base.map (fun x => ((I_abs x).1.exitRay V, restrictField O (I_abs x).2)) := by
    dsimp only [S, S_sc]
    rw [AEMeasurable.map_map_of_aemeasurable hO_m.aemeasurable hMap_S]
    have hMap_base : AEMeasurable (fun x => ((I_abs x).1.exitRay V, restrictField O (I_abs x).2)) S_base :=
      ((aemeasurable_exitRay (measurable_fst.comp hI_m)
        (ae_of_all _ fun x => liftRay_cont (decodePlane_cont (x.1.1 0).1) _) V).prodMk
        (((N25_2.measurable_restrictField (fun _ _ => trivial : O ≤ ⊤)).comp
          (measurable_snd.comp hI_m)).aemeasurable))
    exact Measure.map_smul _ hMap_base
  refine ⟨Q, hQ, F, hF, hJoin, hRed, ?_⟩
  rw [← hJ_eq]
  refine hAC_O.trans ?_
  rw [hS_eq_base]
  exact Measure.smul_absolutelyContinuous

end IGBlueprint.Lib.N27_3
