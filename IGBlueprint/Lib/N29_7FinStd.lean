import IGBlueprint.Lib.N29_7FinRec
import IGBlueprint.Lib.N28_4FinAlign
import IGBlueprint.Lib.N27_1FinUni

/-! A pair of rays may be placed on a standard space, so that almost sure facts on the first ray of a
pair hold for almost every canonical ray. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N28_4Fin

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray}

/-- The standard space of a pair. -/
abbrev Pairs := PlaneField × (Fin 2 → PlaneRay)

/-- The field seen by one ray. -/
def seenField (p : Seed) (θ : Fin 2 → ℝ) (i : Fin 2) (g : PlaneField) : PlaneField := moveField ⊤ 0 (θ i * p.σ) g

theorem measurable_seenField (i : Fin 2) : Measurable (seenField p θ i) :=
  N28_2Fin.measurable_moveField fun w _ => by rw [points_top]; trivial

theorem exists_std_pair (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∃ (P' : Measure Pairs) (γ' : Pairs → Fin 2 → Ray), StdAe P' ∧ IsProbabilityMeasure P' ∧
      conicPair p P' θ Prod.fst γ' ∧ P'.map (fun ω => ω.2 0) = p.rayLaw ∧
      ∀ᵐ ω ∂P', ∃ j : ℤ, γ' ω 0 = ((ω.2 0).addIndex j).sequence := by
  have hs := fun i => sample_ray hp hk hg i
  obtain ⟨hfit, hP, hh, hsam, hind⟩ := hg
  choose e hlaw he using hs
  have hem : ∀ i, AEMeasurable (e i) P := fun i => measurable_fst.comp_aemeasurable (hlaw i).1
  have hhm : AEMeasurable (β := PlaneField) h P := hh.1
  set R : Ω → Pairs := fun x => (hhm.mk h x, fun i => (hem i).mk (e i) x) with hR
  have hRm : Measurable R := hhm.measurable_mk.prodMk (measurable_pi_iff.2 fun i => (hem i).measurable_mk)
  have hRe : ∀ᵐ x ∂P, R x = (h x, fun i => e i x) := by
    filter_upwards [hhm.ae_eq_mk, ae_all_iff.2 fun i => (hem i).ae_eq_mk] with x h1 h2
    exact Prod.ext h1.symm (funext fun i => (h2 i).symm)
  have hmapF : ∀ {E : Type} [MeasurableSpace E] {f : Pairs → E}, Measurable f →
      (P.map R).map f = P.map fun x => f (h x, fun i => e i x) := by
    intro E _ f hf
    rw [Measure.map_map hf hRm]
    exact Measure.map_congr (hRe.mono fun x hx => congrArg f hx)
  have hm : ∀ i, Measurable fun ω : Pairs => (ω.2 i, reduceField p.r (seenField p θ i ω.1)) := fun i =>
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_reduceField p.r).comp ((measurable_seenField i).comp measurable_fst))
  have hl : ∀ i, (P.map R).map (fun ω => (ω.2 i, reduceField p.r (seenField p θ i ω.1))) = entrance p := fun i => by
    rw [hmapF (hm i)]; exact (hlaw i).2
  have hray : ∀ i, (P.map R).map (fun ω => ω.2 i) = p.rayLaw := fun i => by
    rw [← N24_5.Closed.map_fst_entrance hp, ← hl i, Measure.map_map measurable_fst (hm i)]; rfl
  have hP' : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 hP
  have hae : ∀ (i : Fin 2) {Q : PlaneRay → Prop}, (∀ᵐ a ∂p.rayLaw, Q a) → ∀ᵐ ω ∂P.map R, Q (ω.2 i) := by
    intro i Q hQ
    rw [← hray i] at hQ
    exact ae_of_ae_map ((measurable_pi_apply i).comp measurable_snd).aemeasurable hQ
  have hN := ae_ray_nice hp hk
  have hgc : ∀ᵐ a ∂p.rayLaw, a.generated ∧ Continuous a.X := hN.mono fun a ha => ⟨ha.2.gen, ha.1.full.st.1.2.2⟩
  have hsel := fun i => N29_2.exists_measurable_alignedSequence (P := P.map R) hp (fun ω : Pairs => ω.2 i)
    (fun ω => seenField p θ i ω.1) ((measurable_pi_apply i).comp measurable_snd)
    ((measurable_seenField i).comp measurable_fst)
    (hae i hgc)
  choose S hSm hS using hsel
  have hal : ∀ i, ∀ᵐ ω ∂P.map R, ∃ j : ℤ, ((ω.2 i).addIndex j).aligned p (seenField p θ i ω.1) ∧
      S i ω = ((ω.2 i).addIndex j).sequence := by
    intro i
    have h1 := N28_4Fin.ae_entrance_aligned hp
    rw [← hl i] at h1
    filter_upwards [ae_of_ae_map (hm i).aemeasurable h1, hS i, hae i hN] with ω ⟨j, hj⟩ h3 h4
    obtain ⟨m, hm'⟩ := N25_1Fin.exists_turn_rep (N21_3Fin.r_pos hp) (seenField p θ i ω.1)
    have h5 := aligned_add_int (N24_5Ray.atTip_of_generated h4.2.gen 0).1 hj m
    rw [← hm'] at h5
    exact ⟨j + m, h5, h3 _ h5⟩
  refine ⟨P.map R, fun ω i => S i ω, ?_, hP', ⟨hfit, hP', ⟨measurable_fst.aemeasurable, ?_⟩, fun i => ?_, ?_⟩,
    hray 0, (hal 0).mono fun ω ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
  · have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
    refine ⟨PlaneField × (Fin 2 → RayPath), inferInstance, inferInstance,
      fun ω => (ω.1, fun i => rayCode (ω.2 i)), fun s => (s.1, fun i => rayDecode (s.2 i)), ?_, ?_, ?_⟩
    · exact measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        measurable_rayCode.comp ((measurable_pi_apply i).comp measurable_snd))
    · exact measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        measurable_rayDecode.comp ((measurable_pi_apply i).comp measurable_snd))
    · filter_upwards [ae_all_iff.2 fun i => hae i hN] with ω hω
      exact Prod.ext rfl (funext fun i => rayDecode_rayCode (hω i).1.full.st.1)
  · exact (hmapF (E := PlaneField) measurable_fst).trans hh.2
  · refine ⟨by rw [show (Background.plane p.r).U = ⊤ from rfl, points_top]; trivial, (hSm i).aemeasurable, ?_⟩
    rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)]
    exact ⟨fun ω => ω.2 i, ⟨(hm i).aemeasurable, hl i⟩, hal i⟩
  · obtain ⟨K, hK, hK'⟩ := hind
    have hfst : (P.map R).map Prod.fst = Measure.map (β := PlaneField) h P := hmapF measurable_fst
    have hK2 : ∀ᵐ x ∂(P.map R).map Prod.fst, iIndepFun (fun (i : Fin 2) (z : Fin 2 → Ray) => z i) (K x) := by
      rw [hfst]; exact hK'
    refine ⟨K, ?_, hK2⟩
    refine (N9_4Fin.given_map hRm measurable_fst (measurable_pi_iff.2 hSm)).2 ?_
    refine N27_1Fin.given_congr (F := h) ?_ (hRe.mono fun x hx => by
      show h x = (R x).1
      rw [hx])
    refine N25_1Fin.given_congr hK ?_
    filter_upwards [ae_all_iff.2 he, hRe, ae_of_ae_map hRm.aemeasurable (ae_all_iff.2 hS)] with x h1 h2 h3
    funext i
    obtain ⟨j, hj, hj'⟩ := (h1 i).2.2
    have h4 := h3 i j
    simp only [h2] at h4
    show γ x i = S i (R x)
    rw [h2, h4 hj, hj']

/-- The gap of the sheets of a fine ray. -/
theorem gap_sheets {e : PlaneRay} (hf : Fine e) (p : Seed) (θ : ℝ) :
    (sheets p θ e.sequence 0).gapRegion (sheets p θ e.sequence 1) =
      N29_5Fin.Gap e.tipLog (deck 1 ∘ e.tipLog) := by
  show N29_5Fin.Gap (sheets p θ e.sequence 0).pos (sheets p θ e.sequence 1).pos = _
  rw [sheet_zero hf p θ, (sheet_line hf p θ 1).2.1]

/-- **Almost every canonical ray has its line below the first translate.** -/
theorem ae_below
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ e ∂p.rayLaw, N29_5Fin.Below e.tipLog (deck 1 ∘ e.tipLog) := by
  obtain ⟨P', γ', hstd, hP', hg', hlaw, hseq⟩ := exists_std_pair hp hk hg
  have hN := ae_ray_nice hp hk
  have hm : Measurable fun ω : Pairs => ω.2 0 := (measurable_pi_apply 0).comp measurable_snd
  have hN' := hN
  rw [← hlaw] at hN' ⊢
  refine ae_map_of_ae' hm hstd (by rw [hlaw]; exact stdAe_ray (hN.mono fun e h => h.1.full.st.1)) ?_
  filter_upwards [ae_partition_all h29_5 hp hk hg' hd, hseq, ae_of_ae_map hm.aemeasurable hN'] with ω h1 ⟨j, hj⟩ h3
  have h4 := h1 (-j)
  rw [hj, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex, add_neg_cancel, N26_1Fin.addIndex_zero] at h4
  have hf := h3.2
  have h5 := h4.2.2.2.1.injOn
  refine below_of_inj hf.line ?_
  rwa [gap_sheets hf] at h5

end IGBlueprint.Lib.N29_7Fin
