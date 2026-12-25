import IGBlueprint.Lib.N29_7FinStd

/-!
# Two rays in the plane from any two points, on a standard space
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.P8f
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_7Fin

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray}

/-- The field seen by one ray from its start. -/
def seenAt (p : Seed) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (i : Fin 2) (g : PlaneField) : PlaneField :=
  moveField ⊤ (z i) (θ i * p.σ) g

theorem measurable_seenAt {z : Fin 2 → ℂ} (i : Fin 2) : Measurable (seenAt p z θ i) :=
  N28_2Fin.measurable_moveField fun w _ => by rw [points_top]; trivial

/-- **Two rays of one field in the plane may be placed on a standard space.** The old sample is mapped there, and the rays
are read from its image. -/
theorem exists_std_family {z : Fin 2 → ℂ} (hp : p.good) (hk : p.q < 4) (hg : RayFamily (.plane p.r) p P z θ h γ) :
    ∃ (R : Ω → Pairs) (γ' : Pairs → Fin 2 → Ray), Measurable R ∧ StdAe (P.map R) ∧ IsProbabilityMeasure (P.map R) ∧
      RayFamily (.plane p.r) p (P.map R) z θ (fun w : Pairs => w.1) γ' ∧ ∀ᵐ x ∂P, h x = (R x).1 ∧ γ x = γ' (R x) := by
  have hs : ∀ i, ∃ e : Ω → PlaneRay,
      HasLawOn P (fun x => (e x, reduceField p.r (seenAt p z θ i (h x)))) (entrance p) ∧
      ∀ᵐ x ∂P, ∃ j : ℤ, ((e x).addIndex j).aligned p (seenAt p z θ i (h x)) ∧ γ x i = ((e x).addIndex j).sequence := fun i => by
    have h1 := (hg.2.2.2.1 i).2.2
    rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)] at h1
    exact h1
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
  have hm : ∀ i, Measurable fun ω : Pairs => (ω.2 i, reduceField p.r (seenAt p z θ i ω.1)) := fun i =>
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_reduceField p.r).comp ((measurable_seenAt i).comp measurable_fst))
  have hl : ∀ i, (P.map R).map (fun ω => (ω.2 i, reduceField p.r (seenAt p z θ i ω.1))) = entrance p := fun i => by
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
    (fun ω => seenAt p z θ i ω.1) ((measurable_pi_apply i).comp measurable_snd)
    ((measurable_seenAt i).comp measurable_fst)
    (hae i hgc)
  choose S hSm hS using hsel
  have hal : ∀ i, ∀ᵐ ω ∂P.map R, ∃ j : ℤ, ((ω.2 i).addIndex j).aligned p (seenAt p z θ i ω.1) ∧
      S i ω = ((ω.2 i).addIndex j).sequence := by
    intro i
    have h1 := N28_4Fin.ae_entrance_aligned hp
    rw [← hl i] at h1
    filter_upwards [ae_of_ae_map (hm i).aemeasurable h1, hS i, hae i hN] with ω ⟨j, hj⟩ h3 h4
    obtain ⟨m, hm'⟩ := N25_1Fin.exists_turn_rep (N21_3Fin.r_pos hp) (seenAt p z θ i ω.1)
    have h5 := aligned_add_int (N24_5Ray.atTip_of_generated h4.2.gen 0).1 hj m
    rw [← hm'] at h5
    exact ⟨j + m, h5, h3 _ h5⟩
  have hsame : ∀ᵐ x ∂P, γ x = fun i => S i (R x) := by
    filter_upwards [ae_all_iff.2 he, hRe, ae_of_ae_map hRm.aemeasurable (ae_all_iff.2 hS)] with x h1 h2 h3
    funext i
    obtain ⟨j, hj, hj'⟩ := h1 i
    have h4 := h3 i j
    simp only [h2] at h4
    show γ x i = S i (R x)
    rw [h2, h4 hj, hj']
  refine ⟨R, fun ω i => S i ω, hRm, ?_, hP', ⟨hfit, hP', ⟨measurable_fst.aemeasurable, ?_⟩, fun i => ?_, ?_⟩, ?_⟩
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
    exact N25_1Fin.given_congr hK hsame
  · filter_upwards [hRe, hsame] with x h1 h2
    exact ⟨by rw [h1], h2⟩

end IGBlueprint.Lib.P8f
