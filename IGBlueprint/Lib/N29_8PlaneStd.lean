import IGBlueprint.Lib.N29_8FinSmp
import IGBlueprint.Lib.N29_7FinStd

/-!
# Node 29.8, from the plane to the fibres: the sample on a standard space

`exists_std`: the field, the two canonical rays and the two integers of a sample of two conical rays, on their own
standard Borel space, form again such a sample. Almost sure properties of the new sample hold for the old one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

/-- The space of a sample: the field, the canonical rays and the integers. -/
abbrev Wld := PlaneField × (Fin 2 → PlaneRay) × (Fin 2 → ℤ)

instance : MeasurableSpace (Fin 2 → ℤ) := MeasurableSpace.pi

/-- The canonical rays and the integers on the space of the sample. -/
def we (ω : Wld) : Fin 2 → PlaneRay := ω.2.1
def wj (ω : Wld) : Fin 2 → ℤ := ω.2.2

theorem measurable_we (i : Fin 2) : Measurable fun ω : Wld => we ω i :=
  (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)

theorem measurable_wj (i : Fin 2) : Measurable fun ω : Wld => wj ω i :=
  (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)

/-- **The sample on a standard space.** -/
theorem exists_std (S : Smp P p θ h γ e j) :
    ∃ (R : Ω → Wld) (γ' : Wld → Fin 2 → Ray), Measurable R ∧ (∀ᵐ x ∂P, R x = (h x, e x, j x)) ∧
      StdAe (P.map R) ∧ Smp (P.map R) p θ Prod.fst γ' we wj := by
  have hp := S.good
  have hk := S.lt
  obtain ⟨hfit, hP, hh, hsam, hind⟩ := S.fam
  have hem : ∀ i, AEMeasurable (fun x => e x i) P := S.meas_e
  have hhm : AEMeasurable (β := PlaneField) h P := hh.1
  set R : Ω → Wld := fun x => (hhm.mk h x, fun i => (hem i).mk _ x, fun i => (S.int i).mk _ x) with hR
  have hRm : Measurable R := hhm.measurable_mk.prodMk ((measurable_pi_iff.2 fun i => (hem i).measurable_mk).prodMk
    (measurable_pi_iff.2 fun i => (S.int i).measurable_mk))
  have hRe : ∀ᵐ x ∂P, R x = (h x, e x, j x) := by
    filter_upwards [hhm.ae_eq_mk, ae_all_iff.2 fun i => (hem i).ae_eq_mk, ae_all_iff.2 fun i => (S.int i).ae_eq_mk]
      with x h1 h2 h3
    exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) (funext fun i => (h3 i).symm))
  have hmapF : ∀ {E : Type} [MeasurableSpace E] {f : Wld → E}, Measurable f →
      (P.map R).map f = P.map fun x => f (h x, e x, j x) := by
    intro E _ f hf
    rw [Measure.map_map hf hRm]
    exact Measure.map_congr (hRe.mono fun x hx => congrArg f hx)
  have hm : ∀ i, Measurable (frm p θ Prod.fst we i) := fun i =>
    (measurable_we i).prodMk ((measurable_reduceField p.r).comp ((measurable_seenField i).comp measurable_fst))
  have hl : ∀ i, (P.map R).map (frm p θ Prod.fst we i) = entrance p := fun i => by
    rw [hmapF (hm i)]; exact (S.law i).2
  have hray : ∀ i, (P.map R).map (fun ω => we ω i) = p.rayLaw := fun i => by
    rw [← N24_5.Closed.map_fst_entrance hp, ← hl i, Measure.map_map measurable_fst (hm i)]; rfl
  have hP' : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 hP
  have hae : ∀ (i : Fin 2) {Q : PlaneRay → Prop}, (∀ᵐ a ∂p.rayLaw, Q a) → ∀ᵐ ω ∂P.map R, Q (we ω i) := by
    intro i Q hQ
    rw [← hray i] at hQ
    exact ae_of_ae_map (measurable_we i).aemeasurable hQ
  have hN := ae_ray_nice hp hk
  have hstd : StdAe (P.map R) := by
    have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
    refine ⟨PlaneField × (Fin 2 → RayPath) × (Fin 2 → ℤ), inferInstance, inferInstance,
      fun ω => (ω.1, fun i => rayCode (we ω i), wj ω), fun s => (s.1, fun i => rayDecode (s.2.1 i), s.2.2), ?_, ?_, ?_⟩
    · exact measurable_fst.prodMk ((measurable_pi_iff.2 fun i =>
        measurable_rayCode.comp (measurable_we i)).prodMk (measurable_snd.comp measurable_snd))
    · exact measurable_fst.prodMk ((measurable_pi_iff.2 fun i =>
        measurable_rayDecode.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
    · filter_upwards [ae_all_iff.2 fun i => hae i hN] with ω hω
      exact Prod.ext rfl (Prod.ext (funext fun i => rayDecode_rayCode (hω i).1.full.st.1) rfl)
  have hgc : ∀ᵐ a ∂p.rayLaw, a.generated ∧ Continuous a.X := hN.mono fun a ha => ⟨ha.2.gen, ha.1.full.st.1.2.2⟩
  have hsel := fun i => N29_2.exists_measurable_alignedSequence (P := P.map R) hp (fun ω : Wld => we ω i)
    (fun ω => seenField p θ i ω.1) (measurable_we i) ((measurable_seenField i).comp measurable_fst) (hae i hgc)
  choose T hTm hT using hsel
  obtain ⟨J, hJm, hJ⟩ := N29_2.exists_measurable_alignedIndex hp
  -- the integers of the sample are the measurable ones
  have hjJ : ∀ᵐ ω ∂P.map R, ∀ i, J (we ω i, seenField p θ i ω.1) = wj ω i := by
    refine ae_all_iff.2 fun i => ?_
    have hms : MeasurableSet {ω : Wld | J (we ω i, seenField p θ i ω.1) = wj ω i} :=
      measurableSet_eq_fun (hJm.comp ((measurable_we i).prodMk ((measurable_seenField i).comp measurable_fst)))
        (measurable_wj i)
    refine (ae_map_iff hRm.aemeasurable hms).2 ?_
    filter_upwards [hRe, S.al, S.nice] with x h1 h2 h3
    rw [h1]
    exact hJ _ _ (h3 i).2.gen _ (h2 i)
  have hal : ∀ᵐ ω ∂P.map R, ∀ i, ((we ω i).addIndex (wj ω i)).aligned p (seenField p θ i ω.1) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := N28_4Fin.ae_entrance_aligned hp
    rw [← hl i] at h1
    filter_upwards [ae_of_ae_map (hm i).aemeasurable h1, hjJ, hae i hN] with ω ⟨n, hn⟩ h3 h4
    obtain ⟨m, hm'⟩ := N25_1Fin.exists_turn_rep (N21_3Fin.r_pos hp) (seenField p θ i ω.1)
    have h5 : ((we ω i).addIndex (n + m)).aligned p (seenField p θ i ω.1) := by
      rw [hm']; exact aligned_add_int (N24_5Ray.atTip_of_generated h4.2.gen 0).1 hn m
    rw [← h3 i, hJ _ _ h4.2.gen _ h5]
    exact h5
  have hseq : ∀ᵐ ω ∂P.map R, ∀ i, T i ω = ((we ω i).addIndex (wj ω i)).sequence := by
    filter_upwards [ae_all_iff.2 hT, hal] with ω h1 h2 i
    exact h1 i _ (h2 i)
  refine ⟨R, fun ω i => T i ω, hRm, hRe, hstd, hp, hk, ⟨hfit, hP', ⟨measurable_fst.aemeasurable, ?_⟩, fun i => ?_, ?_⟩,
    fun i => ⟨(hm i).aemeasurable, hl i⟩, ae_all_iff.2 fun i => hae i hN, fun i => (measurable_wj i).aemeasurable, hal, hseq⟩
  · exact (hmapF (E := PlaneField) measurable_fst).trans hh.2
  · refine ⟨by rw [show (Background.plane p.r).U = ⊤ from rfl, points_top]; trivial, (hTm i).aemeasurable, ?_⟩
    rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)]
    refine ⟨fun ω => we ω i, ⟨(hm i).aemeasurable, hl i⟩, ?_⟩
    filter_upwards [hal, hseq] with ω h1 h2
    exact ⟨_, h1 i, h2 i⟩
  · obtain ⟨K, hK, hK'⟩ := hind
    have hfst : (P.map R).map Prod.fst = Measure.map (β := PlaneField) h P := hmapF measurable_fst
    have hK2 : ∀ᵐ x ∂(P.map R).map Prod.fst, iIndepFun (fun (i : Fin 2) (z : Fin 2 → Ray) => z i) (K x) := by
      rw [hfst]; exact hK'
    refine ⟨K, ?_, hK2⟩
    refine (N9_4Fin.given_map hRm measurable_fst (measurable_pi_iff.2 hTm)).2 ?_
    refine N27_1Fin.given_congr (F := h) ?_ (hRe.mono fun x hx => by
      show h x = (R x).1
      rw [hx])
    refine N25_1Fin.given_congr hK ?_
    filter_upwards [S.seq, hRe, ae_of_ae_map hRm.aemeasurable hseq] with x h1 h2 h3
    funext i
    show γ x i = T i (R x)
    rw [h3 i, h1 i, h2]; rfl

end IGBlueprint.Lib.N29_8Plane
