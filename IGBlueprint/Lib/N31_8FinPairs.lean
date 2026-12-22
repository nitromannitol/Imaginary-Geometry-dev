import IGBlueprint.Lib.N31_8FinDefs
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N30_2PairLaw
import IGBlueprint.Lib.CurveBorel

/-!
# Node 31.8: pairs of samples with the same observation

`transfer`: a family of rays with one field is a property of the joint laws. `pairs`: two conditionally independent copies of the field
and the rays, given the geometries. If their fields are equal, then the geometries determine the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N30_2PairLaw

variable {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {U : Window} {P : Measure Ω} {J : Measure W} {m : ℂ → ℝ}
  {k θ φ : ℝ} {z w : ℕ → ℂ} {h : Ω → Fld U} {γ δ : Ω → ℕ → Ray} {h' : W → Fld U} {γ' : W → ℕ → Ray}

theorem dense_law (a : denseRays P m k θ z h γ) : HasLawOn P h (gffLaw U m) := by
  have h1 := a.2.2.2.2.2.1
  rwa [Background.law, ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from a.1.2.1)] at h1

theorem ray_aem (a : denseRays P m k θ z h γ) (i : ℕ) : AEMeasurable (fun x => (γ x i, h x)) P :=
  (a.2.2.2.2.2.2 i).2.1.prodMk (dense_law a).1

/-- Rays over one field, from the joint laws. -/
theorem transfer (a : denseRays P m k θ z h γ) (hJ : IsProbabilityMeasure J) (mh : Measurable h')
    (mγ : ∀ i, Measurable fun x => γ' x i) (e : ∀ i, J.map (fun x => (γ' x i, h' x)) = P.map fun x => (γ x i, h x)) :
    denseRays J m k θ z h' γ' := by
  obtain ⟨hm, hd, hk, hf, hP, hl, hr⟩ := id a
  have hVt : ¬ (Background.proper U m).U = ⊤ := hm.2.1
  have e0 : J.map h' = P.map h := by
    have h1 := congrArg (Measure.map Prod.snd) (e 0)
    rw [Measure.map_map measurable_snd ((mγ 0).prodMk mh),
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (ray_aem a 0)] at h1
    exact h1
  refine ⟨hm, hd, hk, hf, hJ, ⟨mh.aemeasurable, e0.trans hl.2⟩, fun i => ⟨(hr i).1, (mγ i).aemeasurable, ?_⟩⟩
  have h1 := N31_3Fin.sample_law hm (hr i)
  have mF : Measurable fun y : Ray × Fld U => (y.1, moveField (around U (z i)) (z i) (θ * (sd k).σ) y.2) :=
    measurable_fst.prodMk ((measurable_moveField around_maps).comp measurable_snd)
  refine (ite_eq_right hVt).mpr ⟨(mF.comp ((mγ i).prodMk mh)).aemeasurable, ?_⟩
  refine Eq.trans ?_ h1.2
  have e1 : J.map (fun x => (γ' x i, moveField (around U (z i)) (z i) (θ * (sd k).σ) (h' x))) =
      (J.map fun x => (γ' x i, h' x)).map fun y => (y.1, moveField (around U (z i)) (z i) (θ * (sd k).σ) y.2) := by
    rw [Measure.map_map mF ((mγ i).prodMk mh)]; rfl
  have e2 : P.map (fun x => (γ x i, moveField (around U (z i)) (z i) (θ * (sd k).σ) (h x))) =
      (P.map fun x => (γ x i, h x)).map fun y => (y.1, moveField (around U (z i)) (z i) (θ * (sd k).σ) y.2) := by
    rw [AEMeasurable.map_map_of_aemeasurable mF.aemeasurable (ray_aem a i)]; rfl
  exact e1.trans ((congrArg _ (e i)).trans e2.symm)

/-- Almost surely the codes of the rays give the rays back. -/
theorem ae_code (a : denseRays P m k θ z h γ) : ∀ᵐ x ∂P, (fun i => decR (encR (γ x i))) = γ x := by
  have h1 : ∀ᵐ x ∂P, ∀ i n, γ x i n ∈ N22_1Fin.Good := by
    refine ae_all_iff.2 fun i => ?_
    have hr := a.2.2.2.2.2.2 i
    have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good a.2.2.1) (N31_3Fin.sample_data a.1 hr)
    have h2 := N31_3Fin.sample_law a.1 hr
    have h3 := ae_good_maximal E
    rw [← h2.2] at h3
    exact ae_of_ae_map h2.1 h3
  exact h1.mono fun x hx => funext fun i => decR_encR (hx i)

/-- The coded history: the field and both families. -/
abbrev Hist (U : Window) := Fld U × ((ℕ → RayStd) × (ℕ → RayStd))

/-- A copy of the history over the pairs. -/
theorem copy_rays {R : Type} [MeasurableSpace R] {Y : Ω → R} {H : Ω → Hist U} {c : W → Hist U} (r : W → R) {q : Hist U → ℕ → RayStd}
    (mq : Measurable q) (hY : AEMeasurable Y P) (hH : AEMeasurable H P) (mr : Measurable r) (mc : Measurable c)
    (hJ : IsProbabilityMeasure J) (e : J.map (fun p => (r p, c p)) = P.map fun x => (Y x, H x))
    (a : denseRays P m k θ z h γ) (e1 : ∀ x, (H x).1 = h x) (e2 : ∀ x i, q (H x) i = encR (γ x i)) :
    denseRays J m k θ z (fun p => (c p).1) (fun p i => decR (q (c p) i)) := by
  refine transfer a hJ (measurable_fst.comp mc) (fun i => measurable_decR.comp ((measurable_pi_apply i).comp (mq.comp mc))) fun i => ?_
  have mT : Measurable fun y : R × Hist U => (decR (q y.2 i), y.2.1) :=
    (measurable_decR.comp ((measurable_pi_apply i).comp (mq.comp measurable_snd))).prodMk (measurable_fst.comp measurable_snd)
  have h1 := congrArg (Measure.map fun y : R × Hist U => (decR (q y.2 i), y.2.1)) e
  rw [Measure.map_map mT (mr.prodMk mc), AEMeasurable.map_map_of_aemeasurable mT.aemeasurable (hY.prodMk hH)] at h1
  refine h1.trans (Measure.map_congr ?_)
  filter_upwards [ae_code a] with x hx
  show (decR (q (H x) i), (H x).1) = (γ x i, h x)
  rw [e2, e1, congrFun hx i]

/-- The record of a copy is read from the copy. -/
theorem copy_record {R : Type} [MeasurableSpace R] [StandardBorelSpace R] {H : Ω → Hist U} {c : W → Hist U} {r : W → R}
    {G : Hist U → R} (hH : AEMeasurable H P) (hG : AEMeasurable G (P.map H)) (mr : Measurable r) (mc : Measurable c)
    (e : J.map (fun p => (r p, c p)) = P.map fun x => (G (H x), H x)) : ∀ᵐ p ∂J, r p = G (c p) := by
  obtain ⟨G', hG', hGe⟩ := id hG
  have h0 : AEMeasurable (fun x => (G (H x), H x)) P := (hG.comp_aemeasurable hH).prodMk hH
  have h1 : ∀ᵐ y ∂P.map (fun x => (G (H x), H x)), y.1 = G' y.2 := by
    have hS : MeasurableSet {y : R × Hist U | y.1 = G' y.2} := measurableSet_eq_fun measurable_fst (hG'.comp measurable_snd)
    exact (ae_map_iff h0 hS).2 (ae_of_ae_map hH hGe)
  have h2 : J.map c = P.map H := by
    have h3 := congrArg (Measure.map Prod.snd) e
    rw [Measure.map_map measurable_snd (mr.prodMk mc), AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h0] at h3
    exact h3
  rw [← e] at h1
  have h4 := ae_of_ae_map (mr.prodMk mc).aemeasurable h1
  rw [← h2] at hGe
  filter_upwards [h4, ae_of_ae_map mc.aemeasurable hGe] with p h6 h7
  exact h6.trans h7.symm

/-- **Step 6.** -/
theorem pairs : Pairs := by
  intro Ω _ U P m k θ φ z w h γ δ a b
  have hP : IsProbabilityMeasure P := a.2.2.2.2.1
  have hsb := LQGMetric.standardBorelSpace_distOn U
  have hh := (dense_law a).1
  let H : Ω → Hist U := fun x => (h x, (fun i => encR (γ x i), fun i => encR (δ x i)))
  let G : Hist U → (ℕ → OpenPath) × (ℕ → OpenPath) := fun η =>
    (geometries U z fun i => decR (η.2.1 i), geometries U w fun i => decR (η.2.2 i))
  have hH : AEMeasurable H P := hh.prodMk
    ((aemeasurable_pi_iff.2 fun i => measurable_encR.comp_aemeasurable (a.2.2.2.2.2.2 i).2.1).prodMk
      (aemeasurable_pi_iff.2 fun i => measurable_encR.comp_aemeasurable (b.2.2.2.2.2.2 i).2.1))
  have m1 : Measurable fun η : Hist U => η.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun η : Hist U => η.2.2 := measurable_snd.comp measurable_snd
  -- the history as a sample on its own space
  have hpH : IsProbabilityMeasure (P.map H) := (Measure.isProbabilityMeasure_map_iff hH).2 hP
  have eH : (P.map H).map (fun η => ((), η)) = P.map fun x => ((), H x) := by
    have mu : Measurable fun η : Hist U => ((), η) := measurable_const.prodMk measurable_id
    rw [AEMeasurable.map_map_of_aemeasurable mu.aemeasurable hH]; rfl
  have hGm : AEMeasurable G (P.map H) :=
    (N31_3Fin.aem_geometries (copy_rays (fun _ => ()) m1 aemeasurable_const hH measurable_const measurable_id hpH eH a
      (fun _ => rfl) fun _ _ => rfl).2.2).prodMk
    (N31_3Fin.aem_geometries (copy_rays (fun _ => ()) m2 aemeasurable_const hH measurable_const measurable_id hpH eH b
      (fun _ => rfl) fun _ _ => rfl).2.2)
  have hY : AEMeasurable (fun x => G (H x)) P := hGm.comp_aemeasurable hH
  have hYe : (fun x => G (H x)) =ᵐ[P] fun x => (geometries U z (γ x), geometries U w (δ x)) := by
    filter_upwards [ae_code a, ae_code b] with x h1 h2
    show (geometries U z (fun i => decR (encR (γ x i))), geometries U w fun i => decR (encR (δ x i))) = _
    rw [h1, h2]
  let Q := pairedLaw P (fun x => G (H x)) H
  have q1 := pairedLaw_fst (P := P) hY hH
  have q2 := pairedLaw_snd (P := P) hY hH
  have c1 : Measurable fun p : ((ℕ → OpenPath) × (ℕ → OpenPath)) × (Hist U × Hist U) => p.2.1 := measurable_fst.comp measurable_snd
  have c2 : Measurable fun p : ((ℕ → OpenPath) × (ℕ → OpenPath)) × (Hist U × Hist U) => p.2.2 := measurable_snd.comp measurable_snd
  have hQ : IsProbabilityMeasure Q := by
    have h1 : IsProbabilityMeasure (Q.map fun p => (p.1, p.2.1)) := by
      rw [q1]; exact (Measure.isProbabilityMeasure_map_iff (hY.prodMk hH)).2 hP
    exact (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk c1).aemeasurable).1 h1
  have r1 := copy_record hH hGm measurable_fst c1 q1
  have r2 := copy_record hH hGm measurable_fst c2 q2
  refine ⟨_, inferInstance, Q, fun p => p.2.1.1, fun p => p.2.2.1, fun p i => decR (p.2.1.2.1 i), fun p i => decR (p.2.2.2.1 i),
    fun p i => decR (p.2.1.2.2 i), fun p i => decR (p.2.2.2.2 i),
    copy_rays Prod.fst m1 hY hH measurable_fst c1 hQ q1 a (fun _ => rfl) fun _ _ => rfl,
    copy_rays Prod.fst m1 hY hH measurable_fst c2 hQ q2 a (fun _ => rfl) fun _ _ => rfl,
    copy_rays Prod.fst m2 hY hH measurable_fst c1 hQ q1 b (fun _ => rfl) fun _ _ => rfl,
    copy_rays Prod.fst m2 hY hH measurable_fst c2 hQ q2 b (fun _ => rfl) fun _ _ => rfl, ?_, ?_, fun he => ?_⟩
  · filter_upwards [r1, r2] with p h1 h2
    exact congrArg Prod.fst (h1.symm.trans h2)
  · filter_upwards [r1, r2] with p h1 h2
    exact congrArg Prod.snd (h1.symm.trans h2)
  · obtain ⟨-, f, hf, hfe⟩ := recovers_field_of_pairedLaw_eq (P := P) hY hH (M := fun η : Hist U => η.1) measurable_fst he
    refine ⟨hY.congr hYe, f, hf, ?_⟩
    filter_upwards [hfe, hYe] with x h1 h2
    rw [← h2]; exact h1

end IGBlueprint.Lib.N31_8Fin
