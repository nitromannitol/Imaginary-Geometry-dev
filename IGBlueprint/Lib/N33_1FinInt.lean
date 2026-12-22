import IGBlueprint.Lib.N33_1FinICore
import IGBlueprint.Lib.N33_1FinIExp
import IGBlueprint.Lib.N33_1FinDetCirc
import IGBlueprint.Lib.N33_1FinAsm
import IGBlueprint.Lib.N33_1FinArMain
import IGBlueprint.Lib.N14_3Recovery
import IGBlueprint.Lib.StrongMarkovGood
import IGBlueprint.Lib.N15_3Up

/-!
# Node 33.1: the target change at an interior point

`exists_read`: a measurable set of fields on which the radial path read from the disk field is the radial path of the stage
read from the field. `interiorStep`: the step `InteriorStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N6_3 (seeded)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N16_1Fin
open IGBlueprint.Lib.StrongMarkov (goodM goodM_sub measurableSet_goodM mem_goodM)
open IGBlueprint.Lib.PathMeasurable (raw)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- **The readings on a measurable set of fields.** -/
theorem exists_read (hu : u ∈ H) {S : HField → Stage} (hS : Measurable S) {f : HField → Radial} (hf : Measurable f) :
    ∃ E : Set HField, MeasurableSet E ∧
      (∀ k ∈ E, Nice (S k) ∧ (S k).path = Curve.ofRaw (raw (S k)) ∧ ∃ τ, Blow (S k).realDriver u τ ∧
        (S k).η τ.toNNReal = u ∧ (f k).W = rW (S k).realDriver u) ∧
      ∀ k, Nice (S k) → (∀ s i, Continuous ((S k).V s i)) → pt u ∈ (S k).path.trace → f k ∈ N21_3.Cset →
        (f k).W = rW (S k).realDriver u → k ∈ E := by
  set A : Set HField := {k | S k ∈ goodM ∧ pt u ∈ (Curve.ofRaw (raw (S k))).trace} with hAd
  have hA : MeasurableSet A := (hS measurableSet_goodM).inter
    ((PathMeasurable.measurable_path'.comp hS) (N15_3.measurableSet_mem_trace' (pt u)))
  have hAn : ∀ k ∈ A, Nice (S k) ∧ (S k).path = Curve.ofRaw (raw (S k)) ∧ pt u ∈ (S k).path.trace := fun k hk => by
    obtain ⟨a1, a2, a3, a4⟩ := goodM_sub hk.1
    have hp := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated a1)
    exact ⟨⟨a1, a2, a3.1, a4⟩, hp, by rw [hp]; exact hk.2⟩
  have hin : ∀ k, Nice (S k) → (∀ s i, Continuous ((S k).V s i)) → pt u ∈ (S k).path.trace → k ∈ A := fun k h1 h2 h3 =>
    ⟨mem_goodM ⟨h1.1, h1.2.1, ⟨h1.2.2.1, h2⟩, h1.2.2.2⟩, by
      rwa [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h1.1)]⟩
  rcases A.eq_empty_or_nonempty with hA0 | ⟨k₀, hk₀⟩
  · exact ⟨∅, MeasurableSet.empty, fun k hk => absurd hk (notMem_empty k), fun k h1 h2 h3 _ _ => by
      have := hin k h1 h2 h3; rwa [hA0] at this⟩
  let a : HField → Stage := fun k => if k ∈ A then S k else S k₀
  have ha : ∀ k, Nice (a k) ∧ pt u ∈ (a k).path.trace := fun k => by
    by_cases hk : k ∈ A
    · simp only [a, ite_eq_left hk]; exact ⟨(hAn k hk).1, (hAn k hk).2.2⟩
    · simp only [a, ite_eq_right hk]; exact ⟨(hAn k₀ hk₀).1, (hAn k₀ hk₀).2.2⟩
  have ham : Measurable a := Measurable.ite hA hS measurable_const
  choose τ hτ hτu using fun k => exists_blow (ha k).1 hu (ha k).2
  have R : Rig0 u (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace HField)) a τ :=
    ⟨hu, fun k => (ha k).1, hτ, fun t => ((N37_3Stage.measurable_W_at t).comp ham).mono le_rfl le_rfl⟩
  have hW : ∀ t : ℝ≥0, Measurable fun k => rW (a k).realDriver u t := fun t =>
    (R.rW_at t).mono ((R.sg_stop t).measurableSpace_le) le_rfl
  have hfW : ∀ t : ℝ≥0, Measurable fun k => (f k).W t := fun t =>
    ((measurable_pi_apply t).comp (measurable_fst.comp (comap_measurable _))).comp hf
  have hCs : MeasurableSet N21_3.Cset := by
    have h1 : Measurable fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (comap_measurable _)))
    have h2 := h1 (measurableSet_singleton true)
    convert h2 using 1
    ext r
    simp [N21_3.Cset]
  refine ⟨A ∩ f ⁻¹' N21_3.Cset ∩ ⋂ q : ℚ, {k | (f k).W (q : ℝ).toNNReal = rW (a k).realDriver u (q : ℝ).toNNReal},
    (hA.inter (hf hCs)).inter (MeasurableSet.iInter fun q => measurableSet_eq_fun (hfW _) (hW _)), ?_, ?_⟩
  · rintro k ⟨⟨hk, hc⟩, hq⟩
    have e : a k = S k := ite_eq_left hk
    obtain ⟨h1, h2, h3⟩ := hAn k hk
    refine ⟨h1, h2, τ k, e ▸ hτ k, e ▸ hτu k, ?_⟩
    have h5 : ∀ q : ℚ, (f k).W (q : ℝ).toNNReal = rW (S k).realDriver u (q : ℝ).toNNReal := fun q => by
      have := mem_iInter.1 hq q
      rwa [mem_ofPred_eq, e] at this
    have h4 := (hτ k).rW_cont
    rw [e] at h4
    have h6 := Continuous.ext_on (f := fun s : ℝ => (f k).W s.toNNReal) (g := fun s : ℝ => rW (S k).realDriver u s.toNNReal)
      Rat.denseRange_cast (hc.1.comp continuous_real_toNNReal) (h4.comp continuous_real_toNNReal)
      (by rintro _ ⟨q, rfl⟩; exact h5 q)
    funext t
    simpa using congrFun h6 t
  · intro k h1 h2 h3 h4 h5
    have hk := hin k h1 h2 h3
    have e : a k = S k := ite_eq_left hk
    refine ⟨⟨hk, h4⟩, mem_iInter.2 fun q => ?_⟩
    show (f k).W (q : ℝ).toNNReal = rW (a k).realDriver u (q : ℝ).toNNReal
    rw [e, h5]

/-- **Step 4 of 33.1.** -/
theorem interiorStep : InteriorStep := by
  intro h19 K w hK hw u hu
  have hK0 : 0 < K := by linarith
  have hord : w.ordered := hw.1.1
  have hWo : (seeded w).ordered := N6_3.ordered_more hord
  obtain ⟨S, hS, hSe⟩ := N37_3Stage.exists_stageGraph hK0 hWo
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, hXh, hlaw⟩ := N37_3.coupled_spec hK0 hWo
  have hE : Evolves K (seeded w) e.law F (Stage.toDrive ∘ X) B := ⟨hC.1, hC.2.1.1⟩
  have hl := N61_1.life_eq_top_of_legal (N6_3.legal_more hw.1) (e := e) (X := X) ⟨hXm, ⟨F, B, hE⟩, hfg⟩
  have hpw : paired K (seeded w) = paired K w := N27_3Fin.paired_seeded hK0 hord
  have hpm := N37_3.aemeasurable_pathPair hK0 hWo
  have hp : AEMeasurable (fun ω => ((X ω).path, h ω)) e.law ∧
      e.law.map (fun ω => ((X ω).path, h ω)) = paired K w := by
    rw [← hlaw] at hpm
    refine ⟨hpm.comp_aemeasurable hXh, ?_⟩
    rw [← hpw]
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hpm hXh]
    rfl
  have htr : ∀ᵐ ω ∂e.law, (X ω).path.trace = closure half := by
    have h1 := ae_fst hK hw (trace_half' h19 hK hw)
    rw [← hp.2] at h1
    exact ae_of_ae_map hp.1 h1
  have hs : ∀ᵐ ω ∂e.law, Smp K w u (X ω) (B · ω) := by
    filter_upwards [hfg, hl, htr, hC.2.1.1.2.2.2.2] with ω h1 h2 h3 h4
    have h4' : IsIntegratedSLEPath K (seeded w).xL (seeded w).xR (seeded w).ρL (seeded w).ρR (X ω).W
      ((X ω).toDrive.left (seeded w)) ((X ω).toDrive.right (seeded w)) (B · ω) ⊤ := h2 ▸ h4
    exact ⟨⟨h1.2, h2, h1.1.1, h4.1⟩, ⟨h4', h1.1.2.1⟩, h1.1.2.2.1, by
      rw [h3]; exact subset_closure ⟨u, hu, rfl⟩⟩
  obtain ⟨G, a, b, τ, R, hae⟩ := exists_rig hK0 hord hu hC hs
  obtain ⟨hleg, -, hstr⟩ := circularStep hK hw u hu
  obtain ⟨hD, -, f, hfm, hfe⟩ := R.disk_law hK0 hstr hleg
  have hdm := measurable_diskTargetField K hu
  have hfe' : ∀ᵐ ω ∂e.law, f (diskTargetField K u (h ω)) = rad (a ω).toDrive w u :=
    ae_of_ae_map (R.pr_meas hK0).aemeasurable hfe
  obtain ⟨E, hEm, hE1, hE2⟩ := exists_read hu hS (hfm.comp hdm)
  have hSe' : ∀ᵐ ω ∂e.law, S (h ω) = X ω := by
    rw [← hlaw] at hSe; exact ae_of_ae_map hXh hSe
  have hRm : Measurable fun x : Curve × HField => (f (diskTargetField K u x.2), diskTargetField K u x.2) :=
    ((hfm.comp hdm).prodMk hdm).comp measurable_snd
  refine ⟨fun x => f (diskTargetField K u x.2), ⟨hRm.aemeasurable, ?_⟩, ?_⟩
  · rw [← hp.2, AEMeasurable.map_map_of_aemeasurable hRm.aemeasurable hp.1, ← hD]
    exact Measure.map_congr (hfe'.mono fun ω h1 => Prod.ext h1 rfl)
  · have key : ∀ᵐ x ∂paired K w, x.2 ∈ E ∧ x.1 = Curve.ofRaw (raw (S x.2)) := by
      rw [← hp.2]
      refine (ae_map_iff hp.1 ((measurable_snd hEm).inter (measurableSet_eq_fun measurable_fst
        ((PathMeasurable.measurable_path'.comp hS).comp measurable_snd)))).2 ?_
      filter_upwards [hs, hSe', hae, hfe', hfg] with ω h1 h2 h3 h4 h5
      refine ⟨hE2 _ ?_ ?_ ?_ ?_ ?_, ?_⟩
      · rw [h2]; exact h1.nice
      · rw [h2]; exact h1.chord.cont
      · rw [h2]; exact h1.hit
      · show f (diskTargetField K u (h ω)) ∈ _
        rw [h4]; exact R.rad_cset hK0 ω
      · show (f (diskTargetField K u (h ω))).W = _
        rw [h4, h2, ← h3]; rfl
      · show (X ω).path = Curve.ofRaw (raw (S (h ω)))
        rw [h2, ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h1.nice.1)]
    filter_upwards [key] with x ⟨h1, h2⟩
    obtain ⟨n1, n2, τ', n3, n4, n5⟩ := hE1 _ h1
    rw [h2, ← n2]
    exact crv_eq n1 n3 n4 n5

end IGBlueprint.Lib.N33_1Fin
