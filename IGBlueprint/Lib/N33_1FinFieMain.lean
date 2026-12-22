import IGBlueprint.Lib.N33_1FinFieChar
import IGBlueprint.Lib.N33_1FinFieStage
import IGBlueprint.Lib.N33_1FinArMain
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N4_5ZN

/-!
# Node 33.1: the filling chord determines the field

`covers`: a complete chord which visits every interior point has visited a given compact set at some integer time. `known_field`:
in the coupling the field is known from the stage: at that time the Green form of the unvisited set vanishes on the test
(node 2.2), so the test is known from the driving past. `fieldStep`: **the step `FieldStep` of 33.1**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N33_1FinFie

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1FinHo (Full)
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N25_1Fin (Com)
open IGBlueprint.Lib.PathMeasurable (raw)

/-- **A filling chord has visited a given compact set at some integer time.** -/
theorem covers {a : Stage} (h : Full a) {C : Set ℂ} (hC : IsCompact C) (hH : C ⊆ QuantumZipper.H) :
    ∃ n : ℕ, C ⊆ a.track n := by
  have ht : Tendsto (pt ∘ a.η) atTop (𝓝 pole) := h.nice.1.2.2.2 h.nice.2.1
  have hc : IsClosed (pt '' C) := (hC.image OnePoint.continuous_coe).isClosed
  have hp : pole ∉ pt '' C := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually (hc.isOpen_compl.mem_nhds hp))
  obtain ⟨n, hn⟩ := exists_nat_ge T
  refine ⟨n, fun z hz => ?_⟩
  obtain ⟨t, h0, e⟩ := h.fill z (hH hz)
  refine ⟨t.toNNReal, ⟨zero_le, ?_⟩, e⟩
  by_contra h1
  exact hT t.toNNReal (hn.trans (not_le.1 h1).le) ⟨z, hz, congrArg pt e.symm⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage}
  {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **In the coupling with a filling chord every test is known from the stage.** -/
theorem known_test (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered) (hf : ∀ᵐ ω ∂P, Full (X ω)) (φ : HTest) :
    Measurable[Com (observed X) P] fun ω => h ω φ := by
  have hP : IsProbabilityMeasure P := hC.1
  obtain ⟨r, -⟩ : ∃ r : RecordedDrive w X, True := ⟨N2_2.recordedDrive_of_coupling hC, trivial⟩
  have hτ : ∀ n : ℕ, IsStoppingTime (driveInfo P w X r) (fun _ : Ω => ((n : ℝ≥0) : ℝ≥0∞)) := fun n =>
    isStoppingTime_const _ (n : ℝ≥0)
  have hG : ∀ n, (hτ n).measurableSpace ≤ mΩ := fun n => (hτ n).measurableSpace_le
  have hL : ∀ n, (hτ n).measurableSpace ≤ Com (observed X) P := fun n =>
    (hτ n).measurableSpace_le'.trans (iSup_le fun t => drive_le r t)
  refine known_real fun k => ?_
  have hhm : Measurable h := hC.2.1.2.1
  let ψ : HTest := ((k : ℝ) + 1)⁻¹ • φ
  have e : (fun ω => cis (((k : ℝ) + 1)⁻¹ * h ω φ)) = fun ω => cis (h ω ψ) := by
    funext ω
    show _ = cis (h ω (((k : ℝ) + 1)⁻¹ • φ))
    rw [map_smul]; rfl
  rw [e]
  have hcis : Continuous cis := by unfold cis; fun_prop
  refine known_unit hG hL (hcis.measurable.comp ((LQGMetric.measurable_distOn_apply ψ).comp hhm)).aestronglyMeasurable
    (fun ω => Complex.norm_exp_ofReal_mul_I _) ?_
  have hg : ∀ n : ℕ, ∃ M : Ω → HField, P[fun ω => cis (h ω ψ) | (hτ n).measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M ω ψ) (greenCov (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track n)) ψ ψ) := fun n => by
    have hlt : ∀ᵐ ω ∂P, ((n : ℝ≥0) : ℝ≥0∞) < (X ω).life := by
      filter_upwards [hf] with ω h1
      rw [h1.nice.2.1]; exact ENNReal.coe_lt_top
    obtain ⟨-, -, -, M, hM, -⟩ := N2_2Integrand.atChordStop_of hC hq hw r (hτ n) hlt
    exact ⟨M, hM.2.2 ψ⟩
  choose M hM using hg
  filter_upwards [hf, ae_all_iff.2 hM] with ω h1 h2
  obtain ⟨n, hn⟩ := covers h1 (C := tsupport ψ) ψ.hasCompactSupport ψ.tsupport_subset
  refine ⟨n, ?_⟩
  have hcl : IsClosed ((X ω).track n) := (isCompact_Icc.image h1.nice.cont).isClosed
  have hz : greenCov (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track n)) ψ ψ = 0 := by
    refine green_zero ?_ fun z hz => image_eq_zero_of_notMem_tsupport fun h3 => hz.2 ⟨hz.1, hn h3⟩
    rw [sdiff_self_inter]
    exact (isOpen_lt continuous_const Complex.continuous_im : IsOpen QuantumZipper.H).sdiff hcl
  rw [h2 n, hz]
  unfold charGaussian
  rw [Complex.norm_exp]; simp

/-- **The field is a function of the stage of a filling chord.** -/
theorem known_field (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered) (hf : ∀ᵐ ω ∂P, Full (X ω)) :
    ∃ g : Stage → HField, Measurable g ∧ ∀ᵐ ω ∂P, h ω = g (X ω) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  have hm : Measurable[Com (observed X) P] h :=
    (@LQGMetric.measurable_distOn_iff hWin Ω (Com (observed X) P) h).2 fun φ => known_test hC hq hw hf φ
  refine N22_1Fin.known_factor fun S hS => ?_
  obtain ⟨-, ⟨D, hD, rfl⟩, h1⟩ := hm hS
  exact ⟨D, hD, h1⟩

end IGBlueprint.Lib.N33_1FinFie

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1FinHo (Full)
open IGBlueprint.Lib.N33_1FinFie
open IGBlueprint.Lib.PathMeasurable (raw)

/-- **Step 5 of 33.1: the filling chord determines the field.** -/
theorem fieldStep : FieldStep := by
  intro h19 K w hK hw
  have hK0 : 0 < K := by linarith
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨G, hG, hGe⟩ := N37_3Stage.exists_stageGraph hK0 hw.1.1
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, hXh, hlaw⟩ := N37_3.coupled_spec hK0 hw.1.1
  have hE : Evolves K w e.law F (Stage.toDrive ∘ X) B := ⟨hC.1, hC.2.1.1⟩
  have hl := N61_1.life_eq_top_of_legal hw.1 (e := e) (X := X) ⟨hXm, ⟨F, B, hE⟩, hfg⟩
  have htr : ∀ᵐ ω ∂e.law, (X ω).path.trace = closure half := by
    have h1 := trace_half' h19 hK hw
    have h2 := ae_of_ae_map (PathMeasurable.aemeasurable_path hK0 hw.1.1) h1
    rw [← N4_5ZN.map_stageLaw hK0 hw.1.1 hC hXm hfg] at h2
    exact ae_of_ae_map hXm.aemeasurable h2
  have hf : ∀ᵐ ω ∂e.law, Full (X ω) := by
    filter_upwards [hfg, hl, htr, hC.2.1.1.2.2.2.2] with ω h1 h2 h3 h4
    exact Full.of_trace ⟨h1.2, h2, h1.1.1, h4.1⟩ h3
  obtain ⟨g, hg, hge⟩ := known_field hC hK0 hw.1.1 hf
  obtain ⟨f, hfm, hfe⟩ := read_back w hG hg
  refine ⟨measurable_fst.aemeasurable, f, hfm, ?_⟩
  unfold paired
  refine (ae_map_iff (N37_3.aemeasurable_pathPair hK0 hw.1.1)
    (measurableSet_eq_fun (hfm.comp measurable_fst) measurable_snd)).2 ?_
  have key : ∀ᵐ a ∂coupled K w, f (Curve.ofRaw (raw a.1)) = a.2 := by
    rw [← hlaw] at hGe ⊢
    refine (ae_map_iff hXh (measurableSet_eq_fun
      (hfm.comp (PathMeasurable.measurable_path'.comp measurable_fst)) measurable_snd)).2 ?_
    filter_upwards [ae_of_ae_map hXh hGe, hge, hf, hfg, hC.2.1.1.2.2.2.2, N2_1.ae_reciprocal_transports hE]
      with ω h1 h2 h3 h4 h5 h6
    have h1' : G (h ω) = X ω := h1
    have h7 : rebuild w (X ω).W = X ω :=
      rebuild_eq ⟨h4.1, h4.2, h5.1, h5.2.1, h5.2.2.1⟩ h3.nice.2.1 h6.2
    have h8 := hfe (h ω) (by
      rw [h1']
      exact StrongMarkov.mem_goodM ⟨h4.2, h3.nice.2.1, ⟨h4.1.1, h4.1.2.1⟩, h5.1⟩) (by rw [h1', h7, ← h2])
    rwa [h1'] at h8
  filter_upwards [key, N37_3.ae_good2 hK0 hw.1.1] with a h1 h2
  show f a.1.path = a.2
  rw [PathMeasurable.path_eq_raw h2.1]; exact h1

end IGBlueprint.Lib.N33_1Fin
