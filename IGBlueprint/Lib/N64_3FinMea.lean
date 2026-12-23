import IGBlueprint.Lib.N64_3FinRoot
import IGBlueprint.Lib.N64_3FinCha
import IGBlueprint.Lib.N57_2FinInC
import IGBlueprint.Lib.N51_1FinRotBlk
import IGBlueprint.Lib.N51_1FinTreRea
import IGBlueprint.Lib.N51_1Fin
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N56_9FinStem
import IGBlueprint.Lib.N43_3FinMeaA

/-!
# Node 64.3: measurability of the two clauses which compare the root ray with the cut and with the parent (`measStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.CurveMeas (measurable_part part_eq_partOf continuous_partOf)

section Prefix

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem part_time (c : Curve) : Continuous fun s : unitInterval => Curve.ofRaw (CurveMeas.partOf c.rep 0 s) := by
  have h0 : Continuous fun s : unitInterval => (c.rep, (0:ℝ), (s:ℝ)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
  have h1 := CurveBorel.continuous_ofRaw.comp (Continuous.comp (g := fun x : RawCurve × ℝ × ℝ => CurveMeas.partOf x.1 x.2.1 x.2.2)
    continuous_partOf h0)
  exact h1

theorem part_dist (p : Curve × Curve) : Continuous fun s : unitInterval => dist (p.2.part 0 s) p.1 := by
  have h1 : Continuous fun c : Curve => dist c p.1 := continuous_id.dist continuous_const
  have h2 : (fun s : unitInterval => dist (p.2.part 0 s) p.1) =
      (fun c : Curve => dist c p.1) ∘ fun s : unitInterval => Curve.ofRaw (CurveMeas.partOf p.2.rep 0 s) :=
    funext fun s => congrArg (fun c : Curve => dist c p.1) (part_eq_partOf p.2 0 s)
  rw [h2]
  exact h1.comp (part_time p.2)

theorem part_meas (s : ℝ) : Measurable fun c : Curve => c.part 0 s := by
  have h0 : Measurable fun c : Curve => (c, (0:ℝ), s) := measurable_id.prodMk measurable_const
  exact measurable_part.comp h0

theorem dist_meas (f : Curve → Curve) (hf : Measurable f) : Measurable fun p : Curve × Curve => dist (f p.2) p.1 :=
  (hf.comp measurable_snd).dist measurable_fst

theorem part_dist_meas (s : unitInterval) : Measurable fun p : Curve × Curve => dist (p.2.part 0 s) p.1 :=
  dist_meas (fun c => c.part 0 s) (part_meas s)

/-- **To be a start of a curve is measurable.** -/
theorem measurableSet_prefix : MeasurableSet {p : Curve × Curve | p.1.Prefix p.2} := by
  let F : Curve × Curve → unitInterval → ℝ := fun p s => dist (p.2.part 0 s) p.1
  have hc : ∀ p, Continuous (F p) := part_dist
  have hm : ∀ s, Measurable fun p => F p s := part_dist_meas
  have e : {p : Curve × Curve | p.1.Prefix p.2} =
      ⋂ n : ℕ, ⋃ m : ℕ, {p | F p (TopologicalSpace.denseSeq unitInterval m) < 1 / ((n:ℝ) + 1)} := by
    ext p
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, h1⟩ n
      have h2 : F p ⟨t, ht⟩ = 0 := by show dist (p.2.part 0 t) p.1 = 0; rw [h1, dist_self]
      have h3 : IsOpen {s | F p s < 1 / ((n:ℝ) + 1)} := isOpen_lt (hc p) continuous_const
      obtain ⟨_, h4, m, rfl⟩ := (TopologicalSpace.denseRange_denseSeq unitInterval).exists_mem_open h3
        ⟨⟨t, ht⟩, by show F p _ < _; rw [h2]; positivity⟩ |> fun ⟨m, hm⟩ => (⟨_, hm, m, rfl⟩ : ∃ x, x ∈ {s | F p s < 1 / ((n:ℝ) + 1)} ∧ ∃ m,
          TopologicalSpace.denseSeq unitInterval m = x)
      exact ⟨m, h4⟩
    · intro h
      obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set unitInterval)) ⟨0, mem_univ _⟩ (hc p).continuousOn
      have h0 : F p s = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε => by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨m, hm⟩ := h n
        rw [zero_add]
        exact ((hs (mem_univ _)).trans hm.le).trans hn.le) dist_nonneg
      exact ⟨s, s.2, dist_eq_zero.1 h0⟩
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => measurableSet_lt (hm _) measurable_const

theorem measurableSet_strict : MeasurableSet {p : Curve × Curve | p.1.StrictPrefix p.2} :=
  measurableSet_prefix.inter (measurableSet_eq_fun measurable_fst measurable_snd).compl

theorem measurable_exchange_map : Measurable fun c : Curve => c.map exchange :=
  (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable

theorem null_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → Sph} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    NullMeasurableSet {x | f x = g x} P := nullMeasurableSet_eq_fun hf hg

theorem half_meas : MeasurableSet (half : Set Sph) := N17_2Far.isOpen_half.measurableSet

end Prefix

/-- The coded stages of a ray are read from the field. -/
theorem aem_stage {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (i : ℕ) :
    AEMeasurable (fun h => Ray.geometry hWin z (halfRay k θ b z h) i) b.law := by
  have hHt := N43_1Fin.half_greenian.2.1
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
  have h1 := N28_4Fin.aem_geometry (h := id) hk (N43_1Fin.half_fits hb) (N43_2Fin.isProb_law hk hb)
    ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩ (N43_2Fin.version (θ := θ) hk hb hz).2
  exact (measurable_pi_apply i).comp_aemeasurable h1

section Main

variable {K : ℝ} {w : Word} {u : ℂ} {θ : ℝ}

/-- The root ray is a measurable function of the parent field. -/
theorem stem_meas (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (θ : ℝ) :
    AEMeasurable (fun g => (rootRay (fusedAt K w g u) θ).stem) (w.field K) := by
  obtain ⟨hk, -⟩ := flow_of hK
  have h1 : ∀ s : Side, AEMeasurable (fun h => (rootArr K s θ h).stem) (s.rootLaw K) := fun s => by
    have hb := const_valid (s.rootHeight K + -period (dual K))
    have h2 := N56_9Fin.aem_path (θ := θ) hk hb I_H
    rw [← root_law (K := K) hk.1 s] at h2
    exact h2.comp_aemeasurable (N14_1.measurable_shift_c _).aemeasurable
  have hU : AEMeasurable (fun g => Fusion.unsigned (fusedAt K w g u)) (w.field K) := by
    obtain ⟨Z, _, _, ζ, σ, D, -, hG, -⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
    exact hG.2.1
  have hS := N51_1Fin.side_meas h35 N51_1Fin.codeStep hK hw hu
  let M : Side × HField → Curve := fun p => (h1 p.1).mk _ p.2
  have hM : Measurable M := measurable_from_prod_countable_right fun s => (h1 s).measurable_mk
  have h3 := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => (rootArr K s θ h).stem = (h1 s).mk _ h) fun s => (h1 s).ae_eq_mk
  exact (hM.comp_aemeasurable (hS.prodMk hU)).congr (h3.mono fun g hg => hg.symm)

theorem measStep : MeasStep := by
  intro h35 K w θ hK hw u hu
  obtain ⟨hk, -⟩ := flow_of hK
  have hcode := N51_1Fin.code_meas h35 N51_1Fin.codeStep hK hw hu
  have hpast : AEMeasurable (fun g => Fusion.past (fusedAt K w g u)) (w.field K) := measurable_fst.comp_aemeasurable hcode
  have hch : ∀ p ∈ closure half, AEMeasurable (fun g => Fusion.chart (fusedAt K w g u) p) (w.field K) := fun p hp => by
    have h1 : AEMeasurable (fun g => (Fusion.code (fusedAt K w g u)).2.2.2.2 p) (w.field K) :=
      (measurable_pi_apply p).comp_aemeasurable (measurable_snd.snd.snd.snd.comp_aemeasurable hcode)
    refine h1.congr (Eventually.of_forall fun g => ?_)
    exact ite_eq_left hp
  have hck : ∀ᵐ g ∂w.field K, N51_1Fin.Tre.Ck u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u)) :=
    (N51_1Fin.Krn.tgt_ae h35 hK hw hu).mono fun g hg => hg.ck
  have hst := stem_meas h35 hK hw hu θ
  have hcl : ∀ᵐ g ∂w.field K, (rootRay (fusedAt K w g u) θ).stem.trace ⊆ closure half :=
    N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => (rootArr K s θ h).stem.trace ⊆ closure half) fun s =>
      (root_ae hk.1 s (-period (dual K)) (ae_good (θ := θ) hk (const_valid _) I_H)).mono fun h hh => stem_closed I_H hh
  have hq := N42_1Fin.aemeasurable_mapCurve (hck.mono fun g hg => hg.K_cont) hch hst hcl
  have hqe : AEMeasurable (fun g => ((rootRay (fusedAt K w g u) θ).stem.map (Fusion.chart (fusedAt K w g u))).map exchange) (w.field K) :=
    measurable_exchange_map.comp_aemeasurable hq
  have hgeo : ∀ i, AEMeasurable (fun g => Ray.geometry hWin (-u⁻¹) (halfRay (dual K) (θ - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)) i)
      (w.field K) := fun i => by
    obtain ⟨h1, h2⟩ := N47_2Fin.Pie.out_law K w
    have h3 := aem_stage (θ := θ - π) hk (N47_2Fin.outerSteps_valid K w) (neg_inv_H hu) i
    rw [← h2] at h3
    exact h3.comp_aemeasurable h1
  have hfin : AEMeasurable (fun g => ((rootRay (fusedAt K w g u) θ).stem.map (Fusion.chart (fusedAt K w g u))).finish) (w.field K) :=
    N43_3Fin.measurable_finish.comp_aemeasurable hq
  have hpf : AEMeasurable (fun g => (Fusion.past (fusedAt K w g u)).finish) (w.field K) := N43_3Fin.measurable_finish.comp_aemeasurable hpast
  have m1 : NullMeasurableSet {g | ((rootRay (fusedAt K w g u) θ).stem.map (Fusion.chart (fusedAt K w g u))).finish ∈ half} (w.field K) :=
    hfin.nullMeasurableSet_preimage half_meas
  have m2 : NullMeasurableSet {g | ((rootRay (fusedAt K w g u) θ).stem.map (Fusion.chart (fusedAt K w g u))).finish =
      (Fusion.past (fusedAt K w g u)).finish} (w.field K) := null_eq hfin hpf
  have m3 := NullMeasurableSet.iUnion fun i => (hqe.prodMk (hgeo i)).nullMeasurableSet_preimage measurableSet_strict
  refine ((m1.inter m2.compl).inter m3).congr (Eventually.of_forall fun g => ?_)
  refine propext ?_
  show ((_ ∈ half ∧ ¬ _ = _) ∧ g ∈ ⋃ i, _) ↔ ((_ ∈ half ∧ _ ∉ {_}) ∧ ∃ i, _)
  rw [mem_iUnion]; rfl

end Main

end IGBlueprint.Lib.N64_3Fin
