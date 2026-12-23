import IGBlueprint.Lib.N63_1FinCor
import IGBlueprint.Lib.N63_1FinUms
import IGBlueprint.Lib.N63_1FinFix
import IGBlueprint.Lib.N42_1FinSampler
import IGBlueprint.Lib.ExtMillerWuGe

/-!
# Node 63.1: the stage of the arc

`stg_host`: for a clean host, the path of the arc of a side is the path of a stage which is good in the sense of 62.8, with the launch word
and the launch field of the host.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every)
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid StageGoodD StageStepD stageStepD)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {K : ℝ} {e : Side → ℝ} {s : Side}

/-- The launch field. -/
def Fs (K : ℝ) (e : Side → ℝ) (s : Side) (g : HField) : HField := moveField hWin (pos e s) 0 (nat K g s)

theorem Fs_law (hK : narrow K) (e : Side → ℝ) (s : Side) :
    AEMeasurable (Fs K e s) ((wd K e).field K) ∧ ((wd K e).field K).map (Fs K e s) = (lau K e s).field (dual K) := by
  obtain ⟨h1, h2⟩ := mov_law K e s
  have h3 : Fs K e s = (fun g : HField => shift g (s.θ * chi (dual K))) ∘ mov K e s := funext fun g => mov_shift g
  have h4 := ExtMillerWu.law_shift (dual_flow hK) (bk_valid (K := K) (e := e) (s := s)) s.θ
  rw [h3]
  refine ⟨(N7_4Fin.measurable_shift _).comp_aemeasurable h1, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable (N7_4Fin.measurable_shift _).aemeasurable h1, h2, h4, lau_eq]; rfl

theorem meas_Fs (K : ℝ) (s : Side) : Measurable fun p : EG => Fs K p.1 s p.2 :=
  N62_7Fin.meas_moveF.comp (((meas_nat K s).comp measurable_snd).prodMk ((meas_pos s).comp measurable_fst))

/-- The stage sample. -/
def smp : ℝ × Word × HField → Stage := Classical.choose N42_1Fin.exists_sampler

theorem smp_spec : Sampler smp := Classical.choose_spec N42_1Fin.exists_sampler

/-- The stage of the arc. -/
def Sg (K : ℝ) (S : Set Sample) (s : Side) (p : EG) : Prop :=
  ∃ X : Stage, StageGoodD (dual K) S (lau K p.1 s) X (Fs K p.1 s p.2) ∧ X.path = pre K p.1 p.2 s

theorem gd_ae {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : ∀ᵐ x ∂coupled k w, x.1 ∈ PathMeasurable.good := by
  have hμ : IsCoupledLaw k w (coupled k w) := N37_3.coupled_spec hk hw
  obtain ⟨e, X, h, F, B, hP, hXm, hC, hr, hμe⟩ := N2_3.isCoupledLaw_data hμ
  rw [hμe]
  refine (ae_map_iff (p := fun x : Stage × HField => x.1 ∈ PathMeasurable.good) (hXm.prodMk hC.2.1).aemeasurable
    (measurable_fst PathMeasurable.measurableSet_good)).2 ?_
  filter_upwards [hr] with ω hω
  exact PathMeasurable.good_of_generated hω.2.1

/-- The measurable form. -/
def Sgm (K : ℝ) (E : Set (Word × (Stage × HField))) (s : Side) (p : EG) : Prop :=
  let X := smp (dual K, lau K p.1 s, Fs K p.1 s p.2)
  (lau K p.1 s, (X, Fs K p.1 s p.2)) ∈ E ∧ X ∈ PathMeasurable.good ∧ Curve.ofRaw (PathMeasurable.raw X) = pre K p.1 p.2 s

theorem meas_sgm (hK : narrow K) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E) (s : Side) : MeasurableSet {p : EG | Sgm K E s p} := by
  have h1 : Measurable fun p : EG => lau K p.1 s := (meas_lau hK s).comp measurable_fst
  have h2 := meas_Fs K s
  have h3 : Measurable fun p : EG => smp (dual K, lau K p.1 s, Fs K p.1 s p.2) := smp_spec.1.comp (measurable_const.prodMk (h1.prodMk h2))
  exact ((h1.prodMk (h3.prodMk h2)) hE).inter ((h3 PathMeasurable.measurableSet_good).inter
    (measurableSet_eq_fun (PathMeasurable.measurable_path'.comp h3) (meas_pre hK s)))

theorem sgm_ae (hK : narrow K) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E)
    (h : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) (he : Dep e) (hs : ft e s ≠ pole) :
    ∀ᵐ g ∂(wd K e).field K, Sgm K E s (e, g) := by
  have hk := dual_flow hK
  have hl := lau_legal hK he hs
  have hr : (lau K e s).ready := N5_2.ready_of_legal hl
  obtain ⟨m1, m2⟩ := Fs_law hK e s
  have h1 : ∀ᵐ a ∂coupled (dual K) (lau K e s), (lau K e s, (smp (dual K, lau K e s, a.2), a.2)) ∈ E ∧ smp (dual K, lau K e s, a.2) ∈ PathMeasurable.good ∧
      Curve.ofRaw (PathMeasurable.raw (smp (dual K, lau K e s, a.2))) = N47_2Fin.jointGraph ((dual K, lau K e s), a.2) := by
    have h2 := (N47_2Fin.Wal.jointGraph_spec.2 (dual K) (lau K e s) hk.1 hl.1).2
    unfold paired at h2
    have h3 : ∀ᵐ a ∂coupled (dual K) (lau K e s), Curve.ofRaw (PathMeasurable.raw a.1) = N47_2Fin.jointGraph ((dual K, lau K e s), a.2) := by
      have hp := N2_3.ae_path_coupled hk.1 hl.1
      have e1 : (coupled (dual K) (lau K e s)).map (fun a => (a.1.path, a.2)) =
          (coupled (dual K) (lau K e s)).map fun a => (Curve.ofRaw (PathMeasurable.raw a.1), a.2) :=
        Measure.map_congr (hp.mono fun a ha => by show (_, _) = (_, _); rw [ha])
      rw [e1] at h2
      have hm : Measurable fun a : Stage × HField => (Curve.ofRaw (PathMeasurable.raw a.1), a.2) :=
        (PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd
      exact (ae_of_ae_map hm.aemeasurable h2).mono fun a ha => ha.symm
    filter_upwards [h _ hr, h3, smp_spec.2 (dual K) ⟨hk.1, hk.2.le⟩ _ hr, N2_3.ae_path_coupled hk.1 hl.1, gd_ae hk.1 hl.1] with a a1 a2 a3 _ a5
    rw [a3]
    exact ⟨a1, a5, a2⟩
  have h4 : ∀ᵐ g ∂(lau K e s).field (dual K), (lau K e s, (smp (dual K, lau K e s, g), g)) ∈ E ∧ smp (dual K, lau K e s, g) ∈ PathMeasurable.good ∧
      Curve.ofRaw (PathMeasurable.raw (smp (dual K, lau K e s, g))) = N47_2Fin.jointGraph ((dual K, lau K e s), g) := by
    have hG : Measurable fun g : HField => smp (dual K, lau K e s, g) := smp_spec.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hB : MeasurableSet {g : HField | (lau K e s, (smp (dual K, lau K e s, g), g)) ∈ E ∧ smp (dual K, lau K e s, g) ∈ PathMeasurable.good ∧
        Curve.ofRaw (PathMeasurable.raw (smp (dual K, lau K e s, g))) = N47_2Fin.jointGraph ((dual K, lau K e s), g)} :=
      ((measurable_const.prodMk (hG.prodMk measurable_id)) hE).inter ((hG PathMeasurable.measurableSet_good).inter
        (measurableSet_eq_fun (PathMeasurable.measurable_path'.comp hG) (N47_2Fin.Wal.jointGraph_spec.1.comp (measurable_const.prodMk measurable_id))))
    rw [← N37_3.coupled_snd hk.1 hl.1]
    exact (ae_map_iff measurable_snd.aemeasurable hB).2 h1
  rw [← m2] at h4
  exact ae_of_ae_map m1 h4

/-- **The stage of the arc of a host.** -/
theorem stg_host (I : Inp) {S : ℝ → Set Sample} (hS : ∀ K, narrow K → Carrier (dual K) (S K)) :
    Every fun d => ∀ s, active d s → Sg d.K (S d.K) s (depth d, field d) := by
  intro K z L R hK hR
  obtain ⟨E, hE, h1, h2⟩ := stageStepD (dual_flow hK) (S K) (hS K hK)
  have h3 := fun s => hostStep I K z L R hK hR {p | ft p.1 s ≠ pole → Sgm K E s p} (um_ne s (UM.of (meas_sgm hK hE s)))
    fun e he => by
      by_cases hs : ft e s = pole
      · exact ae_of_all _ fun g h => absurd hs h
      · exact (sgm_ae hK hE h1 he hs).mono fun g hg _ => hg
  filter_upwards [h3 .left, h3 .right] with h a b i j hc s hs
  have h4 : Sgm K E s (depth (N50_2Fin.hst K z L R h i j), field (N50_2Fin.hst K z L R h i j)) := by
    cases s with
    | left => exact a i j hc hs
    | right => exact b i j hc hs
  obtain ⟨b1, b2, b3⟩ := h4
  exact ⟨_, h2 _ b1, (PathMeasurable.path_eq_raw b2).trans b3⟩

end IGBlueprint.Lib.N63_1Fin
