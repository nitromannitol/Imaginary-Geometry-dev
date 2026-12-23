import IGBlueprint.Lib.N33_1FinISh
import IGBlueprint.Lib.N24_2FinFull
import IGBlueprint.Lib.RepDiskUniq

/-!
# Node 33.1: the law of the radial path with the disk field

`Rig.core`: the pair (radial path, disk field) has the survival property of the disk kernel. `Rig.disk_law`: so its law is
the disk kernel, and the path is a function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (Rec)

variable {K : ℝ} {w : Word} {u : ℂ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {G : Filtration ℝ≥0 mΩ} {a : Ω → Stage} {b : Ω → ℝ≥0 → ℝ} {τ : Ω → ℝ} {h : Ω → HField}

/-- The radial path with the disk field. -/
def pr (K : ℝ) (w : Word) (u : ℂ) (a : Ω → Stage) (h : Ω → HField) (ω : Ω) : DiskPair :=
  (rad (a ω).toDrive w u, diskTargetField K u (h ω))

theorem map_int (φ : DiskTest) (t : ℝ≥0) {B : Set RadialCode} (hB : MeasurableSet B) {p : Ω → DiskPair} (hp : Measurable p) :
    ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, cis (x.2 φ) ∂P.map p = ∫ ω in {ω | cod t (p ω).1 ∈ B}, cis ((p ω).2 φ) ∂P :=
  setIntegral_map (f := fun x : DiskPair => cis (x.2 φ)) (measurable_cod1 t hB)
    ((measurable_cisf φ).comp measurable_snd).aestronglyMeasurable hp.aemeasurable

namespace Rig

variable (R : Rig K w u P G a b τ h) (hK : 0 < K) (hstr : (w.circular K u).strength K = 0)
include R hK

theorem pr_meas : Measurable (pr K w u a h) :=
  (R.rad_meas hK).prodMk ((measurable_diskTargetField K R.imu).comp R.meas)

include hstr

theorem int_disk (t : ℝ≥0) (φ : DiskTest) {B : Set RadialCode} (hB : MeasurableSet B)
    (hs : ∀ c ∈ B, tsupport φ ⊆ dm t c) :
    ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, cis (x.2 φ) ∂P.map (pr K w u a h) =
      ∫ ω in {ω | cod t (rad (a ω).toDrive w u) ∈ B},
        psi K 0 (w.diskConstant K u) (w.circular K u) (fun _ => t) φ (rad (a ω).toDrive w u) ∂P := by
  have := R.prob
  have hD : Measurable fun ω => diskTargetField K u (h ω) := (measurable_diskTargetField K R.imu).comp R.meas
  rw [map_int φ t hB (R.pr_meas hK)]
  have hE := R.cod_ev hK t hB
  show ∫ ω in {ω | cod t (rad (a ω).toDrive w u) ∈ B}, cis (diskTargetField K u (h ω) φ) ∂P = _
  rw [← setIntegral_condExp (R.Fil.le t) (integrable_cisf (f := fun ω => diskTargetField K u (h ω) φ)
    ((N25_2.measurable_eval φ).comp hD)) hE]
  refine setIntegral_congr_ae (R.Fil.le t _ hE) ?_
  filter_upwards [R.char_disk hK hstr t φ] with ω h1 hω
  refine h1 ?_
  have h2 := hs _ hω
  rwa [dm_cod (R.rad_cset hK ω) rfl] at h2

/-- **The survival property of the pair.** -/
theorem core (hord : (w.circular K u).ordered)
    (hg : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (w.circular K u), Gp K (0 / Real.sqrt K) (w.circular K u) r)
    (hL : DiskKernels K 0 (w.diskConstant K u) (diskK K 0 (w.diskConstant K u))) :
    Core K (0 / Real.sqrt K) (w.circular K u) (diskK K 0 (w.diskConstant K u) (w.circular K u)) (P.map (pr K w u a h)) := by
  have := R.prob
  have hpK : IsProbabilityMeasure (diskK K 0 (w.diskConstant K u) (w.circular K u)) := hL.1.2 _ hord
  have hKf := (hL.2 _ hord).1.1
  have hpm := R.pr_meas hK
  have hfst : (P.map (pr K w u a h)).map Prod.fst = radial K (0 / Real.sqrt K) (w.circular K u) := by
    rw [Measure.map_map measurable_fst hpm]
    exact R.rad_law hK hstr hord
  have hrad := R.rad_meas hK
  refine ⟨(Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance, hfst, fun t φ B hB hs => ?_, fun t φ ψ B hB hs => ?_⟩
  · rw [R.int_disk hK hstr t φ hB hs]
    obtain ⟨Q, hQm, hQ⟩ := exists_rm (τ := fun _ => (t : ℝ≥0)) hg aemeasurable_const
    set C : Set Rec := {z : Rec | (recordCode z).2 ∈ B} with hCd
    have hC : MeasurableSet C := (measurable_snd.comp measurable_recordCode) hB
    have he : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (w.circular K u), (Q r ∈ C) ↔ cod t r ∈ B := by
      filter_upwards [hg, hQ] with r e1 e2
      show (recordCode (Q r)).2 ∈ B ↔ _
      rw [e2, code_record e1.cset]
    obtain ⟨g, hgm, -, hg1, hg2⟩ := exists_charFn hKf hQm φ
    have h2 := charAt_disk hK hord hL hg (RepDisk.recordStop_const (t : ℝ≥0)) φ
    have k1 : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (w.circular K u), Q r ∈ C →
        g (Q r) = psi K 0 (w.diskConstant K u) (w.circular K u) (fun _ => t) φ r := by
      refine ae_path hKf (p := fun r => Q r ∈ C → g (Q r) = psi K 0 (w.diskConstant K u) (w.circular K u) (fun _ => t) φ r) ?_
      unfold CharAt at h2
      rw [sigma_rm hKf hQ] at h2
      filter_upwards [h2, hg1, ae_pair hKf he, ae_pair hKf hg] with x e1 e2 e3 e4 hx
      rw [← e2]
      refine e1 ?_
      have := hs _ (e3.1 hx)
      rwa [dm_cod e4.cset e4.life] at this
    have h5 : ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, cis (x.2 φ) ∂diskK K 0 (w.diskConstant K u) (w.circular K u) =
        ∫ x in (fun x : DiskPair => Q x.1) ⁻¹' C, cis (x.2 φ) ∂diskK K 0 (w.diskConstant K u) (w.circular K u) :=
      setIntegral_congr_set ((ae_pair hKf he).mono fun x hx => propext hx.symm)
    have hρ := R.rad_law hK hstr hord
    rw [h5, hg2 C hC, setIntegral_map hC hgm.aestronglyMeasurable hQm.aemeasurable, ← hρ,
      setIntegral_map (f := fun r => g (Q r)) (hQm hC) (hgm.comp hQm).aestronglyMeasurable hrad.aemeasurable]
    rw [← hρ] at he k1
    have he' := ae_of_ae_map hrad.aemeasurable he
    have k1' := ae_of_ae_map hrad.aemeasurable k1
    have e6 : ∫ ω in {ω | cod t (rad (a ω).toDrive w u) ∈ B},
        psi K 0 (w.diskConstant K u) (w.circular K u) (fun _ => t) φ (rad (a ω).toDrive w u) ∂P =
        ∫ ω in (fun ω => rad (a ω).toDrive w u) ⁻¹' (Q ⁻¹' C),
          psi K 0 (w.diskConstant K u) (w.circular K u) (fun _ => t) φ (rad (a ω).toDrive w u) ∂P :=
      setIntegral_congr_set (he'.mono fun x hx => propext hx.symm)
    rw [e6]
    refine setIntegral_congr_ae (hrad (hQm hC)) ?_
    filter_upwards [k1'] with ω h1 hω
    exact (h1 hω).symm
  · have hE := R.cod_ev hK t hB
    have h1 := R.shift_disk t φ ψ _ hE (ae_of_all _ fun ω hω => by
      have h2 := hs _ hω
      rwa [dm_cod (R.rad_cset hK ω) rfl] at h2)
    rw [map_int _ t hB hpm, map_int _ t hB hpm]
    exact h1

/-- **The law of the pair is the disk kernel, and the path is a function of the field.** -/
theorem disk_law (hleg : (w.circular K u).legal) :
    P.map (pr K w u a h) = diskK K 0 (w.diskConstant K u) (w.circular K u) ∧
      Recovers (P.map (pr K w u a h)) Prod.snd Prod.fst := by
  have hL : DiskKernels K 0 (w.diskConstant K u) (diskK K 0 (w.diskConstant K u)) :=
    Classical.epsilon_spec (p := DiskKernels K 0 (w.diskConstant K u)) (N21_1Final.n21_1 K 0 _ hK).2
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hleg
  have hrg := ae_rg (μ := 0 / Real.sqrt K) hK hε hcl
  have hc := R.core hK hstr hleg.1 (hrg.mono fun r hr => hr.gp) hL
  have hs := survival_of_core hK hleg.1 hL (hrg.mono fun r hr => hr.gp) (hrg.mono fun r hr => hr.tip_cont) hc
  have h1 := N24_2Fin.n24_2 K 0 (w.diskConstant K u) (w.circular K u) hK hleg _ hs
  exact ⟨h1.2, h1.1⟩

end Rig

end IGBlueprint.Lib.N33_1Fin
