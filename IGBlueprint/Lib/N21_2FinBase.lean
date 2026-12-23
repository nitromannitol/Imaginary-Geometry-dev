import IGBlueprint.Lib.N21_2FinGiven
import IGBlueprint.Lib.N21_2FinShift
import IGBlueprint.Lib.N21_2FinRec
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N20_0UnboundedStop

/-! # Node 21.2: the plane ray with the disk field at a cut

`jt hp K s` is the joint law of the entrance ray and of the disk field at the time `s`: the law of
the record at `s`, of the inward path and of the disk field is the law of the record followed by the
disk kernel of the word at `s` (`jt_base`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0

theorem exists_fibre {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {A : Set X}
    {L : X → Measure Y} (h : ProbKernelOn A L) :
    ∃ K : Kernel X Y, IsMarkovKernel K ∧ ∀ a ∈ A, K a = L a := by
  obtain ⟨⟨L', hm, hE⟩, hp⟩ := h
  have hS : MeasurableSet {x | L' x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton 1)
  let K : Kernel X Y := ⟨fun x => if x ∈ {x | L' x univ = 1} then L' x
    else Measure.dirac (Classical.arbitrary Y), Measurable.ite hS hm measurable_const⟩
  refine ⟨K, ⟨fun x => ?_⟩, fun a ha => ?_⟩
  · show IsProbabilityMeasure (if _ then _ else _)
    split_ifs with hx
    · exact ⟨hx⟩
    · infer_instance
  · have h1 : L' a univ = 1 := by rw [hE ha]; exact (hp a ha).measure_univ
    show (if _ then _ else _) = _
    rw [ite_eq_left (show a ∈ {x | L' x univ = 1} from h1), hE ha]

/-- The words of a plane record. -/
def Legal (ρ : ℝ) (a : CircleWord) : Prop :=
  ∃ w v : ℝ, v + 2 * π - w ∈ Icc 0 (2 * π) ∧ a = CircleWord.reciprocal w v ρ

theorem Legal.ordered {ρ : ℝ} {a : CircleWord} (h : Legal ρ a) : a.ordered := by
  obtain ⟨w, v, hx, rfl⟩ := h
  exact recip_ordered hx

/-- The word of a plane record. -/
def word (z : PlaneRecord) : CircleWord := z.2.2

theorem measurable_word : Measurable word := measurable_snd.snd

section Ray

variable {p : Seed}

theorem planeLaw (hp : p.good) : PlaneLaw p.q p.ρ p.μ p.rayLaw :=
  Classical.epsilon_spec (existsUnique_planeLaw (μ := p.μ) hp.1 hp.2).exists

theorem prob_ray (hp : p.good) : IsProbabilityMeasure p.rayLaw := (planeLaw hp).1

theorem ae_fine (hp : p.good) : ∀ᵐ e ∂p.rayLaw, FineRay e := (planeLaw hp).2.1

theorem ae_cont (hp : p.good) : ∀ᵐ e ∂p.rayLaw, e ∈ planeCont :=
  (ae_fine hp).mono fun _ he => ⟨⟨he.contU, he.contη⟩, he.2.1⟩

theorem aem_record (hp : p.good) {τ : PlaneRay → ℝ} (hτ : AEMeasurable τ p.rayLaw) :
    AEMeasurable (fun e => e.record p.ρ (τ e)) p.rayLaw := aemeasurable_plane_record (ae_cont hp) hτ p.ρ

theorem aem_inward (hp : p.good) {τ : PlaneRay → ℝ} (hτ : AEMeasurable τ p.rayLaw) :
    AEMeasurable (fun e => e.inward (τ e)) p.rayLaw := aemeasurable_plane_inward (ae_cont hp) hτ

theorem legal_initial {e : PlaneRay} (he : e.generated) (ρ s : ℝ) : Legal ρ (e.initial ρ s) := by
  refine ⟨e.w s, e.v s, ?_, rfl⟩
  have h := ((he s).2.2.2 s le_rfl).1
  have h2 : e.v s + 2 * π - e.w s = fullTurn - e.X s := by unfold PlaneRay.v fullTurn; ring
  rw [h2]
  exact ⟨by linarith [h.2], by have := h.1; unfold fullTurn; linarith⟩

theorem ae_legal (hp : p.good) (s : ℝ) :
    ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ s), Legal p.ρ (word z) := by
  have h : ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ s), z ∈ legalPlaneRecord p.ρ :=
    (ae_map_iff (aem_record hp aemeasurable_const) (measurableSet_legalPlaneRecord p.ρ)).2
      ((ae_fine hp).mono fun e he => record_legalPlaneRecord he.1 p.ρ s)
  exact h.mono fun z hz => ⟨z.2.2.w, RMk.headV z.2.2, hz.2, eq_reciprocal_of_mem hz.1⟩

variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair)

/-- The disk kernel read at the word of a record. -/
def wordK : Kernel PlaneRecord DiskPair := K.comap word measurable_word

instance [IsMarkovKernel K] : IsMarkovKernel (wordK K) := by unfold wordK; infer_instance

instance [IsMarkovKernel K] : IsMarkovKernel ((wordK K).map Prod.fst) :=
  Kernel.IsMarkovKernel.map _ measurable_fst

/-- The law of the record, the inward path and the disk field at the time `s`. -/
def baseLaw (p : Seed) (s : ℝ) : Measure (PlaneRecord × DiskPair) :=
  (p.rayLaw.map fun e => e.record p.ρ s) ⊗ₘ wordK K

def splitR (x : PlaneRecord × DiskPair) : (PlaneRecord × Radial) × DiskField := ((x.1, x.2.1), x.2.2)

theorem measurable_splitR : Measurable splitR :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd

/-- The same law with the field separated. -/
def baseSplit (p : Seed) (s : ℝ) : Measure ((PlaneRecord × Radial) × DiskField) :=
  (baseLaw K p s).map splitR

def cutPair (p : Seed) (s : ℝ) (e : PlaneRay) : PlaneRecord × Radial := (e.record p.ρ s, e.inward s)

theorem aem_cutPair (hp : p.good) (s : ℝ) : AEMeasurable (cutPair p s) p.rayLaw :=
  (aem_record hp aemeasurable_const).prodMk (aem_inward hp aemeasurable_const)

theorem fst_kernel (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    {a : CircleWord} (ha : a.ordered) : (K a).map Prod.fst = radial p.q (p.b/Real.sqrt p.q) a := by
  rw [hK a ha]; exact (hL.2 a ha).1.1

theorem neg_mu (p : Seed) : -p.μ = p.b/Real.sqrt p.q := by unfold Seed.μ; ring

theorem recordStop_time (P : Measure PlaneRay) (s : ℝ) : RecordStop P PlaneRay.past fun _ => s :=
  ⟨aemeasurable_const, fun t => by
    by_cases h : s ≤ t
    · exact ⟨univ, @MeasurableSet.univ _ (observed fun e : PlaneRay => e.past t),
        Eventually.of_forall fun e => by simp [h]⟩
    · exact ⟨∅, @MeasurableSet.empty _ (observed fun e : PlaneRay => e.past t),
        Eventually.of_forall fun e => by simp [h]⟩⟩

variable [hg : Fact p.good]

instance : IsProbabilityMeasure p.rayLaw := prob_ray hg.out

instance [IsMarkovKernel K] (s : ℝ) : IsProbabilityMeasure (baseLaw K p s) := by
  have : IsProbabilityMeasure (p.rayLaw.map fun e => e.record p.ρ s) :=
    (Measure.isProbabilityMeasure_map_iff (aem_record hg.out aemeasurable_const)).2 inferInstance
  unfold baseLaw; infer_instance

instance [IsMarkovKernel K] (s : ℝ) : IsProbabilityMeasure (baseSplit K p s) :=
  (Measure.isProbabilityMeasure_map_iff measurable_splitR.aemeasurable).2 inferInstance

/-- The inward path given the record. -/
theorem ray_givenL [IsMarkovKernel K] (hL : DiskKernels p.q p.b p.C L)
    (hK : ∀ a : CircleWord, a.ordered → K a = L a) {τ : PlaneRay → ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    GivenL p.rayLaw (fun e => e.record p.ρ (τ e)) (fun e => e.inward (τ e))
      ((wordK K).map Prod.fst) := by
  have h := wpLaw_restart (μ := p.μ) hg.out.1 hg.out.2 hτ
  refine givenL_of_given h ((ae_fine hg.out).mono fun e he => ?_)
  rw [Kernel.map_apply _ measurable_fst]
  show radial p.q (-p.μ) (e.initial p.ρ (τ e)) = (K (e.initial p.ρ (τ e))).map Prod.fst
  rw [fst_kernel K hL hK (legal_initial he.1 p.ρ (τ e)).ordered, neg_mu]

theorem baseSplit_fst [IsMarkovKernel K] (hL : DiskKernels p.q p.b p.C L)
    (hK : ∀ a : CircleWord, a.ordered → K a = L a) (s : ℝ) :
    (baseSplit K p s).fst = p.rayLaw.map (cutPair p s) := by
  have h := (ray_givenL K hL hK (recordStop_time _ s)).map_eq
  show _ = p.rayLaw.map fun e => (e.record p.ρ s, e.inward s)
  rw [h]
  have h1 : Measurable fun x : PlaneRecord × DiskPair => (x.1, x.2.1) :=
    measurable_fst.prodMk measurable_snd.fst
  have h2 : (baseSplit K p s).fst = (baseLaw K p s).map fun x => (x.1, x.2.1) := by
    unfold baseSplit Measure.fst
    rw [Measure.map_map measurable_fst measurable_splitR]
    rfl
  rw [h2]
  unfold baseLaw
  ext S hS
  rw [Measure.map_apply h1 hS, Measure.compProd_apply (h1 hS), Measure.compProd_apply hS]
  refine lintegral_congr fun z => ?_
  rw [Kernel.map_apply' _ measurable_fst _ (measurable_prodMk_left hS)]
  rfl

theorem map_comp_kernel {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (hf : Measurable f) (κ : Kernel Y Z)
    [IsMarkovKernel κ] : (μ ⊗ₘ κ.comap f hf).map (fun x => (f x.1, x.2)) = (μ.map f) ⊗ₘ κ := by
  have h2 : Measurable fun x : X × Z => (f x.1, x.2) := (hf.comp measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply h2 hS, Measure.compProd_apply (h2 hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  rfl

theorem ae_fst_compProd {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} [IsFiniteMeasure μ] {κ : Kernel X Z} [IsMarkovKernel κ] {q : X → Prop}
    (h : ∀ᵐ x ∂μ, q x) : ∀ᵐ x ∂(μ ⊗ₘ κ), q x.1 := by
  have h1 : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  rw [← h1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- The ray with the disk field at the time `s`. -/
def jt [IsMarkovKernel K] (p : Seed) [hg : Fact p.good] (s : ℝ) : Measure (PlaneRay × DiskField) :=
  p.rayLaw ⊗ₘ (baseSplit K p s).condKernel.comap ((aem_cutPair hg.out s).mk _)
    (aem_cutPair hg.out s).measurable_mk

instance [IsMarkovKernel K] (s : ℝ) : IsProbabilityMeasure (jt K p s) := by
  unfold jt; infer_instance

theorem jt_fst [IsMarkovKernel K] (s : ℝ) : (jt K p s).map Prod.fst = p.rayLaw :=
  Measure.fst_compProd _ _

theorem ae_jt [IsMarkovKernel K] (s : ℝ) {q : PlaneRay → Prop} (h : ∀ᵐ e ∂p.rayLaw, q e) :
    ∀ᵐ x ∂jt K p s, q x.1 := ae_fst_compProd h

theorem jt_split [IsMarkovKernel K] (hL : DiskKernels p.q p.b p.C L)
    (hK : ∀ a : CircleWord, a.ordered → K a = L a) (s : ℝ) :
    (jt K p s).map (fun x => (cutPair p s x.1, x.2)) = baseSplit K p s := by
  have h1 : (jt K p s).map (fun x => ((aem_cutPair hg.out s).mk _ x.1, x.2)) =
      (p.rayLaw.map ((aem_cutPair hg.out s).mk _)) ⊗ₘ (baseSplit K p s).condKernel :=
    map_comp_kernel (aem_cutPair hg.out s).measurable_mk _
  have h2 : (jt K p s).map (fun x => (cutPair p s x.1, x.2)) =
      (jt K p s).map (fun x => ((aem_cutPair hg.out s).mk _ x.1, x.2)) := by
    refine Measure.map_congr ((ae_jt K s (aem_cutPair hg.out s).ae_eq_mk).mono fun x hx => ?_)
    show (_, _) = (_, _)
    rw [hx]
  rw [h2, h1, ← Measure.map_congr (aem_cutPair hg.out s).ae_eq_mk, ← baseSplit_fst K hL hK]
  exact (baseSplit K p s).disintegrate _

/-- The record at `s`, the inward path and the disk field. -/
def toBase (p : Seed) (s : ℝ) (x : PlaneRay × DiskField) : PlaneRecord × DiskPair :=
  (x.1.record p.ρ s, (x.1.inward s, x.2))

theorem aem_fst [IsMarkovKernel K] {Y : Type} [MeasurableSpace Y] {f : PlaneRay → Y} (s : ℝ)
    (hf : AEMeasurable f p.rayLaw) : AEMeasurable (fun x => f x.1) (jt K p s) := by
  rw [← jt_fst K s] at hf
  exact hf.comp_aemeasurable measurable_fst.aemeasurable

theorem aem_toBase [IsMarkovKernel K] (s : ℝ) : AEMeasurable (toBase p s) (jt K p s) :=
  (aem_fst K s (aem_record hg.out aemeasurable_const)).prodMk
    ((aem_fst K s (aem_inward hg.out aemeasurable_const)).prodMk measurable_snd.aemeasurable)

theorem jt_base [IsMarkovKernel K] (hL : DiskKernels p.q p.b p.C L)
    (hK : ∀ a : CircleWord, a.ordered → K a = L a) (s : ℝ) :
    (jt K p s).map (toBase p s) = baseLaw K p s := by
  let g : (PlaneRecord × Radial) × DiskField → PlaneRecord × DiskPair := fun x => (x.1.1, (x.1.2, x.2))
  have hgm : Measurable g := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have h1 : (baseSplit K p s).map g = baseLaw K p s := by
    unfold baseSplit
    rw [Measure.map_map hgm measurable_splitR]
    exact Measure.map_id
  have h2 : AEMeasurable (fun x : PlaneRay × DiskField => (cutPair p s x.1, x.2)) (jt K p s) :=
    (aem_fst K s (aem_cutPair hg.out s)).prodMk measurable_snd.aemeasurable
  rw [← h1, ← jt_split K hL hK, AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable h2]
  rfl

end Ray

end IGBlueprint.Lib.N21_2Fin
