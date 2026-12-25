import MoTWeld.LabelReading

/-!
# The labelled centered beads form the Poisson collection of 76.3

For the labelled wedge the configuration `config` is the image of the Poisson points (`ae_config`), so it is Poisson with the intensity `goal`
(`isPoisson_thin`). `transfer`: the same for every random chain whose ordered chain of surfaces has the law of the wedge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Labelled

open MoT.Anc MoT.S16C3B

/-- The change of a labelled bead. -/
def ch (γ W : ℝ) (p : ℝ × HField) : ℝ × Fld quantumStrip := (fac γ W * p.1, centerDiskAtMedian γ (st γ p.2))

theorem measurable_centerSt {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable fun h => centerDiskAtMedian γ (st γ h) :=
  (Disk.measurable_center hγ).comp (measurable_st γ)

theorem measurable_ch {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) : Measurable (ch γ W) :=
  (measurable_fst.const_mul _).prodMk ((measurable_centerSt hγ).comp measurable_snd)

/-- The intensity of the labelled centered fields: Lebesgue measure times the disk measure. -/
def goal (γ W : ℝ) : Measure (ℝ × Fld quantumStrip) :=
  (volume.restrict (Ioi 0)).prod (ENNReal.ofReal (γ / (2 * dr γ W)) •
    (beadMeasure γ (dr γ W)).map fun h => centerDiskAtMedian γ (st γ h))

theorem map_label {a : ℝ} (ha : 0 < a) : (volume.restrict (Ioi (0 : ℝ))).map (fun x => a * x) = ENNReal.ofReal a⁻¹ • volume.restrict (Ioi 0) := by
  have hm : Measurable fun x : ℝ => a * x := measurable_const_mul a
  have e : (fun x : ℝ => a * x) ⁻¹' Ioi 0 = Ioi 0 := by ext x; exact mul_pos_iff_of_pos_left ha
  have h := Measure.restrict_map hm (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  rw [e, Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.2 ha), Measure.restrict_smul] at h
  exact h.symm

theorem intensity {γ W : ℝ} (h : Rng γ W) :
    ((volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W))).map (ch γ W) = goal γ W := by
  have hd : -wedgeDrift γ W = dr γ W := (diskDrift_eq h.1.1.ne' W).symm
  have m1 : Measurable fun x : ℝ => fac γ W * x := measurable_const_mul _
  have e : ch γ W = Prod.map (fun x : ℝ => fac γ W * x) fun h => centerDiskAtMedian γ (st γ h) := rfl
  rw [hd, e, ← Measure.map_prod_map _ _ m1 (measurable_centerSt h.1), map_label (fac_pos h), Measure.prod_smul_left]
  unfold goal
  rw [Measure.prod_smul_right]
  congr 2
  unfold fac
  rw [inv_div]

theorem ae_config {γ W : ℝ} (h : Rng γ W) : ∀ᵐ r ∂thinRaw γ W, config γ W r = (pointMeasure r).map (ch γ W) := by
  filter_upwards [ae_reads h] with r hr
  unfold config pointMeasure
  rw [Measure.map_sum (measurable_ch h.1 W).aemeasurable]
  congr 1
  funext n
  have hn := hr n
  rcases e : r n with _ | ⟨l, f⟩
  · simp
  · have h1 : lab r n = l := by simp [lab, e]
    have h2 : fieldAt r n = f := fieldAt_eq e
    rw [e] at hn
    rw [ite_eq_left (Option.isSome_some), Option.elim_some, Measure.map_dirac' (measurable_ch h.1 W)]
    unfold mark ch
    rw [hn rfl, h1, h2]

theorem isPoisson_thin {γ W : ℝ} (h : Rng γ W) : Lev.IsPoisson (config γ W) (goal γ W) (thinRaw γ W) := by
  have hs : SigmaFinite (beadMeasure γ (-wedgeDrift γ W)) := by
    rw [show -wedgeDrift γ W = dr γ W from (diskDrift_eq h.1.1.ne' W).symm]
    exact MoT.GEN.sigmaFinite_beadMeasure h.1 (diskDrift_pos h.1 h.2)
  have h1 := POIA.isPoisson_map (S04J0.isPoisson_poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W))))
    (measurable_ch h.1 W)
  rw [intensity h] at h1
  refine POIA.isPoisson_of_identDistrib h1 ⟨?_, (measurable_config h.1 W).aemeasurable, ?_⟩
  · exact (measurable_config h.1 W).aemeasurable.congr (ae_config h)
  · exact Measure.map_congr ((ae_config h).mono fun r hr => hr.symm)

/-- A labelled version of the chain which is Borel in the chain of surfaces. -/
theorem exists_section {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∃ S : Chain (Bead γ) → RawChain HField, Measurable S ∧ ∀ᵐ x ∂wedge γ W, plainBeads γ (S x) = x := by
  let μ : Measure (Fin 0 → Curve) := Measure.dirac Fin.elim0
  have hm := measurable_plainBeads γ
  have e1 : (rawDecorated γ W μ).map (beads γ) = wedge γ W := by
    unfold rawDecorated wedge
    rw [Measure.map_map (measurable_beads γ 0) S15O1.measurable_attach]
    have e : beads γ ∘ attach = plainBeads γ ∘ (Prod.fst : RawChain HField × (ℕ → Fin 0 → Curve) → _) := by
      funext ⟨r, c⟩
      rw [Function.comp_apply, beads_zero, forget_attach]; rfl
    rw [e, ← Measure.map_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  rw [e1] at h1
  exact ⟨fun x => forget (Ψ x), (RawChain.measurable_map measurable_fst).comp hΨ, h1.mono fun x hx => (beads_zero γ (Ψ x)).symm.trans hx.1⟩

/-- What holds for the labelled wedge. -/
structure Nice (γ W : ℝ) (r : RawChain HField) : Prop where
  good : AllGood γ r
  reads : ∀ n, (r n).isSome → reads γ W r n = lab r n
  pos : ∀ n, (r n).isSome → 0 < lab r n
  clock : ClockChain γ r
  len : ∀ i l h, r i = some (l, h) → LengthReadings γ h

theorem rawWedge_eq {γ W : ℝ} (h : Rng γ W) : rawWedge γ W = thinRaw γ W := by
  unfold rawWedge; exact ite_eq_right (not_le.2 h.2.2)

theorem ae_nice {γ W : ℝ} (h : Rng γ W) : ∀ᵐ r ∂thinRaw γ W, Nice γ W r := by
  have h1 := ae_clockChain h.1 h.2.1
  rw [rawWedge_eq h] at h1
  filter_upwards [ae_good h, ae_reads h, MoT.GEN.ae_thin h.1 h.2.1 h.2.2, h1] with r a b c d
  refine ⟨fun m hm => ?_, b, fun n hn => (c.1 n hn).1, d.1, d.2⟩
  obtain ⟨⟨l, f⟩, e⟩ := Option.isSome_iff_exists.1 hm
  rw [fieldAt_eq e]
  exact a _ _ _ e

/-- **From the labelled wedge to every random chain with the ordered surfaces of the wedge.** -/
theorem transfer {γ W : ℝ} (h : Rng γ W) {Ω : Type} [MeasurableSpace Ω] {R : Measure Ω} {out : Ω → RawChain HField}
    (hout : AEMeasurable out R) (hlaw : HasLawOn R (fun ω => plainBeads γ (out ω)) (wedge γ W)) :
    (∀ᵐ ω ∂(R), ∃ r, Nice γ W r ∧ SameBeads γ r (out ω)) ∧ Lev.IsPoisson (fun ω => config γ W (out ω)) (goal γ W) R := by
  obtain ⟨S, hS, h1⟩ := exists_section h.1 h.2.1
  have hm := measurable_plainBeads γ
  have hc := measurable_config h.1 W
  have h2 : ∀ᵐ r ∂rawWedge γ W, Nice γ W r := by rw [rawWedge_eq h]; exact ae_nice h
  have h3 := ae_wedge_rep h.1 h.2.1 h2
  have h4 : ∀ᵐ ω ∂(R), ∃ r, Nice γ W r ∧ SameBeads γ r (out ω) := by
    rw [← hlaw.2] at h3
    filter_upwards [ae_of_ae_map hlaw.1 h3] with ω ⟨r, hr, e⟩ using ⟨r, hr, sameBeads e⟩
  refine ⟨h4, ?_⟩
  have h5 : ∀ᵐ ω ∂(R), config γ W (out ω) = config γ W (S (plainBeads γ (out ω))) := by
    rw [← hlaw.2] at h1 h3
    filter_upwards [ae_of_ae_map hlaw.1 h1, ae_of_ae_map hlaw.1 h3] with ω a ⟨r, hr, e⟩
    rw [config_same W hr.good (sameBeads e), config_same W hr.good (sameBeads (e.trans a.symm))]
  have h6 : ∀ᵐ r ∂thinRaw γ W, config γ W r = config γ W (S (plainBeads γ r)) := by
    have h7 : ∀ᵐ r ∂rawWedge γ W, plainBeads γ (S (plainBeads γ r)) = plainBeads γ r := ae_of_ae_map hm.aemeasurable h1
    rw [rawWedge_eq h] at h7
    filter_upwards [h7, ae_nice h] with r a hr
    exact (config_same W hr.good (sameBeads a.symm)).symm
  refine POIA.isPoisson_of_identDistrib (isPoisson_thin h) ⟨hc.aemeasurable, hc.comp_aemeasurable hout, ?_⟩
  have e1 : (thinRaw γ W).map (config γ W) = (wedge γ W).map fun x => config γ W (S x) := by
    rw [Measure.map_congr h6]
    unfold wedge
    rw [rawWedge_eq h]
    exact (Measure.map_map (hc.comp hS) hm).symm
  have e2 : R.map (fun ω => config γ W (out ω)) = (wedge γ W).map fun x => config γ W (S x) := by
    rw [Measure.map_congr h5, ← hlaw.2]
    exact (AEMeasurable.map_map_of_aemeasurable (hc.comp hS).aemeasurable hlaw.1).symm
  exact e1.trans e2.symm

end MoT.Weld.Labelled
