import MoT.S15A52B
import MoT.S15A21C
import MoT.S15A3D
import MoT.S13C2J
import MoT.S12NC
import MoT.S13C1

/-!
# 15.A52, part G: the reversed arm

`lam γ w` is the law of the reversed arm in the chart `1 - x/z`; it does not depend on the contact `x` (`arm_law`, from 15.A21 and 15.A3). Its
paths are good chords which do not visit `1` (the old `∞`) and have a null set of contacts (`lam_facts`). `borel_sector`: the left sector is a
Borel function of the field and the chord, off a null set of chords, for every law of good chords (13.C2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15

variable {γ w x : ℝ}

/-- The law of the reversed arm in the chart `1 - x/z`. -/
abbrev lam (γ w : ℝ) : Measure Curve := reverseLaw (chordal (γ ^ 2) (armWord γ w))

theorem gsq_pos (hγ : γ ∈ Ioo 0 2) : 0 < γ ^ 2 := by have := hγ.1; positivity

theorem arm_leg (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : (armWord γ w).legal :=
  S15A3.arm_legal hw (by linarith [gsq_pos hγ])

theorem prob_word (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : IsProbabilityMeasure (chordal (γ ^ 2) (armWord γ w)) :=
  StageLaw.isProbabilityMeasure_chordal (gsq_pos hγ) (arm_leg hγ hw hw').1

theorem prob_lam (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : IsProbabilityMeasure (lam γ w) := by
  have := prob_word hγ hw hw'
  unfold lam reverseLaw
  exact (Measure.isProbabilityMeasure_map_iff N16_1Fin.measurable_changeEnds.aemeasurable).2 inferInstance

theorem measurable_armOf (hx : 0 < x) : Measurable (armOf x) :=
  N16_1Fin.measurable_changeEnds.comp (N61_1.measurable_cmap (S15A21.continuous_toContact hx))

/-- **The law of the reversed arm does not depend on the contact.** -/
theorem arm_law (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hx : 0 < x) :
    (chordal (γ ^ 2) (pointWord w x)).map (armOf x) = lam γ w := by
  have m1 := N61_1.measurable_cmap (S15A21.continuous_toContact hx)
  have h := (S15A21.image_law hγ hw hw' hx).2
  unfold lam reverseLaw
  rw [← h, Measure.map_map N16_1Fin.measurable_changeEnds m1]
  rfl

/-- **The paths of the reversed arm.** -/
theorem lam_facts (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ c ∂lam γ w, ArmGood c ∧ realPt 1 ∉ c.trace ∧ volume c.realTrace = 0 := by
  have := prob_word hγ hw hw'
  have := prob_lam hγ hw hw'
  have hk := S15A21.flowing_sq hγ
  have mE := N16_1Fin.measurable_changeEnds
  have h1 : ∀ᵐ c ∂lam γ w, ArmGood c ∧ realPt 1 ∉ c.trace := by
    refine S03F2.ae_law mE ?_
    filter_upwards [S15A21.arm_facts hγ hw hw'] with d hd
    have hg : N5_3Fin.Good (changeEnds d) :=
      ⟨N6_6Pocket.simple_changeEnds hd.1, N6_5.halfChord_changeEnds ⟨hd.2.1, hd.2.2.1, hd.2.2.2.1⟩⟩
    refine ⟨⟨hg.1, hg.2, S13C1.outwards hg⟩, fun h => hd.2.2.2.2 (-1) le_rfl ?_⟩
    have := (N6_5Fin.mem_changeEnds (c := d) (one_ne_zero (α := ℝ))).1 h
    rwa [inv_one] at this
  have h2 : ∀ y ∈ ({0}ᶜ : Set ℝ), ∀ᵐ c ∂lam γ w, (y, c) ∉ {p : ℝ × Curve | p.1 ∈ p.2.realTrace} := fun y hy => by
    refine S03F2.ae_law mE ?_
    have hy0 : y ≠ 0 := hy
    filter_upwards [N14_2.ordinary_polar ⟨hk.1, hk.2.le⟩ (arm_leg hγ hw hw') (neg_ne_zero.2 (inv_ne_zero hy0))] with d hd h
    exact hd ((N6_5Fin.mem_changeEnds hy0).1 h)
  have hL : S12N.Loc ({0}ᶜ : Set ℝ) (volume : Measure ℝ) :=
    ⟨by rw [compl_compl]; exact measure_singleton 0, fun K hK _ => hK.measure_lt_top⟩
  have h3 := S12N.null_of_points isOpen_compl_singleton hL S12N.meas_real h2
  filter_upwards [h1, h3] with c a b using ⟨a.1, a.2, b⟩

/-- **The left sector is a Borel function** of the field and the chord, off a null set of chords. -/
theorem borel_sector (γ : ℝ) {ρ : Measure Curve} [SFinite ρ] (hρ : ∀ᵐ c ∂ρ, ArmGood c) :
    ∃ T : HField × Curve → Chain (Bead γ), Measurable T ∧ ∀ᵐ c ∂ρ, ∀ h, T (h, c) = sector γ 0 (one h c) := by
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  let N : Set Curve := toMeasurable ρ {c | ¬ ArmGood c}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ρ N = 0 := (measure_toMeasurable _).trans hρ
  have hgood : ∀ c ∉ N, ArmGood c := fun c hc => by
    by_contra h; exact hc (subset_toMeasurable _ _ h)
  let G : Set (Fin 1 → Curve) := {c | c 0 ∉ N}
  have hG : MeasurableSet G := (measurable_pi_apply (0 : Fin 1) : Measurable fun c : Fin 1 → Curve => c 0) hN.compl
  have hm := S13C2.measurable_sector γ hG (fun c hc i => S13C0.goodWalls_chord (hgood _ hc).simple (hgood _ hc).order i) 0
  set S : Set (HField × Curve) := {q | q.2 ∉ N}
  have hS : MeasurableSet S := measurable_snd hN.compl
  have mone : Measurable fun q : HField × Curve => one q.1 q.2 :=
    RawChain.measurable_single.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))
  have h1 : Measurable fun q : S => sector γ 0 (one q.1.1 q.1.2) := by
    refine hm.comp (g := fun r : {r : RawChain (Dec hWin 1) // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G} => sector γ 0 r.1)
      (f := fun q : S => ⟨one q.1.1 q.1.2, S13C0.labelled_single _, fun j l h c e => ?_⟩) ?_
    · obtain ⟨-, e'⟩ := S13C0.single_eq e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e'
      exact q.2
    · exact (mone.comp measurable_subtype_coe).subtype_mk
  refine ⟨S.piecewise (fun q => sector γ 0 (one q.1 q.2)) fun _ => default, ?_, ?_⟩
  · refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · rw [domRestrict_piecewise]; exact h1
    · rw [domRestrict_piecewise_compl]; exact measurable_const
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with c hc h
    exact piecewise_eq_of_mem _ _ _ hc

end MoT.S15A52
