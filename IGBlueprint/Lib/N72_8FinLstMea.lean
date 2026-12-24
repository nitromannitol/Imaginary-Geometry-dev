import IGBlueprint.Lib.N72_8FinLstExt
import IGBlueprint.Lib.N72_8FinLstInv
import IGBlueprint.Lib.N72_4FinPex
import IGBlueprint.Lib.N72_4FinCod
import IGBlueprint.Lib.N72_6FinLcl

/-!
# Node 72.8, `LandStage`: the measures of the family

`fld0`: the field of the pair after the collision near the rational point `q`, in the chart of a probe; it is a random field (`meas_fld0`). `one_idx`: the word, the measure and the null set
of one index of the family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0 T used72 markedLaw)
open IGBlueprint.Lib.N72_4Fin (gap fut hb rad aff aff_cont dfl)
open IGBlueprint.Lib.N72_4Fin.Pex (Fc Fc_bank)
open IGBlueprint.Lib.N69_3Fin (heldS)

/-- The field of a probe for the pair `x`. -/
def fld0 (p : ConeProfile) (s : Side) (q : ℝ) (x : DiskPair) : Fld (hCap (rad q)) :=
  coordField (hCap (rad q)) (fun y => y + (q : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p (x.1.W (T p x.1)) (fut p x).2 s q)

theorem rad_le4 (q : ℝ) : rad q ≤ 1/4 := by
  unfold rad
  have h1 := min_le_left (Int.fract q) (1 - Int.fract q)
  have h2 := min_le_right (Int.fract q) (1 - Int.fract q)
  linarith

theorem fut_W0 (p : ConeProfile) (x : DiskPair) : (fut p x).1.W 0 = x.1.W (T p x.1) := by
  show x.1.W (_ + 0) = _
  rw [add_zero]; rfl

theorem meas_fld0 {p : ConeProfile} (hp : Fit p) (s : Side) {q : ℝ} (hq : 0 < rad q) : AEMeasurable (fld0 p s q) (markedLaw p) := by
  have h1 : AEMeasurable (fut p) (markedLaw p) := (N72_4Fin.given_fut used72 hp).2.1
  have b := fun w : ℝ => Fc_bank (w := w) (z := q) hq (by linarith [rad_le4 q])
  have e : points (hCap (rad q)) = halfDisk (rad q) := N27_1Q3.points_hCap _
  have cf : ∀ y : ℂ, Continuous fun w : ℝ => Fc w q y := fun y => by unfold N72_4Fin.Pex.Fc N72_4Fin.crc; fun_prop
  have ca : ∀ y : ℂ, Continuous fun w : ℝ => aff p w s y := fun y => by unfold N72_4Fin.aff; fun_prop
  have m1 : Measurable fun v : DiskField × ℝ => pullAdd (hCap (rad q)) (Fc v.2 q) (fun y => aff p v.2 s (y + q) + period (dual p.K)) v.1 :=
    N29_2.measurable_pullAdd_chartFamily (fun w : ℝ => Fc w q) (fun w y => aff p w s (y + q) + period (dual p.K)) (fun w => by rw [e]; exact (b w).2.1)
      (fun w => by rw [e]; exact (b w).2.2.1) (fun w => by rw [e]; exact (b w).2.2.2.1) (fun y _ => (cf y).measurable)
      (fun w => (((aff_cont p w s).comp (continuous_id.add continuous_const)).add continuous_const).continuousOn) fun y _ => ((ca _).add continuous_const).measurable
  have mn : Measurable fun g : DiskField => -g := LQGMetric.measurable_distOn_iff.2 fun φ => (LQGMetric.measurable_distOn_apply φ).neg
  have m2 : Measurable fun u : DiskPair => ((-u.2, u.1.W 0) : DiskField × ℝ) := (mn.comp measurable_snd).prodMk meas_W0
  refine ((m1.comp m2).comp_aemeasurable h1).congr (ae_of_all _ fun x => ?_)
  show pullAdd (hCap (rad q)) (Fc ((fut p x).1.W 0) q) (fun y => aff p ((fut p x).1.W 0) s (y + q) + period (dual p.K)) (-(fut p x).2) = _
  rw [fut_W0]
  exact (N72_4Fin.Pex.fld_eq hq (rad_le4 q) (fut p x).2 _).symm

/-- **One index of the family.** `W` is the word which we want, `C` says that it is ready and that `q` is not an integer. -/
theorem one_idx {p : ConeProfile} (hp : Fit p) (W : Word) (s : Side) (q : ℝ) : ∃ (W' : Word) (P : Measure (DiskPair × HField)) (B : Set (Fld (hCap (rad q)))),
    IsFiniteMeasure P ∧ P.map Prod.fst ≪ markedLaw p ∧ heldLaw (dual p.K) P (fun y => heldS (dual p.K) (W', 0) y.2) ∧
      (W.ready → 0 < rad q → W' = W ∧ P.map Prod.snd ≪ W.field (dual p.K) ∧ (∀ᵐ g ∂W.field (dual p.K), restrictField (hCap (rad q)) g ∉ B) ∧
        ∀ G : Set (DiskPair × HField), (∀ᵐ y ∂P, y ∈ G) → ∀ᵐ x ∂markedLaw p, fld0 p s q x ∉ B → ∃ g, (x, g) ∈ G ∧ restrictField (hCap (rad q)) g = fld0 p s q x) := by
  have hk := N72_4Fin.flow hp
  by_cases h : W.ready ∧ 0 < rad q
  · have hfin : IsFiniteMeasure (markedLaw p) := by have := (N72_6Fin.Lcl.fld_gff hp.1 (N72_3Fin.low hp)).1; infer_instance
    obtain ⟨P, B, a1, a2, a3, a4, -, a6, a7⟩ := exists_ext hk h.1 (hCap (rad q)) (N25_2.measurable_restrictField (N24_1Fin.hCap_le_hWin _)) (meas_fld0 hp s h.2)
    exact ⟨W, P, B, a1, a2, a4, fun _ _ => ⟨rfl, a3, a6, a7⟩⟩
  · refine ⟨.bare, 0, ∅, inferInstance, by rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _, held_const hk N1_3.bare_ready (by
      rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

end IGBlueprint.Lib.N72_8Fin.Lst
