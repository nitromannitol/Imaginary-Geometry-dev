import IGBlueprint.Lib.N42_1FinSS1
import IGBlueprint.Outward

/-!
# Node 42.1: an own test gives a stop of the driving filtration

`isStoppingTime_test`: for a test `T` of the retained data of a stage (`T a ≤ t` only depends on the
reading of `a` up to `t`), the time `min (T X) life` is a stopping time of the completed driving
filtration of a coupled stage `X`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 InteractingSLE

/-- A test which reads the stage up to the time. -/
structure OwnT (T : Stage → ℝ≥0∞) : Prop where
  meas : Measurable T
  read : ∀ a b (t : ℝ≥0), Stage.readAt a t = b.readAt t → (T a ≤ (t : ℝ≥0∞) ↔ T b ≤ (t : ℝ≥0∞))

/-- The stage read from a record: the lifetime is kept only when the flag is set. -/
def unread (p : Stage × Bool) : Stage := ⟨⟨p.1.W, p.1.V, if p.2 then p.1.life else ⊤⟩, p.1.η⟩

theorem measurable_unread : Measurable unread := by
  have hd : Measurable fun a : Stage => a.toDrive := measurable_fst.comp (comap_measurable _)
  have hD : Measurable fun a : Stage => (a.W, a.V, a.life,
      decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) :=
    (comap_measurable (fun a : Drive => (a.W, a.V, a.life,
      decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))))).comp hd
  have hE : Measurable fun a : Stage => (a.η, decide (Continuous a.η)) :=
    measurable_snd.comp (comap_measurable _)
  have hl : Measurable fun p : Stage × Bool => if p.2 then p.1.life else ⊤ :=
    Measurable.ite (measurable_snd (measurableSet_singleton true))
      (hD.snd.snd.fst.comp measurable_fst) measurable_const
  have hD1 : Measurable fun p : Stage × Bool =>
      decide (Continuous p.1.W ∧ ∀ s i, Continuous (p.1.V s i)) := hD.snd.snd.snd.comp measurable_fst
  have hE1 : Measurable fun p : Stage × Bool => (p.1.η, decide (Continuous p.1.η)) :=
    hE.comp measurable_fst
  have h1 : Measurable fun p : Stage × Bool => (unread p).toDrive := by
    refine Measurable.of_comap_le (show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _ from ?_)
    rw [MeasurableSpace.comap_comp]
    exact Measurable.comap_le ((hD.fst.comp measurable_fst).prodMk
      ((hD.snd.fst.comp measurable_fst).prodMk (hl.prodMk hD1)))
  refine Measurable.of_comap_le (show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _ from ?_)
  rw [MeasurableSpace.comap_comp]
  exact Measurable.comap_le (h1.prodMk hE1)

theorem readAt_unread {w : Word} {a : Stage} (hf : a.toDrive.frozen w) (hg : a.generated) (t : ℝ≥0) :
    a.readAt t = (unread (core a (min (t : ℝ≥0∞) a.life))).readAt t := by
  have hc : ∀ u, cutT (min t u) (min (t : ℝ≥0∞) a.life) = cutT (min t u) a.life := fun u => by
    unfold cutT
    congr 1
    rw [← min_assoc, min_eq_left (ENNReal.coe_le_coe.2 (min_le_left t u))]
  have key : ∀ {α : Type} (f : ℝ≥0 → α), (∀ s : ℝ≥0, a.life ≤ (s : ℝ≥0∞) → f s = f a.life.toNNReal) →
      ∀ u, f (min t u) = f (cutT (min t u) (min (t : ℝ≥0∞) a.life)) := fun f hf u => by
    rw [hc]
    rcases le_total ((min t u : ℝ≥0) : ℝ≥0∞) a.life with h | h
    · rw [cutT_of_lt h]
    · rw [cutT_of_ge h, hf _ h]
  unfold Stage.readAt
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext u
    show a.W (min t u) = (cutStage a _).W (min t u)
    rw [cutStage_W]; exact key a.W (fun s hs => (hf.2.2.2 s hs).1) u
  · funext e i u
    show a.V e i (min t u) = (cutStage a _).V e i (min t u)
    rw [cutStage_V]; exact key (a.V e i) (fun s hs => (hf.2.2.2 s hs).2 e i) u
  · funext u
    show a.η (min t u) = (cutStage a _).η (min t u)
    rw [cutStage_eta]; exact key a.η (fun s hs => hg.2.2.1 s hs) u
  · show (if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤) =
      if (unread (core a (min (t : ℝ≥0∞) a.life))).life ≤ (t : ℝ≥0∞) then
        (unread (core a (min (t : ℝ≥0∞) a.life))).life else ⊤
    by_cases h : a.life ≤ (t : ℝ≥0∞)
    · have e : (unread (core a (min (t : ℝ≥0∞) a.life))).life = a.life := by
        show (if decide (a.life ≤ min (t : ℝ≥0∞) a.life) = true then _ else _) = _
        rw [min_eq_right h, ite_eq_left (by simp)]
        exact cutStage_life le_rfl
      rw [e]
    · have e : (unread (core a (min (t : ℝ≥0∞) a.life))).life = ⊤ := by
        show (if decide (a.life ≤ min (t : ℝ≥0∞) a.life) = true then _ else _) = _
        rw [min_eq_left (not_le.1 h).le, ite_eq_right (by simp [h])]
      rw [e, ite_eq_right h, ite_eq_right (by simp)]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} {w : Word}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **An own test is a stop of the driving filtration.** -/
theorem isStoppingTime_test (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ready)
    (hXm : Measurable X) (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (r : RecordedDrive w X) {T : Stage → ℝ≥0∞} (hT : OwnT T) :
    IsStoppingTime (driveInfo P w X r) (minT (fun ω => T (X ω)) fun ω => (X ω).life) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨R, hR⟩ := exists_ann hC hq hw r
  have hreg := regular_ae hC hfg
  have hlm : Measurable fun ω => (X ω).life := PathMeasurable.measurable_life.comp hXm
  intro t
  have hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[driveInfo P w X r t] N :=
    fun N hN h0 => InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hN h0 t
  have hfl : MeasurableSet[driveInfo P w X r t] {ω | (t : ℝ≥0∞) < (X ω).life} := by
    have h1 := N37_3.measurableSet_lt_life (W := fun t ω => (X ω).W t)
      (VL := fun i t ω => (X ω).toDrive.left w i t) (VR := fun i t ω => (X ω).toDrive.right w i t)
      (ζ := fun ω => (X ω).life) (le_refl t)
    exact N37_3.measurableSet_aug_of_ae (F := killedDrivingFiltration r) (measurableSet_lt measurable_const hlm) h1
      (Eventually.of_forall fun ω => Iff.rfl)
  -- the record at `min t life` is known at the time `t`
  have hst : ∀ n, IsStoppingTime (driveInfo P w X r) (minT (fun _ => (t : ℝ≥0∞)) (R n)) := fun n =>
    stop_min (stop_const _ t) (hR.stop n)
  have hle : ∀ n, (hst n).measurableSpace ≤ driveInfo P w X r t := fun n =>
    (hst n).measurableSpace_le_of_le_const fun ω => min_le_left _ _
  have hbe : ∀ n, ∀ᵐ ω ∂P, N37_3.readStage w X (minT (fun _ => (t : ℝ≥0∞)) (R n)) ω =
      cutStage (X ω) (minT (fun _ => (t : ℝ≥0∞)) (R n) ω) := fun n => by
    filter_upwards [hR.lt, hreg] with ω h1 h2
    have hlt : minT (fun _ => (t : ℝ≥0∞)) (R n) ω < (X ω).life := (min_le_right _ _).trans_lt (h1 n)
    have h3 := N37_3.readStage_eq (w := w) (X := X) (τ := minT (fun _ => (t : ℝ≥0∞)) (R n)) hlt
      h2.1 h2.2.1 h2.2.2.1
    rw [h3, cutStage, ite_eq_right (ne_top_of_lt hlt)]
    rfl
  have hk := core_known (𝓜 := driveInfo P w X r t) (S := fun ω => min (t : ℝ≥0∞) (X ω).life)
    ((driveInfo P w X r).le t) hnull hXm hreg (measurable_const.min hlm)
    (Eventually.of_forall fun ω => min_le_right _ _)
    (τ := fun n => minT (fun _ => (t : ℝ≥0∞)) (R n))
    (fun n => (N4_5N.measurable_stop (hst n)).mono (hle n) le_rfl)
    (by filter_upwards [hR.lim] with ω h1; exact tendsto_const_nhds.min h1)
    (fun n => (N37_3.measurable_readStage (hst n)).mono (hle n) le_rfl) hbe
    (by
      have e : {ω | min (t : ℝ≥0∞) (X ω).life < (X ω).life} = {ω | (t : ℝ≥0∞) < (X ω).life} := by
        ext ω; simp
      rw [e]; exact hfl)
  have hTm : MeasurableSet[driveInfo P w X r t] {ω | T (unread (core (normS (X ω))
      (min (min (t : ℝ≥0∞) (X ω).life) (X ω).life))) ≤ (t : ℝ≥0∞)} :=
    ((hT.meas.comp measurable_unread).comp hk) measurableSet_Iic
  have hA : MeasurableSet {ω | minT (fun ω => T (X ω)) (fun ω => (X ω).life) ω ≤ (t : ℝ≥0∞)} :=
    ((hT.meas.comp hXm).min hlm) measurableSet_Iic
  refine measurableSet_of_ae hnull ((driveInfo P w X r).le t) hA (hTm.union hfl.compl) ?_
  filter_upwards [hreg] with ω h1
  have h2 := hT.read _ _ t (readAt_unread h1.1 h1.2.1 t)
  simp only [minT, mem_ofPred_eq, mem_union, mem_compl_iff, not_lt,
    normS_eq (good_of_regular h1), min_assoc, min_self]
  exact min_le_iff.trans (or_congr h2 Iff.rfl)

end IGBlueprint.Lib.N42_1Fin
