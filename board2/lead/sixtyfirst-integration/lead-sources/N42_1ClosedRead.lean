import IGBlueprint.Switches
import IGBlueprint.Lib.N42_1PrefixRead
import IGBlueprint.Lib.N42_1KilledPrefix
import IGBlueprint.Lib.N42_1FrozenPrefix
import IGBlueprint.Lib.N4_1Hit
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N2_3Stage

/-! Reading the entire stopped driver, force and trace history, including the
closed finite lifetime, from the actual killed driving filtration. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ClosedRead

open N42_1PrefixRead N42_1KilledPrefix N42_1FrozenPrefix N4_1Rec
open InteractingSLE

theorem measurable_readAt (t : ℝ≥0) : Measurable (fun a => Stage.readAt a t) := by
  refine (measurable_pi_iff.2 fun s => N4_1Stage.measurable_W_at _).prodMk ?_
  refine (measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun i =>
    measurable_pi_iff.2 fun s => N4_1Stage.measurable_V_at e i _).prodMk ?_
  refine (measurable_pi_iff.2 fun s => PathMeasurable.measurable_eta_at _).prodMk ?_
  exact Measurable.ite (measurableSet_le PathMeasurable.measurable_life measurable_const)
    PathMeasurable.measurable_life measurable_const

/-- Reconstructing a continuous prefix leaves its observation unchanged. -/
theorem readAt_reconstruct {a : Stage} (t : ℝ≥0) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hη : Continuous a.η) :
    Stage.readAt (stageOfPrefix (Stage.readAt a t)) t = Stage.readAt a t := by
  have hc := continuous_const.min continuous_id (f := fun _ : ℝ≥0 => t)
  rw [stageOfPrefix_eq (hW.comp hc) (fun s i => (hV s i).comp hc) (hη.comp hc)]
  unfold Stage.readAt
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext s
    simp [Function.comp_apply]
  · funext e i s
    simp [Function.comp_apply]
  · funext s
    simp [Function.comp_apply]
  · split_ifs <;> simp_all

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {w : Word} {X : Ω → Stage}

/-- A Borel representative of the complete history at the fixed time.
Padded coordinates stay zero. The closed values are recovered by continuity. -/
def recovered (w : Word) (X : Ω → Stage) (t : ℝ≥0) (ω : Ω) : PrefixData :=
  let L := lifeAt t (X ω).life
  let W := killAt t (X ω).life (X ω).W
  let V := fun s i => if i < (w.atSide s).length then
    StageLaw.frzPath 0 L (killAt t (X ω).life ((X ω).V s i)) else fun _ => 0
  let H := histRead t (L,W)
  (StageLaw.frzPath 0 L W,V,H.1,L)

theorem measurable_recovered (r : RecordedDrive w X) (t : ℝ≥0) :
    Measurable[killedDrivingFiltration r t] (recovered w X t) := by
  have hL : Measurable[killedDrivingFiltration r t] (fun ω => lifeAt t (X ω).life) :=
    measurable_lifeAt t
  have hW : Measurable[killedDrivingFiltration r t] (fun ω => killAt t (X ω).life (X ω).W) :=
    measurable_killAt t
  letI := killedDrivingFiltration r t
  refine (N2_3.measurable_frzPath' 0 hL hW).prodMk ?_
  refine (measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_).prodMk ?_
  · by_cases hi : i < (w.atSide s).length
    · simp only [recovered,dif_pos hi,if_pos hi]
      apply N2_3.measurable_frzPath' 0 hL
      cases s with
      | left =>
        have hi' : i < w.left.length := hi
        exact measurable_killed_prefix (W := fun t ω => (X ω).W t)
          (VL := fun j t ω => (X ω).toDrive.left w j t)
          (VR := fun j t ω => (X ω).toDrive.right w j t) (ζ := fun ω => (X ω).life) t
          (F := fun p => p.2.1 ⟨i,hi'⟩) ((measurable_pi_apply (⟨i,hi'⟩ : Fin w.left.length)).comp (measurable_fst.comp measurable_snd))
      | right =>
        have hi' : i < w.right.length := hi
        exact measurable_killed_prefix (W := fun t ω => (X ω).W t)
          (VL := fun j t ω => (X ω).toDrive.left w j t)
          (VR := fun j t ω => (X ω).toDrive.right w j t) (ζ := fun ω => (X ω).life) t
          (F := fun p => p.2.2 ⟨i,hi'⟩) ((measurable_pi_apply (⟨i,hi'⟩ : Fin w.right.length)).comp (measurable_snd.comp measurable_snd))
    · simp [recovered,hi]
  · exact (measurable_fst.comp ((measurable_histRead t).comp (hL.prodMk hW))).prodMk hL

/-- On an actual regular positive-lifetime stage the reconstructed history
is precisely its original full closed prefix. -/
theorem recovered_eq {ω : Ω} (h : N2_3.Regular w (X ω)) (hp : 0 < (X ω).life)
    (t : ℝ≥0) : recovered w X t ω = Stage.readAt (X ω) t := by
  obtain ⟨hfr,hg,h0,-,-⟩ := h
  have hW := closed_prefix_read hp hfr.1 (fun s hs => (hfr.2.2.2 s hs).1) t
  have hV (e : Side) (i : ℕ) :
      (if i < (w.atSide e).length then StageLaw.frzPath 0 (lifeAt t (X ω).life)
        (killAt t (X ω).life ((X ω).V e i)) else fun _ => 0) = (X ω).V e i ∘ min t := by
    split_ifs with hi
    · exact closed_prefix_read hp (hfr.2.1 e i) (fun s hs => (hfr.2.2.2 s hs).2 e i) t
    · rw [hfr.2.2.1 e i (not_lt.1 hi)]
      rfl
  have hη := congrArg Prod.fst (history_eq_histRead hfr.1.continuousOn h0 hg t)
  exact Prod.ext hW (Prod.ext (funext fun e => funext (hV e)) (Prod.ext hη.symm rfl))

/-- Every measurable own test whose decisions depend on the entire closed
prefix is a stopping time in the actual usual driving filtration. -/
theorem stoppingTime_of_own_test (r : RecordedDrive w X) (hX : Measurable X)
    (hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω) ∧ 0 < (X ω).life)
    {T : Stage → ℝ≥0∞} (hT : Measurable T)
    (hRule : ∀ a b (t : ℝ≥0), Stage.readAt a t = Stage.readAt b t → (T a ≤ (t:ℝ≥0∞) ↔ T b ≤ (t:ℝ≥0∞))) :
    IsStoppingTime (driveInfo P w X r) (T ∘ X) := by
  intro t
  let E := {ω | T (stageOfPrefix (recovered w X t ω)) ≤ (t:ℝ≥0∞)}
  have hE : MeasurableSet[killedDrivingFiltration r t] E :=
    measurableSet_le (hT.comp (measurable_stageOfPrefix.comp (measurable_recovered r t))) measurable_const
  apply N4_1Hit.measurableSet_aug_of_ae (measurableSet_le (hT.comp hX) measurable_const) hE
  filter_upwards [hreg] with ω ⟨h,p⟩
  have he := recovered_eq h p t
  have hη := N4_3Start.eta_continuous h.2.1
  have hrec := readAt_reconstruct t h.1.1 h.1.2.1 hη
  change T (X ω) ≤ (t:ℝ≥0∞) ↔ T (stageOfPrefix (recovered w X t ω)) ≤ (t:ℝ≥0∞)
  rw [he]
  exact (hRule _ _ t hrec).symm

end IGBlueprint.Lib.N42_1ClosedRead

#print axioms IGBlueprint.Lib.N42_1ClosedRead.measurable_readAt
#print axioms IGBlueprint.Lib.N42_1ClosedRead.readAt_reconstruct
#print axioms IGBlueprint.Lib.N42_1ClosedRead.measurable_recovered
#print axioms IGBlueprint.Lib.N42_1ClosedRead.recovered_eq
#print axioms IGBlueprint.Lib.N42_1ClosedRead.stoppingTime_of_own_test
