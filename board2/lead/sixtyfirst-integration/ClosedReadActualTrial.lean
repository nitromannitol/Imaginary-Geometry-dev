import IGBlueprint.Lib.StageLaw
import IGBlueprint.Laws
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Switches
import IGBlueprint.Lib.N4_1Hit
import IGBlueprint.Lib.N4_1Stage


/-! Continuous representatives of the exact stopped word history, for
reading a nonanticipating test in the driving filtration. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1PrefixRead

/-- The product of coordinate observations appearing in `Stage.readAt`. -/
abbrev PrefixData := (ℝ≥0 → ℝ) × (Side → ℕ → ℝ≥0 → ℝ) × (ℝ≥0 → ℂ) × ℝ≥0∞

/-- A Borel continuous representative of a prefix, with its observed
lifetime unchanged. -/
def stageOfPrefix (p : PrefixData) : Stage :=
  ⟨⟨StageLaw.reg p.1,fun s i => StageLaw.reg (p.2.1 s i),p.2.2.2⟩,
    StageLaw.creg p.2.2.1⟩

theorem measurable_stageOfPrefix : Measurable stageOfPrefix := by
  have hW : Measurable fun p : PrefixData => (stageOfPrefix p).W :=
    StageLaw.measurable_reg fun t => (measurable_pi_apply t).comp measurable_fst
  have hV : Measurable fun p : PrefixData => (stageOfPrefix p).V := by
    refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_
    exact StageLaw.measurable_reg fun t => (measurable_pi_apply t).comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp
        (measurable_fst.comp measurable_snd)))
  have hlife : Measurable fun p : PrefixData => (stageOfPrefix p).life :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hflag : Measurable fun p : PrefixData => decide (Continuous (stageOfPrefix p).W ∧
      ∀ s i, Continuous ((stageOfPrefix p).V s i)) := by
    have e : (fun p : PrefixData => decide (Continuous (stageOfPrefix p).W ∧
        ∀ s i, Continuous ((stageOfPrefix p).V s i))) = fun _ => true :=
      funext fun p => decide_eq_true ⟨StageLaw.continuous_reg _,fun s i => StageLaw.continuous_reg _⟩
    rw [e]
    exact measurable_const
  have hD : Measurable fun p : PrefixData => (stageOfPrefix p).toDrive :=
    StageLaw.measurable_of_comap (hW.prodMk (hV.prodMk (hlife.prodMk hflag)))
  have hη : Measurable fun p : PrefixData => (stageOfPrefix p).η :=
    StageLaw.measurable_creg fun t => (measurable_pi_apply t).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hηflag : Measurable fun p : PrefixData => decide (Continuous (stageOfPrefix p).η) := by
    have e : (fun p : PrefixData => decide (Continuous (stageOfPrefix p).η)) = fun _ => true :=
      funext fun p => decide_eq_true (StageLaw.continuous_creg _)
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap (hD.prodMk (hη.prodMk hηflag))

/-- On continuous readings, reconstruction preserves each observed path
exactly, including the lifetime marker. -/
theorem stageOfPrefix_eq {p : PrefixData} (hW : Continuous p.1)
    (hV : ∀ s i, Continuous (p.2.1 s i)) (hη : Continuous p.2.2.1) :
    stageOfPrefix p = ⟨⟨p.1,p.2.1,p.2.2.2⟩,p.2.2.1⟩ := by
  have he : (fun s i => StageLaw.reg (p.2.1 s i)) = p.2.1 := by
    funext s i
    exact StageLaw.reg_eq (hV s i)
  unfold stageOfPrefix
  rw [StageLaw.reg_eq hW,he,StageLaw.creg_eq hη]

/-- A Borel test whose stopping decision depends only on the observed
prefix is known by that prefix, on any law where the continuous
representative reproduces the observation. -/
theorem known_test_of_prefix {P : Measure Stage} {R : Stage → PrefixData}
    {T : Stage → ℝ≥0∞} (hT : Measurable T) (t : ℝ≥0)
    (hrec : ∀ᵐ a ∂P, R (stageOfPrefix (R a)) = R a)
    (hRule : ∀ a b, R a = R b → (T a ≤ (t:ℝ≥0∞) ↔ T b ≤ (t:ℝ≥0∞))) :
    Known P (observed R) {a | T a ≤ (t:ℝ≥0∞)} := by
  let S : Set PrefixData := {p | T (stageOfPrefix p) ≤ (t:ℝ≥0∞)}
  have hS : MeasurableSet S := measurableSet_le (hT.comp measurable_stageOfPrefix) measurable_const
  refine ⟨R ⁻¹' S, MeasurableSpace.measurableSet_comap.2 ⟨S,hS,rfl⟩, ?_⟩
  filter_upwards [hrec] with a ha
  exact (hRule (stageOfPrefix (R a)) a ha).symm

end IGBlueprint.Lib.N42_1PrefixRead

#print axioms IGBlueprint.Lib.N42_1PrefixRead.measurable_stageOfPrefix
#print axioms IGBlueprint.Lib.N42_1PrefixRead.stageOfPrefix_eq

#print axioms IGBlueprint.Lib.N42_1PrefixRead.known_test_of_prefix


/-! Every coordinate of the stopped killed driving record is measurable
for its actual natural filtration. The same construction applies to the
driver and all force-point coordinates. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1KilledPrefix

open InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {nL nR : ℕ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- A Borel projection of the driving value, killed at the lifetime and
stopped at the fixed observation time, is measurable for the stopped
killed-driving sigma field. -/
theorem measurable_killed_prefix (t : ℝ≥0)
    {F : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) → ℝ} (hF : Measurable F) :
    Measurable[killedDrivingSigma W VL VR ζ t]
      (fun ω (s : ℝ≥0) => if ((min s t:ℝ≥0):ℝ≥0∞) < ζ ω then
        F (W (min s t) ω,fun i => VL i (min s t) ω,fun j => VR j (min s t) ω) else 0) := by
  refine @measurable_pi_iff Ω ℝ≥0 (fun _ => ℝ) (killedDrivingSigma W VL VR ζ t) _ _
    |>.2 fun s => ?_
  intro B hB
  let r := min s t
  have hr : r ≤ t := min_le_right _ _
  have hA : MeasurableSet[killedDrivingSigma W VL VR ζ t]
      {ω | (r:ℝ≥0∞) < ζ ω ∧ F (W r ω,fun i => VL i r ω,fun j => VR j r ω) ∈ B} :=
    MeasurableSpace.measurableSet_generateFrom ⟨r,hr,F ⁻¹' B,hF hB,rfl⟩
  have hL : MeasurableSet[killedDrivingSigma W VL VR ζ t] {ω | (r:ℝ≥0∞) < ζ ω} :=
    MeasurableSpace.measurableSet_generateFrom ⟨r,hr,univ,MeasurableSet.univ,by ext; simp⟩
  have hE : {ω | (if (r:ℝ≥0∞) < ζ ω then
      F (W r ω,fun i => VL i r ω,fun j => VR j r ω) else 0) ∈ B} =
      {ω | (r:ℝ≥0∞) < ζ ω ∧ F (W r ω,fun i => VL i r ω,fun j => VR j r ω) ∈ B} ∪
        ({ω | (r:ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0:ℝ) ∈ B}) := by
    ext ω
    by_cases h : (r:ℝ≥0∞) < ζ ω <;> simp [h]
  change MeasurableSet[killedDrivingSigma W VL VR ζ t] {ω | (if (r:ℝ≥0∞) < ζ ω then
    F (W r ω,fun i => VL i r ω,fun j => VR j r ω) else 0) ∈ B}
  rw [hE]
  exact hA.union (hL.compl.inter (MeasurableSet.const _))

end IGBlueprint.Lib.N42_1KilledPrefix

#print axioms IGBlueprint.Lib.N42_1KilledPrefix.measurable_killed_prefix


/-! The continuous frozen paths through a deterministic observation time
are Borel readings of the killed paths, including a positive finite
lifetime at or before the observation time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1FrozenPrefix

/-- A positive-lifetime continuous frozen path retains its exact closed
prefix through the standard killed-coordinate reconstruction. -/
theorem closed_prefix_read {L : ℝ≥0∞} (hL : 0 < L) {f : ℝ≥0 → ℝ}
    (hf : Continuous f) (hfr : ∀ s : ℝ≥0, L ≤ (s:ℝ≥0∞) → f s = f L.toNNReal)
    (t : ℝ≥0) :
    StageLaw.frzPath 0 (if L ≤ (t:ℝ≥0∞) then L else ⊤)
      (fun s => if ((min s t : ℝ≥0):ℝ≥0∞) < L then f (min s t) else 0) =
      f ∘ min t := by
  by_cases h : L ≤ (t:ℝ≥0∞)
  · rw [if_pos h]
    have hne : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have hlt : L.toNNReal ≤ t := by
      exact_mod_cast (show (L.toNNReal:ℝ≥0∞) ≤ (t:ℝ≥0∞) from (ENNReal.coe_toNNReal hne).trans_le h)
    apply N2_3.frzPath_of_frozen (hf.comp (continuous_const.min continuous_id))
    · intro s hs
      have hs' : L ≤ ((min t s:ℝ≥0):ℝ≥0∞) := by
        rw [ENNReal.coe_min]
        exact le_min h hs
      change f (min t s) = f (min t L.toNNReal)
      rw [hfr _ hs',min_eq_right hlt]
    · exact fun h0 => (hL.ne' h0).elim
    · intro s hs
      have hs' : s ≤ t := by exact_mod_cast hs.le.trans h
      simp [min_eq_left hs',min_eq_right hs',hs]
  · rw [if_neg h]
    have ht : (t:ℝ≥0∞) < L := not_le.1 h
    apply N2_3.frzPath_of_frozen (hf.comp (continuous_const.min continuous_id))
    · intro s hs
      exact (ENNReal.not_top_le_coe hs).elim
    · simp
    · intro s hs
      have hs' : ((min s t : ℝ≥0):ℝ≥0∞) < L :=
        (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt ht
      rw [if_pos hs']
      change f (min s t) = f (min t s)
      rw [min_comm]

end IGBlueprint.Lib.N42_1FrozenPrefix

#print axioms IGBlueprint.Lib.N42_1FrozenPrefix.closed_prefix_read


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
