import IGBlueprint.Switches
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Laws
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N4_1Hit
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N2_2Cond
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N4_1ConditionalTerminalGreen
import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1RecordPoisson
import IGBlueprint.Lib.N2_2Meas
import IGBlueprint.Lib.N4_1AmbientReferenceCondMean
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_1SurvivingRewordHeights
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6PullCongr
import InteractingSLE.Spec.Supplement.GW2KM2StopLaw
import InteractingSLE.Spec.Supplement.LPTrace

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

/-! The entire closed stopped stage has a Borel version in the increasing
pre-lifetime record. Every continuous coordinate is sampled at the same
capped stopping time, even if that time is infinite. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StopVersion

open N42_1ClosedRead N42_1PrefixRead N4_1Hit InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {w : Word} {X : Ω → Stage}

/-- A continuous representative of an actual real coordinate, whose
value at each deterministic time is reconstructed from the killed record. -/
theorem adapted_regular_coordinate (r : RecordedDrive w X)
    {f : Ω → ℝ≥0 → ℝ} (hm : ∀ t, Measurable fun ω => f ω t)
    (hc : ∀ᵐ ω ∂P, Continuous (f ω))
    {read : ℝ≥0 → PrefixData → ℝ} (hread : ∀ t, Measurable (read t))
    (he : ∀ t, ∀ᵐ ω ∂P, read t (recovered w X t ω) = f ω t) :
    IsStronglyProgressive (driveInfo P w X r) (fun t ω => StageLaw.reg (f ω) t) := by
  apply StronglyAdapted.isStronglyProgressive_of_continuous
  · intro t
    apply Measurable.stronglyMeasurable
    intro A hA
    have hfm : Measurable (fun ω => StageLaw.reg (f ω) t) :=
      (measurable_pi_apply t).comp (StageLaw.measurable_reg hm)
    have hgm : Measurable[killedDrivingFiltration r t] (fun ω => read t (recovered w X t ω)) :=
      (hread t).comp (measurable_recovered r t)
    apply measurableSet_aug_of_ae (hfm hA) (hgm hA)
    filter_upwards [hc,he t] with ω hω hE
    simp only [mem_preimage,StageLaw.reg_eq hω,hE]
  · exact fun ω => StageLaw.continuous_reg (f ω)

/-- A continuous progressive coordinate stopped at any time, also at
infinity, has a measurable evaluation at each finite observation time. -/
theorem measurable_clamped {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] {g : ℝ≥0 → Ω → E}
    (r : RecordedDrive w X) (hg : IsStronglyProgressive (driveInfo P w X r) g)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P w X r) σ) (s : ℝ≥0) :
    Measurable[hσ.measurableSpace] fun ω => g (min (s:ℝ≥0∞) (σ ω)).toNNReal ω := by
  have h := measurable_stoppedValue hg (hσ.min_const s)
  have hle := (hσ.min_const s).measurableSpace_mono hσ fun ω => min_le_left _ _
  apply Measurable.mono ?_ hle le_rfl
  convert h using 1
  funext ω
  unfold stoppedValue
  rw [min_comm]
  exact congrArg (fun t => g t ω) (N2_2Ito.toNNReal_eq_untopA (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)))

/-- A pointwise conditional reading of every finite time of a frozen
stage stopped at a possibly infinite stopping time. -/
theorem exists_closed_stage_version (r : RecordedDrive w X) (hX : Measurable X)
    (hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω) ∧ 0 < (X ω).life)
    {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    {σ : Ω → ℝ≥0∞} (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    (hmono : Monotone τ) :
    let G := ⨆ n, (hτ n).measurableSpace
    ∃ Z : Ω → Stage, Measurable[G] Z ∧
      (∀ ω, Continuous (Z ω).W ∧ (∀ s i, Continuous ((Z ω).V s i)) ∧ Continuous (Z ω).η) ∧
      ∀ᵐ ω ∂P, (Z ω).life = σ ω ∧ (∀ t, (Z ω).W t = (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal) ∧
        (∀ s i t, (Z ω).V s i t = (X ω).V s i (min (t:ℝ≥0∞) (σ ω)).toNNReal) ∧
        (∀ t, (Z ω).η t = (X ω).η (min (t:ℝ≥0∞) (σ ω)).toNNReal) := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hW : IsStronglyProgressive (driveInfo P w X r) (fun t ω => StageLaw.reg (X ω).W t) :=
    adapted_regular_coordinate r (fun t => (N4_1Stage.measurable_W_at t).comp hX)
      (hreg.mono fun _ h => h.1.1.1)
      (read := fun t p => p.1 t) (fun t => (measurable_pi_apply t).comp measurable_fst) fun t => by
        filter_upwards [hreg] with ω ⟨h,hp⟩
        rw [recovered_eq h hp t]
        simp [Stage.readAt]
  have hV (s : Side) (i : ℕ) : IsStronglyProgressive (driveInfo P w X r)
      (fun t ω => StageLaw.reg ((X ω).V s i) t) :=
    adapted_regular_coordinate r (fun t => (N4_1Stage.measurable_V_at s i t).comp hX)
      (hreg.mono fun _ h => h.1.1.2.1 s i)
      (read := fun t p => p.2.1 s i t) (fun t => (measurable_pi_apply t).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)))) fun t => by
        filter_upwards [hreg] with ω ⟨h,hp⟩
        rw [recovered_eq h hp t]
        simp [Stage.readAt]
  have hη : IsStronglyProgressive (driveInfo P w X r) (etaC X) :=
    isStronglyProgressive_etaC r hX (hreg.mono fun _ h => ⟨h.1.1.1.continuousOn,h.1.2.2.1,h.1.2.1⟩)
  let L : Ω → ℝ≥0∞ := fun ω => ⨆ n, τ n ω
  let W : Ω → ℝ≥0 → ℝ := fun ω t => limUnder atTop fun n => StageLaw.reg (X ω).W (min (t:ℝ≥0∞) (τ n ω)).toNNReal
  let V : Ω → Side → ℕ → ℝ≥0 → ℝ := fun ω s i t => limUnder atTop fun n => StageLaw.reg ((X ω).V s i) (min (t:ℝ≥0∞) (τ n ω)).toNNReal
  let η : Ω → ℝ≥0 → ℂ := fun ω t => limUnder atTop fun n => etaC X (min (t:ℝ≥0∞) (τ n ω)).toNNReal ω
  have hle (n : ℕ) : (hτ n).measurableSpace ≤ G :=
    le_iSup (fun n => (hτ n).measurableSpace) n
  have hLm : Measurable[G] L := Measurable.iSup fun n => (hτ n).measurable.mono (hle n) le_rfl
  have hWclamp (n : ℕ) (t : ℝ≥0) : Measurable[G] fun ω =>
      StageLaw.reg (X ω).W (min (t:ℝ≥0∞) (τ n ω)).toNNReal :=
    (measurable_clamped r hW (hτ n) t).mono (hle n) le_rfl
  have hVclamp (n : ℕ) (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable[G] fun ω =>
      StageLaw.reg ((X ω).V s i) (min (t:ℝ≥0∞) (τ n ω)).toNNReal :=
    (measurable_clamped r (hV s i) (hτ n) t).mono (hle n) le_rfl
  have hηclamp (n : ℕ) (t : ℝ≥0) : Measurable[G] fun ω =>
      etaC X (min (t:ℝ≥0∞) (τ n ω)).toNNReal ω :=
    (measurable_clamped r hη (hτ n) t).mono (hle n) le_rfl
  have hWm : Measurable[G] W := by
    letI := G
    exact measurable_pi_iff.2 fun t => (StronglyMeasurable.limUnder fun n =>
      (hWclamp n t).stronglyMeasurable).measurable
  have hVm : Measurable[G] V := by
    letI := G
    exact measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t =>
      (StronglyMeasurable.limUnder fun n => (hVclamp n s i t).stronglyMeasurable).measurable
  have hηm : Measurable[G] η := by
    letI := G
    exact measurable_pi_iff.2 fun t => (StronglyMeasurable.limUnder fun n =>
      (hηclamp n t).stronglyMeasurable).measurable
  let Z : Ω → Stage := fun ω => stageOfPrefix (W ω,V ω,η ω,L ω)
  refine ⟨Z,measurable_stageOfPrefix.comp (hWm.prodMk (hVm.prodMk (hηm.prodMk hLm))),
    fun ω => ⟨StageLaw.continuous_reg _,fun s i => StageLaw.continuous_reg _,StageLaw.continuous_creg _⟩,?_⟩
  filter_upwards [hreg,hlim] with ω ⟨h,p⟩ hl
  have hLe : L ω = σ ω := tendsto_nhds_unique (tendsto_atTop_iSup (fun n m hnm => hmono hnm ω)) hl
  have hmin (t : ℝ≥0) : Tendsto (fun n => (min (t:ℝ≥0∞) (τ n ω)).toNNReal) atTop
      (𝓝 (min (t:ℝ≥0∞) (σ ω)).toNNReal) :=
    (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp (tendsto_const_nhds.min hl)
  have hWread : W ω = fun t => (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal := by
    funext t
    unfold W
    rw [StageLaw.reg_eq h.1.1]
    exact ((h.1.1.continuousAt.tendsto).comp (hmin t)).limUnder_eq
  have hVread (s : Side) (i : ℕ) : V ω s i = fun t => (X ω).V s i (min (t:ℝ≥0∞) (σ ω)).toNNReal := by
    funext t
    unfold V
    rw [StageLaw.reg_eq (h.1.2.1 s i)]
    exact (((h.1.2.1 s i).continuousAt.tendsto).comp (hmin t)).limUnder_eq
  have hηc := N4_3Start.eta_continuous h.2.1
  have hηread : η ω = fun t => (X ω).η (min (t:ℝ≥0∞) (σ ω)).toNNReal := by
    funext t
    unfold η
    exact ((hηc.continuousAt.tendsto.comp (hmin t)).congr (fun n => (etaC_eq hηc _).symm)).limUnder_eq
  have htime : Continuous (fun t : ℝ≥0 => (min (t:ℝ≥0∞) (σ ω)).toNNReal) := by
    by_cases hσ : σ ω = ⊤
    · simp [hσ]
    · have he : ((σ ω).toNNReal:ℝ≥0∞) = σ ω := ENNReal.coe_toNNReal hσ
      simp only [← he,← ENNReal.coe_min,ENNReal.toNNReal_coe]
      exact continuous_id.min continuous_const
  have hZ : Z ω = ⟨⟨W ω,V ω,L ω⟩,η ω⟩ := by
    apply stageOfPrefix_eq
    · rw [hWread]; exact h.1.1.comp htime
    · intro s i; rw [hVread]; exact (h.1.2.1 s i).comp htime
    · rw [hηread]; exact hηc.comp htime
  rw [hZ]
  exact ⟨hLe,congrFun hWread,fun s i => congrFun (hVread s i),congrFun hηread⟩

end IGBlueprint.Lib.N42_1StopVersion

#print axioms IGBlueprint.Lib.N42_1StopVersion.adapted_regular_coordinate
#print axioms IGBlueprint.Lib.N42_1StopVersion.measurable_clamped
#print axioms IGBlueprint.Lib.N42_1StopVersion.exists_closed_stage_version

/-! Borel versions of the actual finite directed stage prefixes and full
paths. These use the frozen Curve.ofFun and are valid at capacity zero. -/

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory
open scoped NNReal Classical

namespace IGBlueprint.Lib.N42_1StageCurve

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

set_option maxHeartbeats 800000 in
/-- Read the regularized actual trace at a variable observed time. -/
theorem measurable_etaTime : Measurable fun p : Stage × ℝ≥0 => StageLaw.creg p.1.η p.2 := by
  have h (t : ℝ≥0) : Measurable fun a : Stage => StageLaw.creg a.η t :=
    (measurable_pi_apply t).comp (StageLaw.measurable_creg PathMeasurable.measurable_eta_at)
  exact (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_creg a.η) h).comp
    measurable_swap

/-- The actual stopped path at any finite recorded duration, with a
continuous representative on all samples of the Borel code. -/
def rawSegment (p : Stage × ℝ≥0) : RawCurve :=
  ⟨fun u => pt (StageLaw.creg p.1.η ((p.2:ℝ)*(u:ℝ)).toNNReal),
    OnePoint.continuous_coe.comp ((StageLaw.continuous_creg _).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.const_mul _)))⟩

theorem measurable_rawSegment : Measurable rawSegment := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact PathMeasurable.measurable_pt.comp (measurable_etaTime.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp
      ((NNReal.continuous_coe.measurable.comp measurable_snd).mul_const (u:ℝ)))))

def segment (a : Stage) (t : ℝ≥0) : Curve := Curve.ofRaw (rawSegment (a,t))

theorem measurable_segment : Measurable fun p : Stage × ℝ≥0 => segment p.1 p.2 :=
  CurveBorel.continuous_ofRaw.measurable.comp measurable_rawSegment

theorem segment_eq (a : Stage) (t : ℝ≥0) (hη : Continuous a.η) : segment a t = a.segment t := by
  unfold segment Stage.segment
  congr 1
  ext u
  rw [N1_2.ofFun_spec (f := fun x : ℝ => pt (a.η ((t:ℝ)*x).toNNReal))
    (OnePoint.continuous_coe.comp (hη.comp
      (continuous_real_toNNReal.comp (continuous_id.const_mul (t:ℝ))))).continuousOn u]
  simp [rawSegment,StageLaw.creg_eq hη]

/-- Read the same full directed path including an infinite hold. -/
theorem path_eq (a : Stage) (ha : a.generated) : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
  (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha)).symm

end IGBlueprint.Lib.N42_1StageCurve

#print axioms IGBlueprint.Lib.N42_1StageCurve.measurable_segment
#print axioms IGBlueprint.Lib.N42_1StageCurve.segment_eq

/-! Any own stop, capped at the actual lifetime, is the monotone limit of
pre-lifetime stops. This includes infinite holds. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Announced

open InteractingSLE N2_2Integrand N4_1 N4_1Rec

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The lifetime is a stopping time of the killed driving filtration. -/
theorem isStoppingTime_life (r : RecordedDrive w X) :
    IsStoppingTime (driveInfo P w X r) (fun ω => (X ω).life) := by
  intro t
  have hm : MeasurableSet[killedDrivingFiltration r t] {ω | (t:ℝ≥0∞) < (X ω).life} :=
    measurableSet_lt_life le_rfl
  have he : {ω | (X ω).life ≤ (t:ℝ≥0∞)} = {ω | (t:ℝ≥0∞) < (X ω).life}ᶜ := by
    ext ω
    simp [not_lt]
  change MeasurableSet[driveInfo P w X r t] {ω | (X ω).life ≤ (t:ℝ≥0∞)}
  rw [he]
  exact Ito.le_usualAugmentation _ _ _ _ hm.compl

/-- The actual capped stop admits an increasing pre-lifetime sequence. -/
theorem announce_capped_stop (hq : 0 < q) (hw : w.ready)
    (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
    {T : Ω → ℝ≥0∞} (hT : IsStoppingTime (driveInfo P w X r) T) :
    let σ := fun ω => min (T ω) (X ω).life
    ∃ (τ : ℕ → Ω → ℝ≥0∞),
      (∀ n, IsStoppingTime (driveInfo P w X r) (τ n)) ∧
      (∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life) ∧ Monotone τ ∧
      (∀ n, τ n ≤ σ) ∧ (∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) ∧
      (∀ᵐ ω ∂P, (∀ n, τ n ω < T ω) ↔ (X ω).life ≤ T ω) := by
  let σ := fun ω => min (T ω) (X ω).life
  have hσ : IsStoppingTime (driveInfo P w X r) σ := hT.min (isStoppingTime_life r)
  obtain ⟨R,hRst,hRae⟩ := N2_2.announced_of_coupling hq hw hC r
  let τ (n : ℕ) (ω : Ω) := min (σ ω) (runMax R n ω)
  refine ⟨τ,fun n => hσ.min (isStoppingTime_runMax hRst n),?_,?_,fun n ω => min_le_left _ _,?_,?_⟩
  · intro n
    filter_upwards [hRae] with ω ⟨hm,hR,_⟩
    exact (min_le_right _ _).trans_lt (by rw [runMax_eq hm]; exact (hR n).1)
  · intro n m hnm ω
    exact min_le_min_left _ (runMax_mono R ω hnm)
  · filter_upwards [hRae] with ω ⟨hm,hR,hlim⟩
    have h : Tendsto (fun n => min (σ ω) (R n ω)) atTop (𝓝 (min (σ ω) (X ω).life)) :=
      tendsto_const_nhds.min hlim
    have he : min (σ ω) (X ω).life = σ ω := min_eq_left (min_le_right _ _)
    rw [he] at h
    exact h.congr fun n => by rw [show τ n ω = min (σ ω) (runMax R n ω) from rfl,runMax_eq hm]
  · filter_upwards [hRae] with ω ⟨hm,hR,hlim⟩
    constructor
    · intro hall
      by_contra hn
      have ht : T ω < (X ω).life := not_le.1 hn
      obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds ht)).exists
      have he : τ n ω = T ω := by
        simp only [τ,σ,runMax_eq hm,min_eq_left ht.le,min_eq_left hn.le]
      exact (hall n).ne he
    · intro hl n
      exact ((min_le_right _ _).trans_lt (by rw [runMax_eq hm]; exact (hR n).1)).trans_le hl

/-- The open complement at a finite stop or at the full infinite lifetime. -/
def stoppedDomain (a : Stage) (s : ℝ≥0∞) : Set ℂ :=
  if s = ⊤ then N4_5K.offTr a.path else N4_5L.offAt a s

/-- The actual scalar Green covariance converges along a sequence of
pre-lifetime stops to the full stopped trace, also for infinite holds. -/
theorem stopped_cov_limit {a : Stage} (ha : a.generated) {s : ℝ≥0∞} (hs : s ≤ a.life)
    {t : ℕ → ℝ≥0∞} (hmono : Monotone t) (hlt : ∀ n, t n < a.life) (hle : ∀ n, t n ≤ s)
    (hlim : Tendsto t atTop (𝓝 s)) (φ : HTest) :
    Tendsto (fun n => greenCov (N4_5L.offAt a (t n)) φ φ) atTop
      (𝓝 (greenCov (stoppedDomain a s) φ φ)) := by
  by_cases hfin : s = ⊤
  · have he : s = a.life := le_antisymm hs (hfin.symm ▸ le_top)
    rw [stoppedDomain,if_pos hfin]
    rw [he] at hlim
    exact N4_5Q.traceCov a ha t hmono hlt hlim φ
  · rw [stoppedDomain,if_neg hfin]
    exact greenCov_closed_left ha hfin hs hmono hle hlim φ

/-- Actual bracket covariance of the stopped trace, including a full hold. -/
theorem vcov_stoppedDomain (hC : SignedCoupling q w P F X B h)
    (hgen : ∀ᵐ ω ∂P, (X ω).generated)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞}
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hσ : ∀ᵐ ω ∂P, σ ω ≤ (X ω).life)
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (φ : HTest) :
    ∀ᵐ ω ∂P, vcov P X σ φ φ ω = greenCov (stoppedDomain (X ω) (σ ω)) φ φ := by
  filter_upwards [hgen,hσ,hlim,ae_all_iff.2 hτζ,ae_all_iff.2 (fun n => vcov_eq_greenCov hC (hτζ n) φ φ)]
    with ω hg hs hl hlt he
  have hA := vcov_tendsto_stop (A := ⟨w,id,fun _ => 0⟩) hC (fun n m hnm => hmono hnm ω)
    (fun n => hle n ω) hl φ φ
  have hB := stopped_cov_limit hg hs (fun n m hnm => hmono hnm ω) hlt (fun n => hle n ω) hl φ
  exact tendsto_nhds_unique (hA.congr fun n => he n) hB

end IGBlueprint.Lib.N42_1Announced

#print axioms IGBlueprint.Lib.N42_1Announced.isStoppingTime_life
#print axioms IGBlueprint.Lib.N42_1Announced.announce_capped_stop
#print axioms IGBlueprint.Lib.N42_1Announced.stopped_cov_limit
#print axioms IGBlueprint.Lib.N42_1Announced.vcov_stoppedDomain

/-! The closed stopped stage itself reads the Brownian innovation and
every tested predictable sum, including when the horizon is infinite.
Only actual prefix coordinates enter the reading. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedNoise

open N2_2Ito N2_2Adapt N2_2Avg N2_2Integrand N4_1

/-- The integrated driver equation reads the noise from the labelled
force displacements. -/
def noise (q : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) : ℝ :=
  (a.W t - (∑ i : Fin w.left.length, (-w.ρL i/2)*(a.toDrive.left w i t-w.xL i)) -
    (∑ i : Fin w.right.length, (-w.ρR i/2)*(a.toDrive.right w i t-w.xR i))) / Real.sqrt q

theorem measurable_noise (q : ℝ) (w : Word) (t : ℝ≥0) : Measurable fun a => noise q w a t := by
  unfold noise Drive.left Drive.right
  exact (((N4_1Stage.measurable_W_at t).sub (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((N4_1Stage.measurable_V_at .left i.val t).sub measurable_const))).sub
    (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((N4_1Stage.measurable_V_at .right i.val t).sub measurable_const))).div_const _

theorem noise_eq {q : ℝ} (hq : 0<q) {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i t => a.toDrive.left w i t) (fun i t => a.toDrive.right w i t) B a.life)
    (hW : Continuous a.W) (hB : Continuous B)
    (hL : ∀ i, Continuous (a.toDrive.left w i)) (hR : ∀ i, Continuous (a.toDrive.right w i))
    (hpos : 0<a.life) {s : ℝ≥0} (hs : (s:ℝ≥0∞)≤a.life) :
    noise q w a s = B s := by
  obtain ⟨T,hT,hTs,hTl⟩ : ∃ T : ℝ≥0, 0<T ∧ s≤T ∧ (T:ℝ≥0∞)≤a.life := by
    by_cases hs0 : s=0
    · obtain ⟨T,hT,hTl⟩ := exists_between_life (d := 0) (by simpa using hpos)
      exact ⟨T,hT,by rw [hs0]; exact bot_le,hTl.le⟩
    · exact ⟨s,bot_lt_iff_ne_bot.2 hs0,le_rfl,hs⟩
  have he : EqOn a.W a.W (Icc 0 T) := fun _ _ => rfl
  obtain ⟨hVL,hVR⟩ := stopped_force_read hp hW hL hR hT hTl hW he
  have hb := record_innovation_of_stopped_driver hq hp hW hB hL hR hT hTl hW he
  have h := hb (show s∈Icc 0 T from ⟨bot_le,hTs⟩)
  unfold recordInnovation at h
  simp_rw [← hVL _ (show s∈Icc 0 T from ⟨bot_le,hTs⟩),
    ← hVR _ (show s∈Icc 0 T from ⟨bot_le,hTs⟩)] at h
  exact h

/-- The stopped predictable sum on the actual closed stage. -/
def closedSum (q : ℝ) (w : Word) (φ : HTest) (n : ℕ) : Stage → ℝ :=
  predSum (fun t a => noise q w a t)
    (fun a u => -testPk (fun t (a : Stage) => a.W t) (fun a => a.life) univ φ a u) n

theorem measurable_closedSum {Y : Type} [MeasurableSpace Y] {Z : Y → Stage} (hZ : Measurable Z)
    (hW : ∀ y, Continuous (Z y).W) (q : ℝ) (w : Word) (φ : HTest) (n : ℕ) :
    Measurable (closedSum q w φ n ∘ Z) := by
  let W : ℝ≥0 → Y → ℝ := fun t y => (Z y).W t
  have hcoeff := measurable_record_poisson (fun t => (N4_1Stage.measurable_W_at t).comp hZ)
    hW (PathMeasurable.measurable_life.comp hZ) φ.continuous.measurable
  have hI (i : ℕ) : Measurable (fun y => avgB n (fun u => -testPk W (fun y => (Z y).life) univ φ y u) i) := by
    unfold avgB
    apply Measurable.div_const
    convert (hcoeff.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (N2_2Avg.grid n (i-1)) (N2_2Avg.grid n i)))).measurable using 1
    funext y
    rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le i 1))]
    rfl
  unfold closedSum predSum elemSum coef
  exact Finset.measurable_sum _ fun i _ => (hI i).mul
    (((measurable_noise q w _).comp hZ).sub ((measurable_noise q w _).comp hZ))

/-- Before the closed lifetime the tested coefficient reads exactly
the original Poisson kernel, even when the horizon is infinite. -/
theorem coefficient_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → Stage}
    {σ : Ω → ℝ≥0∞} {ω : Ω} (hgood : ω ∈ goodSet P X) (hσ : σ ω ≤ (X ω).life)
    (hZlife : (Z ω).life = σ ω)
    (hread : ∀ t, (Z ω).W t = (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal)
    {u : ℝ} (hu : 0 ≤ u) (hlt : ENNReal.ofReal u < σ ω) (φ : HTest) :
    integrand P X φ ω u =
      -testPk (fun t (a : Stage) => a.W t) (fun a => a.life) univ φ (Z ω) u := by
  obtain ⟨T,huT,hT⟩ := exists_between_life (d := u.toNNReal) (by simpa [ENNReal.ofReal] using hlt)
  have hEq : EqOn (Ito.rpath (drvW X · ω)) (Ito.rpath (Z ω).W) (Icc 0 (T:ℝ)) := by
    intro s hs
    have ht : ((s.toNNReal:ℝ≥0):ℝ≥0∞) ≤ σ ω :=
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans hT.le
    simp [Ito.rpath,drvW,hread,min_eq_left ht]
  unfold integrand testPk
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold pkW drvζ
  by_cases hz : z∈H
  · rw [if_pos ⟨hgood,hlt.trans_le hσ,hz⟩,if_pos ⟨mem_univ _,by change ENNReal.ofReal u < (Z ω).life; rw [hZlife]; exact hlt,hz⟩,max_eq_left hu]
    rw [pk_congr hu ((Real.toNNReal_lt_iff_lt_coe hu).1 huT) hEq]
  · rw [if_neg (fun h => hz h.2.2),if_neg (fun h => hz h.2.2)]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X Z : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The actual predictable sum is the Borel sum of the closed recorded
stage. A grid block after the stop contributes zero, so no future
coefficient is required. -/
theorem closed_sum_read (hq : 0<q) (hC : SignedCoupling q w P F X B h)
    {σ : Ω → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂P, IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
        (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life ∧
      Continuous (X ω).W ∧ (∀ i, Continuous ((X ω).toDrive.left w i)) ∧
      (∀ i, Continuous ((X ω).toDrive.right w i)) ∧ 0 < (X ω).life ∧ σ ω ≤ (X ω).life)
    (hread : ∀ᵐ ω ∂P, (Z ω).life = σ ω ∧
        (∀ t, (Z ω).W t = (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal) ∧
        (∀ s i t, (Z ω).V s i t = (X ω).V s i (min (t:ℝ≥0∞) (σ ω)).toNNReal))
    (φ : HTest) (n : ℕ) :
    predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n =ᵐ[P] closedSum q w φ n ∘ Z := by
  filter_upwards [hpath,hread,ae_iff.2 (goodSet_spec hC).2.1,ae_iff.2 (contSet_spec hC).2.1] with ω hp hr hg hb
  obtain ⟨hp,hW,hL,hR,hpos,hσ⟩ := hp
  obtain ⟨hZlife,hZW,hZV⟩ := hr
  have hnoise (t : ℝ≥0) : noise q w (Z ω) t = stoppedProcess (noiseC P B) σ t ω := by
    let s := (min (t:ℝ≥0∞) (σ ω)).toNNReal
    have hs : (s:ℝ≥0∞) ≤ (X ω).life := by
      dsimp [s]
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact (min_le_right _ _).trans hσ
    have he : noise q w (Z ω) t = noise q w (X ω) s := by
      unfold noise Drive.left Drive.right
      simp_rw [hZW,hZV]
      rfl
    rw [he,noise_eq hq hp hW ((contSet_spec hC).2.2 ω hb) hL hR hpos hs]
    unfold stoppedProcess noiseC WholeField.noiseOn
    rw [if_pos hb]
    exact congrArg (fun v => B v ω) (toNNReal_eq_untopA (x := min (t:ℝ≥0∞) (σ ω))
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)))
  unfold closedSum predSum elemSum coef Function.comp
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [hnoise,hnoise]
  by_cases hcut : σ ω ≤ (gridT n i:ℝ≥0∞)
  · have hcut' := hcut.trans (ENNReal.coe_le_coe.2 (gridT_mono n (Nat.le_succ i)))
    have hcutW : (σ ω : WithTop ℝ≥0) ≤ (gridT n i : WithTop ℝ≥0) := hcut
    have hcutW' : (σ ω : WithTop ℝ≥0) ≤ (gridT n (i+1) : WithTop ℝ≥0) := hcut'
    have hstop_eq : stoppedProcess (noiseC P B) σ (gridT n (i+1)) ω =
        stoppedProcess (noiseC P B) σ (gridT n i) ω := by
      exact (stoppedProcess_eq_of_ge hcutW').trans (stoppedProcess_eq_of_ge hcutW).symm
    rw [hstop_eq,sub_self,mul_zero,mul_zero]
  · congr 1
    unfold avgB
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
    have hu0 : 0 ≤ u := (grid_nonneg n _).trans hu.1
    have hlt : ENNReal.ofReal u < σ ω := by
      apply lt_of_le_of_lt _ (lt_of_not_ge hcut)
      rw [ENNReal.ofReal,ENNReal.coe_le_coe]
      exact Real.toNNReal_le_iff_le_coe.2 hu.2
    exact coefficient_read hg hσ hZlife hZW hu0 hlt φ

/-- The same terminal stochastic integral has a conditional measurable
version whenever the closed stage is measurable from the record. -/
theorem aesm_closed_integral (hC : SignedCoupling q w P F X B h)
    {G : MeasurableSpace Ω} (hZ : Measurable[G] Z) (hW : ∀ ω, Continuous (Z ω).W)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (letI := mΩ; filt F P) σ) (φ : HTest)
    (hread : letI := mΩ; ∀ n, predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n =ᵐ[P]
      closedSum q w φ n ∘ Z) :
    letI := mΩ
    AEStronglyMeasurable[G] (ilimF hC hσ φ) P := by
  letI := mΩ
  apply aesm_of_tendstoInMeasure (f := fun n => predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n)
  · intro n
    exact ⟨_,(@measurable_closedSum Ω G Z hZ hW q w φ n).stronglyMeasurable,hread n⟩
  · exact (ilimF_spec hC hσ φ).2.2

end IGBlueprint.Lib.N42_1ClosedNoise

#print axioms IGBlueprint.Lib.N42_1ClosedNoise.noise_eq
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.measurable_closedSum
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.coefficient_read
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.closed_sum_read
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.aesm_closed_integral

/-! The actual stopped conditional mean is a distribution. The scalar
reference character and mean theorem applies to an arbitrary ordered
word and to any recorded sigma field that reads the terminal integral
and bracket. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedMean

open N2_2Integrand N2_2Ito InteractingSLE InteractingSLE.Coupling N4_1

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The scalar closed character and covariance readers determine a
measurable distributional mean for the same actual stopped field. -/
theorem exists_closed_mean (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ)
    {G : MeasurableSpace Ω} (hG : G ≤ hσ.measurableSpace)
    (hI : ∀ φ : HTest, @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; ilimF hC (isStoppingTime_filt hC r hσ) φ) P)
    (hV : ∀ φ : HTest, @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; vcov P X σ φ φ) P) :
    letI := mΩ
    ∃ M : Ω → HField, Measurable[G] M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD w q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cexp (I*(h ω φ:ℂ)) | G] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (vcov P X σ φ φ ω)) := by
  letI := mΩ
  have hGm := hG.trans (stop_le hσ)
  have hχ (φ : HTest) := ambient_reference_condExp_cexp hq hw hC r hσ hG φ (hI φ) (hV φ)
  have hmean₀ (ψ : HTest) := ambient_reference_cond_mean hq hw hC r hσ hG ψ
    (fun t => hI (t • ψ)) (fun t => hV (t • ψ))
  have hcf (ψ : HTest) (t : ℝ) :
      P[fun ω => cexp (I*((t*(h ω-meanD w q) ψ:ℝ):ℂ)) | G] =ᵐ[P]
      fun ω => cexp (I*((t*(P[fun ω => (h ω-meanD w q) ψ | G]) ω:ℝ):ℂ)) *
        ((Real.exp (-(1/2)*(t^2*vcov P X σ ψ ψ ω)) : ℝ):ℂ) := by
    let c := cexp (-(I*(meanD w q (t • ψ):ℂ)))
    have he : (fun ω => cexp (I*((t*(h ω-meanD w q) ψ:ℝ):ℂ))) =
        c • fun ω => cexp (I*(h ω (t • ψ):ℂ)) := by
      funext ω
      simp only [Pi.smul_apply,smul_eq_mul,c,← Complex.exp_add,sub_apply,map_smul]
      congr 1
      push_cast
      ring
    rw [he]
    filter_upwards [condExp_smul c (fun ω => cexp (I*(h ω (t • ψ):ℂ))) G,hχ (t • ψ),
      ilimF_smul hC (isStoppingTime_filt hC r hσ) t ψ,hmean₀ ψ] with ω h1 h2 h3 h4
    rw [h1,Pi.smul_apply,h2,kexp,charGaussian,h3,vcov_smul_left,vcov_smul_right,
      show c = cexp (-(I*(meanD w q (t • ψ):ℂ))) from rfl,smul_eq_mul,
      h4,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,map_smul]
    congr 1
    push_cast
    ring
  obtain ⟨M₀,hM₀,hMread⟩ := WholeField.exists_condMean_version (gff_centred hC) hGm (q := fun ψ => vcov P X σ ψ ψ) hcf
  have hm (φ : HTest) : (fun ω => (M₀ ω+meanD w q) φ) =ᵐ[P]
      fun ω => meanD w q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω := by
    filter_upwards [hMread φ,hmean₀ φ] with ω h1 h2
    simp only [add_apply]
    rw [h1,h2]
    ring
  refine ⟨fun ω => M₀ ω+meanD w q,(measurable_add_distOnConst _).comp hM₀,hm,fun φ => ?_⟩
  filter_upwards [hχ φ,hm φ] with ω h1 h2
  rw [h1,kexp,h2]

/-- The increasing pre-lifetime records supply both actual readers.
The identity launch is used only to specialize the existing word theorem. -/
theorem exists_announced_mean (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) :
    let G := ⨆ n, (hτ n).measurableSpace
    letI := mΩ
    ∃ M : Ω → HField, Measurable[G] M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD w q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cexp (I*(h ω φ:ℂ)) | G] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (vcov P X σ φ φ ω)) := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hG : G ≤ hσ.measurableSpace := iSup_le fun n => (hτ n).measurableSpace_mono hσ (hle n)
  have ha (φ : HTest) := aesm_terminal_record (A := ⟨w,id,fun _ => 0⟩) hq hC r hτ hτζ hmono hσ hle hlim φ φ
  exact exists_closed_mean hq hw hC r hσ hG (fun φ => (ha φ).1) (fun φ => (ha φ).2)

end IGBlueprint.Lib.N42_1ClosedMean

#print axioms IGBlueprint.Lib.N42_1ClosedMean.exists_closed_mean
#print axioms IGBlueprint.Lib.N42_1ClosedMean.exists_announced_mean

/-! The stopped trace and its remaining covariance are read by the same
closed stage that reads the Brownian integral. Thus the full ambient
conditional mean can be conditioned on the actual closed record. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ClosedCurveLaw

open N42_1ClosedNoise N42_1Announced N2_2Integrand N2_2Ito N4_1 InteractingSLE

/-- The full trace at an infinite horizon, and the directed finite
segment at a finite horizon (including zero). -/
def recordedCurve (a : Stage) : Curve :=
  if a.life = ⊤ then Curve.ofRaw (PathMeasurable.raw a) else N42_1StageCurve.segment a a.life.toNNReal

set_option maxHeartbeats 1000000 in
theorem measurable_recordedCurve : Measurable recordedCurve := by
  unfold recordedCurve
  exact Measurable.ite (PathMeasurable.measurable_life (measurableSet_singleton ⊤))
    PathMeasurable.measurable_path' (N42_1StageCurve.measurable_segment.comp
      (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life)))

/-- The recorded covariance is precisely the covariance of the actual
trace up to the chosen stop, for both finite and infinite horizons. -/
theorem recorded_domain_eq {a Z : Stage} {σ : ℝ≥0∞} (ha : a.generated)
    (hZη : Continuous Z.η) (hZlife : Z.life = σ)
    (hZW : ∀ t, Z.W t = a.W (min (t:ℝ≥0∞) σ).toNNReal)
    (hZV : ∀ s i t, Z.V s i t = a.V s i (min (t:ℝ≥0∞) σ).toNNReal)
    (hZtrace : ∀ t, Z.η t = a.η (min (t:ℝ≥0∞) σ).toNNReal)
    (hle : σ ≤ a.life) :
    (N4_5K.offTr (recordedCurve Z) : Set ℂ) = stoppedDomain a σ := by
  by_cases htop : σ = ⊤
  · have hlife : a.life = ⊤ := top_unique (htop ▸ hle)
    have hEq : Z = a := by
      apply N2_3.stage_ext
      · apply N2_3.drive_ext
        · funext t
          simpa [htop] using hZW t
        · funext s i t
          simpa [htop] using hZV s i t
        · rw [hZlife,htop,hlife]
      · funext t
        simpa [htop] using hZtrace t
    subst Z
    rw [stoppedDomain,if_pos htop,recordedCurve,if_pos hlife,N42_1StageCurve.path_eq a ha]
  · let s := σ.toNNReal
    have hs : (s:ℝ≥0∞) = σ := ENNReal.coe_toNNReal htop
    have hsegment : Z.segment s = a.segment s := by
      unfold Stage.segment
      apply N1_2.ofFun_congr
      intro u hu
      have ht : ((s:ℝ)*u).toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2
        (mul_le_of_le_one_right s.coe_nonneg hu.2)
      have hcut : (((s:ℝ)*u).toNNReal:ℝ≥0∞) ≤ σ := hs ▸ (ENNReal.coe_le_coe.2 ht)
      rw [hZtrace,min_eq_left hcut,ENNReal.toNNReal_coe]
    rw [recordedCurve,if_neg (hZlife ▸ htop),hZlife,N42_1StageCurve.segment_eq Z _ hZη,
      hsegment,stoppedDomain,if_neg htop,N4_5K.coe_offTr,N4_5L.offAt]
    unfold Curve.finiteTrace
    rw [N4_6PrefixGeom.trace_segment_generated ha]
    ext z
    simp only [mem_diff,mem_inter_iff,mem_preimage]
    have he : pt z ∈ pt '' a.track s ↔ z ∈ a.track s :=
      ⟨fun ⟨y,hy,he⟩ => (OnePoint.coe_injective he) ▸ hy,fun hz => ⟨z,hz,rfl⟩⟩
    rw [he]
    tauto

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X Z : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- With the actual closed-record stochastic-integral read, the
ambient Gaussian conditional character and distribution-valued mean
are readers of that record itself. -/
theorem exists_mean_from_closed_stage (hq : 0<q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P w X r) σ)
    {G : MeasurableSpace Ω} (hG : G ≤ hσ.measurableSpace) (hZ : Measurable[G] Z)
    (hW : ∀ ω, Continuous (Z ω).W)
    (hD : ∀ᵐ ω ∂P, (N4_5K.offTr (recordedCurve (Z ω)) : Set ℂ) = stoppedDomain (X ω) (σ ω))
    (hV : letI := mΩ; ∀ φ : HTest, ∀ᵐ ω ∂P, vcov P X σ φ φ ω = greenCov (stoppedDomain (X ω) (σ ω)) φ φ)
    (hI : letI := mΩ; ∀ φ : HTest, ∀ n,
      predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n =ᵐ[P] closedSum q w φ n ∘ Z) :
    letI := mΩ
    ∃ M : Ω → HField, Measurable[G] M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD w q φ - ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cis (h ω φ) | G] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (greenCov (stoppedDomain (X ω) (σ ω)) φ φ)) := by
  letI := mΩ
  have hreadI (φ : HTest) : AEStronglyMeasurable[G] (ilimF hC (isStoppingTime_filt hC r hσ) φ) P :=
    aesm_closed_integral hC hZ hW (isStoppingTime_filt hC r hσ) φ (hI φ)
  have hreadV (φ : HTest) : AEStronglyMeasurable[G] (vcov P X σ φ φ) P := by
    refine ⟨fun ω => greenCov (N4_5K.offTr (recordedCurve (Z ω))) φ φ,
      ((N4_5M.measurable_cov_offTr φ φ).comp (measurable_recordedCurve.comp hZ)).stronglyMeasurable,?_⟩
    filter_upwards [hV φ,hD] with ω hv hd
    rw [hv,hd]
  obtain ⟨M,hM,hm,hχ⟩ := N42_1ClosedMean.exists_closed_mean hq hw hC r hσ hG hreadI hreadV
  refine ⟨M,hM,hm,fun φ => ?_⟩
  have he : (fun ω => cis (h ω φ)) = fun ω => Complex.exp (Complex.I * (h ω φ:ℂ)) := by
    funext ω
    unfold cis
    rw [mul_comm]
  rw [he]
  filter_upwards [hχ φ,hV φ] with ω hc hv
  rw [hc,hv]

end IGBlueprint.Lib.N42_1ClosedCurveLaw

#print axioms IGBlueprint.Lib.N42_1ClosedCurveLaw.recorded_domain_eq
#print axioms IGBlueprint.Lib.N42_1ClosedCurveLaw.exists_mean_from_closed_stage

/-! At a finite closed stop, the upstream regular driver record and each
actual labelled stage-force image agree. The actual active field and
word therefore use the very same chart and Gaussian mean. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RecordField

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart QuantumZipper LQGMetric

/-- The Gaussian mean of the word recorded at the closed stop is exactly
that of the original labelled force points at the stop. -/
theorem record_mean_eq {κ : ℝ} {a : Stage} {w : Word} {T : ℝ≥0∞} {b : ℝ≥0 → ℝ}
    (hg : IsGoodStopPath κ w.xL w.xR w.ρL w.ρR T (a.W,a.life)
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b)
    (hW : Continuous a.W) (hL : ∀ i, Continuous (a.toDrive.left w i))
    (hR : ∀ i, Continuous (a.toDrive.right w i))
    {s : ℕ → ℝ≥0} (hs : ∀ n, (s n:ℝ≥0∞) < a.life)
    (hlim : Tendsto s atTop (𝓝 (min T a.life).toNNReal))
    {xLp xRp ρLp ρRp : ℕ → ℝ} (hxL : ∀ i : Fin w.left.length, xLp i = w.xL i)
    (hxR : ∀ i : Fin w.right.length, xRp i = w.xR i)
    (hρL : ∀ i : Fin w.left.length, ρLp i = w.ρL i)
    (hρR : ∀ i : Fin w.right.length, ρRp i = w.ρR i) :
    let R := recOf T (a.W,a.life)
    EqOn ((a.reword w (min T a.life).toNNReal).mean κ)
      (forceWord κ w.left.length w.right.length (fun i => markPosL (rdrv R) (rtime R) (xLp i))
        (fun j => markPos (rdrv R) (rtime R) (xRp j)) ρLp ρRp 0).mean H := by
  let R := recOf T (a.W,a.life)
  let t := (min T a.life).toNNReal
  let pL := fun i => markPosL (rdrv R) (rtime R) (xLp i)
  let pR := fun j => markPos (rdrv R) (rtime R) (xRp j)
  have hl (i : Fin w.left.length) : Tendsto (fun n => a.toDrive.left w i (s n)-a.W (s n)) atTop (𝓝 (pL i)) := by
    simpa only [pL,hxL] using hg.tendsto_left i hs hlim
  have hr (i : Fin w.right.length) : Tendsto (fun n => a.toDrive.right w i (s n)-a.W (s n)) atTop (𝓝 (pR i)) := by
    simpa only [pR,hxR] using hg.tendsto_right i hs hlim
  have hcl (i : Fin w.left.length) : pL i = a.toDrive.left w i t-a.W t :=
    tendsto_nhds_unique (hl i) (((hL i).sub hW).continuousAt.tendsto.comp hlim)
  have hcr (i : Fin w.right.length) : pR i = a.toDrive.right w i t-a.W t :=
    tendsto_nhds_unique (hr i) (((hR i).sub hW).continuousAt.tendsto.comp hlim)
  have horder : IsMarkOrder w.left.length w.right.length pL pR := by
    have hm (n : ℕ) := isMarkOrder_padPos hg.1 (hs n) pL pR
    refine ⟨fun i j hij hj => ?_,fun i hi => ?_,fun i j hij hj => ?_,fun i hi => ?_⟩
    · have hi : i < w.left.length := lt_of_le_of_lt hij hj
      apply le_of_tendsto_of_tendsto' (hl ⟨j,hj⟩) (hl ⟨i,hi⟩)
      intro n
      simpa [padPos,hi,hj] using (hm n).1 i j hij hj
    · apply le_of_tendsto_of_tendsto' (hl ⟨i,hi⟩) tendsto_const_nhds
      intro n
      simpa [padPos,hi] using (hm n).2.1 i hi
    · have hi : i < w.right.length := lt_of_le_of_lt hij hj
      apply le_of_tendsto_of_tendsto' (hr ⟨i,hi⟩) (hr ⟨j,hj⟩)
      intro n
      simpa [padPos,hi,hj] using (hm n).2.2.1 i j hij hj
    · apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hr ⟨i,hi⟩)
      intro n
      simpa [padPos,hi] using (hm n).2.2.2 i hi
  have hu := N4_1.mean_spec' κ (a.reword w t)
  rw [N4_1.reword_boundary_data,N4_1.reword_boundary_marks,← funext hcl,← funext hcr,← funext hρL,← funext hρR] at hu
  have he := eqOn_mean_forceWord κ ρLp ρRp 0 horder hu
  dsimp only
  intro z hz
  simpa only [add_zero] using he (show z ∈ QuantumZipper.H from hz)

/-- The actual active field coincides with the field transported in the
regular closed driver record chart. -/
theorem active_eq_recField {κ : ℝ} {a : Stage} {w : Word} {T : ℝ≥0∞} {b : ℝ≥0 → ℝ}
    (hg : IsGoodStopPath κ w.xL w.xR w.ρL w.ρR T (a.W,a.life)
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b)
    (hW : Continuous a.W) (h0 : a.W 0 = 0) (h : HField) :
    a.active κ h (min T a.life).toNNReal = recField κ (recOf T (a.W,a.life)) h := by
  let R := recOf T (a.W,a.life)
  let t := (min T a.life).toNNReal
  have ht : rtime R = (t:ℝ) := rfl
  have he : EqOn a.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) := hg.eqOn_rpath le_rfl
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  have hInv : EqOn (a.unzip t) (fwdMapInv (rdrv R) (rtime R)) H := by
    intro z hz
    rw [ht]
    exact LP.fwdMapInv_eq_of_eqOn_Icc hc (continuous_rdrv R) hW0 (rdrv_zero R) t.coe_nonneg he hz
  have hLog (z : ℂ) : logDerivFwd a.toDrive.realDriver t z = logDerivFwd (rdrv R) (rtime R) z := by
    rw [ht]
    unfold logDerivFwd
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [Ito.fwdMap_congr_of_eqOn_of_le he hs.2]
  have hfields : a.active κ h t = pullAdd hWin (fwdMapInv (rdrv R) (rtime R))
      (fun z => chi κ * (logDerivFwd (rdrv R) (rtime R) (fwdMapInv (rdrv R) (rtime R) z)).im) h := by
    unfold Stage.active
    apply N4_6FieldRead.pullAdd_congr_on h hInv
    intro z hz
    dsimp only
    rw [hInv hz,hLog]
  rw [hfields]
  change pullAdd hWin (fwdMapInv (rdrv R) (rtime R)) (fun z => chi κ * N37_3.logTerm (rdrv R) (rtime R) z) h = recField κ R h
  rw [N37_3.pullAdd_eq_chartTransport (continuous_rdrv R) (rdrv_zero R) (rtime_nonneg R)]
  unfold recField
  simp only [recChart_eq]
  rfl

end IGBlueprint.Lib.N42_1RecordField

#print axioms IGBlueprint.Lib.N42_1RecordField.record_mean_eq
#print axioms IGBlueprint.Lib.N42_1RecordField.active_eq_recField
