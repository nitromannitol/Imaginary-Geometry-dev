import IGBlueprint.Lib.N63_4FinEst
import IGBlueprint.Lib.N63_3FinDet
import IGBlueprint.Lib.N63_3FinDefs
import IGBlueprint.Lib.N63_6FinCar
import IGBlueprint.Lib.N63_1FinNat
import IGBlueprint.Lib.N62_5Fin
import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N63_6FinSmp
import IGBlueprint.Lib.N3_2

/-!
# Node 63.3: the stage of a copy

For a launch from the left corner the copy is seen in the mirror: `nwrd a j` is its word, `nlyr a j` its field, `nrun a j` its path.
`str_ae`: at almost every regular landing, for each copy, the path is the path of a stage which is good in the sense of 62.8.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (reflStage iso_mirror cmap map_eq_cmap measurable_cmap path_refl)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid StageGoodD StageStepD stageStepD)
open IGBlueprint.Lib.N63_1Fin (smp smp_spec gd_ae)
open IGBlueprint.Lib.N63_6Fin (lyr chd Facts carry)
open IGBlueprint (jointGraph)

/-- The word of the copy. -/
def nwrd (a : Arrival) (j : ℕ) : Word := a.chosen.select (a.word j).swap (a.word j)

/-- The field of the copy. -/
def nlyr (a : Arrival) (j : ℕ) : HField := a.chosen.select (N43_3Fin.flip (lyr a j)) (lyr a j)

/-- A good stage with the word `w`, the field `h` and the path `c`. -/
structure Str (k : ℝ) (S : Set Sample) (w : Word) (h : HField) (c : Curve) (X : Stage) : Prop where
  legal : w.legal
  path : X.path = c
  good : StageGoodD k S w X h
  seed : X ∈ seedSet
  life : X.life = ⊤
  marks : ∀ m ∈ w.marks, m ≠ 0 → realPt m ∉ c.trace

theorem meas_swap : Measurable Word.swap := by
  have h : ∀ s : Side, Measurable fun w : Word => (w.atSide s).map fun p : ℝ × ℝ => (-p.1, p.2) := fun s =>
    N7_3Fin.measurable_map (N7_3Fin.measurable_atSide s) (g := fun x : Word × (ℝ × ℝ) => (-x.2.1, x.2.2))
      ((measurable_fst.comp measurable_snd).neg.prodMk (measurable_snd.comp measurable_snd))
  refine measurable_comap_iff.2 ?_
  exact (h .right).prodMk (h .left)

/-- The sampler gives a good stage with this path. -/
def Smd (k : ℝ) (E : Set (Word × (Stage × HField))) (w : Word) (h : HField) (c : Curve) : Prop :=
  (w, (smp (k, w, h), h)) ∈ E ∧ smp (k, w, h) ∈ PathMeasurable.good ∧ Curve.ofRaw (PathMeasurable.raw (smp (k, w, h))) = c ∧
    smp (k, w, h) ∈ seedSet ∧ (smp (k, w, h)).life = ⊤ ∧
    ∀ (s : Side) (i : ℕ), ((w.atSide s).getD i (0,0)).1 ≠ 0 → realPt ((w.atSide s).getD i (0,0)).1 ∉ c.trace

theorem marks_getD {w : Word} {m : ℝ} (hm : m ∈ w.marks) (h0 : m ≠ 0) : ∃ (s : Side) (i : ℕ), ((w.atSide s).getD i (0,0)).1 = m := by
  have key : ∀ s : Side, (∃ q ∈ w.atSide s, q.1 = m) → ∃ (s : Side) (i : ℕ), ((w.atSide s).getD i (0,0)).1 = m := fun s ⟨q, hq, he⟩ => by
    obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.1 hq
    exact ⟨s, i, by rw [List.getD_eq_getElem _ _ hi, hi', he]⟩
  rcases (N7_1H.mem_marks w m).1 hm with h | h | h
  · exact absurd h h0
  · exact key .left h
  · exact key .right h

theorem smd_marks {w : Word} {c : Curve} (H : ∀ (s : Side) (i : ℕ), ((w.atSide s).getD i (0,0)).1 ≠ 0 → realPt ((w.atSide s).getD i (0,0)).1 ∉ c.trace) :
    ∀ m ∈ w.marks, m ≠ 0 → realPt m ∉ c.trace := fun m hm h0 => by
  obtain ⟨s, i, rfl⟩ := marks_getD hm h0
  exact H s i h0

theorem meas_smd (k : ℝ) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E) :
    MeasurableSet {y : Word × HField × Curve | Smd k E y.1 y.2.1 y.2.2} := by
  have h1 : Measurable fun y : Word × HField × Curve => y.1 := measurable_fst
  have h2 : Measurable fun y : Word × HField × Curve => y.2.1 := measurable_fst.comp measurable_snd
  have h3 : Measurable fun y : Word × HField × Curve => smp (k, y.1, y.2.1) := smp_spec.1.comp (measurable_const.prodMk (h1.prodMk h2))
  refine ((h1.prodMk (h3.prodMk h2)) hE).inter ((h3 PathMeasurable.measurableSet_good).inter
    ((measurableSet_eq_fun (PathMeasurable.measurable_path'.comp h3) (measurable_snd.comp measurable_snd)).inter
      ((h3 meas_seedSet).inter ((measurableSet_eq_fun (PathMeasurable.measurable_life.comp h3) measurable_const).inter ?_))))
  have hreal : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have e : {y : Word × HField × Curve | ∀ (s : Side) (i : ℕ), ((y.1.atSide s).getD i (0,0)).1 ≠ 0 → realPt ((y.1.atSide s).getD i (0,0)).1 ∉ y.2.2.trace} =
      ⋂ (s : Side) (i : ℕ), ({y | ((y.1.atSide s).getD i (0,0)).1 = 0} ∪ {y | realPt ((y.1.atSide s).getD i (0,0)).1 ∈ y.2.2.trace}ᶜ) := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    exact forall_congr' fun s => forall_congr' fun i => by tauto
  show MeasurableSet {y : Word × HField × Curve | ∀ (s : Side) (i : ℕ), ((y.1.atSide s).getD i (0,0)).1 ≠ 0 → realPt ((y.1.atSide s).getD i (0,0)).1 ∉ y.2.2.trace}
  rw [e]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun i => ?_
  have h4 : Measurable fun y : Word × HField × Curve => ((y.1.atSide s).getD i (0,0)).1 := measurable_fst.comp ((N42_1WordReads.measurable_getD s i).comp h1)
  exact (measurableSet_eq_fun h4 measurable_const).union
    (((hreal.comp h4).prodMk (measurable_snd.comp measurable_snd)) N43_4Fin.measurableSet_mem_trace).compl

theorem smd_ae {k : ℝ} (hk : flowing k) {E : Set (Word × (Stage × HField))} (h : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E)
    {w : Word} (hw : w.legal) : ∀ᵐ p ∂coupled k w, Smd k E w p.2 p.1.path := by
  have hr := N5_2.ready_of_legal hw
  have h1 : ∀ᵐ p ∂coupled k w, ∀ (s : Side) (i : ℕ), ((w.atSide s).getD i (0,0)).1 ≠ 0 → realPt ((w.atSide s).getD i (0,0)).1 ∉ p.1.path.trace := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun i => ?_
    by_cases h0 : ((w.atSide s).getD i (0,0)).1 = 0
    · exact ae_of_all _ fun p h => absurd h0 h
    have h2 := N63_6Fin.ae_avoid hk hw h0
    rw [← N15_6.coupled_fst hk.1 hw.1] at h2
    exact (ae_of_ae_map measurable_fst.aemeasurable h2).mono fun p hp _ => hp
  filter_upwards [h _ hr, smp_spec.2 k ⟨hk.1, hk.2.le⟩ _ hr, gd_ae hk.1 hw.1, ae_seeds hk.1 hw, h1] with p a1 a2 a3 a4 a5
  unfold Smd
  rw [a2]
  exact ⟨a1, a3, (PathMeasurable.path_eq_raw a3).symm, a4.1, a4.2, a5⟩

/-- **One full Borel set of chords**, seen from both corners. -/
theorem exists_strands {k : ℝ} (hk : flowing k) {S : Set Sample} (hS : Carrier k S) : ∃ U : Set (Word × (Curve × HField)), MeasurableSet U ∧
    (∀ w : Word, w.legal → ∀ᵐ x ∂paired k w, (w, x) ∈ U) ∧ ∀ w c h, w.legal → (w, (c, h)) ∈ U →
      (∃ X, Str k S w h c X) ∧ ∃ X, Str k S w.swap (N43_3Fin.flip h) (c.map mirror) X := by
  obtain ⟨E, hE, h1, h2⟩ := stageStepD hk S hS
  have hm := meas_smd k hE
  refine ⟨{y | Smd k E y.1 y.2.2 y.2.1 ∧ Smd k E y.1.swap (N43_3Fin.flip y.2.2) (cmap iso_mirror y.2.1)}, ?_, fun w hw => ?_, fun w c h hw H => ?_⟩
  · have m1 : Measurable fun y : Word × (Curve × HField) => y.1 := measurable_fst
    have m2 : Measurable fun y : Word × (Curve × HField) => y.2.2 := measurable_snd.comp measurable_snd
    have m3 : Measurable fun y : Word × (Curve × HField) => y.2.1 := measurable_fst.comp measurable_snd
    exact ((m1.prodMk (m2.prodMk m3)) hm).inter
      (((meas_swap.comp m1).prodMk ((N43_3Fin.meas_flip.comp m2).prodMk ((measurable_cmap iso_mirror).comp m3))) hm)
  · have hsw := N19_1Cor.legal_swap hw
    have a1 := smd_ae hk h1 hsw
    rw [← coupled_swap hk.1 hw.1] at a1
    have a2 := ae_of_ae_map meas_turnover.aemeasurable a1
    have hmU : MeasurableSet {x : Curve × HField | Smd k E w x.2 x.1 ∧ Smd k E w.swap (N43_3Fin.flip x.2) (cmap iso_mirror x.1)} := by
      refine ((measurable_const.prodMk (measurable_snd.prodMk measurable_fst)) hm).inter
        ((measurable_const.prodMk ((N43_3Fin.meas_flip.comp measurable_snd).prodMk ((measurable_cmap iso_mirror).comp measurable_fst))) hm)
    unfold paired
    refine (ae_map_iff (N4_1.aemeasurable_pathPair hk.1 hw.1) hmU).2 ?_
    filter_upwards [smd_ae hk h1 hw, a2, gd_ae hk.1 hw.1] with p b1 b2 b3
    refine ⟨b1, ?_⟩
    have b2 : Smd k E w.swap (N43_3Fin.flip p.2) (reflStage p.1).path := b2
    rwa [path_refl b3] at b2
  · have key : ∀ {w' : Word} {h' : HField} {c' : Curve}, w'.legal → Smd k E w' h' c' → ∃ X, Str k S w' h' c' X := fun hw' H =>
      ⟨_, hw', (PathMeasurable.path_eq_raw H.2.1).trans H.2.2.1, h2 _ H.1, H.2.2.2.1, H.2.2.2.2.1, smd_marks H.2.2.2.2.2⟩
    refine ⟨key hw H.1, ?_⟩
    have := key (N19_1Cor.legal_swap hw) H.2
    rwa [← map_eq_cmap] at this

theorem ang_mem (s : Side) : s.θ + π ∈ Icc (π/2) (3*π/2) := by
  cases s <;> simp only [Side.θ, Side.sign] <;> constructor <;> linarith [Real.pi_pos]

/-- **The stage of each copy.** -/
theorem str_ae {K : ℝ} {u : ℂ} (hK : narrow K) (hu : u ∈ H) {S : Set Sample} (hS : Carrier (dual K) S) (s : Side) :
    ∀ᵐ g ∂Word.bare.field K, let a := outwardArrival K .bare u (s.θ + π) g
      a.regularHit → Facts a ∧ ∀ j ≤ a.turns, ∃ X, Str (dual K) S (nwrd a j) (nlyr a j) (nrun a j) X := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨U, hU, h1, h2⟩ := exists_strands hk hS
  have h3 := carry (w := .bare) (u := u) (θ := s.θ + π) N62_5Fin.n62_5 hK (N36_2Fin.bare_branching hK.1) (IGBlueprint.Lib.N63_4Fin.bare_returnRange hK) hu (ang_mem s)
    (U := {y | (y.1.1, y.2) ∈ U}) (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hU) fun w hw r _ => h1 w hw
  filter_upwards [h3] with g hg a hr
  obtain ⟨F, h4⟩ := hg hr
  refine ⟨F, fun j hj => ?_⟩
  obtain ⟨h5, h6⟩ := h2 _ _ _ (F.legal j hj) (h4 j hj)
  unfold nwrd nlyr nrun
  cases hc : a.chosen with
  | left => exact h6
  | right => rw [show Side.right.toRight = id from rfl, N1_1.map_id]; exact h5

end IGBlueprint.Lib.N63_3Fin
