import IGBlueprint.Lib.N63_4FinEst
import IGBlueprint.Lib.N63_3FinCOrd
import IGBlueprint.Lib.N63_3FinCnt
import IGBlueprint.Lib.N63_1FinStg

/-!
# Node 63.3: the samples of the copies and of the arcs lie in one good set

`exists_bca`: for each `K` one set of samples `S K` which is a carrier, rigid, reads its boundary data, and has one graph for all launches (`Uni`).
`Gsm k S w h c`: the sample lies in `S`, and it is the sample of a good stage. `cpy_host`: this holds for each copy in each clean host. `arc_host`: it holds
for each arc of the common disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (reflStage iso_mirror cmap map_eq_cmap measurable_cmap path_refl)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid Reads)
open IGBlueprint.Lib.N63_1Fin (dual_flow lau Fs Dep ft EG)
open IGBlueprint.Lib.N50_2Fin (field)
open IGBlueprint.Lib.N63_6Fin (lyr chd Facts carry)
open IGBlueprint (jointGraph)

/-- What is used about the set of the samples. -/
structure Bca (k : ℝ) (S : Set Sample) : Prop where
  car : Carrier k S
  rig : Rigid k S
  rds : ∀ p ∈ S, Reads k p.1 p.2.2
  uni : Uni k S

theorem exists_bca : ∃ S : ℝ → Set Sample, ∀ K, narrow K → Bca (dual K) (S K) := by
  have h : ∀ K, ∃ S : Set Sample, narrow K → Bca (dual K) S := fun K => by
    by_cases hK : narrow K
    · have hk := dual_flow hK
      obtain ⟨S, h1, h2, h3⟩ := N62_8Fin.rigidStep hk
      obtain ⟨V, g1, g2, g3⟩ := launch_unique hk
      refine ⟨S ∩ V, fun _ => ⟨⟨h1.1.inter g1, fun p hp => h1.2.1 p hp.1, fun w hw => (h1.2.2 w hw).and (g2 w hw)⟩, ?_, fun p hp => h3 p hp.1,
        fun p hp q hq => g3 p hp.2 q hq.2⟩⟩
      intro w₁ w₂ c₁ c₂ f₁ f₂ a₁ a₂
      exact h2 w₁ w₂ c₁ c₂ f₁ f₂ a₁.1 a₂.1
    · exact ⟨∅, fun h => absurd h hK⟩
  choose S hS using h
  exact ⟨S, hS⟩

/-- A sample in `S` which is the sample of a good stage. -/
def Gsm (k : ℝ) (S : Set Sample) (w : Word) (h : HField) (c : Curve) : Prop := (w, (c, h)) ∈ S ∧ ∃ X, Str k S w h c X

/-- **One full Borel set of good samples**, seen from both corners. -/
theorem exists_both {k : ℝ} (hk : flowing k) {S : Set Sample} (hS : Carrier k S) : ∃ U : Set (Word × (Curve × HField)), MeasurableSet U ∧
    (∀ w : Word, w.legal → ∀ᵐ x ∂paired k w, (w, x) ∈ U) ∧ ∀ w c h, w.legal → (w, (c, h)) ∈ U →
      Gsm k S w h c ∧ Gsm k S w.swap (N43_3Fin.flip h) (c.map mirror) := by
  obtain ⟨U, hU, h1, h2⟩ := exists_strands hk hS
  have m1 : Measurable fun y : Word × (Curve × HField) => y.1 := measurable_fst
  have m2 : Measurable fun y : Word × (Curve × HField) => y.2.2 := measurable_snd.comp measurable_snd
  have m3 : Measurable fun y : Word × (Curve × HField) => y.2.1 := measurable_fst.comp measurable_snd
  have hW : MeasurableSet {y : Word × (Curve × HField) | (y.1.swap, (cmap iso_mirror y.2.1, N43_3Fin.flip y.2.2)) ∈ S} :=
    ((meas_swap.comp m1).prodMk (((measurable_cmap iso_mirror).comp m3).prodMk (N43_3Fin.meas_flip.comp m2))) hS.1
  refine ⟨(U ∩ S) ∩ {y | (y.1.swap, (cmap iso_mirror y.2.1, N43_3Fin.flip y.2.2)) ∈ S}, (hU.inter hS.1).inter hW, fun w hw => ?_, fun w c h hw H => ?_⟩
  · refine ((h1 w hw).and (hS.2.2 w (N5_2.ready_of_legal hw))).and ?_
    have hsw := N19_1Cor.legal_swap hw
    have mp : Measurable fun a : Stage × HField => (Curve.ofRaw (PathMeasurable.raw a.1), a.2) :=
      (PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd
    have a1 := hS.2.2 w.swap (N5_2.ready_of_legal hsw)
    unfold paired at a1 ⊢
    have a2 := ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hsw.1) a1
    rw [← coupled_swap hk.1 hw.1] at a2
    have a3 := ae_of_ae_map meas_turnover.aemeasurable a2
    have hmU : MeasurableSet {x : Curve × HField | (w.swap, (cmap iso_mirror x.1, N43_3Fin.flip x.2)) ∈ S} :=
      (measurable_const.prodMk (((measurable_cmap iso_mirror).comp measurable_fst).prodMk (N43_3Fin.meas_flip.comp measurable_snd))) hS.1
    refine (ae_map_iff (N4_1.aemeasurable_pathPair hk.1 hw.1) hmU).2 ?_
    filter_upwards [a3, N63_1Fin.gd_ae hk.1 hw.1] with p b1 b2
    have b1 : (w.swap, ((reflStage p.1).path, N43_3Fin.flip p.2)) ∈ S := b1
    rwa [path_refl b2] at b1
  · obtain ⟨⟨H1, H2⟩, H3⟩ := H
    have H3 : (w.swap, (cmap iso_mirror c, N43_3Fin.flip h)) ∈ S := H3
    rw [← map_eq_cmap] at H3
    exact ⟨⟨H2, (h2 w c h hw H1).1⟩, ⟨H3, (h2 w c h hw H1).2⟩⟩

/-- What is used about one arrival. -/
structure Cpy (S : Set Sample) (s : Side) (a : Arrival) : Prop where
  hit : a.regularHit
  facts : Facts a
  gd : ∀ j ≤ a.turns, Gsm a.k S (nwrd a j) (nlyr a j) (nrun a j)
  idx : 0 < a.chosen.sign * a.x → a.chosen = s ∧ a.turns = 0

theorem cpy_ae (R25 : N43_2Fin.R25.Repaired25_6) {K : ℝ} (hK : narrow K) {S : Set Sample} (hS : Carrier (dual K) S) {u : ℂ} (hu : u ∈ H) (s : Side) :
    ∀ᵐ g ∂Word.bare.field K, Cpy S s (outwardArrival K .bare u (s.θ + π) g) := by
  obtain ⟨U, hU, h1, h2⟩ := exists_both (dual_flow hK) hS
  have h3 := carry (w := .bare) (u := u) (θ := s.θ + π) N62_5Fin.n62_5 hK (N36_2Fin.bare_branching hK.1) (IGBlueprint.Lib.N63_4Fin.bare_returnRange hK) hu (ang_mem s)
    (U := {y | (y.1.1, y.2) ∈ U}) (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hU) fun w hw r _ => h1 w hw
  filter_upwards [reg_bare R25 hK hu (s.θ + π), h3] with g hr hg
  obtain ⟨F, h4⟩ := hg hr
  refine ⟨hr, F, fun j hj => ?_, agn_idx hK s g F.law⟩
  obtain ⟨h5, h6⟩ := h2 _ _ _ (F.legal j hj) (h4 j hj)
  unfold nwrd nlyr nrun
  cases hc : (outwardArrival K .bare u (s.θ + π) g).chosen with
  | left => exact h6
  | right => rw [show Side.right.toRight = id from rfl, N1_1.map_id]; exact h5

/-- **The copies in each clean host.** -/
theorem cpy_host (R25 : N43_2Fin.R25.Repaired25_6) (I : Inp) {u : ℂ} (hu : u ∈ H) {S : ℝ → Set Sample} (hS : ∀ K, narrow K → Bca (dual K) (S K)) :
    Every fun d => ∀ s, Cpy (S d.K) s (arr d u s) := by
  intro K z L R hK hR
  exact N63_1Fin.up_ae I.h343 I.h344 hK (Ψ := fun g => ∀ s, Cpy (S K) s (outwardArrival K .bare u (s.θ + π) g))
    (ae_all_iff.2 fun s => cpy_ae R25 hK (hS K hK).car hu s) hR

/-- The path of the graph lies in every full set. -/
theorem gsm_ae {k : ℝ} (hk : flowing k) {U : Set (Word × (Curve × HField))} (hU : MeasurableSet U) {w : Word} (hw : w.legal)
    (h : ∀ᵐ x ∂paired k w, (w, x) ∈ U) : ∀ᵐ g ∂w.field k, (w, (jointGraph ((k, w), g), g)) ∈ U := by
  have h2 := (N47_2Fin.Wal.jointGraph_spec.2 k w hk.1 hw.1).2
  have h3 : ∀ᵐ x ∂paired k w, (w, (jointGraph ((k, w), x.2), x.2)) ∈ U := by
    filter_upwards [h, h2] with x a b
    have b : jointGraph ((k, w), x.2) = x.1 := b
    rw [b]; exact a
  have hB : MeasurableSet {g : HField | (w, (jointGraph ((k, w), g), g)) ∈ U} :=
    (measurable_const.prodMk ((N47_2Fin.Wal.jointGraph_spec.1.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id)) hU
  have h4 : (paired k w).map Prod.snd = w.field k := by
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (N4_1.aemeasurable_pathPair hk.1 hw.1), ← N37_3.coupled_snd hk.1 hw.1]; rfl
  rw [← h4]
  exact (ae_map_iff measurable_snd.aemeasurable hB).2 h3

/-- **The arcs in each clean host.** -/
theorem arc_host (I : Inp) {S : ℝ → Set Sample} (hS : ∀ K, narrow K → Bca (dual K) (S K)) :
    Every fun d => ∀ s, active d s → Gsm (dual d.K) (S d.K) (lau d.K (depth d) s) (Fs d.K (depth d) s (field d)) (N63_1Fin.pre d.K (depth d) (field d) s) := by
  intro K z L R hK hR
  obtain ⟨U, hU, h1, h2⟩ := exists_both (dual_flow hK) (hS K hK).car
  have hm : ∀ s, MeasurableSet {p : EG | (lau K p.1 s, (N63_1Fin.pre K p.1 p.2 s, Fs K p.1 s p.2)) ∈ U} := fun s =>
    (((N63_1Fin.meas_lau hK s).comp measurable_fst).prodMk ((N63_1Fin.meas_pre hK s).prodMk (N63_1Fin.meas_Fs K s))) hU
  have h3 := fun s => N63_1Fin.hostStep I K z L R hK hR {p | ft p.1 s ≠ pole → (lau K p.1 s, (N63_1Fin.pre K p.1 p.2 s, Fs K p.1 s p.2)) ∈ U}
    (N63_1Fin.um_ne s (N47_2Fin.Wal.UM.of (hm s))) fun e he => by
      by_cases hs : ft e s = pole
      · exact ae_of_all _ fun g h => absurd hs h
      · have hl := N63_1Fin.lau_legal hK he hs
        have h4 := gsm_ae (dual_flow hK) hU hl (h1 _ hl)
        rw [← (N63_1Fin.Fs_law hK e s).2] at h4
        exact (ae_of_ae_map (N63_1Fin.Fs_law hK e s).1 h4).mono fun g hg _ => hg
  filter_upwards [h3 .left, h3 .right, N50_2Fin.resStep I K z L R hK hR] with h a b r i j hc s hs
  have hl := N63_1Fin.lau_legal hK (N63_1Fin.depths (r i j hc)) hs
  cases s with
  | left => exact (h2 _ _ _ hl (a i j hc hs)).1
  | right => exact (h2 _ _ _ hl (b i j hc hs)).1

end IGBlueprint.Lib.N63_3Fin
