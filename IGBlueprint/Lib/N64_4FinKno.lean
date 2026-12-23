import IGBlueprint.Lib.SameRecord
import IGBlueprint.Lib.N64_4FinCnd
import IGBlueprint.Lib.N64_4FinBnk

/-!
# Node 64.4: the arrival of a bank is known (`knownStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit nearLen nearEnd map_clock)
open IGBlueprint.Lib.SameRecord (sameSetting)

variable {K : ℝ} {s e : Side}

/-- **All chords are good.** -/
theorem good_ae (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) :
    ∀ᵐ g ∂JR K s, ∀ j ≤ (arr K s e g).turns, N62_7Fin.Good (nearLen (arr K s e g) j) (chd (arr K s e g) j) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hw := (N49_2Fin.word_ok (s := s) hK).1
  have hr := N63_7Fin.root_range hK s
  have hb : ((s.rootWord K).outerSteps K).valid := N47_2Fin.outerSteps_valid K _
  have hprob : IsProbabilityMeasure (JR K s) := N7_1F.isProb_word K (s.rootWord K)
  rw [ae_all_iff]; intro j
  have hP : (JR K s).restrict {g | (outwardArrival K (s.rootWord K) Complex.I (e.θ+π) g).regularHit} = JR K s :=
    Measure.restrict_eq_self_of_ae_mem ((reg_ae h63 hK s e).mono fun _ h => h.hit)
  obtain ⟨⟨κ, hG, -⟩, hrec⟩ := N62_5Fin.n62_5 K (s.rootWord K) Complex.I (e.θ+π) hK hw I_mem (turn_mem e)
  rw [hP] at hG hrec
  have hun : AEMeasurable (fun g => (arr K s e g).unzipped) (JR K s) := measurable_snd.comp_aemeasurable (hrec hr).1.1
  obtain ⟨m1, m2⟩ := N62_7Fin.meaStep (dual K) (e.θ+π-π) ((s.rootWord K).outerSteps K) (-Complex.I⁻¹) (JR K s) (centeredOut (dual K))
    inferInstance hk hb hG.1 hun (slit_ae h63 hK s e) j
  have hE : NullMeasurableSet {g | N62_7Fin.Good (nearLen (arr K s e g) j) (chd (arr K s e g) j)} (JR K s) :=
    (m1.prodMk m2).nullMeasurableSet_preimage N62_7Fin.goodStep
  have h := cond_ae h63 hK s e j hE (C := fun _ => True) (R := fun a c => N62_7Fin.Good (nearLen a j) c) (fun _ _ _ h => h)
    (fun a a' c h h' => by
      have : nearLen a j = nearLen a' j := by
        unfold nearLen nearEnd
        rw [SameRecord.turns_eq h, SameRecord.width_eq h, SameRecord.chosen_eq h, SameRecord.seam_eq h, SameRecord.port_eq h]
      rw [this]; exact h')
    (Eventually.of_forall fun g _ _ h => h) fun g => by
      intro a hS hj _ hleg
      obtain ⟨n1, -⟩ := N62_7Fin.wordStep a hk hb hS j hj
      exact N62_7Fin.chordStep (dual K) (a.word j) (nearLen a j) _ ⟨hk.1, hk.2.le⟩ hleg (N62_7Fin.nearLen_pos hS j) (N62_7Fin.avoid_le hk j) n1
  exact h.mono fun g h hj => h hj trivial

/-- The lift of the stem. -/
theorem lift_ae (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) :
    ∀ᵐ g ∂JR K s, ∃ T, N62_7Fin.LogLift (arr K s e g).z (arr K s e g).stem T := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hb : ((s.rootWord K).outerSteps K).valid := N47_2Fin.outerSteps_valid K _
  have h1 := N62_7Fin.liftStep (dual K) (e.θ+π-π) ((s.rootWord K).outerSteps K) (-Complex.I⁻¹) hk hb (N62_7Fin.seed_mem I_mem)
  rw [← N56_9Fin.out_law K (s.rootWord K)] at h1
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h1, reg_ae h63 hK s e] with g h2 h3
  exact h2 (arr K s e g).x h3.hit.1.1 h3.hit.1.2.1 h3.hit.1.2.2

/-- The ends of a chord in the slit. -/
theorem slit_ends {a : Arrival} {j : ℕ} {r : ℝ} (hS : Slit a.stem a.z a.x a.port a.seam) (h : N62_7Fin.Good r (chd a j)) :
    (slitChord a j).start = pt 0 ∧ (slitChord a j).finish = (if j < a.turns then realPt (-a.width) else pole) ∧
      (slitChord a j).trace ⊆ closure half := by
  have hw := N62_7Fin.width_pos hS
  by_cases hj : j < a.turns
  · have e1 : slitChord a j = (chd a j).map (targetMap (-a.width)) := ite_eq_left hj
    have hT : N47_2Fin.Turn (targetMap (-a.width)) := N47_2Fin.turn_target (neg_ne_zero.2 hw.ne')
    obtain ⟨φ, hφ, hrun⟩ := map_clock h.simple (F := targetMap (-a.width)) hT.cont.continuousOn
    rw [e1, ite_eq_left hj]
    refine ⟨?_, ?_, ?_⟩
    · have := hrun 0 ⟨le_rfl, zero_le_one⟩
      rw [hφ.zero, show (chd a j).run 0 = pt 0 from h.start, N62_7Fin.target_zero hw] at this
      exact this
    · have := hrun 1 ⟨zero_le_one, le_rfl⟩
      rw [hφ.one, show (chd a j).run 1 = pole from h.finish, N62_7Fin.target_pole] at this
      exact this
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [hrun u hu]
      exact hT.maps' (h.sub ⟨u, hu, rfl⟩)
  · have e1 : slitChord a j = chd a j := ite_eq_right hj
    rw [e1, ite_eq_right hj]
    exact ⟨h.start, h.finish, h.sub⟩

/-- **The arrival is known**, almost surely. -/
theorem known_ae (h35 : Open35_3) (h57 : RootLift) (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) :
    ∀ᵐ g ∂JR K s, Known K s e (arr K s e g) (geometricBanks K (s.rootWord K) Complex.I g e) := by
  have hr := N63_7Fin.root_range hK s
  filter_upwards [reg_ae h63 hK s e, slit_ae h63 hK s e, lift_ae h63 hK s e, good_ae h63 hK s e, arm_ae h35 h57 hK s,
    N62_7Fin.n62_7 K (s.rootWord K) Complex.I (e.θ+π) hK (N49_2Fin.word_ok hK).1 I_mem (turn_mem e)] with g h1 h2 h3 h4 h5 h6
  have e0 : -(arr K s e g).z⁻¹ = Complex.I := by show -(-Complex.I⁻¹)⁻¹ = _; rw [seedI, seedI]
  have h7 := index_facts hK h1.hit h1.jump
  refine ⟨h2, h3, (h5 e).toArm, ?_, ?_, fun j hj => (slit_ends h2 (h4 j hj)).1, fun j hj => (slit_ends h2 (h4 j hj)).2.1,
    fun j hj => (slit_ends h2 (h4 j hj)).2.2, fun j hj => ((h6 h1.hit).2.2 hr j hj).2.1, ?_, h7.1, h7.2⟩
  · rw [e0]; exact (h5 e).proj
  · rw [e0]; exact (h5 e).once
  · rw [e0]; exact h1.comp.symm

theorem knownStep : KnownStep := fun h35 h57 h63 _ s e hK => known_ae h35 h57 h63 hK s e

end IGBlueprint.Lib.N64_4Fin
