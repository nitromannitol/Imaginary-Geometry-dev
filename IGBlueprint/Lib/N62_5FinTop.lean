import IGBlueprint.Lib.N62_5FinAsm
import IGBlueprint.Lib.N43_3FinRstDefs

/-!
# Node 62.5: the assembly, second part

`goal_of`: 62.5, from 62.1 and the steps of `N62_5FinDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Open62_5 Good pieces chord completed layer viewed nearLen)

section Same

variable {a a' : Arrival} (h : SameRecord.sameSetting a a')
include h

theorem viewOf_same (s : Side) (f : HField) : viewOf a s f = viewOf a' s f := by unfold viewOf; rw [SameRecord.port_eq h]

theorem layerOf_same (j : ℕ) (f : HField) : layerOf a j f = layerOf a' j f := by
  unfold layerOf
  rw [viewOf_same h, SameRecord.chosen_eq h, SameRecord.tilt_eq h, SameRecord.turns_eq h, SameRecord.width_eq h, h.1]

theorem known_same (h' : Known a) (hz : a.z = a'.z) (hr : a'.jumpLaw) : Known a' := by
  have e1 := SameRecord.stem_eq h
  have e2 : a.port = a'.port := funext (SameRecord.port_eq h)
  have e3 := SameRecord.seam_eq h
  have e4 : a.x = a'.x := by unfold Arrival.x; rw [e1]
  refine ⟨hr, ?_, ?_⟩
  · have := (atSeam_iff _ _).1 h'.seam
    rw [atSeam_iff, ← e1, ← e3, ← SameRecord.corners_eq h]; exact this
  · have := h'.slit
    rwa [e1, e2, e3, e4, hz] at this

theorem copyOf_same (j : ℕ) (c : Curve) : copyOf a j c = copyOf a' j c := by
  unfold copyOf
  rw [SameRecord.turns_eq h, SameRecord.width_eq h, SameRecord.place_eq h, SameRecord.chosen_eq h]

theorem completeOf_same (C : ℕ → Curve) : completeOf a C = completeOf a' C := by
  unfold completeOf
  rw [SameRecord.turns_eq h, SameRecord.stem_eq h]
  congr 2
  exact funext fun j => copyOf_same h j _

end Same

/-- An almost sure property of a function holds for almost all values, without measurability of the property. -/
theorem pull_ae {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {P : Measure HField} [IsFiniteMeasure P] {F : HField → X}
    (hF : AEMeasurable F P) {p : X → Prop} (h : ∀ᵐ g ∂P, p (F g)) : ∀ᵐ r ∂P.map F, p r := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  rw [Measure.map_congr hF.ae_eq_mk]
  refine N22_1Fin.ae_map_of_ae' hF.measurable_mk (N26_1Fin.stdAe_std _) (N26_1Fin.stdAe_std _) ?_
  filter_upwards [h, hF.ae_eq_mk] with g a b using b ▸ a

theorem ends_of_good {r : ℝ} {c : Curve} (h : Good r c) : Ends c := ⟨h.start, h.finish, h.sub⟩

/-- The clauses of `pieces`. -/
theorem pieces_of (hE : EndsStep) {a : Arrival} (hs : Slit a.stem a.z a.x a.port a.seam) (hl : ∀ j ≤ a.turns, (a.word j).legal)
    (hc : ∀ j ≤ a.turns, Ends (chord N43_3Fin.flip N47_2Fin.jointGraph a j)) :
    pieces N43_3Fin.flip N47_2Fin.jointGraph a := by
  obtain ⟨h1, h2, h3⟩ := hE a _ hs hc
  refine ⟨fun j hj => ⟨hl j hj, h1 j hj⟩, fun h => ?_, fun h => ?_, h2, h3⟩
  · unfold Arrival.chosen Arrival.turns
    rw [ite_eq_left h, ite_eq_left h]
    exact ⟨rfl, Int.toNat_of_nonneg (by omega)⟩
  · have h' : ¬ a.index ≤ 0 := by omega
    unfold Arrival.chosen Arrival.turns
    rw [ite_eq_right h', ite_eq_right h']
    exact ⟨rfl, Int.toNat_of_nonneg (by omega)⟩

/-- For `k ≤ 8/3` the curve of a landed ray is simple. -/
theorem stem_simple {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hk' : k ≤ 8/3) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∀ x : ℝ, (halfPath k θ b z h).finish = realPt x → (halfPath k θ b z h).Simple := by
  filter_upwards [N43_3Fin.Rst.ae_run (θ := θ) hk hk' hb hz] with h a x hx
  obtain ⟨φ, E, hc, -, he, hi⟩ := (a x hx).walk
  rw [he]; exact N4_5B.simple_ofRaw hi

/-- **62.5 from 62.1 and the steps.** -/
theorem goal_of (h1 : Open62_1) (hS : SeamStep) (hL : LawStep) (hV : ViewStep) (hLe : LegalStep) (hE : EndsStep) (hR : RecoverStep)
    (hT : TurnStep) (hC : ClearStep) (hJ : JoinStep) : Open62_5 := by
  intro K w u θ hK hw hu ht
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hk2 : dual K ≠ 2 := by
    have h1 : 2 < 16 / K := by rw [lt_div_iff₀ (by linarith [hK.1])]; linarith [hK.2]
    exact h1.ne'
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hz := N62_7Fin.seed_mem hu
  have hlaw := N56_9Fin.out_law K w
  have hm : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out _
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hkn := known_ae h1 hS (θ := θ-π) hK hb hz
  obtain ⟨hN, hG0⟩ := hL (dual K) (θ-π) (w.outerSteps K) (-u⁻¹) hk hk2 hb hz hkn
  set A := outwardArrival K w u θ with hA
  set P := (w.field K).restrict {g | (A g).regularHit} with hP
  rw [← hlaw] at hN hG0 hkn
  have hPm := map_restrict_null hm hN
  have hGu : Given P (Arrival.record ∘ A) (fun g => (A g).unzipped) fun r => (slitC (dual K) (θ-π) (w.outerSteps K) r).law :=
    N73_1Fin.given_pull hm.aemeasurable (hPm ▸ hG0)
  have hNA : NullMeasurableSet {g | (A g).regularHit} (w.field K) := hN.preimage ⟨hm, Measure.AbsolutelyContinuous.rfl⟩
  have hrm : AEMeasurable (Arrival.record ∘ A) P := hGu.1
  have hkA : ∀ᵐ g ∂P, (A g).regularHit ∧ Known (A g) := by
    refine (ae_restrict_iff'₀ hNA).2 ?_
    filter_upwards [ae_of_ae_map hm.aemeasurable hkn] with g h hg using ⟨hg, h hg⟩
  have hrange : w.returnRange K → ∀ g, (A g).regularHit → InRange K w θ (A g) := fun hr g hg => ⟨hK, hr, ht, rfl, rfl, rfl, hg.2⟩
  obtain ⟨κ, hG⟩ := exists_id hrm
  have hcon := const_ae hG
  have hsame : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → SameRecord.sameSetting (A g') (A g) :=
    fun g g' h => ⟨rfl, rfl, rfl, h⟩
  have hpr := ae_of_ae_map hrm hG.2.2.2.1
  have hlu := law_ae hG hGu
  -- the laws of the views and the layers
  have hview : ∀ᵐ g ∂P, HasLawOn (κ ((Arrival.record ∘ A) g)) (fun g' => viewed N43_3Fin.flip (A g') .right) ((A g).viewedData .right).law ∧
      ∀ j, HasLawOn (κ ((Arrival.record ∘ A) g)) (fun g' => layer N43_3Fin.flip (A g') j) (((A g).word j).field (dual K)) := by
    filter_upwards [hcon, hlu, hkA] with g a1 a2 a3'
    have a3 := a3'.2
    obtain ⟨v1, v2⟩ := hV (A g) hk hb a3.slit
    have hcomp : ∀ {T : HField → HField} {S : HField → HField} {ν : Measure HField}, HasLawOn (A g).slitData.law T ν →
        (∀ᵐ g' ∂κ ((Arrival.record ∘ A) g), S g' = T (A g').unzipped) → HasLawOn (κ ((Arrival.record ∘ A) g)) S ν := by
      intro T S ν hT hS'
      have hT' : HasLawOn ((κ ((Arrival.record ∘ A) g)).map fun g' => (A g').unzipped) T ν := by rw [a2.2]; exact hT
      refine ⟨(hT'.1.comp_aemeasurable a2.1).congr (EventuallyEq.symm hS'), ?_⟩
      rw [Measure.map_congr hS']
      exact (AEMeasurable.map_map_of_aemeasurable hT'.1 a2.1).symm.trans hT'.2
    refine ⟨hcomp (v1 .right) (a1.mono fun g' h => ?_), fun j => hcomp (v2 j) (a1.mono fun g' h => ?_)⟩
    · rw [N62_5Fin.viewed_eq]; exact viewOf_same (hsame g g' h) _ _
    · rw [N62_5Fin.layer_eq]; exact layerOf_same (hsame g g' h) _ _
  -- the paths
  have hpath : w.returnRange K → ∀ᵐ g ∂P, ∀ j ≤ (A g).turns, ((A g).word j).legal ∧
      PathOf (dual K) ((A g).word j) (κ ((Arrival.record ∘ A) g)) (fun g' => layer N43_3Fin.flip (A g') j)
        (fun g' => chord N43_3Fin.flip N47_2Fin.jointGraph (A g') j) := by
    intro hr
    filter_upwards [hview, hcon, hkA] with g a1 a2 ⟨a3, a4⟩ j hj
    have hleg := hLe K w θ (A g) (hrange hr g a3) a4 j hj
    refine ⟨hleg, ?_⟩
    have h2 := pathOf_joint hk.1 hleg (a1.2 j)
    have h3 : (fun g' => (chord N43_3Fin.flip N47_2Fin.jointGraph (A g') j, layer N43_3Fin.flip (A g') j)) =ᵐ[κ ((Arrival.record ∘ A) g)]
        fun g' => (N47_2Fin.jointGraph ((dual K,(A g).word j),layer N43_3Fin.flip (A g') j), layer N43_3Fin.flip (A g') j) := by
      filter_upwards [a2] with g' h
      show (N47_2Fin.jointGraph ((dual K,(A g').word j),_),_) = _
      rw [SameRecord.word_eq (hsame g g' h) j]
    exact ⟨h2.1.congr h3.symm, (Measure.map_congr h3).trans h2.2⟩
  -- facts on the chords
  have hun : AEMeasurable (fun g => (A g).unzipped) P := hGu.2.1
  have hslit : ∀ᵐ g ∂P, Slit (A g).stem (-u⁻¹) (A g).x (A g).port (A g).seam := hkA.mono fun g h => h.2.slit
  have hchord : w.returnRange K → ∀ᵐ g ∂P, ∀ j, j ≤ (A g).turns →
      Good (nearLen (A g) j) (chord N43_3Fin.flip N47_2Fin.jointGraph (A g) j) := by
    intro hr
    rw [ae_all_iff]; intro j
    obtain ⟨m1, m2⟩ := N62_7Fin.meaStep (dual K) (θ-π) (w.outerSteps K) (-u⁻¹) P (centeredOut (dual K)) inferInstance hk hb hrm hun
      hslit j
    have hE' : NullMeasurableSet {g | Good (nearLen (A g) j) (chord N43_3Fin.flip N47_2Fin.jointGraph (A g) j)} P :=
      (m1.prodMk m2).nullMeasurableSet_preimage N62_7Fin.goodStep
    refine N36_2Fin.of_cond hG hE' (C := fun g => j ≤ (A g).turns) ?_
    filter_upwards [hpath hr, hcon, hkA] with g a1 a2 a4' hj
    have a4 := a4'.2
    obtain ⟨hleg, hp⟩ := a1 j hj
    obtain ⟨n1, -⟩ := N62_7Fin.wordStep (A g) hk hb a4.slit j hj
    have hgood := N62_7Fin.chordStep (dual K) ((A g).word j) (nearLen (A g) j) _ ⟨hk.1, hk.2.le⟩ hleg
      (N62_7Fin.nearLen_pos a4.slit j) (N62_7Fin.avoid_le hk j) n1
    rw [← N15_6.paired_fst hk.1 hleg.1, ← hp.2] at hgood
    have h10 := ae_of_ae_map hp.1 (ae_of_ae_map measurable_fst.aemeasurable hgood)
    filter_upwards [h10, a2] with g'' h11 h12
    have h13 := hsame g g'' h12
    show Good (nearLen (A g'') j) _
    have e : nearLen (A g'') j = nearLen (A g) j := by
      unfold nearLen N62_7Fin.nearEnd
      rw [SameRecord.turns_eq h13, SameRecord.width_eq h13, SameRecord.chosen_eq h13, SameRecord.seam_eq h13,
        SameRecord.port_eq h13]
    rw [e]; exact h11
  have hpieces : w.returnRange K → ∀ᵐ g ∂P, pieces N43_3Fin.flip N47_2Fin.jointGraph (A g) := by
    intro hr
    filter_upwards [hchord hr, hkA] with g a1 ⟨a2, a3⟩
    exact pieces_of hE a3.slit (hLe K w θ (A g) (hrange hr g a2) a3) fun j hj => ends_of_good (a1 j hj)
  refine ⟨⟨κ, hG, ?_⟩, fun hr => ?_⟩
  · -- the conditional statement
    have q1 := N43_1Fin.given_all hG hkA
    have q2 : ∀ᵐ r ∂P.map (Arrival.record ∘ A), ∀ᵐ g ∂κ r, w.returnRange K → pieces N43_3Fin.flip N47_2Fin.jointGraph (A g) := by
      by_cases hr : w.returnRange K
      · exact (N43_1Fin.given_all hG (hpieces hr)).mono fun r h => h.mono fun g h' _ => h'
      · exact ae_of_all _ fun r => ae_of_all _ fun g h => absurd h hr
    -- the laws, as a property of the record and one sample
    have q3 : ∀ᵐ r ∂P.map (Arrival.record ∘ A), ∀ᵐ g ∂κ r, (Arrival.record ∘ A) g = r ∧ ∃ g₀, (Arrival.record ∘ A) g₀ = r ∧
        HasLawOn (κ r) (fun g => (A g).unzipped) (A g₀).slitData.law ∧
        HasLawOn (κ r) (fun g' => viewed N43_3Fin.flip (A g') .right) ((A g₀).viewedData .right).law ∧
        (w.returnRange K → ∀ j ≤ (A g₀).turns, PathOf (dual K) ((A g₀).word j) (κ r) (fun g' => layer N43_3Fin.flip (A g') j)
          (fun g' => chord N43_3Fin.flip N47_2Fin.jointGraph (A g') j)) := by
      have hall : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ ((Arrival.record ∘ A) g), (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g ∧
          HasLawOn (κ ((Arrival.record ∘ A) g)) (fun g => (A g).unzipped) (A g).slitData.law ∧
          HasLawOn (κ ((Arrival.record ∘ A) g)) (fun g' => viewed N43_3Fin.flip (A g') .right) ((A g).viewedData .right).law ∧
          (w.returnRange K → ∀ j ≤ (A g).turns, PathOf (dual K) ((A g).word j) (κ ((Arrival.record ∘ A) g))
            (fun g' => layer N43_3Fin.flip (A g') j) (fun g' => chord N43_3Fin.flip N47_2Fin.jointGraph (A g') j)) := by
        have hp' : ∀ᵐ g ∂P, w.returnRange K → ∀ j ≤ (A g).turns, PathOf (dual K) ((A g).word j) (κ ((Arrival.record ∘ A) g))
            (fun g' => layer N43_3Fin.flip (A g') j) (fun g' => chord N43_3Fin.flip N47_2Fin.jointGraph (A g') j) := by
          by_cases hr : w.returnRange K
          · exact (hpath hr).mono fun g h _ j hj => (h j hj).2
          · exact ae_of_all _ fun g h => absurd h hr
        filter_upwards [hcon, hlu, hview, hp'] with g a1 a2 a3 a4
        filter_upwards [a1] with g' b1 using ⟨b1, a2, a3.1, a4⟩
      have h4 := pull_ae hrm (p := fun r => ∀ᵐ g' ∂κ r, (Arrival.record ∘ A) g' = r ∧ ∃ g₀, (Arrival.record ∘ A) g₀ = r ∧
        HasLawOn (κ r) (fun g => (A g).unzipped) (A g₀).slitData.law ∧
        HasLawOn (κ r) (fun g' => viewed N43_3Fin.flip (A g') .right) ((A g₀).viewedData .right).law ∧
        (w.returnRange K → ∀ j ≤ (A g₀).turns, PathOf (dual K) ((A g₀).word j) (κ r) (fun g' => layer N43_3Fin.flip (A g') j)
          (fun g' => chord N43_3Fin.flip N47_2Fin.jointGraph (A g') j)))
        (hall.mono fun g h => h.mono fun g' h' => ⟨h'.1, g, rfl, h'.2⟩)
      exact h4
    filter_upwards [q1, q2, q3] with r a1 a2 a3
    show ∀ᵐ g ∂κ r, _
    filter_upwards [a1, a2, a3] with g b1' b2 b3'
    have b1 := b1'.2
    obtain ⟨b3, g₀, b4, b5, b6, b7⟩ := b3'
    have hs := hsame g₀ g (b3.trans b4.symm)
    refine ⟨b1.law, b1.seam, ?_, ?_, fun hr => ⟨b2 hr, fun j hj => ?_⟩⟩
    · rw [SameRecord.slitData_eq hs]; exact b5
    · rw [SameRecord.viewedData_eq hs]; exact b6
    · rw [SameRecord.word_eq hs]
      exact b7 hr j (by rw [← SameRecord.turns_eq hs]; exact hj)
  · -- the completed curve
    have hrec := hR (dual K) (θ-π) (w.outerSteps K) (-u⁻¹) P (centeredOut (dual K)) inferInstance hk hb hrm hun (by
      filter_upwards [hslit, hchord hr] with g a1 a2 using ⟨a1, fun j hj => ends_of_good (a2 j hj)⟩)
    refine ⟨hrec, ?_⟩
    by_cases h6 : 6 ≤ K
    swap
    · filter_upwards [hpieces hr] with g a1 using ⟨a1, fun h => absurd h h6⟩
    have hcm : AEMeasurable (fun g => completed N43_3Fin.flip N47_2Fin.jointGraph (A g)) P := by
      obtain ⟨m1, f, m2, m3⟩ := hrec
      exact (m2.comp_aemeasurable m1).congr m3
    have hE' : NullMeasurableSet {g | (completed N43_3Fin.flip N47_2Fin.jointGraph (A g)).Simple} P :=
      hcm.nullMeasurableSet_preimage N4_5I.measurableSet_simple
    have hk8 : dual K ≤ 8/3 := by unfold dual; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hstem : ∀ᵐ g ∂P, (A g).stem.Simple := by
      have h2 := stem_simple (θ := θ-π) hk hk8 hb hz
      rw [← hlaw] at h2
      refine (ae_restrict_iff'₀ hNA).2 ?_
      filter_upwards [ae_of_ae_map hm.aemeasurable h2] with g h hg using h _ hg.1.2.2
    have hsimple : ∀ᵐ g ∂P, True → g ∈ {g | (completed N43_3Fin.flip N47_2Fin.jointGraph (A g)).Simple} := by
      refine N36_2Fin.of_cond hG hE' (C := fun _ => True) ?_
      filter_upwards [hpath hr, hcon, hkA, hstem, ae_of_ae_map hrm (N43_1Fin.given_all hG (hchord hr))]
        with g a1 a2 ⟨a3, a4⟩ a5 a6 _
      have hin := hrange hr g a3
      have ht0 := hT K w θ (A g) hin a4 h6
      obtain ⟨hleg, hp⟩ := a1 0 (Nat.zero_le _)
      have hcl := hC K w θ (A g) hin a4 h6
      rw [show (A g).k = dual K from rfl, ← N15_6.paired_fst hk.1 hleg.1, ← hp.2] at hcl
      have h10 := ae_of_ae_map hp.1 (ae_of_ae_map measurable_fst.aemeasurable hcl)
      filter_upwards [h10, a2, a6] with g' b1 b2 b3
      have hs := hsame g g' b2
      have b4 := b3 0 (Nat.zero_le _)
      show (completed N43_3Fin.flip N47_2Fin.jointGraph (A g')).Simple
      rw [N62_5Fin.completed_eq, completeOf_same hs]
      have e : completeOf (A g) (chord N43_3Fin.flip N47_2Fin.jointGraph (A g')) =
          (A g).stem.join ((chord N43_3Fin.flip N47_2Fin.jointGraph (A g') 0).map ((A g).place (A g).chosen)) := by
        unfold completeOf
        rw [ht0]
        show (Curve.join (A g).stem (copyOf (A g) 0 _)) = _
        unfold copyOf
        rw [ite_eq_right (by rw [ht0]; exact lt_irrefl _)]
      rw [e]
      exact hJ (A g) _ a4.slit a5 (ends_of_good b4) b4.simple b1
    filter_upwards [hpieces hr, hsimple, hkA] with g a1 a2 ⟨a3, a4⟩
    exact ⟨a1, fun _ => ⟨hT K w θ (A g) (hrange hr g a3) a4 h6, a2 trivial⟩⟩

end IGBlueprint.Lib.N62_5Fin
