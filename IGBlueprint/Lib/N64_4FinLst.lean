import IGBlueprint.Lib.SameRecord
import IGBlueprint.Lib.N64_4FinLoc
import IGBlueprint.Lib.N64_4FinFot
import IGBlueprint.Lib.N64_4FinChd
import IGBlueprint.Lib.N64_4FinNul
import IGBlueprint.Lib.N64_4FinKno

/-!
# Node 64.4: what the last chord gives for the bank (`lastStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.SameRecord (sameSetting)

variable {K : ℝ} {s e : Side}

/-- The bank `e`. -/
abbrev bnk (K : ℝ) (s e : Side) (g : HField) : Curve := geometricBanks K (s.rootWord K) Complex.I g e

theorem slit_last (a : Arrival) : slitChord a a.turns = chd a a.turns := ite_eq_right (lt_irrefl _)

theorem opp_sign (t : Side) : t.opp.sign = -t.sign := by cases t <;> simp [Side.opp, Side.sign]
theorem opp_opp (t : Side) : t.opp.opp = t := by cases t <;> rfl
theorem opp_cases (t t' : Side) : t = t' ∨ t = t'.opp := by cases t <;> cases t' <;> simp [Side.opp]

/-- **The side beyond the far corner is not reached.** -/
theorem clear_ae (h35 : Open35_3) (h57 : RootLift) (h63 : N63_7Fin.Goal) (hK : narrow K) (s e t : Side) {q : ℝ} (hq : avoid (dual K) ≤ q)
    (hc : ∀ g, let a := arr K s e g; Slit a.stem a.z a.x a.port a.seam → a.chosen = t.opp → ∀ v > a.width, (a.word a.turns).cum .left v = q) :
    ∀ᵐ g ∂JR K s, (arr K s e g).chosen = t.opp → ClearOn t (bnk K s e g) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hB : AEMeasurable (geometricBanks K (s.rootWord K) Complex.I) (JR K s) := (h57 K s hK).1
  have hE : NullMeasurableSet {g | ClearOn t (bnk K s e g)} (JR K s) :=
    ((measurable_pi_apply e).comp_aemeasurable hB).nullMeasurableSet_preimage (meas_clear t)
  have key : ∀ j : ℕ, ∀ᵐ g ∂JR K s, j ≤ (arr K s e g).turns → ((arr K s e g).turns = j ∧ (arr K s e g).chosen = t.opp) →
      g ∈ {g | ClearOn t (bnk K s e g)} := fun j => by
    refine cond_ae h63 hK s e j hE (C := fun a => a.turns = j ∧ a.chosen = t.opp) (R := FarClear) (fun a a' h hh => ?_) (fun a a' c h hh => ?_) ?_ ?_
    · rw [SameRecord.turns_eq h, SameRecord.chosen_eq h]; exact hh
    · unfold FarClear; rw [SameRecord.width_eq h]; exact hh
    · filter_upwards [known_ae h35 h57 h63 hK s e] with g hkn _ ⟨hj, hch⟩ hR v hv hvZ
      obtain ⟨-, y, hy, hyc⟩ := (liftStep K s e _ _ hkn).far v (by rw [hch, opp_sign]; linarith) hvZ
      rw [slit_last, hj] at hyc
      exact hR y hy hyc
    · intro g
      show Slit (arr K s e g).stem (arr K s e g).z (arr K s e g).x (arr K s e g).port (arr K s e g).seam → _ ≤ (arr K s e g).turns →
        ((arr K s e g).turns = j ∧ (arr K s e g).chosen = t.opp) → ((arr K s e g).word j).legal →
          ∀ᵐ c ∂chordal (dual K) ((arr K s e g).word j), FarClear (arr K s e g) c
      rintro hS - ⟨hj, hch⟩ hleg
      have h1 := hc g hS hch
      rw [hj] at h1
      exact far_clear ⟨hk.1, hk.2.le⟩ hleg (N62_7Fin.width_pos hS) hq h1
  filter_upwards [ae_all_iff.2 key] with g h hch using h _ le_rfl ⟨rfl, hch⟩

/-- **The far side is reached, off a null set.** -/
theorem hit_ae (h35 : Open35_3) (h57 : RootLift) (h63 : N63_7Fin.Goal) (hK : narrow K) (s : Side) {N : Set ℝ} (hNm : MeasurableSet N)
    (hN : volume N = 0) : ∀ᵐ g ∂JR K s, (arr K s s g).chosen = s.opp → HitOff s N (bnk K s s g) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hB : AEMeasurable (geometricBanks K (s.rootWord K) Complex.I) (JR K s) := (h57 K s hK).1
  have hE : NullMeasurableSet {g | HitOff s N (bnk K s s g)} (JR K s) :=
    ((measurable_pi_apply s).comp_aemeasurable hB).nullMeasurableSet_preimage (meas_hit s hNm)
  have key : ∀ j : ℕ, ∀ᵐ g ∂JR K s, j ≤ (arr K s s g).turns → ((arr K s s g).turns = j ∧ (arr K s s g).chosen = s.opp) →
      g ∈ {g | HitOff s N (bnk K s s g)} := fun j => by
    refine cond_ae h63 hK s s j hE (C := fun a => a.turns = j ∧ a.chosen = s.opp) (R := fun a c => FarHit a c N) (fun a a' h hh => ?_) (fun a a' c h hh => ?_) ?_ ?_
    · rw [SameRecord.turns_eq h, SameRecord.chosen_eq h]; exact hh
    · unfold FarHit; rw [SameRecord.width_eq h, SameRecord.chosen_eq h, SameRecord.place_eq h]; exact hh
    · filter_upwards [known_ae h35 h57 h63 hK s s] with g hkn _ ⟨hj, hch⟩ ⟨y, hy, hyc, hmax, x, hx, hpl⟩
      have hL := liftStep K s s _ _ hkn
      rw [slit_last, hj] at hL
      obtain ⟨β, hβ, hb⟩ := hL.back
      obtain ⟨b1, b2, b3, -⟩ := hb y hy.le
      have hσ : ∀ v : ℝ, (arr K s s g).chosen.sign*v = -(s.sign*v) := fun v => by rw [hch, opp_sign]; ring
      have h0 : 0 < s.sign*β y := by rw [hσ] at b1; linarith
      have hZ : realPt (β y) ∈ (bnk K s s g).trace := b3.1 hyc
      have habs : ∀ v : ℝ, 0 < s.sign*v → |v| = s.sign*v := fun v hv => by
        cases s
        · simp only [Side.sign] at hv ⊢; rw [abs_of_neg (by linarith)]; ring
        · simp only [Side.sign, one_mul] at hv ⊢; exact abs_of_pos hv
      refine ⟨⟨β y, h0, hZ⟩, ?_⟩
      rw [foot_eq hkn.arm h0 hZ ?_ fun v hv hvZ => ?_]
      · refine ⟨x, hx, ?_⟩
        have e0 : -(arr K s s g).z⁻¹ = Complex.I := by show -(-Complex.I⁻¹)⁻¹ = _; rw [seedI, seedI]
        rw [e0] at b2
        exact (b2.trans hpl).symm
      · obtain ⟨⟨h1, h2⟩, -⟩ := hL.far (β y) b1 hZ
        rw [hσ] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · have hv' : (arr K s s g).chosen.sign*v < 0 := by rw [hσ]; linarith
        obtain ⟨y', hy', rfl⟩ := (hb y hy.le).2.2.2 v hv' hvZ
        have h1 : y' ≤ y := hmax y' hy' ((hb y' hy').2.2.1.2 hvZ)
        have h2 := hβ.monotoneOn (show y' ∈ Iic _ from hy') (show y ∈ Iic _ from hy.le) h1
        simp only [hσ] at h2
        rw [habs _ h0, habs _ hv]; linarith
    · intro g
      show Slit (arr K s s g).stem (arr K s s g).z (arr K s s g).x (arr K s s g).port (arr K s s g).seam → _ ≤ (arr K s s g).turns →
        ((arr K s s g).turns = j ∧ (arr K s s g).chosen = s.opp) → ((arr K s s g).word j).legal →
          ∀ᵐ c ∂chordal (dual K) ((arr K s s g).word j), FarHit (arr K s s g) c N
      rintro hS - ⟨hj, hch⟩ hleg
      have h1 := (cum_cases hK ⟨g, rfl⟩ hS).2.1 hch rfl
      rw [hj] at h1
      have hlt : dual K - 4 < avoid (dual K) := by unfold avoid; linarith [hk.2]
      refine (far_hit hk hleg (N62_7Fin.width_pos hS) hlt h1 (place_null hS (arr K s s g).chosen hN)).mono ?_
      rintro c ⟨y, hy, hyc, hmax, hyN⟩
      refine ⟨y, hy, hyc, hmax, ?_⟩
      have hp : (arr K s s g).place (arr K s s g).chosen (realPt y) =
          (arr K s s g).stem.hydroChart (realPt ((arr K s s g).port (arr K s s g).chosen + (arr K s s g).chosen.sign*y)) := by
        show (arr K s s g).stem.hydroChart ((arr K s s g).entry _ (realPt y)) = _
        rw [N62_7Fin.entry_real]
      obtain ⟨x, -, hx⟩ := (N62_7Fin.geomStep _ _ _ _ _ hS).2.1 ((arr K s s g).port (arr K s s g).chosen + (arr K s s g).chosen.sign*y) (by
        have hw' : (arr K s s g).width = (arr K s s g).corners.2 - (arr K s s g).corners.1 := rfl
        rintro ⟨h2, h3⟩
        rw [N62_7Fin.port_left] at h2
        rw [N62_7Fin.port_right] at h3
        rcases hcc : (arr K s s g).chosen with _ | _ <;> rw [hcc] at h2 h3
        · simp only [Side.sign, N62_7Fin.port_left] at h2 h3; linarith
        · simp only [Side.sign, N62_7Fin.port_right] at h2 h3; linarith)
      refine ⟨x, fun hxN => hyN ⟨x, hxN, hp.trans hx⟩, hp.trans hx⟩
  filter_upwards [ae_all_iff.2 key] with g h hch using h _ le_rfl ⟨rfl, hch⟩

/-- **The last chord.** -/
theorem lastStep : LastStep := by
  intro h35 h57 h63 K s e hK N hNm hN
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 : ∀ᵐ g ∂JR K s, e = s.opp → ClearOn s (bnk K s e g) := by
    by_cases he : e = s.opp
    · filter_upwards [clear_ae h35 h57 h63 hK s e s le_rfl fun g => fun hS hch => (cum_cases hK ⟨g, rfl⟩ hS).1 hch he, known_ae h35 h57 h63 hK s e] with g a1 a2 _
      refine a1 ((opp_cases _ s).resolve_left fun h => ?_)
      have := (a2.same h).1
      rw [he] at this
      cases s <;> cases this
    · exact Eventually.of_forall fun g h => absurd h he
  have h2 : ∀ᵐ g ∂JR K s, 6 ≤ K → e = s → ClearOn s.opp (bnk K s e g) := by
    by_cases he : 6 ≤ K ∧ e = s
    · obtain ⟨h6, he⟩ := he
      have hq : avoid (dual K) ≤ 2 - dual K := by
        have h4 : dual K ≤ 8/3 := by unfold dual; rw [div_le_iff₀ hK0]; linarith
        unfold avoid; linarith
      filter_upwards [clear_ae h35 h57 h63 hK s e s.opp hq fun g => fun hS hch => (cum_cases hK ⟨g, rfl⟩ hS).2.2 (hch.trans (opp_opp s)) he,
        known_ae h35 h57 h63 hK s e] with g a1 a2 _ _
      exact a1 (((a2.high h6).2 he).trans (opp_opp s).symm)
    · exact Eventually.of_forall fun g h h' => absurd ⟨h, h'⟩ he
  have h3 : ∀ᵐ g ∂JR K s, e = s → (arr K s e g).chosen = s.opp → HitOff s N (bnk K s e g) := by
    by_cases he : e = s
    · subst he
      exact (hit_ae h35 h57 h63 hK e hNm hN).mono fun g h _ => h
    · exact Eventually.of_forall fun g h => absurd h he
  filter_upwards [h1, h2, h3, tip_ae h63 hK s e hN] with g a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩

end IGBlueprint.Lib.N64_4Fin
