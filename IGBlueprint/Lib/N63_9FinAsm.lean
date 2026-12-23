import IGBlueprint.Lib.N63_9FinDefs
import IGBlueprint.Lib.N63_7FinTwn
import IGBlueprint.Lib.N62_5FinTop
import IGBlueprint.Lib.N62_5FinLeg
import IGBlueprint.Lib.N64_3FinRoot

/-!
# Node 63.9: the assembly

`goal_of`: 63.9 from the steps of `N63_9FinDefs.lean` and the first clause of 63.7 (the completed arrival of the
rooted field is the bank), at `K = 5`, for the positive root word and the target `I` only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_9Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Good nearLen)
open IGBlueprint.Lib.N63_7Fin (Twin)

theorem narrow5 : narrow 5 := by constructor <;> norm_num

/-- The numbers at `K = 5`. -/
theorem nums : 0 < period (dual 5) ∧ lam (dual 5) = 5 * period (dual 5) / 4 ∧ c5 = 0 ∧
    (Side.right.θ + π) * chi (dual 5) = period (dual 5) / 4 ∧ (Side.left.θ + π) * chi (dual 5) = 3 * period (dual 5) / 4 := by
  have h1 := N62_5Fin.lam_dual narrow5
  have h2 := N62_5Fin.period_dual narrow5
  have h3 := N62_5Fin.lam_pos' narrow5
  have h4 : period (dual 5) = 2 * π * chi (dual 5) := rfl
  refine ⟨by rw [h2]; linarith, by rw [h1, h2]; ring, ?_, ?_, ?_⟩
  · show lam 5 - period (dual 5) = 0
    rw [h2]; ring
  · rw [h4]; show (-(1:ℝ) * π/2 + π) * _ = _; ring
  · rw [h4]; show (-(-1:ℝ) * π/2 + π) * _ = _; ring

/-- The completed curve with one chord. -/
theorem completed_one {a : Arrival} (h : a.turns = 0) : completed a = a.stem.join ((chord a 0).map (a.place a.chosen)) := by
  show ((List.range (a.turns+1)).map (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a)).foldl Curve.join a.stem = _
  rw [h]
  show a.stem.join (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a 0) = _
  unfold N62_7Fin.copy N62_7Fin.inSlit
  rw [ite_eq_right (by rw [h]; exact lt_irrefl _)]

theorem twin_refl {a : Arrival} (hz : a.z ∈ H) (hv : a.b.valid) (h : a.regularHit) : Twin 0 a a :=
  ⟨rfl, rfl, hz, rfl, (N63_7Fin.shift_nul _ _).symm, fun _ _ _ => by rw [Int.cast_zero, zero_mul, add_zero], hv, hv, h, h⟩

theorem chosen_of {a : Arrival} : (a.index = 0 → a.chosen = .right ∧ a.turns = 0) ∧ (a.index = 1 → a.chosen = .left ∧ a.turns = 0) ∧
    (a.index = 2 → a.chosen = .left ∧ a.turns = 1) := by
  unfold Arrival.chosen Arrival.turns
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩

/-- **The test at one sample.** -/
theorem test_of (hM : MatchStep) (hO : OnceStep) (hT : TwiceStep) (hA : ApartStep) {e : Side} {g : HField} {X : Curve}
    (hm : (con c5 e g).marked (ind e)) (C : Chords (con c5 e g)) (T : Twin 1 (con c5 e g) (low e g)) (C' : Chords (low e g))
    (hX : completed (con c5 e g) = X) :
    let a := con c5 e g
    let P := period (dual 5)
    a.jumpLaw ∧ completed a = X ∧ a.chosen = .left ∧
    (e = .right →
      a.c = P/4 ∧ a.index = 1 ∧ a.jumps = (P,P/2) ∧
      a.turns = 0 ∧ (∀ s, (a.singleWord s).legal) ∧
      singleCompletion a .left = X ∧ singleCompletion a .right ≠ X) ∧
    (e = .left →
      a.c = 3*P/4 ∧ a.index = 2 ∧ a.jumps = (3*P/2,0) ∧
      a.turns = 1 ∧ (inSlit a 0).start = pt 0 ∧ (inSlit a 0).finish = realPt (-a.width) ∧
      2 ≤ X.visits (realPt a.x) ∧ (a.singleWord .left).legal ∧
      (singleCompletion a .left).visits (realPt a.x) = 1 ∧ singleCompletion a .left ≠ X) := by
  intro a P
  obtain ⟨hP, hl, hc5, hr, hle⟩ := nums
  have hk : flowing (dual 5) := N56_9Fin.flowing_dual narrow5.1
  set b := low e g with hb
  have hi : a.index = ind e := (C.law.2.1 _ hm).symm
  have hi' : a.index = b.index + 1 := (C.law.2.1 _ (N63_7Fin.markStep 1 a b T _ C'.law.1)).symm
  have hleg : ∀ (j : ℕ), j ≤ a.turns → (a.word j).legal := fun j hj => N62_5Fin.legal_word C.slit (fun y _ => by
    show c5 + (e.θ + π) * chi (dual 5) ∈ Ioo (-lam (dual 5)) (lam (dual 5))
    rw [hc5, hl]
    cases e
    · rw [hle]; constructor <;> linarith
    · rw [hr]; constructor <;> linarith) hk (N64_3Fin.const_valid _) hj
  have hleg' : ∀ (j : ℕ), j ≤ b.turns → (b.word j).legal := fun j hj => N62_5Fin.legal_word C'.slit (fun y _ => by
    show c5 - period (dual 5) + (e.θ + π) * chi (dual 5) ∈ Ioo (-lam (dual 5)) (lam (dual 5))
    rw [hc5, hl]
    cases e
    · rw [hle]; constructor <;> linarith
    · rw [hr]; constructor <;> linarith) hk (N64_3Fin.const_valid _) hj
  have hjump : ∀ s, a.jump s = s.sign * (a.c - (s.select (lam (dual 5) - P) (-lam (dual 5)) + a.index * P)) := fun _ => rfl
  have hac : a.c = c5 + (e.θ + π) * chi (dual 5) := rfl
  cases e
  · -- two chords
    have hi2 : a.index = 2 := hi
    have hb1 : b.index = 1 := by omega
    obtain ⟨n1, n2⟩ := chosen_of.2.2 hi2
    obtain ⟨n3, n4⟩ := chosen_of.2.1 hb1
    obtain ⟨m1, m2⟩ := hM 1 a b .left T rfl rfl hi' hb1 C.slit
    have hl0 := hleg' 0 (Nat.zero_le _)
    obtain ⟨g1, g2⟩ := C'.good 0 (Nat.zero_le _) hl0
    obtain ⟨t1, t2, t3⟩ := hT a C.slit n2 fun j hj => (C.good j (by rw [n2]; exact hj) (hleg j (by rw [n2]; exact hj))).1
    have ho := hO b C'.slit n4 g1 g2
    rw [← T.x, ← m2 hl0] at ho
    have hc : a.c = 3 * P / 4 := by rw [hac, hc5, hle]; ring
    refine ⟨C.law, hX, n1, fun h => (Side.noConfusion h), fun _ => ⟨hc, hi2, ?_, n2, t1, t2, hX ▸ t3, m1 ▸ hl0, ho, fun h => ?_⟩⟩
    · unfold Arrival.jumps
      rw [hjump, hjump, hc, hi2, hl]
      refine Prod.ext ?_ ?_
      · show (-1:ℝ) * (3 * P / 4 - (5 * P / 4 - P + ((2:ℤ):ℝ) * P)) = 3 * P / 2
        push_cast; ring
      · show (1:ℝ) * (3 * P / 4 - (-(5 * P / 4) + ((2:ℤ):ℝ) * P)) = 0
        push_cast; ring
    · rw [h, ← hX] at ho
      rw [ho] at t3
      exact absurd t3 (by norm_num)
  · -- one chord
    have hi1 : a.index = 1 := hi
    have hb0 : b.index = 0 := by omega
    obtain ⟨n1, n2⟩ := chosen_of.2.1 hi1
    obtain ⟨n3, n4⟩ := chosen_of.1 hb0
    obtain ⟨m1, m2⟩ := hM 1 a b .right T rfl rfl hi' hb0 C.slit
    obtain ⟨l1, l2⟩ := hM 0 a a .left (twin_refl T.seed T.val T.hit) rfl rfl (by omega) hi1 C.slit
    have hl0 := hleg 0 (Nat.zero_le _)
    have hl0' := hleg' 0 (Nat.zero_le _)
    obtain ⟨g1, g2⟩ := C.good 0 (Nat.zero_le _) hl0
    obtain ⟨g3, g4⟩ := C'.good 0 (Nat.zero_le _) hl0'
    have hc : a.c = P / 4 := by rw [hac, hc5, hr]; ring
    refine ⟨C.law, hX, n1, fun _ => ⟨hc, hi1, ?_, n2, fun s => ?_, (l2 hl0).trans hX, fun h => ?_⟩, fun h => (Side.noConfusion h)⟩
    · unfold Arrival.jumps
      rw [hjump, hjump, hc, hi1, hl]
      refine Prod.ext ?_ ?_
      · show (-1:ℝ) * (P / 4 - (5 * P / 4 - P + ((1:ℤ):ℝ) * P)) = P
        push_cast; ring
      · show (1:ℝ) * (P / 4 - (-(5 * P / 4) + ((1:ℤ):ℝ) * P)) = P / 2
        push_cast; ring
    · cases s
      · rw [l1]; exact hl0
      · rw [m1]; exact hl0'
    · rw [m2 hl0', ← hX, completed_one n2, completed_one n4, n1, n3] at h
      have hpl : b.place .right = a.place .right := by unfold Arrival.place Arrival.entry; rw [T.stem, T.port]
      have hnl : nearLen b 0 = a.port .right - a.seam := by
        unfold nearLen N62_7Fin.nearEnd
        rw [ite_eq_right (by rw [n4]; exact lt_irrefl _), n3, T.port, T.seam]
        show -((1:ℝ) * _) = _
        ring
      rw [hpl, ← T.stem] at h
      rw [hnl] at g3
      rw [← T.width] at g4
      exact hA a _ _ _ C.slit g1 g3 g2 g4 h.symm

/-- **63.9 from the steps** and the first clause of 63.7. -/
theorem goal_of (hP : PosStep) (hC : ChordsStep) (hL : LowStep) (hM : MatchStep) (hO : OnceStep) (hT : TwiceStep) (hA : ApartStep)
    (h637 : ∀ᵐ h ∂Side.right.rootLaw 5, N63_7Fin.rootReturns 5 .right Complex.I h) : Goal := by
  intro e
  have hk0 : 0 < dual 5 := by unfold dual; norm_num
  have hlaw : (Side.right.rootLaw 5).map (fun h => shift h (-period (dual 5))) = (StepConstant c5).law := N64_3Fin.root_law hk0 .right _
  have hmeas : Measurable fun h : HField => shift h (-period (dual 5)) := N14_1.measurable_shift_c _
  have h1 : ∀ᵐ g ∂(StepConstant c5).law, (con c5 e g).marked (ind e) →
      Chords (con c5 e g) ∧ Twin 1 (con c5 e g) (low e g) ∧ Chords (low e g) := by
    have h2 := hC (c5 - period (dual 5)) e
    rw [← hL.1.2] at h2
    filter_upwards [hC c5 e, hL.2 e, ae_of_ae_map hL.1.1 h2] with g a1 a2 a3 hm
    have T := a2 hm.1
    exact ⟨a1 hm.1, T, a3 T.hit'⟩
  rw [← hlaw] at h1
  have h3 := ae_of_ae_map hmeas.aemeasurable h1
  rw [pos_iff_ne_zero]
  intro h0
  have h4 : ∀ᵐ h ∂Side.right.rootLaw 5, ¬ fiveRootTest e h := measure_eq_zero_iff_ae_notMem.1 h0
  have h5 : ∀ᵐ h ∂Side.right.rootLaw 5, ¬ (con c5 e (shift h (-period (dual 5)))).marked (ind e) := by
    filter_upwards [h3, h4, h637] with h a1 a2 a3 hm
    obtain ⟨b1, b2, b3⟩ := a1 hm
    exact a2 (test_of hM hO hT hA hm b1 b2 b3 (a3 e).2.2.2.2.2.2.2)
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : IsProbabilityMeasure (Side.right.rootLaw 5) :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (locallyIntegrableOn_const _)
  have h6 := N62_5Fin.pull_ae (p := fun g => ¬ (con c5 e g).marked (ind e)) hmeas.aemeasurable h5
  rw [hlaw] at h6
  exact (hP e).ne' (measure_eq_zero_iff_ae_notMem.2 h6)

end IGBlueprint.Lib.N63_9Fin
