import IGBlueprint.Lib.N79_1RulPstCndLaw
import IGBlueprint.Lib.N79_1RulPstLoc
import IGBlueprint.Lib.N79_1RulPstIns

/-!
# `CondStep`

For almost every held line, all disks and all stops, the facts `Sit` hold; `Sit.law_at` is then `StopLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulMov IGBlueprint.Lib.N79_1Rul.Law LQGMetric
open IGBlueprint.Lib.N79_1RulWst (runTo)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- A generating set algebra as a sequence, with the whole space first. -/
theorem exists_events : ∃ E : ℕ → Set (Curve × Curve), (∀ k, MeasurableSet (E k)) ∧ IsSetAlgebra (range E) ∧
    (inferInstance : MeasurableSpace (Curve × Curve)) = MeasurableSpace.generateFrom (range E) ∧ E 0 = univ := by
  obtain ⟨𝒜, h1, h2, h3⟩ := exists_alg (Curve × Curve)
  have hu : univ ∈ 𝒜 := h2.univ_mem
  obtain ⟨e, he⟩ := h1.exists_eq_range ⟨_, hu⟩
  have hr : range (fun k : ℕ => Nat.casesOn k univ e : ℕ → Set (Curve × Curve)) = 𝒜 := by
    ext s
    constructor
    · rintro ⟨_ | k, rfl⟩
      · exact hu
      · rw [he]; exact ⟨k, rfl⟩
    · intro hs
      rw [he] at hs
      obtain ⟨k, rfl⟩ := hs
      exact ⟨k + 1, rfl⟩
  refine ⟨_, fun k => ?_, by rw [hr]; exact h2, by rw [hr]; exact h3, rfl⟩
  have h4 : (Nat.casesOn k univ e : Set (Curve × Curve)) ∈ 𝒜 := by rw [← hr]; exact ⟨k, rfl⟩
  rw [h3]; exact MeasurableSpace.measurableSet_generateFrom h4

/-- **`CondStep`.** -/
theorem condStep : CondStep := by
  intro hMov hPL hVal p hp hL I hI hs hm second K hK
  have hprob : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hac : onHeld p I second ≪ I.gaussian p := Measure.restrict_le_self.absolutelyContinuous
  have hlin := hL I hI hs
  have hℓ : AEMeasurable (line p I second) (I.gaussian p) := aemeasurable_line hlin
  have hS : ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → AEMeasurable (stopAt p I second n i) (I.gaussian p) := fun n i hn =>
    (N37_3.measurable_through (isClosed_ball i)).comp_aemeasurable (hMov p hp hL I hI hs hm second n hn)
  obtain ⟨E, hE, ha, hgen, h0⟩ := exists_events
  choose! M hM using fun (n i k : ℕ) (hn : 1 / ((n : ℝ) + 1) < I.modulus) => hPL p hp hL I hI hs hm second n i hn (E k) (hE k)
  choose! m m1 m2 using fun (n i : ℕ) (hn : 1 / ((n : ℝ) + 1) < I.modulus) => (hM n i 0 hn).2.1
  have hall : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {q : ℕ → ℕ → α → Prop}, (∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∀ᵐ x ∂μ, q n i x) →
      ∀ᵐ x ∂μ, ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → q n i x := fun h =>
    ae_all_iff.2 fun n => ae_all_iff.2 fun i => eventually_all.2 fun hn => h n i hn
  have r1 := hall fun n i hn => hVal p hp hL I hI hs hm second n i hn E (M n i) hE (fun k => hM n i k hn) K hK
  have r2 := hall fun n i hn => ae_all_iff.2 fun j => ae_all_iff.2 fun j' =>
    pair_one hI hℓ (hS n i hn) hK hE ha hgen (fun k => hM n i k hn) (tfam I.window j) (tfam I.window j')
  have hland : ∀ᵐ h ∂onHeld p I second, line p I second h ∈ Law.lands I second :=
    ae_restrict_mem₀ (hℓ.nullMeasurable (Loc.measurableSet_lands hI second))
  have s1 := hall fun n i hn => hac.ae_le (m2 n i hn)
  have s2 := hall fun n i hn => N79_1RulPstVal.insideTwo p hp hL I hI hs hm second n i hn
  have s3 := hall fun n (_ : ℕ) hn => hac.ae_le (runs_ae hp hL hI hs second hn)
  have s4 := hall fun n i hn => ae_all_iff.2 fun k => hac.ae_le (hM n i k hn).2.2.2.1
  have r3 := push (T := fun A => ∀ᵐ h ∂K A, line p I second h = A ∧ A ∈ Law.lands I second ∧ Neat I A second ∧
      ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → M n i 0 h = m n i h ∧ Reach p I second n h (mover p I second n h) ∧
        (∀ D, D ∈ complete I A second ∨ IsLast I A second D → stopAt p I second n i h ∈ Live I D n i →
          ∀ (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η → onward D (stopAt p I second n i h) = (runTo X t).map D.chart →
            0 < t ∧ ∀ z ∈ X.exterior t, place I D z ∈ points (offTwo I A (stopAt p I second n i h))) ∧
        ∀ k, (A, stopAt p I second n i h) ∈ E k → HarmonicDist (M n i k h) (points (offTwo I A (stopAt p I second n i h)))) hK.1
    (N8_1Fin.given_ae hK (p := fun z => line p I second z.2 = z.1 ∧ z.1 ∈ Law.lands I second ∧ Neat I z.1 second ∧
      ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → M n i 0 z.2 = m n i z.2 ∧ Reach p I second n z.2 (mover p I second n z.2) ∧
        (∀ D, D ∈ complete I z.1 second ∨ IsLast I z.1 second D → stopAt p I second n i z.2 ∈ Live I D n i →
          ∀ (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η → onward D (stopAt p I second n i z.2) = (runTo X t).map D.chart →
            0 < t ∧ ∀ y ∈ X.exterior t, place I D y ∈ points (offTwo I z.1 (stopAt p I second n i z.2))) ∧
        ∀ k, (z.1, stopAt p I second n i z.2) ∈ E k → HarmonicDist (M n i k z.2) (points (offTwo I z.1 (stopAt p I second n i z.2)))) (by
      filter_upwards [hland, N79_1.neatStep p hp hL I hI hs hm second, s1, s2, s3, s4] with h b1 b2 b3 b4 b5 b6
      refine ⟨rfl, b1, b2, fun n i hn => ⟨b3 n i hn, (b5 n i hn).1, fun D hD hC X t c1 c2 c3 => ?_, fun k hk => ?_⟩⟩
      · obtain ⟨d1, -, d2⟩ := b4 n i hn (b5 n i hn).1 D hD hC X t c1 c2 c3
        exact ⟨d1, d2⟩
      · have h1 : seenTwo I second (E k) (line p I second h) (stopAt p I second n i h) = offTwo I (line p I second h) (stopAt p I second n i h) :=
          ite_eq_left ⟨hk, b1⟩
        have h2 := b6 n i hn k
        rw [h1] at h2; exact h2))
  filter_upwards [r1, r2, r3, hK.2.2.2.1] with A q1 q2 q3 q4 D hD a w g1 g2 g3 n hn X c hX hT L hLm hLe i τ hτ
  have hne : ∃ h, Neat I A second := (q3.mono fun h b => b.2.2.1).exists
  obtain ⟨-, hneat⟩ := hne
  have hdisk : D ∈ I.disks A second := hD.elim (fun h => h.1) fun h => h.1
  obtain ⟨W, hW⟩ := q1 n i hn D hD a w g1 g2 g3
  have T : Sit p I second A D a w (Live I D n i) E (M n i) W (K A) (stopAt p I second n i) :=
    { prob := q4
      mark := hI
      disk := hdisk
      lift := g1
      inj := (hneat.1 D hdisk).1
      comp := (hneat.1 D hdisk).2
      whole := h0
      mean := ⟨m n i, m1 n i hn, q3.mono fun h b => (b.2.2.2 n i hn).1⟩
      pair := fun j j' => q2 n i hn j j'
      harm := q3.mono fun h b => (b.2.2.2 n i hn).2.2.2
      val := by
        filter_upwards [q3, hW] with h b1 b2 b3 Y t hY
        obtain ⟨c1, c2⟩ := (b1.2.2.2 n i hn).2.2.1 D hD b3 Y t hY.1 hY.2.1 hY.2.2
        obtain ⟨c3, c4, c5⟩ := b2 b3 Y t hY.1 hY.2.1 hY.2.2
        exact ⟨c1, c2, c3, c4, c5⟩ }
  exact T.law_at hp.1.1 g2.1.1 (measurableSet_live I D n i) (L := fun h => (L h).through (ball i)) ((N37_3.measurable_through (isClosed_ball i)).comp hLm)
    (hLe.mono fun h hh => by show (L h).through _ = (mover p I second n h).through _; rw [hh]) hX (hτ.mono fun h h1 h2 => (h1 h2).2)

end IGBlueprint.Lib.N79_1RulPst
