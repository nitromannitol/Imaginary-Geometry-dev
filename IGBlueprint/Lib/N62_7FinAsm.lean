import IGBlueprint.Lib.N62_7FinDefs
import IGBlueprint.Lib.SameRecord
import IGBlueprint.Lib.N36_2FinReaCnd
import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N15_6

/-!
# Node 62.7: the assembly

`goal_of`: 62.7, from 62.5 and the steps of `N62_7FinDefs.lean`. What 62.5 says under
almost every conditional law given the landing record goes back to the field in two ways: the facts on the slit are functions
of the record; the facts on a chord are a measurable event (`GoodStep`, `MeaStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib

theorem period_nonneg {k : ℝ} (hk : flowing k) : 0 ≤ period k := by
  rw [N43_3Fin.period_dual k hk.1]
  have h1 : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  exact mul_nonneg (by linarith [hk.2]) h1.le

theorem lam_pos {k : ℝ} (hk : flowing k) : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)

theorem avoid_le {k : ℝ} (hk : flowing k) (j : ℕ) : avoid k ≤ j*period k/lam k := by
  have h1 : 0 ≤ j*period k/lam k := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (period_nonneg hk)) (lam_pos hk).le
  have := hk.2
  unfold avoid; linarith

/-- The near bank of a slit has a positive length, and does not reach the far corner. -/
theorem nearEnd_mem {a : Arrival} (hs : Slit a.stem a.z a.x a.port a.seam) : nearEnd a ∈ Ioo (-a.width) 0 := by
  have h := hs.mid
  have e1 : a.port .left = a.corners.1 := rfl
  have e2 : a.port .right = a.corners.2 := rfl
  unfold nearEnd Arrival.width
  rw [e1, e2] at h
  rcases hc : a.chosen with _ | _
  · rw [e1]; simp only [Side.sign]; constructor <;> linarith [h.1, h.2]
  · rw [e2]; simp only [Side.sign]; constructor <;> linarith [h.1, h.2]

theorem nearLen_pos {a : Arrival} (hs : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) : 0 < nearLen a j := by
  obtain ⟨h1, h2⟩ := nearEnd_mem hs
  unfold nearLen
  split_ifs
  · exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · linarith

theorem seed_mem {u : ℂ} (hu : u ∈ H) : -u⁻¹ ∈ H := N7_1F.J_mem hu

/-- 62.7 from 62.5 and the steps. -/
theorem goal_of (hL : LiftStep) (hS : SlitStep) (hGe : GeomStep) (hB : BankStep) (hW : WordStep) (hC : ChordStep)
    (hM : MeaStep) (hGo : GoodStep) (hF : FacingStep) (h62 : Open62_5) : Goal62_7 := by
  intro K w u θ hK hw hu ht
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hz := seed_mem hu
  have hlaw := N56_9Fin.out_law K w
  have hlift := hL (dual K) (θ-π) (w.outerSteps K) (-u⁻¹) hk hb hz
  rw [← hlaw] at hlift
  have hlift := ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable hlift
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set A := outwardArrival K w u θ with hA
  set P := (w.field K).restrict {g | (A g).regularHit} with hP
  obtain ⟨⟨κ, hG, hc⟩, hrec⟩ := h62 K w u θ hK hw hu ht
  have hrm : AEMeasurable (Arrival.record ∘ A) P := hG.1
  have hc' := ae_of_ae_map hrm hc
  have hpr := ae_of_ae_map hrm hG.2.2.2.1
  -- the record is constant under the conditional law
  have hcon : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ ((Arrival.record ∘ A) g), (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g := by
    have hE : MeasurableSet {p : (Curve × ℤ × ℝ) × HField | hrm.mk _ p.2 = p.1} :=
      measurableSet_eq_fun (hrm.measurable_mk.comp measurable_snd) measurable_fst
    have h1 := ae_of_ae_map hrm (N5_2Fin.ae_kernel_of_ae hG hE (hrm.ae_eq_mk.mono fun x hx => hx.symm))
    have h2 := ae_of_ae_map hrm (N43_1Fin.given_all hG hrm.ae_eq_mk)
    filter_upwards [h1, h2] with g a b
    filter_upwards [a, b] with g' a' b' using b'.trans a'
  have hsame : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → SameRecord.sameSetting (A g') (A g) :=
    fun g g' h => ⟨rfl, rfl, rfl, h⟩
  -- the slit
  have hslit : ∀ᵐ g ∂P, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam ∧ (A g).atSeam (A g).seam := by
    filter_upwards [hc', hpr, hcon] with g h1 h2 h3
    have : (ae (κ ((Arrival.record ∘ A) g))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨g', ⟨h4, h5, -⟩, h6⟩ := (h1.and h3).exists
    have h7 := hsame g g' h6
    have h8 := hS (A g') hz h4.1.1 h4 h5
    have e1 := SameRecord.stem_eq h7
    have e2 : (A g').port = (A g).port := funext (SameRecord.port_eq h7)
    have e3 := SameRecord.seam_eq h7
    have e4 : (A g').x = (A g).x := by unfold Arrival.x; rw [e1]
    constructor
    · rw [e1, e2, e3, e4] at h8; exact h8
    · unfold Arrival.atSeam Arrival.bankArc at h5 ⊢
      rw [e1, e2, e3, SameRecord.corners_eq h7] at h5
      exact h5
  -- the chords
  have hchord : w.returnRange K → ∀ᵐ g ∂P, ∀ j, j ≤ (A g).turns →
      Good (nearLen (A g) j) (chord N43_3Fin.flip N47_2Fin.jointGraph (A g) j) := by
    intro hr
    rw [ae_all_iff]; intro j
    have hun : AEMeasurable (fun g => (A g).unzipped) P := measurable_snd.comp_aemeasurable (hrec hr).1.1
    obtain ⟨m1, m2⟩ := hM (dual K) (θ-π) (w.outerSteps K) (-u⁻¹) P (centeredOut (dual K)) inferInstance hk hb hrm hun
      (hslit.mono fun g h => h.1) j
    have hE : NullMeasurableSet {g | Good (nearLen (A g) j) (chord N43_3Fin.flip N47_2Fin.jointGraph (A g) j)} P :=
      (m1.prodMk m2).nullMeasurableSet_preimage hGo
    refine N36_2Fin.of_cond hG hE (C := fun g => j ≤ (A g).turns) ?_
    filter_upwards [hc', hpr, hcon, hslit] with g h1 h2 h3 h4 hj
    have : (ae (κ ((Arrival.record ∘ A) g))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨g', ⟨-, -, -, -, h5⟩, h6⟩ := (h1.and h3).exists
    have h7 := hsame g g' h6
    obtain ⟨h8, h9⟩ := h5 hr
    have hj' : j ≤ (A g').turns := by rw [SameRecord.turns_eq h7]; exact hj
    have hleg := (h8.1 j hj').1
    have hpath := h9 j hj'
    rw [SameRecord.word_eq h7 j] at hleg hpath
    obtain ⟨n1, -⟩ := hW (A g) hk hb h4.1 j hj
    have hgood := hC (dual K) ((A g).word j) (nearLen (A g) j) _ ⟨hk.1, hk.2.le⟩ hleg (nearLen_pos h4.1 j) (avoid_le hk j) n1
    rw [← N15_6.paired_fst hk.1 hleg.1, ← show _ = paired (dual K) ((A g).word j) from hpath.2] at hgood
    have h10 := ae_of_ae_map hpath.1 (ae_of_ae_map measurable_fst.aemeasurable hgood)
    filter_upwards [h10, h3] with g'' h11 h12
    have h13 := hsame g g'' h12
    show Good (nearLen (A g'') j) _
    have e : nearLen (A g'') j = nearLen (A g) j := by
      unfold nearLen nearEnd
      rw [SameRecord.turns_eq h13, SameRecord.width_eq h13, SameRecord.chosen_eq h13, SameRecord.seam_eq h13,
        SameRecord.port_eq h13]
    rw [e]; exact h11
  -- the statement
  have hfin : ∀ᵐ g ∂P, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam ∧ (A g).atSeam (A g).seam ∧
      (w.returnRange K → ∀ j, j ≤ (A g).turns →
        Good (nearLen (A g) j) (chord N43_3Fin.flip N47_2Fin.jointGraph (A g) j)) := by
    by_cases hr : w.returnRange K
    · filter_upwards [hslit, hchord hr] with g h1 h2 using ⟨h1.1, h1.2, fun _ => h2⟩
    · filter_upwards [hslit] with g h1 using ⟨h1.1, h1.2, fun h => absurd h hr⟩
  filter_upwards [ae_imp_of_ae_restrict hfin, hlift] with g h1 h2 a hreg
  obtain ⟨hs, hseam, hch⟩ := h1 hreg
  obtain ⟨-, -, hinj⟩ := hGe _ _ _ _ _ hs
  refine ⟨⟨hseam, fun s y hy => ?_⟩, ?_, fun hr j hj => ?_⟩
  · -- the collars
    have hO : IsOpen (uIoo (A g).seam ((A g).port s)) := isOpen_Ioo
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO y hy
    refine ⟨δ/2, by linarith, (hinj s.opp s).mono ?_⟩
    have hne : (A g).port s ≠ (A g).seam := by
      have := hs.mid
      cases s
      · exact this.1.ne
      · exact this.2.ne'
    rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
    refine ⟨image_closure_subset_closure_image (f := (OnePoint.some : ℂ → Sph)) OnePoint.continuous_coe ⟨v, hv2, rfl⟩, ?_⟩
    rintro ⟨t, ht, ht'⟩
    have e : (t : ℂ) = v := OnePoint.coe_injective ht'
    have ht1 : t ∈ uIoo (A g).seam ((A g).port s) := hδO (by
      rw [← e] at hv1
      have h3 := Metric.mem_closedBall.1 hv1
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at h3
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_le_of_lt h3 (by linarith))
    have hm := hs.mid
    rcases ht with ⟨ht2, ht3⟩ | ht2
    · cases s
      · rw [uIoo_of_gt hm.1] at ht1
        have : (A g).port Side.left.opp = (A g).port .right := rfl
        rw [this, uIcc_of_le hm.2.le] at ht2
        linarith [ht1.2, ht2.1]
      · rw [uIoo_of_lt hm.2] at ht1
        have : (A g).port Side.right.opp = (A g).port .left := rfl
        rw [this, uIcc_of_ge hm.1.le] at ht2
        linarith [ht1.1, ht2.2]
    · rw [mem_singleton_iff] at ht2
      subst ht2
      cases s
      · rw [uIoo_of_gt hm.1] at ht1; exact lt_irrefl _ ht1.1
      · rw [uIoo_of_lt hm.2] at ht1; exact lt_irrefl _ ht1.2
  · obtain ⟨T, hT⟩ := h2 (A g).x hreg.1.1 hreg.1.2.1 hreg.1.2.2
    exact hB _ _ _ _ _ T hs hT
  · rw [oldFacing_iff]
    exact hF (A g) j _ hs (hch hr j hj) (hW (A g) hk hb hs j hj).2

end IGBlueprint.Lib.N62_7Fin
