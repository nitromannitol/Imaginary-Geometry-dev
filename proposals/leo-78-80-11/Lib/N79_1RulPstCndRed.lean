import IGBlueprint.Lib.N79_1RulPstCndGod
import IGBlueprint.Lib.N79_1RulPstCndWme

/-!
# `CondStep`: the driving value and the characters for one held line

`Sit.drive`: the driving value is a Borel function of the stop. `Sit.char`: the characters of the field in the disk, given the stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst.Sit

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul LQGMetric N79_1RulPst
open IGBlueprint.Lib.N25_1Fin (egau)
open IGBlueprint.Lib.N29_8Fin (bR)
open IGBlueprint.Lib.N44_2Fin (Fm hk fm_tst data_congr)
open InteractingSLE.Coupling (ballsU ballsK)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {A : Curve} {D : Chamber} {a : ℂ → ℝ} {w : Word} {Lv : Set Curve}
  {E : ℕ → Set (Curve × Curve)} {M : ℕ → Fld I.window → Fld I.window} {W : Curve → ℝ} {κ : Measure (Fld I.window)} {S : Fld I.window → Curve}

variable (T : Sit p I second A D a w Lv E M W κ S) {G : Set Curve} {Y : Curve → HalfPath} (g : Good D Lv G Y)
  {L : Fld I.window → Curve} (hL : Measurable L) (hLe : L =ᵐ[κ] S)
include T g hLe

/-- The means in the disk, with the path which is read from the stop. -/
theorem facts : ∀ᵐ h ∂κ, L h ∈ G → ∃ X t, At D (L h) X t ∧ (Y (L h)).exterior 1 = X.exterior t ∧
    (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ (Y (L h)).exterior 1 →
      readDisk p I second D a (M 0 h) φ = Fm (Y (L h)) p.q w (bR p.q w) 1 (W (L h)) φ ∧
      greenCov (pre (place I D) (offTwo I A (L h))) φ φ = greenCov ((Y (L h)).exterior 1) φ φ) := by
  filter_upwards [hLe, T.harm, T.val] with h b2 b3 b4 b5
  obtain ⟨X, t, hX⟩ := g.has _ b5
  have h1 := g.same _ b5 X t hX
  have h2 := (data_congr h1).1
  refine ⟨X, t, hX, h2, fun φ hφ => ?_⟩
  have h3 : X.survives φ t := by show tsupport (φ : ℂ → ℝ) ⊆ X.exterior t; rw [← h2]; exact hφ
  have c1 := g.live b5
  rw [b2] at c1
  have c2 : At D (S h) X t := b2 ▸ hX
  obtain ⟨-, d2, -, -, d5⟩ := b4 c1 X t c2
  obtain ⟨-, -, k3, k4, -⟩ := T.one b3 c2 d2 d5
  rw [b2] at h1 h2 ⊢
  refine ⟨(k3 φ h3).trans ?_, (k4 φ h3).trans (by rw [h2])⟩
  unfold Fm; rw [N48_3Fin.force_congr h1]

include hL

/-- **The driving value is a Borel function of the stop.** -/
theorem drive (hq : 0 < p.q) (hw : w.ordered) : ∃ V : Curve → ℝ, Measurable V ∧ ∀ᵐ h ∂κ, L h ∈ G → V (L h) = W (L h) := by
  have := T.prob
  set Ek : ℕ → Set Curve := fun k => G ∩ {C | closedBall (hk k) 1 ⊆ (Y C).exterior 1} with hEk
  have hEm : ∀ k, MeasurableSet (Ek k) := fun k => N48_3Fin.surv_meas g.meas g.val g.eta (isCompact_closedBall _ _)
  have key : ∀ k, ∃ N : Curve → ℝ, Measurable N ∧ ∀ᵐ h ∂κ, L h ∈ Ek k → N (L h) = N29_4Fin.Nz (Y (L h)) p.q w (bR p.q w) 1 (W (L h)) 0 (hk k) := fun k => by
    by_cases hc : closedBall (hk k) 1 ⊆ (hWin : Set ℂ)
    · set φ := N29_4Fin.tst (hk k) hc with hφ
      have m1 : AEMeasurable (fun h => readDisk p I second D a (M 0 h) φ) κ := by
        simp_rw [T.read]
        exact ((measurable_distOn_apply _).comp_aemeasurable T.mean).add_const _
      have m2 : AEMeasurable ((L ⁻¹' Ek k).indicator fun h => readDisk p I second D a (M 0 h) φ) κ := m1.indicator (hL (hEm k))
      obtain ⟨N, n1, -, n2⟩ := AeFactor.ae_factor (P := κ) hL m2.measurable_mk (ψ := (Ek k).indicator fun C => Fm (Y C) p.q w (bR p.q w) 1 (W C) φ) (by
        filter_upwards [m2.ae_eq_mk, T.facts g hLe] with h a1 a2
        rw [← a1]
        by_cases hx : L h ∈ Ek k
        · obtain ⟨X, t, -, -, a3⟩ := a2 hx.1
          rw [indicator_of_mem (show h ∈ L ⁻¹' Ek k from hx), indicator_of_mem hx]
          exact (a3 φ (N29_4Fin.tst_survives hc hx.2)).1
        · rw [indicator_of_notMem (show h ∉ L ⁻¹' Ek k from hx), indicator_of_notMem hx])
      refine ⟨fun C => N C / N29_4Fin.mass, n1.div_const _, ?_⟩
      filter_upwards [m2.ae_eq_mk, n2, T.facts g hLe] with h a1 a2 a3 hx
      obtain ⟨X, t, -, -, a4⟩ := a3 hx.1
      rw [indicator_of_mem (show h ∈ L ⁻¹' Ek k from hx), a2, (a4 φ (N29_4Fin.tst_survives hc hx.2)).1, fm_tst (g.val _ hx.1) hc hx.2] at a1
      show N (L h) / _ = _
      rw [← a1, mul_div_cancel_right₀ _ N29_4Fin.mass_pos.ne']
    · exact ⟨0, measurable_const, .of_forall fun h hx => absurd (hx.2.trans (N29_4Fin.ext_sub (g.val _ hx.1) 1)) hc⟩
  choose N n1 n2 using key
  obtain ⟨G', k1, k2, k3⟩ := exists_full (κ := κ) hL (P := fun C => ∀ k, C ∈ Ek k → N k C = N29_4Fin.Nz (Y C) p.q w (bR p.q w) 1 (W C) 0 (hk k))
    (ae_all_iff.2 n2)
  have h1 := solve_ord (k1.inter g.meas) (fun C hC => g.val C hC.2) g.eta hw hq n1 (W := W) fun C hC k hs => k2 C hC.1 k ⟨hC.2, hs⟩
  refine ⟨(G' ∩ G).indicator W, h1, ?_⟩
  filter_upwards [k3] with h b1 b2
  exact indicator_of_mem (s := G' ∩ G) ⟨b1, b2⟩ W

/-- **The characters of the field in the disk, given the stop.** -/
theorem char (φ : HTest) : ∀ᵐ h ∂κ, L h ∈ G → tsupport (φ : ℂ → ℝ) ⊆ (Y (L h)).exterior 1 →
    condExp (readSigma κ L) κ (fun h => cis (readDisk p I second D a h φ)) h =
      charGaussian (Fm (Y (L h)) p.q w (bR p.q w) 1 (W (L h)) φ) (greenCov ((Y (L h)).exterior 1) φ φ) := by
  have := T.prob
  have e0 : ∀ B : Set ℂ, greenCov B (φ + 0 : HTest) (φ + 0 : HTest) - greenCov B (0 : HTest) (0 : HTest) = greenCov B φ φ := fun B => by
    have : greenCov B (0 : HTest) (0 : HTest) = 0 := by
      unfold greenCov QuantumZipper.zeroGFFTestCov QuantumZipper.dualCov
      simp [QuantumZipper.testMeasPos, QuantumZipper.testMeasNeg]
    rw [this, sub_zero, add_zero]
  set R : Fld I.window → ℂ := fun h => cis (readDisk p I second D a (M 0 h) φ) *
      egau (greenCov (pre (place I D) (offTwo I A (L h))) (φ + 0 : HTest) (φ + 0 : HTest) - greenCov (pre (place I D) (offTwo I A (L h))) (0 : HTest) (0 : HTest)) *
        cis (readDisk p I second D a h 0) with hRd
  have hR1 : ∀ h, R h = cis (∫ z, Rdg.add p I second D a z * (φ + 0 : HTest) z) *
      rhs (offTwo I A (L h)) (M 0 h) h (up T.conf I.window φ) (up T.conf I.window 0) := fun h => by
    have h1 := (T.read_char h (M 0 h) (offTwo I A (L h)) φ 0).2
    rw [ev2_up T.conf T.box_le (adm_two T.mark A (L h)) (T.clo (L h))] at h1
    exact h1
  have hRi : Integrable R κ := by
    refine ((Integrable.of_bound (rhs_aem T.mark hL A T.mean (up T.conf I.window φ) (up T.conf I.window 0)) (top2 I (up T.conf I.window 0))
      (.of_forall fun h => norm_rhs T.mark (offTwo_le _ _) _ h _ _)).const_mul (cis (∫ z, Rdg.add p I second D a z * (φ + 0 : HTest) z))).congr
      (.of_forall fun h => (hR1 h).symm)
  have hfi : Integrable (fun h => cis (readDisk p I second D a h φ)) κ := by
    refine ((cis_int (up T.conf I.window φ) κ).const_mul (cis (∫ z, Rdg.add p I second D a z * φ z))).congr (.of_forall fun h => ?_)
    show _ = cis (readDisk p I second D a h φ)
    rw [T.read, cis_add']; ring
  have hF : ∀ F : Finset (ℚ × ℚ × ℚ), tsupport (φ : ℂ → ℝ) ⊆ ballsU F → ballsK F ⊆ H → ∀ᵐ h ∂κ, L h ∈ G ∩ {C | ballsK F ⊆ (Y C).exterior 1} →
      condExp (readSigma κ L) κ (fun h => cis (readDisk p I second D a h φ)) h =
        charGaussian (Fm (Y (L h)) p.q w (bR p.q w) 1 (W (L h)) φ) (greenCov ((Y (L h)).exterior 1) φ φ) := fun F f1 f2 => by
    have f3 := InteractingSLE.Coupling.ballsU_subset_ballsK F
    refine cond_read (r := fun C => charGaussian (Fm (Y C) p.q w (bR p.q w) 1 (W C) φ) (greenCov ((Y C).exterior 1) φ φ)) hL
      (N48_3Fin.surv_meas g.meas g.val g.eta (InteractingSLE.Coupling.isCompact_ballsK F)) hfi hRi ?_ fun G' h1 h2 => ?_
    · filter_upwards [T.facts g hLe] with h a1 a2
      obtain ⟨X, t, -, -, a3⟩ := a1 a2.1
      obtain ⟨a4, a5⟩ := a3 φ (f1.trans (f3.trans a2.2))
      show cis _ * egau _ * cis _ = _
      rw [e0, a4, a5, map_zero, cis_zero, mul_one]
      unfold charGaussian cis egau
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    · have h3 := T.disk_id hL hLe h1 (O := ballsU F) (isOpen_biUnion fun _ _ => isOpen_ball) (f3.trans f2) (by
        filter_upwards [T.facts g hLe] with h a1 a2
        obtain ⟨X, t, a3, a4, -⟩ := a1 (h2 a2).1
        exact ⟨g.live (h2 a2).1, X, t, a3, a4 ▸ f3.trans (h2 a2).2⟩) f1 0
      rw [add_zero] at h3
      simpa only [hRd, add_zero] using h3
  have hF' := ae_all_iff.2 fun F : Finset (ℚ × ℚ × ℚ) => eventually_all.2 fun f1 => eventually_all.2 fun f2 => hF F f1 f2
  filter_upwards [hF'] with h b1 b2 b3
  obtain ⟨F, h1, h2⟩ := InteractingSLE.Coupling.exists_rationalBalls φ.hasCompactSupport.isCompact (N29_8Fin.ext_open (g.val _ b2) 1) b3
  exact b1 F h1 (h2.trans (N29_4Fin.ext_sub (g.val _ b2) 1)) ⟨b2, h2⟩

end IGBlueprint.Lib.N79_1RulPst.Sit
