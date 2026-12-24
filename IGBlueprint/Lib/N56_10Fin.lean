import IGBlueprint.Lib.Stm53_4
import IGBlueprint.Lib.Stm56_10
import IGBlueprint.Lib.Stm56_4
import IGBlueprint.Lib.N56_10FinDefs
import IGBlueprint.Lib.N56_4Fin
import IGBlueprint.Lib.N56_6Fin
import IGBlueprint.Lib.N56_7Fin
import IGBlueprint.Lib.N38_3Fin

/-!
# Node 56.10: two random circle maxima

`n56_10_of`: the frozen statement from one clause of 53.4 (the low strip is the inward graph), which enters only through 56.4 at
`K = 5`, `ρ = -4/3`, `μ = 0`, for the maximum three. `partOne`: all the rest, without inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_10Fin

open IGBlueprint IGBlueprint.Lib

theorem lam_dual {K : ℝ} (hK : 0 < K) : lam (dual K) = lam K*K/4 := by
  have hs := Real.sqrt_pos.2 hK
  have h4 : Real.sqrt (16 / K) = 4 / Real.sqrt K := by
    rw [Real.sqrt_div (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  show π / Real.sqrt (16 / K) = π / Real.sqrt K * K / 4
  rw [h4]
  field_simp
  rw [Real.sq_sqrt hK.le]

theorem numStep : NumStep := by
  have h3 : 0 < lam 3 := N56_6Fin.lam_pos ⟨by norm_num, by norm_num⟩
  have h5 : 0 < lam 5 := N55_1Fin.lam_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ⟨?_, by linarith⟩, ?_⟩
  · have e : 2*lp 3/(lam 3/2) = ((3:ℕ):ℝ) := by
      unfold lp
      rw [lam_dual (by norm_num)]
      field_simp
      norm_num
    unfold sourceMax
    rw [e, Nat.ceil_natCast]
  · unfold bankJ
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  · unfold intrinsicMax
    norm_num
  · rw [N55_1Fin.period_dual (by norm_num)]
    nlinarith
  · field_simp
    norm_num

/-- 56.6 at the first example. -/
theorem ord : ordinaryCircle 3 (-3/2) 0 3 := by
  have h := (N56_6Fin.n56_6 3 (-3/2) 0 ⟨by norm_num, by norm_num⟩ (by norm_num)).2.2
  have e : (-3/2+2)*lam 3 = lam 3/2 := by ring
  rwa [e, numStep.1, neg_zero] at h

theorem ordStep : OrdStep := fun w v hv => (ord w v hv).1

/-- A positive event and an almost sure one. -/
theorem pos_and {P : Measure Radial} {A B : Set Radial} (hA : 0 < P A) (hB : ∀ᵐ a ∂P, a ∈ B) (C : Set Radial)
    (h : ∀ a ∈ A, a ∈ B → a ∈ C) : 0 < P C :=
  hA.trans_le (measure_mono_ae (hB.mono fun a hb ha => h a ha hb))

/-- 38.3: at variance five the path visits a point of the original circle. -/
theorem visit_five {w v : ℝ} (hv : sidedStart v) : ∀ᵐ a ∂OneRadial 5 (-4/3) 0 w v, ∃ z ∈ a.original, 1 ≤ a.path.visits (pt z) := by
  have hI : v ∈ Icc (0:ℝ) (2 * π) := by
    rcases hv with rfl | rfl
    · exact ⟨by unfold fullTurn; positivity, le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  filter_upwards [N56_4Fin.mirStep 5 (-4/3) 0 w v ⟨by norm_num, by norm_num⟩ (by unfold crit; norm_num) (by norm_num) hv,
    N23_1Fin.ae_allGen (w := w) (μ := 0) (q := 5) (ρ := -4/3) (by norm_num) (by norm_num) hI,
    (n20_1 5 (-4/3) 0 (by norm_num) (by norm_num)).1 w v hI] with a h1 h2 h3
  have hne : (a.firstCircle false).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.1 hn, dimH_empty] at h1
    exact (ENNReal.ofReal_pos.2 (by norm_num : (0:ℝ) < 2-8/5)).ne h1.2
  obtain ⟨z, hz, hz1, t, ht, -⟩ := hne
  refine ⟨z, ⟨hz, hz1⟩, ?_⟩
  exact_mod_cast (N38_6Fin.le_visits_disk h2 h3.1 (N56_4Fin.circle_ne hz) 1).2 ⟨fun _ => t, fun i j hij => absurd hij (by omega), fun _ => ht⟩

theorem lowStep : LowStep := fun w v hv => by
  refine ⟨pos_and (N56_7Fin.n56_7 3 (-3/2) 0 w v hv (Or.inl ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩))
    (B := {a | (a.originalLevel 1).Nonempty}) ((ord w v hv).2.2.mono fun a h => h.1 (by norm_num)) _ fun a ha hb => ⟨ha, Or.inr hb⟩,
    pos_and (N56_7Fin.n56_7 5 (-4/3) 0 w v hv (Or.inr ⟨⟨by norm_num, by norm_num⟩, by unfold crit; norm_num⟩))
      (B := {a | ∃ z ∈ a.original, 1 ≤ a.path.visits (pt z)}) (visit_five hv) _ ?_⟩
  rintro a ha ⟨z, hz, h1⟩
  exact ⟨ha, Or.inr ⟨z, hz, le_antisymm (ha z hz) (by exact_mod_cast h1)⟩⟩

theorem ctrStep : CtrStep := fun h w v hv => by
  have h1 := h w v hv
  rw [numStep.2.1] at h1
  exact ⟨h1.1.mono fun a ha => ha.2.2.2.1, pos_and (h1.2 3 (by norm_num) (by norm_num)) (h1.1.mono fun a ha => ha.2.2.2.1) _
    fun a ha hb => ⟨hb, Or.inr ha⟩⟩

/-- **All of the node except the essential maximum three**, without inputs. -/
theorem partOne (w v : ℝ) (hv : sidedStart v) :
    sourceMax 3 (lam 3/2) = 3 ∧ twoPeaks 3 (-3/2) w v 2 ∧ bankJ 5 (-4/3) = 4 ∧ intrinsicMax 5 = 2 ∧
    0 < OneRadial 5 (-4/3) 0 w v {a | a.circlePeak 1} :=
  ⟨numStep.1, ⟨ordStep w v hv, (lowStep w v hv).1⟩, numStep.2.1, numStep.2.2.1, (lowStep w v hv).2⟩

/-- The node from one instance of 56.4. -/
theorem n56_10_of_low (h : lowCircle 5 (-4/3) 0) : IGBlueprint.Lib.Stm.n56_10 :=
  frozen (n56_10_of_steps numStep lowStep ordStep ctrStep h)

/-- The node from the text of 56.4. -/
theorem n56_10_of_56_4 (h : IGBlueprint.Lib.Stm.n56_4) : IGBlueprint.Lib.Stm.n56_10 := by
  have h1 := h 5 ((2/3)*lam 5) 0 ⟨by norm_num, by norm_num⟩ numStep.2.2.2.1
  rw [numStep.2.2.2.2] at h1
  exact n56_10_of_low h1

/-- **Node 56.10**, from the second clause of 53.4. -/
theorem n56_10_of (h : ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → inwardGraph K p (lowStrip K p)) : IGBlueprint.Lib.Stm.n56_10 :=
  n56_10_of_56_4 (N56_4Fin.n56_4_of h)

/-- **Node 56.10**, from the text of 53.4. -/
theorem n56_10_of_53_4 (h : IGBlueprint.Lib.Stm.n53_4) : IGBlueprint.Lib.Stm.n56_10 :=
  n56_10_of_56_4 (N56_4Fin.n56_4_of_53_4 h)

end IGBlueprint.Lib.N56_10Fin
