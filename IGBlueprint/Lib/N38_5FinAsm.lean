import IGBlueprint.Lib.N38_5FinDefs

/-!
# Node 38.5 from its steps

`level_step`: from level `m` to level `m + 1`; a small domain has no visits at the scale `ε`, in a large one a cut point far
from both ends is taken to `-1`. `n38_5_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N19_1Rep (inChart_comp mirror_maps)
open IGBlueprint.Lib.N19_3Fin (Nice nice_cont nice_shift shift_cont shift_maps far_point nice_id inChart_id)
open IGBlueprint.Lib.N38_1Fin (Vis Many exists_shift shift_real good_small)

attribute [-instance] curveTopology

variable {K ε : ℝ} {m : ℕ} {g : SphereMap} {c : Curve}

local notation "cl" => closure (half : Set Sph)

theorem crit_trace (hK : narrow K) : ∀ᵐ c ∂critical K, c.trace ⊆ cl := (N17_3Fin.scaled_crit hK).trace

/-- The critical law is invariant under dilations and the reflection. -/
theorem crit_shift (hK : narrow K) (s : Side) {a : ℝ} (ha : 0 < a) : inChart (N19_3Fin.shift s a) (critical K) = critical K := by
  have hP := N17_3Fin.scaled_crit hK
  have hd := N16_1Fin.mob_dilation ha
  cases s
  · exact hP.dil a ha
  · have h := inChart_comp (f := mirror) hP.trace hd.cont.continuousOn hd.closed N3_2.continuous_mirror.continuousOn
    rw [hP.dil a ha] at h
    exact h.symm.trans (N17_3Fin.crit_mirror hK)

/-- **The refinement at an arbitrary cut point.** -/
theorem cut_at (hK : narrow K) (cut : ∀ g, Nice g → ε / 32 ≤ sdist (g (realPt (-1))) (g (pt 0)) →
      ε / 32 ≤ sdist (g (realPt (-1))) (g pole) →
        ∀ᵐ c ∂inChart g (critical K), Moves c (ε / 32) (m + 1) ∨ Two ε c)
    (hg : Nice g) {t : ℝ} (ht : t ≠ 0) (f1 : ε / 32 ≤ sdist (g (realPt t)) (g (pt 0)))
    (f2 : ε / 32 ≤ sdist (g (realPt t)) (g pole)) :
    ∀ᵐ c ∂inChart g (critical K), Moves c (ε / 32) (m + 1) ∨ Two ε c := by
  obtain ⟨s, a, ha, e1⟩ := exists_shift ht
  have e2 : N19_3Fin.shift s a (pt 0) = pt 0 := by rw [N17_1Fin.pt_zero_real, shift_real]; congr 1; ring
  have e3 : N19_3Fin.shift s a pole = pole := by cases s <;> rfl
  have h := cut _ (nice_shift s ha hg) (by
      show ε / 32 ≤ sdist (g (N19_3Fin.shift s a _)) (g (N19_3Fin.shift s a _)); rw [e1, e2]; exact f1) (by
      show ε / 32 ≤ sdist (g (N19_3Fin.shift s a _)) (g (N19_3Fin.shift s a _)); rw [e1, e3]; exact f2)
  rwa [← inChart_comp (crit_trace hK) (shift_cont s ha).continuousOn (shift_maps s ha) (nice_cont hg),
    crit_shift hK s ha] at h

theorem two_small {T : Set Sph} (hc : c.trace ⊆ T) (hT : sDiam T < ε) : Two ε c := fun z hz =>
  (good_small (B := univ) hc hT).edge z (mem_univ z) hz

/-- **One more level.** -/
theorem level_step (hK : narrow K) (hε : 0 < ε) (cut : ∀ g, Nice g → ε / 32 ≤ sdist (g (realPt (-1))) (g (pt 0)) →
      ε / 32 ≤ sdist (g (realPt (-1))) (g pole) →
        ∀ᵐ c ∂inChart g (critical K), Moves c (ε / 32) (m + 1) ∨ Two ε c) :
    Level K ε (m + 1) := by
  intro g hg
  have hgc := nice_cont hg
  have hgm : ∀ z, (g ∘ mirror) (mirror z) = g z := fun z => congrArg g (N1_1.mirror_mirror z)
  have small : ∀ U : Region, MapsTo g cl (closure U) → sDiam (closure U) < ε →
      ∀ᵐ c ∂inChart g (critical K), Moves c (ε / 32) (m + 1) ∨ Two ε c := fun U h1 h2 =>
    (N17_2Big.ae_trace_in hgc isClosed_closure h1 (crit_trace hK)).mono fun c hc => Or.inr (two_small hc h2)
  obtain ⟨U, x, y, hU, h | h⟩ := id hg
  · rcases lt_or_ge (sDiam (closure U)) ε with hs | hs
    · exact small U (fun z hz => N19_2.image_closure_subset h ⟨z, hz, rfl⟩) hs
    · obtain ⟨t, h0, f1, f2⟩ := far_point h hU hε hs
      exact cut_at hK cut hg h0 f1 f2
  · rcases lt_or_ge (sDiam (closure U)) ε with hs | hs
    · refine small U (fun z hz => ?_) hs
      rw [← hgm z]; exact N19_2.image_closure_subset h ⟨_, mirror_maps hz, rfl⟩
    · obtain ⟨t, h0, f1, f2⟩ := far_point h hU hε hs
      refine cut_at hK cut hg (t := -t) (neg_ne_zero.2 h0) ?_ ?_
      · rw [← N5_4.mirror_realPt]
        have e : g (pt 0) = (g ∘ mirror) (pt 0) := (congrArg g N5_4.mirror_pt_zero).symm
        rw [e]; exact f1
      · rw [← N5_4.mirror_realPt]; exact f2

/-- **Node 38.5 from its steps.** -/
theorem n38_5_of (h1 : FixedStep) (h2 : RimStep) (h3 : LawStep) (h4 : SideStep) (h5 : SepStep) (h6 : BackStep)
    (h7 : CutStep) (K : ℝ) (hK : narrow K) : ∀ᵐ c ∂critical K, ∀ z ∈ closure half, c.visits z ≤ 2 := by
  have hS : ∀ᵐ c ∂critical K, Sep c ∧ Sep' c := (h5 h3 h1 h2 K hK).and (h6 (h5 h3 h1 h2) K hK)
  have hall : ∀ ε > 0, ∀ m, Level K ε m := fun ε hε m => by
    induction m with
    | zero => exact fun g _ => Eventually.of_forall fun c => Or.inl (N17_2Moves.moves_zero _ _)
    | succ m ih => exact level_step hK hε (h7 h3 h4 K hK hS ε hε m ih)
  have h : ∀ᵐ c ∂critical K, ∀ n m : ℕ, Moves c (1 / ((n : ℝ) + 1) / 32) m ∨ Two (1 / ((n : ℝ) + 1)) c :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun m => by
      have h := hall (1 / ((n : ℝ) + 1)) (by positivity) m id nice_id
      rwa [inChart_id] at h
  filter_upwards [h, N38_4Fin.critical_facts hK] with c hc hf z _
  by_contra hlt
  have h8 : ((3 : ℕ) : ℕ∞) ≤ c.visits z := by
    have := (ENat.add_one_le_iff (ENat.natCast_ne_top 2)).2 (not_le.1 hlt)
    refine le_trans (le_of_eq ?_) this
    norm_num
  obtain ⟨δ, hδ, t, t1, t2, t3⟩ := N38_1Fin.many_of_visits (N38_4Fin.ne_ends hf) h8
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m, hm⟩ := N17_2Moves.exists_not_Moves c (show 0 < 1 / ((n : ℝ) + 1) / 32 by positivity)
  exact (hc n m).resolve_left hm z ⟨t, t1, t2, fun i hi => hn.le.trans (t3 i hi)⟩

end IGBlueprint.Lib.N38_5Fin
