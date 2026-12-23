import IGBlueprint.Lib.N60_2FinDefs
import IGBlueprint.Lib.N49_3FinHlf
import IGBlueprint.Lib.N74_1Cross

/-!
# Node 60.2: the full fusion is the first separation (`SepStep`)

`free_iff`: a circle point is free at the time `t` (untouched and on the boundary of the domain of `0`) for some angle exactly while the
trace does not separate `0` from `2`. The marks of the flow meet at the full fusion and not before; by `openStep` and `endStep` of 49.3
a circle point is free exactly before.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N60_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Free Run Marks2 norm_tip exists_cis mergeStep openStep endStep)
open IGBlueprint.Lib.N23_1Fin (AllGen)

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem far_of_free {W : Angle} (hA : AllGen W) {t : ℝ≥0} (hK : IsCompact (radialTip W '' Icc 0 t)) {a : ℝ} (h : Free W t a) :
    (2 : ℂ) ∈ connectedComponentIn (radialTip W '' Icc 0 t)ᶜ 0 := by
  set K := radialTip W '' Icc 0 t with hKdef
  have hKn : ∀ z ∈ K, ‖z‖ ≤ 1 := by rintro _ ⟨s, -, rfl⟩; exact norm_tip hA s
  have hdom : radialDomain W t = connectedComponentIn (D \ K) 0 := (hA.gen0 t).2.2.2.2.2
  have hpA : cis a ∈ Kᶜ := by rintro ⟨s, hs, e⟩; exact h.1 s hs.2 e
  obtain ⟨ρ, hρ, hρA⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hpA
  obtain ⟨a', ha'V, ha'⟩ := Metric.mem_closure_iff.1 h.2 ρ hρ
  rw [hdom] at ha'V
  have h3 : a' ∈ connectedComponentIn Kᶜ 0 := connectedComponentIn_mono _ (fun z hz => hz.2) ha'V
  have hpn : ‖cis a‖ = 1 := norm_cis a
  set b' : ℂ := ((1 + ρ/2 : ℝ) : ℂ) * cis a with hb'
  have hb'n : ‖b'‖ = 1 + ρ/2 := by rw [hb', norm_mul, hpn, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h4 : b' ∈ connectedComponentIn Kᶜ a' := by
    refine (convex_ball (cis a) ρ).isPreconnected.subset_connectedComponentIn (by rw [mem_ball, dist_comm]; exact ha') hρA ?_
    rw [mem_ball, dist_eq_norm, show b' - cis a = ((ρ/2 : ℝ) : ℂ) * cis a by rw [hb']; push_cast; ring, norm_mul, hpn, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have h5 : (2 : ℂ) ∈ connectedComponentIn Kᶜ b' := by
    refine (N74_1Cross.isPreconnected_compl_closedBall 0 zero_le_one).subset_connectedComponentIn ?_ ?_ (by simp)
    · intro h; rw [mem_closedBall_zero_iff, hb'n] at h; linarith
    · exact fun z hz h => hz (mem_closedBall_zero_iff.2 (hKn z h))
  rw [connectedComponentIn_eq h3, connectedComponentIn_eq h4]
  exact h5

theorem free_of_far {W : Angle} (hA : AllGen W) {t : ℝ≥0} (hK : IsCompact (radialTip W '' Icc 0 t))
    (h : (2 : ℂ) ∈ connectedComponentIn (radialTip W '' Icc 0 t)ᶜ 0) : ∃ a, Free W t a := by
  by_contra hcon
  push Not at hcon
  set K := radialTip W '' Icc 0 t with hKdef
  have hdom : radialDomain W t = connectedComponentIn (D \ K) 0 := (hA.gen0 t).2.2.2.2.2
  have h0K : (0 : ℂ) ∉ K := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  have h0 : (0 : ℂ) ∈ D \ K := ⟨mem_ball_self one_pos, h0K⟩
  have hO : IsOpen (D \ K) := isOpen_ball.sdiff hK.isClosed
  have hsub : connectedComponentIn Kᶜ 0 ⊆ radialDomain W t := by
    rw [hdom]
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hO.connectedComponentIn
      ⟨0, mem_connectedComponentIn h0K, mem_connectedComponentIn h0⟩ ?_
    rintro z ⟨hz, hzc⟩
    have hzK : z ∉ K := connectedComponentIn_subset _ _ hzc
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall
      (closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset) hz))
    rcases hz1.lt_or_eq with h1 | h1
    · have hzO : z ∈ D \ K := ⟨mem_ball_zero_iff.2 h1, hzK⟩
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ hO.connectedComponentIn (mem_connectedComponentIn hzO)
      rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hzO
    · obtain ⟨a, rfl⟩ := exists_cis h1
      exact (hcon a ⟨fun s hs e => hzK ⟨s, ⟨zero_le, hs⟩, e⟩, by rw [hdom]; exact hz⟩).elim
  have h2 := hsub h
  rw [hdom] at h2
  have h3 := mem_ball_zero_iff.1 (connectedComponentIn_subset _ _ h2).1
  norm_num at h3

theorem sepStep : SepStep := by
  intro a r hR
  obtain ⟨i, j, hi, hj, hM, hall⟩ := hR.marks
  have hA := hR.gen
  have hpi := Real.pi_pos
  have hK : ∀ t, IsCompact (radialTip r.W '' Icc 0 t) := fun t => isCompact_Icc.image hR.whole.tip_cont
  have gi : ∀ t, r.gap a i t = r.V i.val t - r.W t := fun t => by unfold Radial.gap; rw [hi, add_zero]
  have gj : ∀ t, r.gap a j t = r.V j.val t - r.W t := fun t => by unfold Radial.gap; rw [hj, add_zero]
  have h1 : ∀ t, r.allFused a t → r.V i.val t = r.V j.val t := by
    rintro t (h | h)
    · have a1 := h i; have a2 := h j; rw [gi] at a1; rw [gj] at a2; linarith
    · have a1 := h i; have a2 := h j; rw [gi] at a1; rw [gj] at a2; linarith
  have h2 : ∀ t, r.V i.val t = r.V j.val t → ∃ s ≤ t, r.allFused a s := fun t ht => by
    obtain ⟨s, hs, e1, e2⟩ := mergeStep _ _ _ hA.cont hM t ht
    refine ⟨s, hs, ?_⟩
    rcases e2 with e2 | e2
    · refine Or.inl fun k => le_antisymm ?_ ?_
      · refine (hall s k).2.trans ?_; rw [gj, ← e1, e2, sub_self]
      · refine le_trans ?_ (hall s k).1; rw [gi, e2, sub_self]
    · refine Or.inr fun k => le_antisymm ?_ ?_
      · refine (hall s k).2.trans ?_; rw [gj, ← e1, e2]; unfold fullTurn; linarith
      · refine le_trans ?_ (hall s k).1; rw [gi, e2]; unfold fullTurn; linarith
  have hcl : IsClosed {t | r.allFused a t} := by
    have k1 : IsClosed {t | ∀ k, r.gap a k t = 0} := by
      simp only [ofPred_forall]; exact isClosed_iInter fun k => isClosed_eq (hR.cont k) continuous_const
    have k2 : IsClosed {t | ∀ k, r.gap a k t = fullTurn} := by
      simp only [ofPred_forall]; exact isClosed_iInter fun k => isClosed_eq (hR.cont k) continuous_const
    exact k1.union k2
  have hne : {t | r.allFused a t}.Nonempty := by obtain ⟨t, ht⟩ := hR.fused; exact ⟨t, Or.inl ht⟩
  have hL : IsLeast {t | r.allFused a t} (r.firstFull a) := hcl.isLeast_csInf hne (OrderBot.bddBelow _)
  refine ⟨pos_iff_ne_zero.2 fun h => ?_, fun s hs => ?_, fun h => ?_⟩
  · have := h1 _ hL.1
    rw [h, hM.startP, hM.startQ] at this
    linarith
  · obtain ⟨α, hα⟩ := openStep _ _ _ hA hM s (lt_of_le_of_ne (hM.le s) fun he => by
      obtain ⟨v, hv, h⟩ := h2 s he
      exact absurd (hL.2 h) (not_le.2 (hv.trans_lt hs)))
    exact far_of_free hA (hK s) hα
  · obtain ⟨α, hα⟩ := free_of_far hA (hK _) h
    exact endStep _ _ _ hA hM _ (h1 _ hL.1) α hα

end IGBlueprint.Lib.N60_2Fin
