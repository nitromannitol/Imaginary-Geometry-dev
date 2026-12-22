import IGBlueprint.Lib.N7_4FinBJ
import IGBlueprint.Lib.N7_4FinEKA
import IGBlueprint.Lib.N7_4FinPCB
import IGBlueprint.Lib.N7_4FinY2

/-!
# Node 7.4: the states after two cuts, in both orders

`stA`: the state after the first line and then the second one have run to the exit of a ball. `stB`: the same with
the second line first. `meet_seg`: the two pieces meet only at the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj aff_realPt)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_3Fin (farSet)

variable {k : ℝ} {s : Side} {w : Word} {σ α σ' α' : Curve} {w' : Word} {e' : ℝ} {f : SphereMap} {C : ℝ}

/-- The state sees the pieces through their traces and their ends. -/
theorem At.congr (h : At k s w σ α w' e' f C) (h1 : σ'.trace = σ.trace) (h2 : σ'.finish = σ.finish)
    (h3 : α'.trace = α.trace) (h4 : α'.finish = α.finish) : At k s w σ' α' w' e' f C := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := h
  constructor <;> (try simp only [h1, h2, h3, h4]) <;> assumption

theorem mem_const0 {p : Sph} : p ∈ (Curve.const (pt 0)).trace ↔ p = pt 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩; exact N42_1Fin.const_run _ u hu
  · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, N42_1Fin.const_run _ 0 ⟨le_rfl, zero_le_one⟩⟩

/-- **The first piece of the first line.** -/
theorem At.first (hk : 0 < k) (h : At k s w (Curve.const (pt 0)) α w' e' f C) {a : Stage} {T : ℝ≥0}
    (ha : Slt s w' a T) (ht : (a.segment T).finish ∈ half) {ε : ℝ} (hε : ∀ r ≤ T, |a.W r| ≤ ε) :
    At k s w ((a.segment T).map f) α (mW k w' a T) (mE s e' a T) (f ∘ a.zipChart T)
      (C + (24 * ε + 8 * √T)) := by
  have hG := ha.geo
  obtain ⟨m1, -, m3⟩ := N7_3Fin.map_facts hG.sub h.pre.cont
  have h0 : f (pt 0) = pt 0 := h.tipM.1.trans (N42_1Fin.finish_const _)
  have hj : (Curve.const (pt 0)).finish = ((a.segment T).map f).start := by
    rw [m1, hG.start, N42_1Fin.finish_const, h0]
  refine (h.cut hk ha ht hε).congr ?_ ?_ rfl rfl
  · rw [N7_3Fin.trace_join hj]
    refine (union_eq_self_of_subset_left ?_).symm
    intro p hp
    rw [mem_const0.1 hp, m3]
    exact ⟨pt 0, by rw [← hG.start]; exact N7_3Fin.start_mem _, h0⟩
  · rw [N42_1Fin.finish_join hj]

/-- The driver is bounded up to the cut. -/
theorem exists_eps {a : Stage} (hW : Continuous a.W) (T : ℝ≥0) : ∃ ε : ℝ, ∀ r ≤ T, |a.W r| ≤ ε := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le⟩
    (hW.abs.continuousOn)
  exact ⟨_, fun r hr => hx ⟨zero_le, hr⟩⟩

/-! ### The two exchanges -/

/-- The word of the second line, exchanged again. -/
theorem oword_twice (hk : 0 < k) (hcan : N7_4Fin.can k w = w) : oword k s.opp (oword k s w 0) 0 = w := by
  rw [oword_eq]
  refine (wdOf_congr (stp_up _) (stp_heights k w) ?_ k 0).trans ((can_eq k w).symm.trans hcan)
  refine ((oword_heights hk s w 0).add _).trans ?_
  refine ⟨∅, finite_empty, fun y _ => ?_⟩
  beta_reduce
  rw [hh_opp, add_zero]; ring

theorem yW_eq (hk : 0 < k) {b : Stage} {T : ℝ≥0} {e : ℝ} (hb : (b.reword (oword k s w e) T).ordered) :
    oword k s.opp (mW k (oword k s w e) b T) (mE s.opp (-e) b T) = yW k s w e b T := by
  rw [oword_eq]
  unfold mW yW
  rw [(can_facts hk hb).2.2.1, hh_opp]
  congr 1
  unfold yE mE
  rw [neg_neg]

theorem yE_eq' {b : Stage} {T : ℝ≥0} {e : ℝ} : -mE s.opp (-e) b T = yE s e b T := rfl

/-- **The state read again in the first order.** -/
theorem At.back (hk : 0 < k) (hcan : N7_4Fin.can k w = w) {w₁ : Word} {e₁ : ℝ} {b : Stage} {T : ℝ≥0} {g : SphereMap}
    (hb : (b.reword (oword k s w₁ e₁) T).ordered)
    (h : At k s.opp (oword k s w 0) α σ (mW k (oword k s w₁ e₁) b T) (mE s.opp (-e₁) b T)
      ((g ∘ aff 1 e₁) ∘ b.zipChart T) C) :
    At k s w σ α (yW k s w₁ e₁ b T) (yE s e₁ b T) (g ∘ yC s e₁ b T) (C + |mE s.opp (-e₁) b T|) := by
  have h1 := h.swap hk
  rw [oword_twice hk hcan, yW_eq hk hb, yE_eq', opp_opp] at h1
  have h2 : ((g ∘ aff 1 e₁) ∘ b.zipChart T) ∘ aff 1 (mE s.opp (-e₁) b T) = g ∘ yC s e₁ b T := by
    unfold yC; rw [← yE_eq', neg_neg]; rfl
  rwa [h2] at h1

theorem Slt.rord {d : Side} {v : Word} {a : Stage} {T : ℝ≥0} (ha : Slt d v a T) : (a.reword v T).ordered := by
  obtain ⟨W, -, -, -, -, -, -, h1⟩ := ha.reg.alive ha.pos (le_refl (T : ℝ≥0∞))
  rw [N42_1Fin.reword_stopped] at h1
  exact h1 ha.ord

/-! ### The states -/

/-- The state after the exit of the first line. -/
theorem stA₁ (hk : 0 < k) (hcan : N7_4Fin.can k w = w) {R : ℝ} {a : Stage} (ha : Ok₁ s w R a) {ε : ℝ}
    (hε : ∀ r ≤ cT (farSet R) a, |a.W r| ≤ ε) :
    At k s w (sgA R a) (Curve.const (pt 0)) (wA k w R a) (eA s R a) (a.zipChart (cT (farSet R) a))
      (24 * ε + 8 * √(cT (farSet R) a)) := by
  have h1 := (At.triv (s := s) hcan).first hk ha.1 ha.2 hε
  rw [N1_1.map_id, zero_add] at h1
  exact h1

/-- **The state after both exits, the first line first.** -/
theorem stA (hk : 0 < k) (hcan : N7_4Fin.can k w = w) {R : ℝ} {a b : Stage} (ha : Ok₁ s w R a)
    (hb : Ok₂ k s w R a b) :
    ∃ C, At k s w (sgA R a) (alA s R a b) (yW k s (wA k w R a) (eA s R a) b (TA s R a b))
      (yE s (eA s R a) b (TA s R a b)) (chA s R a b) C := by
  obtain ⟨ε, hε⟩ := exists_eps ha.1.pre.cont (cT (farSet R) a)
  obtain ⟨ε', hε'⟩ := exists_eps hb.1.pre.cont (TA s R a b)
  exact ⟨_, (((stA₁ hk hcan ha hε).swap hk).first hk hb.1 hb.2 hε').back hk hcan hb.1.rord⟩

/-- The state after the exit of the second line. -/
theorem stB₁ (hk : 0 < k) (hcan : N7_4Fin.can k w = w) {b : Stage} {T : ℝ≥0} (hb : Slt s.opp (oword k s w 0) b T)
    (ht : (b.segment T).finish ∈ half) {ε : ℝ} (hε : ∀ r ≤ T, |b.W r| ≤ ε) :
    At k s w (Curve.const (pt 0)) (b.segment T) (yW k s w 0 b T) (yE s 0 b T) (yC s 0 b T)
      (24 * ε + 8 * √T + |mE s.opp (-0) b T|) := by
  have hv : N7_4Fin.can k (oword k s w 0) = oword k s w 0 := by rw [oword_eq]; exact can_wdOf hk (stp_up w) 0
  have h1 := (At.triv (s := s.opp) hv).first hk hb ht hε
  rw [N1_1.map_id, zero_add, show mE s.opp 0 b T = mE s.opp (-0) b T by rw [neg_zero]] at h1
  refine At.back (g := id) hk hcan hb.rord ?_
  rwa [Function.id_comp, aff_zero']

/-- **The state after both exits, the second line first.** -/
theorem stB (hk : 0 < k) (hcan : N7_4Fin.can k w = w) {a b : Stage} {T T' : ℝ≥0}
    (hb : Slt s.opp (oword k s w 0) b T) (ht : (b.segment T).finish ∈ half) (ha : Slt s (yW k s w 0 b T) a T')
    (ht' : (a.segment T').finish ∈ half) :
    ∃ C, At k s w ((a.segment T').map (yC s 0 b T)) (b.segment T) (mW k (yW k s w 0 b T) a T')
      (mE s (yE s 0 b T) a T') (yC s 0 b T ∘ a.zipChart T') C := by
  obtain ⟨ε, hε⟩ := exists_eps hb.pre.cont T
  obtain ⟨ε', hε'⟩ := exists_eps ha.pre.cont T'
  exact ⟨_, (stB₁ hk hcan hb ht hε).first hk ha ht' hε'⟩

/-- **The two pieces meet only at the launch point of the second one.** -/
theorem meet_seg {d : Side} {v v' : Word} {a b : Stage} {T T' : ℝ≥0} {e : ℝ} (ha : Slt d v a T) (he : 0 ≤ d.sign * e)
    (hb : Slt d.opp v' b T') :
    (a.segment T).trace ∩ ((b.segment T').map (a.zipChart T ∘ aff 1 (mE d e a T))).trace ⊆ {realPt e} := by
  have hG := ha.geo
  have hG' := hb.geo
  have hf := (N7_3Fin.Emb.aff one_pos (mE d e a T))
  have hc : ContinuousOn (a.zipChart T ∘ aff 1 (mE d e a T)) (closure half) := ha.chart.cont.comp hf.cont hf.maps
  rintro p ⟨hp, hp'⟩
  rw [(N7_3Fin.map_facts hG'.sub hc).2.2] at hp'
  obtain ⟨q, hq, rfl⟩ := hp'
  rw [Function.comp_apply] at hp ⊢
  rcases N7_3Fin.closed_cases (hG'.sub hq) with h1 | h1 | ⟨y, rfl⟩
  · exact absurd hp (hG.up (hf.up h1)).2
  · rw [h1] at hq; exact absurd hq hG'.fin
  · have h2 : 0 ≤ d.sign * y := by
      by_contra h3
      refine disjoint_left.1 hb.off hq ⟨y, ?_, rfl⟩
      show 0 < d.opp.sign * y
      rw [sign_opp, neg_mul]; linarith [not_le.1 h3]
    rw [aff_realPt, one_mul] at hp ⊢
    rcases h2.lt_or_eq with h3 | h3
    · exact absurd hp (ha.off_beyond he (by rw [mul_add]; linarith))
    · rw [(mul_eq_zero.1 h3.symm).resolve_left (sign_ne d), zero_add]
      exact ha.val he

end IGBlueprint.Lib.N7_4Fin
