import IGBlueprint.Lib.N69_4FinTai
import IGBlueprint.Lib.N47_4FinWst
import IGBlueprint.Lib.N44_2FinVlr

/-!
# Node 69.3: the pending tests of a path in pieces

`pend_join`: the pending tests are read on two pieces one after the other. `pend_step`: along one step of a program, which stops at the first hit of its test, the
rest of the list is the pending list. `pend_last`: a last step without a hit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (pendingTests)
open IGBlueprint.Lib.N69_1Fin (arcF pendF pendF_hit pendF_no pendF_add pend_arc hitsF)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {D : HitBook} {A B P S : Curve} {Q : ℝ → Sph} {l ls : List (ℝ × HitName)}

theorem arcF_run (c : Curve) : arcF c.run 0 1 = c := by
  have h := N1_1.part_zero_one c
  exact h

theorem arcF_const (Q : ℝ → Sph) (T : ℝ) : arcF Q T T = Curve.const (Q T) := by
  unfold arcF Curve.const; congr 1; funext s; rw [sub_self, zero_mul, add_zero]

/-- **The pending tests of two pieces.** -/
theorem pend_join (h : A.finish = B.start) (l : List (ℝ × HitName)) : pendingTests D l (A.join B) = pendingTests D (pendingTests D l A) B := by
  set J := N1_1J.joinF A B with hJ
  have hc : Continuous J := N1_1J.continuous_joinF h
  have e0 : A.join B = arcF J 0 1 := by
    show Curve.ofFun J = _
    unfold arcF; congr 1; funext s; congr 1; ring
  have e1 : A = arcF J 0 (1/2) := by
    conv_lhs => rw [← arcF_run A]
    unfold arcF
    refine N5_2.ofFun_congr fun s hs => ?_
    have h1 : (0 : ℝ) + (1/2 - 0) * s ≤ 1/2 := by linarith [hs.2]
    show _ = if _ then _ else _
    rw [ite_eq_left h1]; congr 1; ring
  have e2 : B = arcF J (1/2) 1 := by
    conv_lhs => rw [← arcF_run B]
    unfold arcF
    refine N5_2.ofFun_congr fun s hs => ?_
    show _ = if _ then _ else _
    split_ifs with h1
    · have h2 : s = 0 := le_antisymm (by linarith) hs.1
      subst h2
      have h3 : A.run 1 = B.run 0 := h
      norm_num; exact h3.symm
    · congr 1; ring
  rw [e0, pend_arc l zero_le_one hc.continuousOn, pendF_add (b := 1/2) (by norm_num) l (by norm_num) hc.continuousOn]
  conv_rhs => rw [e2, pend_arc _ (by norm_num) hc.continuousOn, e1, pend_arc l (by norm_num) hc.continuousOn]

/-- The start of a piece is read only once. -/
theorem pend_start (l : List (ℝ × HitName)) {T : ℝ} (hT : 0 ≤ T) (hQ : ContinuousOn Q (Icc 0 T)) :
    pendingTests D (pendingTests D l (Curve.const (Q 0))) (arcF Q 0 T) = pendingTests D l (arcF Q 0 T) := by
  rw [← arcF_const Q 0, pend_arc l le_rfl (hQ.mono (Icc_subset_Icc_right hT)), pend_arc _ hT hQ, pend_arc _ hT hQ]
  exact (pendF_add hT l le_rfl (hQ.mono (Icc_subset_Icc_right hT))).symm

/-- The set of the test `j` of a list. -/
def aimL (D : HitBook) (ls : List (ℝ × HitName)) (j : ℕ) : Set Sph :=
  match ls[j]? with
  | none => ∅
  | some x => pt '' D.tests x.2

/-- **One step of a program.** -/
theorem pend_step {j : ℕ} {Q' : ℝ≥0 → Sph} (hQ' : Continuous Q') {L : ℝ≥0∞} (ht : min (HitProgram.firstHit (aimL D ls j) Q') L < ⊤)
    (hj : pendingTests D ls P = pendingTests D (ls.drop j) (Curve.const P.finish)) (h0 : Q' 0 = P.finish) :
    let τ := HitProgram.firstHit (aimL D ls j) Q'
    let T := (min τ L).toNNReal
    let S := arcF (fun r => Q' r.toNNReal) 0 T
    P.finish = S.start ∧ S.finish = Q' T ∧
      pendingTests D ls (P.join S) = pendingTests D (ls.drop (if τ ≤ L then j+1 else j)) (Curve.const (Q' T)) := by
  intro τ T S
  set Q : ℝ → Sph := fun r => Q' r.toNNReal with eQ
  have hQ : Continuous Q := hQ'.comp continuous_real_toNNReal
  have hT : (0 : ℝ) ≤ T := T.2
  have hQT : Q T = Q' T := by show Q' (T : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  have hQ0 : Q 0 = P.finish := by show Q' (0 : ℝ).toNNReal = _; rw [Real.toNNReal_zero, h0]
  have hends := N11_3Fin.ends_ofFun (N69_1Fin.arcF_cont hT hQ.continuousOn)
  have hs : S.start = P.finish := by
    refine hends.1.trans ?_
    show Q _ = _
    rw [mul_zero, add_zero, hQ0]
  have hf : S.finish = Q' T := by
    refine hends.2.trans ?_
    show Q _ = _
    rw [show (0 : ℝ) + ((T : ℝ) - 0) * 1 = T by ring, hQT]
  refine ⟨hs.symm, hf, ?_⟩
  rw [pend_join hs.symm, hj, ← hQ0, pend_start _ hT hQ.continuousOn]
  have hTT : ((T : ℝ≥0) : ℝ≥0∞) = min τ L := ENNReal.coe_toNNReal ht.ne
  by_cases hl : j < ls.length
  · have hdrop : ls.drop j = ls[j] :: ls.drop (j+1) := List.drop_eq_getElem_cons hl
    have hA : aimL D ls j = pt '' D.tests ls[j].2 := by unfold aimL; rw [List.getElem?_eq_getElem hl]
    have hAc : IsClosed (aimL D ls j) := by rw [hA]; exact N47_4Fin.isClosed_test D _
    have hoff : ∀ t : ℝ, 0 ≤ t → t < T → Q t ∉ pt '' D.tests ls[j].2 := fun t h0 h1 h2 => by
      have h3 : τ ≤ t.toNNReal := N47_4Fin.firstHit_le (by rw [hA]; exact h2)
      have h4 : ((T : ℝ≥0) : ℝ≥0∞) ≤ t.toNNReal := hTT ▸ (min_le_left _ _).trans h3
      have h5 : T ≤ t.toNNReal := by exact_mod_cast h4
      have h6 : (T : ℝ) ≤ t := by rw [← Real.coe_toNNReal t h0]; exact_mod_cast h5
      linarith
    split_ifs with hc
    · have e : (T : ℝ≥0∞) = τ := by rw [hTT, min_eq_left hc]
      have hτ : τ < ⊤ := e ▸ ENNReal.coe_lt_top
      have h1 := N47_4Fin.firstHit_mem hAc hQ' hτ
      have h2 : Q T ∈ pt '' D.tests ls[j].2 := by
        rw [hQT, ← hA, show T = τ.toNNReal from congrArg ENNReal.toNNReal (min_eq_left hc)]
        exact h1
      have hleast : IsLeast (hitsF D Q 0 T ls[j].2) (T : ℝ) :=
        ⟨⟨⟨hT, le_rfl⟩, h2⟩, fun t ht => not_lt.1 fun h3 => hoff t ht.1.1 h3 ht.2⟩
      rw [hdrop, pend_arc _ hT hQ.continuousOn, pendF_hit hleast, ← hQT, ← arcF_const Q T, pend_arc _ le_rfl hQ.continuousOn]
    · have e : (T : ℝ≥0∞) = L := by rw [hTT, min_eq_right (not_le.1 hc).le]
      have hno : ∀ t ∈ Icc (0 : ℝ) T, Q t ∉ pt '' D.tests ls[j].2 := fun t ht' h2 => by
        have h3 : τ ≤ t.toNNReal := N47_4Fin.firstHit_le (by rw [hA]; exact h2)
        have h4 : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ht'.2
        exact hc (h3.trans ((ENNReal.coe_le_coe.2 h4).trans e.le))
      rw [hdrop, pend_arc _ hT hQ.continuousOn, pendF_no hno, ← hQT, ← arcF_const Q T, pend_arc _ le_rfl hQ.continuousOn]
      exact (pendF_no fun t ht' => hno t ⟨hT.trans ht'.1, ht'.2⟩).symm
  · have h1 : ls.drop j = [] := List.drop_eq_nil_of_le (not_lt.1 hl)
    have h2 : ls.drop (if τ ≤ L then j+1 else j) = [] := List.drop_eq_nil_of_le (by split_ifs <;> omega)
    rw [h1, h2]; rfl

/-- **The last step of a program** does not hit its test. -/
theorem pend_last {j : ℕ} (hs : P.finish = S.start) (hS : ∀ z ∈ S.trace, z ∉ aimL D ls j)
    (hj : pendingTests D ls P = pendingTests D (ls.drop j) (Curve.const P.finish)) : pendingTests D ls (P.join S) = ls.drop j := by
  have key : ∀ C : Curve, C.trace ⊆ S.trace → pendingTests D (ls.drop j) C = ls.drop j := fun C hC => by
    refine N69_4Fin.pend_none fun z hz i l' e => ?_
    have h1 := hS z (hC hz)
    have hl : j < ls.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (not_lt.1 h)] at e; exact absurd e (by simp)
    rw [List.drop_eq_getElem_cons hl] at e
    obtain ⟨rfl, -⟩ := List.cons.inj e
    unfold aimL at h1; rw [List.getElem?_eq_getElem hl] at h1; exact h1
  have h0 : (Curve.const P.finish).trace ⊆ S.trace := by
    have h1 : (Curve.const P.finish).trace = {P.finish} := by
      unfold Curve.const; rw [N5_2.trace_ofFun continuousOn_const]
      exact (nonempty_Icc.2 zero_le_one).image_const _
    rw [h1, singleton_subset_iff, hs]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [pend_join hs, hj, key _ h0, key S subset_rfl]

end IGBlueprint.Lib.N69_3Fin
