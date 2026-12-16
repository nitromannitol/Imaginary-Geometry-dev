import IGBlueprint.Lib.N6_3Fix
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N2_6Eq

/-!
# Node 6.3: the slit word is legal

IG.tex 2353-2354: "conditional on one initial stub the slit word is legal with the same final
cumulatives". The restarted word `a.reword w t` keeps the weights; its positions are the force
points relative to the tip. They are ordered, and marks starting at the same place stay
together (`N2_6.right_eq_of_same_start`, and `left_eq_of_same_start` here). So a cumulative of the
restarted word is either `0` or a cumulative of `w` at a mark (`sum_tie`), hence `> -2`.

* `legal_reword`: the pathwise statement.
* `ae_legal_reword`: almost surely before the lifetime, given an infinite lifetime almost surely
  (the hypothesis `hlife` of `N6_3Fix.n6_3_of_restart`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov

/-- A sum over the marks below a level, read with ties kept, is `0` or a sum over the marks
up to one mark. -/
theorem sum_tie {n : ℕ} (x y ρ : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y)
    (htie : ∀ i j, x i = x j → y i = y j) (r : ℝ) :
    (∑ j, if y j ≤ r then ρ j else 0) = 0 ∨
      ∃ j0, (∑ j, if y j ≤ r then ρ j else 0) = ∑ j, if x j ≤ x j0 then ρ j else 0 := by
  by_cases hne : (Finset.univ.filter fun j => y j ≤ r).Nonempty
  · right
    set j0 := (Finset.univ.filter fun j => y j ≤ r).max' hne with hj0def
    have hj0 : y j0 ≤ r := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    refine ⟨j0, Finset.sum_congr rfl fun j _ => ?_⟩
    have hiff : y j ≤ r ↔ x j ≤ x j0 := by
      constructor
      · intro h
        exact hx (Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      · intro h
        rcases le_total j j0 with hj | hj
        · exact (hy hj).trans hj0
        · rw [htie j j0 (le_antisymm h (hx hj))]
          exact hj0
    by_cases h : y j ≤ r
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg fun h' => h (hiff.2 h')]
  · left
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : ¬ y j ≤ r := fun h => hne ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    rw [if_neg h]

/-- **Equal starting positions give equal left force processes** on an infinite lifetime. -/
theorem left_eq_of_same_start {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hl : a.life = ⊤) (i j : Fin w.left.length) (hij : i ≤ j) (hx : w.xL i = w.xL j) :
    a.V .left i = a.V .left j := by
  obtain ⟨-, -, -, -, -, -, hanti, hLle, -, -, hintL, -, -, hvLeq, -, hcol, -⟩ := hp
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  have hfun : ∀ k : Fin w.left.length,
      (fun u : ℝ => 2 / (a.V .left k u.toNNReal - a.W u.toNNReal)) =
        fun u => -2 * (a.W u.toNNReal - a.V .left k u.toNNReal)⁻¹ := fun k => by
    funext u
    rw [div_eq_mul_inv, ← neg_sub, inv_neg]
    ring
  have hgi : ∀ (k : Fin w.left.length) (t : ℝ≥0), IntervalIntegrable
      (fun u : ℝ => 2 / (a.V .left k u.toNNReal - a.W u.toNNReal)) volume 0 t := by
    intro k t
    rw [hfun k]
    exact (hintL t (hlt t) k).const_mul (-2)
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < a.life ∧ a.W s.toNNReal = a.V .left i s.toNNReal} :=
    measure_eq_zero_iff_ae_notMem.1 (hcol i)
  funext t
  have hle : a.V .left j t ≤ a.V .left i t := hanti t (hlt t) hij
  have hint : ∫ u in (0 : ℝ)..t, 2 / (a.V .left i u.toNNReal - a.W u.toNNReal) ≤
      ∫ u in (0 : ℝ)..t, 2 / (a.V .left j u.toNNReal - a.W u.toNNReal) := by
    refine intervalIntegral.integral_mono_ae_restrict (NNReal.coe_nonneg t) (hgi i t)
      (hgi j t) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with u hu hn
    have hne : a.W u.toNNReal ≠ a.V .left i u.toNNReal := fun h => hn ⟨hu.1, hlt _, h⟩
    have hWi : a.V .left i u.toNNReal < a.W u.toNNReal :=
      lt_of_le_of_ne (hLle _ (hlt _) i) (Ne.symm hne)
    have hij' : a.V .left j u.toNNReal ≤ a.V .left i u.toNNReal := hanti _ (hlt _) hij
    have h2 : 2 / (a.W u.toNNReal - a.V .left j u.toNNReal) ≤
        2 / (a.W u.toNNReal - a.V .left i u.toNNReal) :=
      div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hWi) (by linarith)
    have e1 : ∀ k : Fin w.left.length, 2 / (a.V .left k u.toNNReal - a.W u.toNNReal) =
        -(2 / (a.W u.toNNReal - a.V .left k u.toNNReal)) := fun k => by
      rw [← neg_sub, div_neg]
    rw [e1 i, e1 j]
    linarith
  have e1 : a.V .left i t =
      w.xL i + ∫ u in (0 : ℝ)..t, 2 / (a.V .left i u.toNNReal - a.W u.toNNReal) :=
    hvLeq t (hlt t) i
  have e2 : a.V .left j t =
      w.xL j + ∫ u in (0 : ℝ)..t, 2 / (a.V .left j u.toNNReal - a.W u.toNNReal) :=
    hvLeq t (hlt t) j
  linarith

/-- The pathwise conditions at time `t` making the restarted word legal. -/
def Tied (w : Word) (t : ℝ≥0) (a : Stage) : Prop :=
  (∀ i : Fin w.left.length, a.toDrive.left w i t ≤ a.W t) ∧
  (∀ i j : Fin w.left.length, i ≤ j → a.toDrive.left w j t ≤ a.toDrive.left w i t) ∧
  (∀ j : Fin w.right.length, a.W t ≤ a.toDrive.right w j t) ∧
  (∀ i j : Fin w.right.length, i ≤ j → a.toDrive.right w i t ≤ a.toDrive.right w j t) ∧
  (∀ i j : Fin w.left.length, w.xL i = w.xL j → a.toDrive.left w i t = a.toDrive.left w j t) ∧
  (∀ i j : Fin w.right.length, w.xR i = w.xR j → a.toDrive.right w i t = a.toDrive.right w j t)

theorem measurableSet_tied (w : Word) (t : ℝ≥0) : MeasurableSet {a : Stage | Tied w t a} := by
  have hL : ∀ i : Fin w.left.length, Measurable fun a : Stage => a.toDrive.left w i t :=
    fun i => stV .left i.val t
  have hR : ∀ j : Fin w.right.length, Measurable fun a : Stage => a.toDrive.right w j t :=
    fun j => stV .right j.val t
  simp only [Tied, setOf_and, setOf_forall]
  have h1 := MeasurableSet.iInter fun i => measurableSet_le (hL i) (stW t)
  have h2 := MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun (_ : i ≤ j) => measurableSet_le (hL j) (hL i)
  have h3 := MeasurableSet.iInter fun j => measurableSet_le (stW t) (hR j)
  have h4 := MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun (_ : i ≤ j) => measurableSet_le (hR i) (hR j)
  have h5 := MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun (_ : w.xL i = w.xL j) => measurableSet_eq_fun (hL i) (hL j)
  have h6 := MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun (_ : w.xR i = w.xR j) => measurableSet_eq_fun (hR i) (hR j)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- **The restarted word is legal** under the pathwise conditions at `t`. -/
theorem legal_reword {w : Word} (hw : w.legal) {a : Stage} {t : ℝ≥0} (h : Tied w t a) :
    (a.reword w t).legal := by
  obtain ⟨hL0, hLa, hR0, hRm, htL, htR⟩ := h
  obtain ⟨hxa, hxl, hxm, hxr⟩ := hw.1
  have hord : (a.reword w t).ordered := by
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩
    · rw [N15_1M.xL_rw, N15_1M.xL_rw]
      have := hLa (Fin.cast N15_1M.length_left_rw i) (Fin.cast N15_1M.length_left_rw j) hij
      linarith
    · rw [N15_1M.xL_rw]
      linarith [hL0 (Fin.cast N15_1M.length_left_rw i)]
    · rw [N15_1M.xR_rw, N15_1M.xR_rw]
      have := hRm (Fin.cast N15_1M.length_right_rw i) (Fin.cast N15_1M.length_right_rw j) hij
      linarith
    · rw [N15_1M.xR_rw]
      linarith [hR0 (Fin.cast N15_1M.length_right_rw j)]
  refine ⟨hord, fun s r hr => ?_⟩
  cases s
  · have e : (a.reword w t).cum .left r = ∑ i : Fin w.left.length,
        if a.W t - a.toDrive.left w i t ≤ r then w.ρL i else 0 := by
      show (∑ i : Fin (a.reword w t).left.length,
          if |(a.reword w t).xL i| ≤ r then (a.reword w t).ρL i else 0) = _
      simp_rw [N15_1M.xL_rw, N15_1M.ρL_rw]
      rw [Fin.sum_congr' (fun i => if |a.toDrive.left w i t - a.W t| ≤ r then w.ρL i else 0)
        N15_1M.length_left_rw]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_of_nonpos (by linarith [hL0 i]), neg_sub]
    rw [e]
    rcases sum_tie (fun i => -w.xL i) (fun i => a.W t - a.toDrive.left w i t) w.ρL
      (fun i j hij => by have := hxa hij; simp only; linarith)
      (fun i j hij => by have := hLa i j hij; simp only; linarith)
      (fun i j hij => congrArg (a.W t - ·) (htL i j (neg_inj.1 hij))) r with h0 | ⟨i0, hi0⟩
    · rw [h0]
      norm_num
    · rw [hi0]
      have hc := hw.2 .left (-w.xL i0) (by linarith [hxl i0])
      have e2 : w.cum .left (-w.xL i0) = ∑ i : Fin w.left.length,
          if -w.xL i ≤ -w.xL i0 then w.ρL i else 0 := by
        show (∑ i : Fin w.left.length, if |w.xL i| ≤ -w.xL i0 then w.ρL i else 0) = _
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_of_nonpos (hxl i)]
      rw [e2] at hc
      exact hc
  · have e : (a.reword w t).cum .right r = ∑ j : Fin w.right.length,
        if a.toDrive.right w j t - a.W t ≤ r then w.ρR j else 0 := by
      show (∑ j : Fin (a.reword w t).right.length,
          if |(a.reword w t).xR j| ≤ r then (a.reword w t).ρR j else 0) = _
      simp_rw [N15_1M.xR_rw, N15_1M.ρR_rw]
      rw [Fin.sum_congr' (fun j => if |a.toDrive.right w j t - a.W t| ≤ r then w.ρR j else 0)
        N15_1M.length_right_rw]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_of_nonneg (by linarith [hR0 j])]
    rw [e]
    rcases sum_tie w.xR (fun j => a.toDrive.right w j t - a.W t) w.ρR hxm
      (fun i j hij => by have := hRm i j hij; simp only; linarith)
      (fun i j hij => congrArg (· - a.W t) (htR i j hij)) r with h0 | ⟨j0, hj0⟩
    · rw [h0]
      norm_num
    · rw [hj0]
      have hc := hw.2 .right (w.xR j0) (hxr j0)
      have e2 : w.cum .right (w.xR j0) = ∑ j : Fin w.right.length,
          if w.xR j ≤ w.xR j0 then w.ρR j else 0 := by
        show (∑ j : Fin w.right.length, if |w.xR j| ≤ w.xR j0 then w.ρR j else 0) = _
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_of_nonneg (hxr j)]
      rw [e2] at hc
      exact hc

/-- **The restarted word is legal almost surely before the lifetime**, given an infinite
lifetime almost surely. -/
theorem ae_legal_reword {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) (t : ℝ≥0)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤) :
    ∀ᵐ a ∂stageLaw k w, (t : ℝ≥0∞) < a.life → (a.reword w t).legal := by
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  have hM : ∀ᵐ a ∂stageLaw k w, a ∈ {a : Stage | a.life = ⊤}ᶜ ∪ {a | Tied w t a} := by
    rw [← hlaw]
    refine (ae_map_iff hXa ((measurableSet_eq_fun PathMeasurable.measurable_life
      measurable_const).compl.union (measurableSet_tied w t))).2 ?_
    have hRt : ∀ᵐ ω ∂e.law, ∀ i j : Fin w.right.length, w.xR i = w.xR j →
        (X ω).life = ⊤ → (X ω).V .right i = (X ω).V .right j := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      by_cases hx : w.xR i = w.xR j
      · rcases le_total i j with hij | hij
        · filter_upwards [N2_6.ae_right_eq hR i j hij hx] with ω h _ hl
          exact h hl
        · filter_upwards [N2_6.ae_right_eq hR j i hij hx.symm] with ω h _ hl
          exact (h hl).symm
      · exact Eventually.of_forall fun ω hx' => absurd hx' hx
    obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
    have hLt : ∀ᵐ ω ∂e.law, ∀ i j : Fin w.left.length, w.xL i = w.xL j →
        (X ω).life = ⊤ → (X ω).V .left i = (X ω).V .left j := by
      filter_upwards [hEv.2.2.2.2.2] with ω hp i j hx hl
      rcases le_total i j with hij | hij
      · exact left_eq_of_same_start hp hl i j hij hx
      · exact (left_eq_of_same_start hp hl j i hij hx.symm).symm
    filter_upwards [hEv.2.2.2.2.2, hRt, hLt] with ω hp hr hl'
    by_cases hl : (X ω).life = ⊤
    · right
      have htl : (t : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
      exact ⟨fun i => hp.2.2.2.2.2.2.2.1 t htl i,
        fun i j hij => hp.2.2.2.2.2.2.1 t htl hij,
        fun j => hp.2.2.2.2.2.2.2.2.1 t htl j,
        fun i j hij => hp.2.2.2.2.2.2.2.2.2.1 t htl hij,
        fun i j hx => congrFun (hl' i j hx hl) t,
        fun i j hx => congrFun (hr i j hx hl) t⟩
    · left
      exact hl
  filter_upwards [hM, hlife] with a ha hl _
  rcases ha with ha | ha
  · exact absurd hl ha
  · exact legal_reword hw ha

/-- **Node 6.3 from the restart at fixed times**, with the legality of the slit word proved. -/
theorem n6_3_of_zip (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hΘ : ∀ t : ℝ≥0, 0 < t →
      Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => zipRead t p.1 p.2)
    (hpath : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w, ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ zipRead t a (rpath w t a) ∈ G))
    (hchart : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w,
      KeepsTarget k (w.total .right) (w.total .left) (a.zipChart t)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_restart k w hk hw hlife hid (fun t _ => ae_legal_reword hk.1 hw t hlife) hΘ hpath hchart

end IGBlueprint.Lib.N6_3
