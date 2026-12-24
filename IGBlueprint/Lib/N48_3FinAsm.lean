import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.N48_3FinEnd

/-!
# Node 48.3: the assembly

`pair_shape`: the ends and the trace of the reversed graph. `closing_of`: the node for each filling, from the steps, 34.4 and the labels of 48.2.
`dev48_3_from`: 48.3. Of 36.2 only the first clause is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N34_5Fin (Open34_4)
open IGBlueprint.Lib.N48_1Fin (pairG)

local notation "I" => unitInterval

variable {K : ℝ} {G : HGraph}

/-- The ends and the trace of the reversed graph, and the dense visits of the open half-plane. -/
theorem pair_shape {g : HField} (h : Shape (G (reverseSigned K g))) (hd : ∃ z, inHalf z ∧ (G (reverseSigned K g)).denseVisits z) :
    (pairG K G g).start = pt 0 ∧ (pairG K G g).finish = pole ∧ (pairG K G g).trace = closure half ∧
      ∀ a b : I, a < b → ∃ t, a < t ∧ t < b ∧ (pairG K G g).run t ∈ half := by
  obtain ⟨e, he⟩ := pair_run h
  set A := G (reverseSigned K g) with hA
  have e0 : e 0 = 0 := map_bot e
  have e1 : e 1 = 1 := map_top e
  refine ⟨?_, ?_, ?_, fun a b hab => ?_⟩
  · have := he 0
    rw [e0] at this
    show (pairG K G g).run ((0:I):ℝ) = _
    rw [this, show (1:ℝ) - ((0:I):ℝ) = 1 by simp, show A.run 1 = pole from h.2.1, N17_2Ends.exchange_pole]
  · have := he 1
    rw [e1] at this
    show (pairG K G g).run ((1:I):ℝ) = _
    rw [this, show (1:ℝ) - ((1:I):ℝ) = 0 by simp, show A.run 0 = pt 0 from h.1, N17_2Ends.exchange_pt_zero]
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨r, hr, rfl⟩
      have := he (e.symm ⟨r, hr⟩)
      rw [e.apply_symm_apply] at this
      rw [this]
      refine N17_2Raw.mapsTo_exchange (h.2.2.2.1 ▸ ⟨_, ⟨?_, ?_⟩, rfl⟩)
      · linarith [(e.symm ⟨r, hr⟩).2.2]
      · linarith [(e.symm ⟨r, hr⟩).2.1]
    · have h1 : exchange x ∈ A.trace := h.2.2.2.1 ▸ N17_2Raw.mapsTo_exchange hx
      obtain ⟨r, hr, h2⟩ := h1
      have h3 := he ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩
      refine ⟨_, (e ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩).2, ?_⟩
      rw [h3]
      show exchange (A.run (1 - (1 - r))) = x
      rw [sub_sub_cancel, h2, N3_2.exchange_exchange]
  · obtain ⟨z, hz, hdv⟩ := hd
    set a' := e.symm a with ha'
    set b' := e.symm b with hb'
    have hab' : (a' : ℝ) < b' := e.symm.strictMono hab
    obtain ⟨m, m1, m2⟩ := exists_between (show 1 - (b':ℝ) < 1 - a' by linarith)
    obtain ⟨_, h3, ⟨i, rfl⟩⟩ := mem_closure_iff.1 (hdv.2 ⟨by linarith [b'.2.2], by linarith [a'.2.1]⟩) (Ioo (1 - (b':ℝ)) (1 - a')) isOpen_Ioo
      ⟨m1, m2⟩
    set t := A.firstTime {pt (z i)} with ht
    have h4 : A.run t = pt (z i) := (first_mem (hdv.1 i)).2
    set s : I := ⟨1 - t, by linarith [h3.2, a'.2.1], by linarith [h3.1, b'.2.2]⟩ with hs
    have h5 : a' < s := show (a':ℝ) < 1 - t by linarith [h3.2]
    have h6 : s < b' := show 1 - t < (b':ℝ) by linarith [h3.1]
    refine ⟨e s, ?_, ?_, ?_⟩
    · have := e.strictMono h5; rwa [ha', e.apply_symm_apply] at this
    · have := e.strictMono h6; rwa [hb', e.apply_symm_apply] at this
    · rw [he s, show (1:ℝ) - ((s:I):ℝ) = t by show 1 - (1 - t) = t; ring, h4]
      exact N17_2Raw.mapsTo_exchange_half (half_mem.2 (hz.1.1 (mem_range_self i)))

/-- The facts on the ends, almost surely. -/
theorem pair_ae (hK : narrow K) (hG : Fill K G) : ∀ᵐ g ∂JJ K, (pairG K G g).start = pt 0 ∧ (pairG K G g).finish = pole ∧
    (pairG K G g).trace = closure half ∧ ∀ a b : I, a < b → ∃ t, a < t ∧ t < b ∧ (pairG K G g).run t ∈ half := by
  obtain ⟨z, hz⟩ := N48_1Fin.exists_inHalf
  filter_upwards [to_pair hK hG.shape, to_pair hK (hG.dense z hz)] with g h1 h2 using pair_shape h1 ⟨z, hz, h2⟩

/-- **48.3 for each filling**, from the steps. -/
theorem closing_of (S : All) (h4 : Open34_4) (hK : narrow K) (hG : Fill K G) (hz : ∃ z, labelsG K G z) : closingG K G := by
  obtain ⟨z, hz⟩ := hz
  have hS := pair_ae hK hG
  have hE := S.finish K G hK hG
  have hP : Proj K G := by
    filter_upwards [hS, hE, S.chord K G z hK hG hz hE] with g h1 h2 h3
    have hx : pole ∈ (pairG K G g).trace := by rw [h1.2.2.1]; exact N1_1.pole_mem_closure_half
    have h0 : pole ≠ (pairG K G g).start := by rw [h1.1]; exact OnePoint.infty_ne_coe _
    refine ⟨hx, ?_⟩
    rw [ite_eq_right h0]
    obtain ⟨T, hT⟩ := h3
    refine ⟨T, ?_⟩
    have e : (pairG K G g).through {pole} = pairG K G g := by
      unfold Curve.through
      rw [first_eq h2]
      exact N1_1.part_zero_one _
    rwa [e]
  have hU := S.uni h4 K G hK hG hP
  obtain ⟨D, d1, d2, d3, d4⟩ := S.cell h4 K G hK hG hP hU
  refine ⟨?_, N15_6.fieldGraph_graphPath (by linarith [hK.1]) (N3_2.ordered_adj _ _), z, hz, fun i w hw =>
    S.move K G hK hG hU D d1 d2 d3 d4 (S.gap h4 K G hK hG) _ (hz.1.1.1 (mem_range_self i)) w hw⟩
  filter_upwards [hP, hE, hS, hU] with g h1 h2 h3 h4
  exact ⟨h1, h2, blocks_of_cvx h3.2.2.1 h4, fills_of h3.2.2.1 h4 h3.2.1 h2 h3.2.2.2⟩

theorem tgt_pole {w : Word} {f : HField} : N36_2Fin.targetBranch K w pole f = graphPath K w f := by
  unfold N36_2Fin.targetBranch
  rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]

theorem tgt_pole' {w : Word} {f : HField} : IGBlueprint.targetBranch K w pole f = graphPath K w f := by
  unfold IGBlueprint.targetBranch
  rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]

/-- The filling. -/
theorem fill_dev (hK : 4 < K) (h36 : Repaired36_2) : Fill K (N36_2Fin.plainFill K) := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, -⟩, -⟩ := h36 K hK
  exact ⟨h1, h2, h3, (h4 pole N1_1.pole_mem_closure_half).mono fun f h => by rwa [tgt_pole] at h, h5, h6, h7⟩

/-- **The statement** from the steps, 34.4, 36.2 and 48.2. -/
theorem dev48_3_from (S : All) (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : Repaired36_2) (h48 : Dev48_2) : Dev48_3 :=
  fun K hK => closing_of S h34 hK (fill_dev hK.1 h36) (h48 K hK)

end IGBlueprint.Lib.N48_3Fin
