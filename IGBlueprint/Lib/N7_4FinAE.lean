import IGBlueprint.Lib.N7_4FinAD

/-!
# Node 7.4: the recursion over the pieces of a pass

`rec_eq`: two payoffs with the same means over the first line at the end of the exposure have the same
means over the pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N8_1Fin (sit nxt)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w w₀ : Word} {e : ℝ} {g : SphereMap} {P : Curve}

/-- The second line can always be launched on the far side. -/
theorem oword_ready (hk : ordinary k) (hw : w.ready) (hlow : Lw k s w e) (he : 0 ≤ s.sign * e)
    (hc : -2 < (oword k s w e).cum s 0) : (oword k s w e).ready := by
  have ho : (oword k s w e).ordered := by rw [oword_eq]; exact wdOf_ordered _ _ _
  refine N42_1Fin.ready_iff.2 ⟨ho, fun σ => ?_⟩
  rcases (show σ = s ∨ σ = s.opp by cases σ <;> cases s <;> simp [Side.opp]) with rfl | rfl
  · exact hc
  have hlam := lam_pos hk.1
  have hso : s.opp.sign = -s.sign := N7_3Fin.sign_opp s
  have hsq := N7_3Fin.sign_sq s
  obtain ⟨S₄, hS₄, H₄⟩ := oword_heights hk.1 s w e
  obtain ⟨S, hS, H⟩ := hlow
  have h1 := N7_3Fin.cum_right_cont ho s.opp 0
  have h2 := (N42_1Fin.ready_iff.1 hw).2 s.opp
  have h3 := N7_3Fin.cum_right_cont hw.1 s.opp 0
  have h4 := sgn_fin s.opp 0 0 (((hS₄.union (N7_3Fin.spots (oword k s w e) s.opp).finite_toSet).union
    (N7_3Fin.spots w s.opp).finite_toSet).union
    (hS.preimage ((add_left_injective e).injOn) : ((fun y => y + e) ⁻¹' S).Finite))
  have hpos : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
  have hsm : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < s.sign * e → z < s.sign * e := by
    by_cases h : 0 < s.sign * e
    · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h)] with z hz _ using hz
    · exact Eventually.of_forall fun z h' => absurd h' h
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := (h1.and (h3.and (h4.and (hpos.and hsm)))).exists
  set p := s.opp.sign * z + 0 with hp
  simp only [mem_union, not_or, mem_preimage, Finset.mem_coe] at z3
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := z3
  have hpz : s.opp.sign * p = z := by
    rw [hp, add_zero, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have hsp : s.sign * p = -z := by rw [← hpz, hso]; ring
  have e1 : (oword k s w e).heights k p = w.heights k (p + e) + hh k s := H₄ _ p1
  rw [N7_3Fin.heights_cum ho s.opp (by rw [hpz]; exact z4) (N7_3Fin.not_spot p2), hpz, z1] at e1
  have hlp := lp_eq hk.1
  have e2 : lam k * (1 + (oword k s w e).cum s.opp 0) = -(s.sign * w.heights k (p + e)) + 2 * (lam k * k / 4) := by
    have e3 : (s.opp.sign * s.opp.sign) * (lam k * (1 + (oword k s w e).cum s.opp 0)) =
        s.opp.sign * (w.heights k (p + e) + hh k s) := by rw [← e1]; ring
    rw [N7_3Fin.sign_sq, one_mul, hso] at e3
    rw [e3]; unfold hh
    rw [← hlp]
    linear_combination (2 * lp k) * hsq
  rcases he.eq_or_lt with h | h
  · have he0 : e = 0 := by
      rcases mul_eq_zero.1 h.symm with h | h
      · exact absurd h (N7_3Fin.sign_ne s)
      · exact h
    rw [he0, add_zero, N7_3Fin.heights_cum hw.1 s.opp (by rw [hpz]; exact z4) (N7_3Fin.not_spot p3), hpz, z2,
      hso] at e2
    rw [he0]
    have e4 : lam k * (1 + (oword k s w 0).cum s.opp 0) = lam k * (1 + w.cum s.opp 0 + k / 2) := by
      rw [e2]; linear_combination (lam k * (1 + w.cum s.opp 0)) * hsq
    have e5 := mul_left_cancel₀ hlam.ne' e4
    linarith [hk.1]
  · have e4 := H (p + e) p4 (by rw [mul_add, hsp]; linarith [z5 h]) (by rw [mul_add, hsp]; linarith)
    unfold avoid at e4
    have e5 : 0 ≤ lam k * (oword k s w e).cum s.opp 0 := by nlinarith
    have := nonneg_of_mul_nonneg_right e5 hlam
    linarith

/-- **The recursion.** -/
theorem rec_eq (hk : ordinary k)
    (hPL : ∀ (w : Word) (e : ℝ), w.ready → N7_4Fin.can k w = w → 0 ≤ s.sign * e → (oword k s w e).ready →
      Low k s w e → ∃ J, PairLaw k s w e J)
    {F F' : Curve × Curve → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    (hT : ∀ (g : SphereMap) (A : Curve) (w : Word), Fnl k s w₀ g A w →
      ∫⁻ m in Gd s, F (m.map g, A) ∂chordal k w = ∫⁻ m in Gd s, F' (m.map g, A) ∂chordal k w) (n : ℕ) :
    ∀ (g : SphereMap) (P : Curve) (w : Word) (e : ℝ), Out k s w₀ g P w e →
      ∫⁻ m in Gd s, VV k s F n (m.map g, xin k s P g e w m) ∂chordal k w =
        ∫⁻ m in Gd s, VV k s F' n (m.map g, xin k s P g e w m) ∂chordal k w := by
  induction n with
  | zero => intro g P w e _; rfl
  | succ n ih =>
    intro g P w e h
    rcases le_or_gt ((oword k s w e).cum s 0) (-2) with hc | hc
    · rw [lintegral_congr_ae (blk hk h hc F n), lintegral_congr_ae (blk hk h hc F' n)]
      by_cases hE : sit s (oword k s w e) = ∅
      · simp only [ite_eq_left hE]
        exact hT _ _ _ (h.done hk hc hE)
      · simp only [ite_eq_right hE]
        exact ih _ _ _ _ (h.conn hk hc hE)
    · have ho := oword_ready hk h.rdy h.low h.le hc
      obtain ⟨J, hJ⟩ := hPL w e h.rdy h.can h.le ho (h.low.low hk)
      obtain ⟨J₂, j1, j2, j3, j4⟩ := hJ.snd
      have := hJ.fin
      obtain ⟨H, h1, h2, h3⟩ := actv hk h ho hJ.fst j1 j2 j3 hF n
      obtain ⟨H', h1', h2', h3'⟩ := actv hk h ho hJ.fst j1 j2 j3 hF' n
      rw [h1, h1']
      refine lintegral_congr_ae ?_
      filter_upwards [h3, h3', j4] with Y q q' hY
      rcases hY with hY | ⟨a, o, ha, -, hfit, ho0, hro, hr, hlaw⟩
      · rw [h2 Y hY, h2' Y hY]
      · rw [q a o ha hfit ho0 hro hr hlaw, q' a o ha hfit ho0 hro hr hlaw]
        obtain ⟨y₁, I, hB⟩ := reg_all hk.1 hfit
        unfold aft
        by_cases hl : a.life = ⊤
        · rw [ite_eq_left hl, ite_eq_left hl]
          exact hT _ _ _ (h.last hk hfit hl hB hro hr)
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact ih _ _ _ _ (h.act hk hfit hl hB ho0 hro hr)

end IGBlueprint.Lib.N7_4Fin
