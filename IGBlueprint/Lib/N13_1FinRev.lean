import IGBlueprint.Lib.N13_1FinRst
import IGBlueprint.Lib.N7_2FinPR
import IGBlueprint.Lib.N9_4FinCnjD
import IGBlueprint.S07
import IGBlueprint.S06

/-!
# Node 13.1: the reversal of a chord with all partial sums at least `avoid k`

`turn_law`: the law of the reversed path is a constant times the chord of the turned word, weighted by powers of
the side derivatives of the original path. `bare_law`: when all partial sums vanish at both ends, the chord is a
weighted chord of the empty word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {S : Shp} {σ : Vals S}

theorem rev_word (hk : ordinary k) {w : Word} (hw : w.legal) (h1 : w.atMostOne) : ReversalByPowers k w := by
  rcases hk.2.lt_or_eq with h | h
  · exact IGBlueprint.n6_5 k w ⟨hk.1, h⟩ hw h1
  · subst h; exact (IGBlueprint.n7_1.2.1 w hw h1).1

/-- **The reversal of a chord.** -/
theorem turn_law (hko : ordinary k) (hge : ∀ s j, avoid k ≤ σ s j) :
    ∃ b : ℝ≥0, 0 < b ∧ AEMeasurable (fun d => resB k (changeEnds d) S σ) (chordal k (S.turn.word (turnV σ))) ∧
      (chordal k (S.word σ)).map changeEnds = b • (chordal k (S.turn.word (turnV σ))).withDensity fun d =>
        ENNReal.ofReal (Real.exp (-resB k (changeEnds d) S σ)) := by
  have hk := hko.1
  have hk0 := hk.ne'
  have hσ : ∀ s j, -2 < σ s j := fun s j => (avoid_gt' hko).trans_le (hge s j)
  have hσ1 : ∀ s j, -2 < oneV σ s j := fun s j => by
    rcases one_cases σ s j with h | h <;> rw [h] <;> exact hσ _ _
  have hge1 : ∀ s j, avoid k ≤ oneV σ s j := fun s j => by
    rcases one_cases σ s j with h | h <;> rw [h] <;> exact hge _ _
  have e0 : ∀ s, oneV σ s 0 = σ s 0 := fun s => oneS_zero _
  have e1 : ∀ s, oneV σ s (Fin.last _) = σ s (Fin.last _) := fun s => oneS_last _
  have e0' : ∀ t, turnV (oneV σ) t 0 = turnV σ t 0 := fun t => by
    show oneV σ t.opp (Fin.rev 0) = σ t.opp (Fin.rev 0)
    rw [Fin.rev_zero]; exact e1 _
  have e1' : ∀ t, turnV (oneV σ) t (Fin.last _) = turnV σ t (Fin.last _) := fun t => by
    show oneV σ t.opp (Fin.rev (Fin.last _)) = σ t.opp (Fin.rev (Fin.last _))
    rw [Fin.rev_last]; exact e0 _
  let R : Side → Prop := fun _ => True
  have aeM := ae_word (S := S) hko hσ1 (R := R) (fun s _ => hge1 s)
  have aeP := ae_word (S := S) hko hσ (R := R) (fun s _ => hge s)
  have aeM' := ae_word (S := S.turn) (σ := turnV (oneV σ)) hko (fun t j => hσ1 _ _) (R := R) fun t _ j => hge1 _ _
  have aeP' := ae_word (S := S.turn) (σ := turnV σ) hko (fun t j => hσ _ _) (R := R) fun t _ j => hge _ _
  obtain ⟨κ, hG, hP⟩ := dens_full (S := S) hko hσ1 e0 e1 (R := R) (fun _ _ => trivial) (aeM.mono fun c h => h.2.1)
    (aeP.mono fun c h => h.2.1)
  obtain ⟨κ', hG', hP'⟩ := dens_full (S := S.turn) (σ := turnV (oneV σ)) (τ := turnV σ) hko
    (fun t j => hσ1 _ _) e0' e1' (R := R) (fun _ _ => trivial) (aeM'.mono fun c h => h.2.1)
    (aeP'.mono fun c h => h.2.1)
  set M := chordal k (S.word (oneV σ)) with hM
  set M' := chordal k (S.turn.word (turnV (oneV σ))) with hM'
  -- the reversal of the reduced word
  have hwl : (S.red.word (redV σ)).legal := S.red.legal fun s j => by
    rcases red_cases σ s j with h | h <;> rw [h] <;> exact hσ _ _
  obtain ⟨hint, -, -, hν⟩ := rev_word hko hwl (red_atMostOne σ)
  rw [← chordal_red hk, ← chordal_red_turn hk] at hν
  rw [← chordal_red_turn hk] at hint
  have hMp : IsProbabilityMeasure M := StageLaw.isProbabilityMeasure_chordal hk (S.ordered _)
  have hEp : IsProbabilityMeasure (reverseLaw M) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 hMp
  obtain ⟨a, ha, hMa⟩ := normalize_smul hEp hν
  have hw0 : ∀ᵐ d ∂M', 0 < powers k (S.red.word (redV σ)) d := by
    filter_upwards [aeM'] with d ⟨_, _, hN⟩
    exact powers_pos _ fun s => .inl (hN s.opp trivial)
  obtain ⟨κ₀, hκ₀⟩ := dE_turned hk0 (oneV σ) σ
  have hchord : ∀ {c : Curve}, N4_5I.Good c → halfChord c := fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hwL : ∀ᵐ c ∂M, powers k (S.red.word (redV σ)) (changeEnds c) =
      Real.exp (-resB k c S (oneV σ)) := by
    filter_upwards [aeM] with c ⟨hg, _, hN⟩
    exact powers_red σ hg.1 (hchord hg) fun s => .inl (hN s trivial)
  -- measurability
  have hr : AEMeasurable (fun c => resB k c S σ) M := by
    have hs := fun s => ae_avoid (σ := oneV σ) S hko (S.legal hσ1) (s := s) (hge1 s)
    have h2 : ∀ s, AEMeasurable (fun c => resE k c (S.x s) (σ s)) M := fun s =>
      Finset.aemeasurable_fun_sum _ fun i _ => (aem_d S hko (S.legal hσ1) (hs s) i).log.const_mul _
    exact (h2 .left).add (h2 .right)
  have hE := N17_2Rev.measurable_changeEnds
  have hac : M'.map changeEnds ≪ M := by
    have h1 : M' ≪ M.map changeEnds := by
      have h3 : M.map changeEnds = a • M'.withDensity fun d => ENNReal.ofReal (powers k (S.red.word (redV σ)) d) :=
        hMa
      have h2 : M' ≪ M'.withDensity fun d => ENNReal.ofReal (powers k (S.red.word (redV σ)) d) :=
        withDensity_absolutelyContinuous' hint.aemeasurable.ennreal_ofReal
          (hw0.mono fun d hd => (ENNReal.ofReal_pos.2 hd).ne')
      rw [h3]
      refine h2.trans ?_
      refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
      rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hA
      exact (mul_eq_zero.1 hA).resolve_left (by exact_mod_cast ha.ne')
    have h4 := h1.map hE
    rw [Measure.map_map hE hE] at h4
    have h5 : changeEnds ∘ changeEnds = id := funext N6_5Fin.changeEnds_invol
    rwa [h5, Measure.map_id] at h4
  have hF' : AEMeasurable (fun d => -resB k (changeEnds d) S σ) M' :=
    ((hr.mono_ac hac).comp_measurable hE).neg
  have hid : ∀ᵐ c ∂M, -resB k (changeEnds (changeEnds c)) S σ +
      (dE k (changeEnds c) S.turn (turnV (oneV σ)) (turnV σ) + κ') =
      0 + (dE k c S (oneV σ) σ + κ) + -resB k c S (oneV σ) + (κ₀ + κ' - κ) := by
    filter_upwards [aeM] with c ⟨hg, _, hN⟩
    rw [N6_5Fin.changeEnds_invol, hκ₀ c hg.1 (hchord hg) fun s => .inl (hN s trivial)]
    ring
  obtain ⟨b, hb, h⟩ := rev_prop (F := fun _ => 0) (F' := fun d => -resB k (changeEnds d) S σ) hE (aem_of_exp hG)
    aemeasurable_const (aem_of_exp hG') hF' hint.aemeasurable hw0 hP hP' ha hMa hwL hid
  refine ⟨b, hb, ?_, ?_⟩
  · rw [hP']
    exact ((hr.mono_ac hac).comp_measurable hE).mono_ac (withDensity_absolutelyContinuous _ _)
  · simpa using h

/-- **The chord between two exchanged ends is a weighted chord of the empty word.** -/
theorem bare_law (hko : ordinary k) (hge : ∀ s j, avoid k ≤ σ s j) (h0 : ∀ s, σ s 0 = 0)
    (h1 : ∀ s, σ s (Fin.last _) = 0) : ∃ b : ℝ, 0 < b ∧
      AEMeasurable (fun c => ∏ s ∈ ({.left, .right} : Finset Side),
        Real.exp (lamE k c (S.x s) (σ s) + upsE k c s (S.x s) (σ s))) (chordal k .bare) ∧
      chordal k (S.word σ) = (chordal k .bare).withDensity fun c =>
        ENNReal.ofReal (b * ∏ s ∈ ({.left, .right} : Finset Side),
          Real.exp (lamE k c (S.x s) (σ s) + upsE k c s (S.x s) (σ s))) := by
  have hz : avoid k ≤ 0 := by unfold avoid; linarith [hko.2]
  have hB : chordal k (S.word (0 : Vals S)) = chordal k .bare := by
    refine N14_1.chordal_eq_of_cum hko.1 (S.ordered _) ?_ fun s r _ => ?_
    · exact N1_3.ordered_bare
    · rw [cum_list, cum_list, S.atSide, side_ofFn]
      have h2 : Word.bare.atSide s = [] := by cases s <;> rfl
      rw [h2, List.map_ofFn, List.sum_ofFn]
      simp only [List.map_nil, List.sum_nil]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h3 : Shp.wgt ((0 : Vals S) s) j = 0 := by
        refine Fin.cases ?_ (fun i => ?_) j <;> simp [Shp.wgt, jmp]
      exact ite_eq_right_iff.2 fun _ => h3
  have hσ : ∀ s j, -2 < σ s j := fun s j => (avoid_gt' hko).trans_le (hge s j)
  let R : Side → Prop := fun _ => True
  obtain ⟨κ, hm, hP⟩ := dens_full (S := S) (σ := 0) (τ := σ) hko (fun _ _ => by simp) (fun s => (h0 s).symm)
    (fun s => (h1 s).symm) (R := R) (fun _ _ => trivial)
    ((ae_word (S := S) hko (fun _ _ => by simp) (R := R) fun s _ j => hz).mono fun c h => h.2.1)
    ((ae_word (S := S) hko hσ (R := R) fun s _ => hge s).mono fun c h => h.2.1)
  rw [hB] at hm hP
  have hzE : ∀ c s, tE k c S s 0 = 0 := fun c s => by
    simp [tE, lamE, upsE, cstE, jmp, hExponent]
  set C : ℝ := cstE k (S.x .left) (σ .left) + cstE k (S.x .right) (σ .right) + κ with hC
  have he : ∀ c, Real.exp (dE k c S 0 σ + κ) = Real.exp C * ∏ s ∈ ({.left, .right} : Finset Side),
      Real.exp (lamE k c (S.x s) (σ s) + upsE k c s (S.x s) (σ s)) := fun c => by
    rw [Finset.prod_pair (by decide), ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold dE
    rw [hzE, hzE, hC]
    unfold tE
    ring
  simp only [he] at hm hP
  refine ⟨_, Real.exp_pos C, ?_, hP⟩
  have := hm.const_mul (Real.exp C)⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos C).ne', one_mul] using this

end IGBlueprint.Lib.N13_1Fin
