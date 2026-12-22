import IGBlueprint.Lib.N7_2FinPR
import IGBlueprint.Lib.N7_2FinOne
import IGBlueprint.Lib.N7_2FinEnds
import IGBlueprint.Lib.N6_5FinRev

/-!
# One-sided reversal: changing the inner weights

Two words with the same marks, the same first and the same last partial sum on every shore, and all
partial sums of the changed shores at least `avoid k`: if one of them is reversed by powers of the
side derivatives, so is the other one (`rev_of_rev`). This is the density of node 7.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin

variable {k : ℝ} {S : Shp}

/-- A positive multiple of a weighted probability law with positive weight is a tilt. -/
theorem tilt_of_nn {Z : Type} [MeasurableSpace Z] {μ ν : Measure Z} [IsProbabilityMeasure ν]
    {f : Z → ℝ} (hf : AEMeasurable f μ) (f0 : ∀ᵐ z ∂μ, 0 < f z) {C : ℝ≥0∞}
    (C0 : C ≠ 0) (h : ν = C • μ.withDensity fun z => ENNReal.ofReal (f z)) : IsTilt ν μ f := by
  set g : Z → ℝ := fun z => if 0 < hf.mk f z then hf.mk f z else 1 with hg
  have hgm : Measurable g := Measurable.ite (measurableSet_lt measurable_const hf.measurable_mk)
    hf.measurable_mk measurable_const
  have hgp : ∀ z, 0 < g z := fun z => by
    by_cases h : 0 < hf.mk f z
    · simp only [hg, h, ite_true]
    · simp only [hg, h, ite_false]; exact one_pos
  have hgf : ∀ᵐ z ∂μ, g z = f z := by
    filter_upwards [f0, hf.ae_eq_mk] with z h1 h2
    have : 0 < hf.mk f z := h2 ▸ h1
    simp only [hg, this, ite_true]; exact h2.symm
  refine N6_5Fin.tilt_of_smul hgm hgp hgf C0 (h.trans ?_)
  congr 1
  exact withDensity_congr_ae (hgf.mono fun z hz => by
    show ENNReal.ofReal (f z) = ENNReal.ofReal (g z); rw [hz])

theorem rev_of_rev (hko : ordinary k) {σ τ : Vals S} (hσ : ∀ s j, -2 < σ s j)
    (hτ : ∀ s j, -2 < τ s j) (h0 : ∀ s, σ s 0 = τ s 0)
    (h1 : ∀ s, σ s (Fin.last _) = τ s (Fin.last _))
    (hge : ∀ s, IsEmpty (Fin (S.n s)) ∨ ∀ j, avoid k ≤ σ s j ∧ avoid k ≤ τ s j)
    (h : ReversalByPowers k (S.word σ)) : ReversalByPowers k (S.word τ) := by
  have hk := hko.1
  have hk0 := hk.ne'
  let R : Side → Prop := fun s => ¬ IsEmpty (Fin (S.n s))
  let R' : Side → Prop := fun t => R t.opp
  have hR1 : ∀ s, R s → ∀ j, avoid k ≤ σ s j := fun s hs j => ((hge s).resolve_left hs j).1
  have hR2 : ∀ s, R s → ∀ j, avoid k ≤ τ s j := fun s hs j => ((hge s).resolve_left hs j).2
  have hne : ∀ s, σ s ≠ τ s → R s := fun s h' he => h' (funext fun j => by
    rcases Fin.eq_zero_or_eq_succ j with h2 | ⟨i, -⟩
    · rw [h2]; exact h0 s
    · exact he.elim i)
  have hne' : ∀ t, turnV σ t ≠ turnV τ t → R' t := fun t h' => by
    refine hne _ fun he => h' (funext fun j => congrFun he _)
  have e0' : ∀ t, turnV σ t 0 = turnV τ t 0 := fun t => by
    show σ t.opp (Fin.rev 0) = τ t.opp (Fin.rev 0)
    rw [Fin.rev_zero]; exact h1 _
  have e1' : ∀ t, turnV σ t (Fin.last _) = turnV τ t (Fin.last _) := fun t => by
    show σ t.opp (Fin.rev (Fin.last _)) = τ t.opp (Fin.rev (Fin.last _))
    rw [Fin.rev_last]; exact h0 _
  have aeM := ae_word (S := S) (R := R) hko hσ hR1
  have aeP := ae_word (S := S) (R := R) hko hτ hR2
  have aeM' := ae_word (S := S.turn) (σ := turnV σ) (R := R') hko (fun t j => hσ _ _)
    fun t ht j => hR1 _ ht _
  have aeP' := ae_word (S := S.turn) (σ := turnV τ) (R := R') hko (fun t j => hτ _ _)
    fun t ht j => hR2 _ ht _
  obtain ⟨κ, hG, hP⟩ := dens_full (S := S) hko hσ h0 h1 hne (aeM.mono fun c h => h.2.1)
    (aeP.mono fun c h => h.2.1)
  obtain ⟨κ', hG', hP'⟩ := dens_full (S := S.turn) (σ := turnV σ) (τ := turnV τ) hko
    (fun t j => hσ _ _) e0' e1' hne' (aeM'.mono fun c h => h.2.1) (aeP'.mono fun c h => h.2.1)
  set M := chordal k (S.word σ) with hM
  set M' := chordal k (S.turn.word (turnV σ)) with hM'
  obtain ⟨hint, -, -, hν⟩ := h
  rw [check_word] at hν hint
  have hMp : IsProbabilityMeasure M := StageLaw.isProbabilityMeasure_chordal hk (S.ordered _)
  have hEp : IsProbabilityMeasure (reverseLaw M) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 hMp
  have hPp : IsProbabilityMeasure (reverseLaw (chordal k (S.word τ))) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2
      (StageLaw.isProbabilityMeasure_chordal hk (S.ordered _))
  obtain ⟨a, ha, hMa⟩ := normalize_smul hEp hν
  have hN' : ∀ {d : Curve}, (∀ s, R' s → Nrm d s) → ∀ s, Nrm d s.opp ∨ IsEmpty (Fin (S.n s)) := by
    intro d hd s
    by_cases hs : IsEmpty (Fin (S.n s))
    · exact .inr hs
    · exact .inl (hd s.opp (by show ¬ IsEmpty _; rwa [opp_opp]))
  have hw0 : ∀ (υ : Vals S), ∀ᵐ d ∂M', 0 < powers k (S.word υ) d := fun υ =>
    aeM'.mono fun d hd => powers_pos _ (hN' hd.2.2)
  obtain ⟨κ₀, hκ₀⟩ := dE_turned hk0 σ τ
  have hchord : ∀ {c : Curve}, N4_5I.Good c → halfChord c := fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hN : ∀ {c : Curve}, (∀ s, R s → Nrm c s) → ∀ s, Nrm c s ∨ IsEmpty (Fin (S.n s)) := by
    intro c hc s
    by_cases hs : IsEmpty (Fin (S.n s))
    · exact .inr hs
    · exact .inl (hc s hs)
  have hpw : ∀ (υ : Vals S), ∀ᵐ c ∂M, powers k (S.word υ) (changeEnds c) =
      Real.exp (-resB k c S υ) := fun υ => by
    filter_upwards [aeM] with c ⟨hg, _, hc⟩
    have a1 := tilt_word (k := k) υ hg.1 (hchord hg) .right (hN hc .right)
    have a2 := tilt_word (k := k) υ hg.1 (hchord hg) .left (hN hc .left)
    show sideTilt k (S.side υ .right) _ * sideTilt k (S.side υ .left) _ = _
    rw [a1, a2, ← Real.exp_add, resB]
    congr 1; ring
  -- the factor of the second word
  have hF' : AEMeasurable (fun d => Real.log (powers k (S.word τ) d)) M' := by
    have h1 : AEMeasurable (N6_5Fin.Gv k (S.word τ)) M' := (N6_5Fin.measurable_Gv _ _).aemeasurable
    refine (h1.congr ?_).log
    have hl : (S.turn.word (turnV σ)).legal := S.turn.legal fun t j => hσ _ _
    exact (N6_5Fin.ae_clear hko hl (S.word τ)).mono fun x hx => hx.powers
  have hid : ∀ᵐ c ∂M, Real.log (powers k (S.word τ) (changeEnds c)) +
      (dE k (changeEnds c) S.turn (turnV σ) (turnV τ) + κ') =
      0 + (dE k c S σ τ + κ) + -resB k c S σ + (κ₀ + κ' - κ) := by
    filter_upwards [aeM, hpw τ] with c ⟨hg, _, hc⟩ h2
    rw [h2, Real.log_exp, hκ₀ c hg.1 (hchord hg) fun s => ?_]
    · ring
    · by_cases hs : R s
      · exact .inl (hc s hs)
      · exact .inr (not_not.1 fun h' => hs (hne s h'))
  obtain ⟨b, hb, h⟩ := rev_prop N17_2Rev.measurable_changeEnds (aem_of_exp hG)
    (F := fun _ => 0) aemeasurable_const (aem_of_exp hG')
    hF' hint.aemeasurable (hw0 σ) hP hP' ha hMa (hpw σ) hid
  have e1 : (chordal k (S.word τ)).withDensity (fun _ => ENNReal.ofReal (Real.exp 0)) =
      chordal k (S.word τ) := by simp
  rw [e1] at h
  have hac : chordal k (S.turn.word (turnV τ)) ≪ M' := by
    rw [hP']; exact withDensity_absolutelyContinuous _ _
  have h3 : ∀ᵐ d ∂chordal k (S.turn.word (turnV τ)), 0 < powers k (S.word τ) d := hac.ae_le (hw0 τ)
  unfold ReversalByPowers
  rw [check_word]
  refine tilt_of_nn ?_ h3 (C := b) (by exact_mod_cast hb.ne') (h.trans ?_)
  · have := (hF'.mono_ac hac).exp
    refine this.congr (h3.mono fun d hd => ?_)
    simp only [Real.exp_log hd]
  · congr 1
    exact withDensity_congr_ae (h3.mono fun d hd => by simp only [Real.exp_log hd])

end IGBlueprint.Lib.ExtYuOne
