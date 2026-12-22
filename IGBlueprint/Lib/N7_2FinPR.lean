import IGBlueprint.Lib.N7_2FinPT
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 7.2: the reversal of the weighted law of a profile

`part_rev`: if every legal word with at most one separated mark on each shore is reversed by powers
of the side derivatives, the reversed weighted law of a profile is proportional to the weighted law
of the turned profile, for arbitrary signs of the wall values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {p : Profile} {k : ℝ}

/-- The powers are positive when the exchanged marks have pockets. -/
theorem powers_pos {S : Shp} (σ : Vals S) {d : Curve}
    (hN : ∀ s, Nrm d s.opp ∨ IsEmpty (Fin (S.n s))) : 0 < powers k (S.word σ) d := by
  have h : ∀ s, 0 < sideTilt k (S.side σ s) d := by
    intro s
    unfold sideTilt
    refine Finset.prod_pos fun i _ => ?_
    have hi : (S.side σ s).get i ∈ S.side σ s := List.get_mem _ _
    rcases List.mem_cons.1 hi with h | h
    · show 0 < if ((S.side σ s).get i).1 = 0 then _ else _
      rw [h]; simp
    · obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
      rcases hN s with hN | hN
      · simp only [← hj, ray_ne (S.mem s j), ite_false]
        exact Real.rpow_pos_of_pos (hN.sideD_pos (neg_inv_ray (S.mem s j))) _
      · exact hN.elim j
  exact mul_pos (h .right) (h .left)

/-- A normalized measure of total mass one is a positive multiple. -/
theorem normalize_smul {X : Type} [MeasurableSpace X] {ν μ : Measure X}
    (hν : IsProbabilityMeasure ν) (h : ν = normalize μ) : ∃ a : ℝ≥0, 0 < a ∧ ν = a • μ := by
  have h1 : (μ univ)⁻¹ * μ univ = 1 := by
    have h2 : ν univ = 1 := measure_univ
    rw [h] at h2
    exact h2
  have h0 : μ univ ≠ 0 := fun h' => by rw [h', mul_zero] at h1; exact zero_ne_one h1
  have ht : μ univ ≠ ⊤ := fun h' => by
    rw [h', ENNReal.inv_top, zero_mul] at h1; exact zero_ne_one h1
  refine ⟨(μ univ)⁻¹.toNNReal, ENNReal.toNNReal_pos (ENNReal.inv_ne_zero.2 ht)
    (ENNReal.inv_ne_top.2 h0), ?_⟩
  rw [h, normalize]
  conv_lhs => rw [← ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h0)]
  rfl

theorem aem_of_exp {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (h : AEMeasurable (fun x => Real.exp (f x)) μ) : AEMeasurable f μ := by
  simpa only [Real.log_exp] using h.log

/-- **The reversal of the weighted law.** -/
theorem part_rev (hko : ordinary k) (hp : p.valid)
    (hrev : ∀ w : Word, w.legal → w.atMostOne → ReversalByPowers k w) :
    proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) := by
  have hk := hko.1
  have hk0 := hk.ne'
  set S := shpP p hp with hS
  set σ : Vals S := valP p hp k abs with hσdef
  have hσ : ∀ s j, -2 < σ s j := protected_gt hk hp
  have hge : ∀ s, p.required s → ∀ j, avoid k ≤ σ s j := fun s h => protected_ge hp h
  have hσ1 : ∀ s j, -2 < oneV σ s j := fun s j => by
    rcases one_cases σ s j with h | h <;> rw [h] <;> exact hσ _ _
  have hge1 : ∀ s, p.required s → ∀ j, avoid k ≤ oneV σ s j := fun s hs j => by
    rcases one_cases σ s j with h | h <;> rw [h] <;> exact hge _ hs _
  have hge' : ∀ t, p.turned.required t → ∀ j, avoid k ≤ turnV σ t j := fun t h j =>
    hge _ ((turned_req p t).1 h) _
  have hge1' : ∀ t, p.turned.required t → ∀ j, avoid k ≤ turnV (oneV σ) t j := fun t h j =>
    hge1 _ ((turned_req p t).1 h) _
  have heq : ∀ s, ¬ p.required s → oneV σ s = σ s := fun s h => funext fun j => by
    have hr : ∀ j, σ s j = p.r := fun j => by simp [hσdef, valP, gP, h]
    rcases one_cases σ s j with h | h <;> rw [h, hr, hr]
  have hne : ∀ s, oneV σ s ≠ σ s → p.required s := fun s h => by
    by_contra h'; exact h (heq s h')
  have hne' : ∀ t, turnV (oneV σ) t ≠ turnV σ t → p.turned.required t := fun t h => by
    by_contra h'
    exact h (funext fun j => congrFun (heq _ fun h2 => h' ((turned_req p t).2 h2)) _)
  have e0 : ∀ s, oneV σ s 0 = σ s 0 := fun s => oneS_zero _
  have e1 : ∀ s, oneV σ s (Fin.last _) = σ s (Fin.last _) := fun s => oneS_last _
  have e0' : ∀ t, turnV (oneV σ) t 0 = turnV σ t 0 := fun t => by
    show oneV σ t.opp (Fin.rev 0) = σ t.opp (Fin.rev 0)
    rw [Fin.rev_zero]; exact e1 _
  have e1' : ∀ t, turnV (oneV σ) t (Fin.last _) = turnV σ t (Fin.last _) := fun t => by
    show oneV σ t.opp (Fin.rev (Fin.last _)) = σ t.opp (Fin.rev (Fin.last _))
    rw [Fin.rev_last]; exact e0 _
  have aeM := ae_word (S := S) hko hσ1 hge1
  have aeP := ae_word (S := S) hko hσ hge
  have aeM' := ae_word (S := S.turn) (σ := turnV (oneV σ)) hko (fun t j => hσ1 _ _) hge1'
  have aeP' := ae_word (S := S.turn) (σ := turnV σ) hko (fun t j => hσ _ _) hge'
  obtain ⟨κ, hG, hP⟩ := dens_full (S := S) hko hσ1 e0 e1 hne (aeM.mono fun c h => h.2.1)
    (aeP.mono fun c h => h.2.1)
  obtain ⟨κ', hG', hP'⟩ := dens_full (S := S.turn) (σ := turnV (oneV σ)) (τ := turnV σ) hko
    (fun t j => hσ1 _ _) e0' e1' hne' (aeM'.mono fun c h => h.2.1) (aeP'.mono fun c h => h.2.1)
  set M := chordal k (S.word (oneV σ)) with hM
  set M' := chordal k (S.turn.word (turnV (oneV σ))) with hM'
  have hF : AEMeasurable (denE k p) M := aem_denE hko hp hσ1 hge1
  have hF' : AEMeasurable (denE k p.turned) M' := by
    have h1 := aem_denE hko (turned_valid hp) (protected_gt hk (turned_valid hp))
      fun _ h => protected_ge (turned_valid hp) h
    rw [protected_turned hp, hP'] at h1
    exact h1.mono_ac (withDensity_absolutelyContinuous' hG'.ennreal_ofReal
      (ae_of_all _ fun c => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'))
  -- the reversal of the reduced word
  have hempty : ∀ s, ¬ p.required s → IsEmpty (Fin (S.n s)) := fun s h => empty_of hp h
  have hwl : (S.red.word (redV σ)).legal := S.red.legal fun s j => by
    rcases red_cases σ s j with h | h <;> rw [h] <;> exact hσ _ _
  obtain ⟨hint, -, -, hν⟩ := hrev _ hwl (red_atMostOne σ)
  rw [← chordal_red hk, ← chordal_red_turn hk] at hν
  rw [← chordal_red_turn hk] at hint
  have hMp : IsProbabilityMeasure M := StageLaw.isProbabilityMeasure_chordal hk (S.ordered _)
  have hEp : IsProbabilityMeasure (reverseLaw M) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 hMp
  obtain ⟨a, ha, hMa⟩ := normalize_smul hEp hν
  have hw0 : ∀ᵐ d ∂M', 0 < powers k (S.red.word (redV σ)) d := by
    filter_upwards [aeM'] with d ⟨_, _, hN⟩
    refine powers_pos _ fun s => ?_
    by_cases h : p.required s
    · exact .inl (hN s.opp ((turned_req p s.opp).2 (by rwa [opp_opp])))
    · refine .inr ⟨fun i => ?_⟩
      obtain ⟨j, -⟩ := fstX_mem (S.x s) i
      exact (hempty s h).elim j
  obtain ⟨κ₀, hκ₀⟩ := dE_turned hk0 (oneV σ) σ
  have hchord : ∀ {c : Curve}, N4_5I.Good c → halfChord c := fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hwL : ∀ᵐ c ∂M, powers k (S.red.word (redV σ)) (changeEnds c) =
      Real.exp (-resB k c S (oneV σ)) := by
    filter_upwards [aeM] with c ⟨hg, _, hN⟩
    refine powers_red σ hg.1 (hchord hg) fun s => ?_
    by_cases h : p.required s
    · exact .inl (hN s h)
    · exact .inr (hempty s h)
  have hid : ∀ᵐ c ∂M, denE k p.turned (changeEnds c) +
      (dE k (changeEnds c) S.turn (turnV (oneV σ)) (turnV σ) + κ') =
      denE k p c + (dE k c S (oneV σ) σ + κ) + -resB k c S (oneV σ) + (κ₀ + κ' - κ) := by
    filter_upwards [aeM] with c ⟨hg, _, hN⟩
    rw [denE_turned hk0 hp hg.1 (hchord hg) hN, hκ₀ c hg.1 (hchord hg) fun s => ?_]
    · ring
    · by_cases h : p.required s
      · exact .inl (hN s h)
      · exact .inr (heq s h)
  obtain ⟨b, hb, h⟩ := rev_prop N17_2Rev.measurable_changeEnds (aem_of_exp hG) hF (aem_of_exp hG')
    hF' hint.aemeasurable hw0 hP hP' ha hMa hwL hid
  refine ⟨b, hb, ?_⟩
  rw [weighted_eq hko hp, weighted_eq hko (turned_valid hp), protected_turned hp]
  exact h

end IGBlueprint.Lib.N7_2Fin
