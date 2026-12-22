import Mathlib

/-!
Passage from identities on the finite winner sets to an identity at a fixed time.

The sets `E n i` (`i ≤ n`) are disjoint for each `n`; on `E n i` a conditional expectation for the
restricted measure is known, and its value tends to `c` as `n → ∞`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N34_2

theorem condExp_of_winners {Ω : Type*} (J : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] (hJ : J ≤ mΩ) (Y c : Ω → ℂ)
    (hY : AEStronglyMeasurable Y Q) (hYb : ∀ x, ‖Y x‖ ≤ 1)
    (hc : StronglyMeasurable[J] c) (hcb : ∀ x, ‖c x‖ ≤ 1)
    (S : Set Ω) (hS : MeasurableSet[J] S)
    (E : ℕ → ℕ → Set Ω) (hE : ∀ n i, i ≤ n → MeasurableSet (E n i))
    (hdisj : ∀ᵐ x ∂Q, ∀ n i k, i ≤ n → k ≤ n → x ∈ E n i → x ∈ E n k → i = k)
    (J' : ℕ → ℕ → MeasurableSpace Ω) (hJ' : ∀ n i, i ≤ n → J' n i ≤ mΩ)
    (hJJ : ∀ n i, i ≤ n → J ≤ J' n i)
    (V : ℕ → ℕ → Ω → Prop) (cu : ℕ → ℕ → Ω → ℂ)
    (hcu : ∀ n i, i ≤ n → ∀ᵐ x ∂Q.restrict (E n i),
      V n i x → ((Q.restrict (E n i))[Y|J' n i]) x = cu n i x)
    (hlim : ∀ᵐ x ∂Q, x ∈ S → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ i, i ≤ n ∧ x ∈ E n i ∧ V n i x ∧ ‖cu n i x - c x‖ < ε) :
    ∀ᵐ x ∂Q, x ∈ S → (Q[Y|J]) x = c x := by
  have hSm : MeasurableSet S := hJ S hS
  have hcm : StronglyMeasurable c := hc.mono hJ
  have hYi : Integrable Y Q :=
    (integrable_const (1 : ℝ)).mono' hY (ae_of_all _ hYb)
  have hci : Integrable c Q :=
    (integrable_const (1 : ℝ)).mono' hcm.aestronglyMeasurable (ae_of_all _ hcb)
  have hdi : Integrable (fun x => Y x - c x) Q := hYi.sub hci
  -- the conditional expectations on the winner sets
  set F : ℕ → ℕ → Ω → ℂ := fun n i => (Q.restrict (E n i))[Y|J' n i] with hF
  set g : ℕ → ℕ → Ω → ℂ := fun n i => (E n i).indicator (fun x => F n i x - c x) with hg
  set D : ℕ → Ω → ℂ := fun n x => ∑ i ∈ Finset.range (n+1), g n i x with hD
  set U : ℕ → Set Ω := fun n => ⋃ i ∈ Finset.range (n+1), E n i with hU
  have hle (n i : ℕ) (hi : i ∈ Finset.range (n+1)) : i ≤ n :=
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hUm (n : ℕ) : MeasurableSet (U n) :=
    Finset.measurableSet_biUnion _ fun i hi => hE n i (hle n i hi)
  have hFm (n i : ℕ) (hi : i ≤ n) : StronglyMeasurable (F n i) :=
    (stronglyMeasurable_condExp (m := J' n i)).mono (hJ' n i hi)
  have hgm (n i : ℕ) (hi : i ≤ n) : StronglyMeasurable (g n i) :=
    ((hFm n i hi).sub hcm).indicator (hE n i hi)
  have hFb : ∀ᵐ x ∂Q, ∀ n i, i ≤ n → x ∈ E n i → ‖F n i x‖ ≤ 1 := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro i
    by_cases hi : i ≤ n
    · have h : ∀ᵐ x ∂Q.restrict (E n i), ‖F n i x‖ ≤ 1 :=
        ae_bdd_norm_condExp_of_ae_bdd_norm (m := J' n i) (ae_of_all _ hYb)
      filter_upwards [(ae_restrict_iff' (hE n i hi)).1 h] with x hx _ hm
      exact hx hm
    · exact ae_of_all _ fun x h => (hi h).elim
  have hgb : ∀ᵐ x ∂Q, ∀ n i, i ≤ n → ‖g n i x‖ ≤ 2 := by
    filter_upwards [hFb] with x hx n i hi
    by_cases hm : x ∈ E n i
    · rw [hg]
      simp only [indicator_of_mem hm]
      exact (norm_sub_le _ _).trans (by linarith [hx n i hi hm, hcb x])
    · rw [hg]
      simp [indicator_of_notMem hm]
  have hDb : ∀ᵐ x ∂Q, ∀ n, ‖D n x‖ ≤ 2 := by
    filter_upwards [hgb, hdisj] with x hx hdx n
    by_cases hm : ∃ i ∈ Finset.range (n+1), x ∈ E n i
    · obtain ⟨i, hi, hxi⟩ := hm
      have : D n x = g n i x := by
        refine Finset.sum_eq_single i (fun k hk hki => ?_) (fun h => (h hi).elim)
        refine indicator_of_notMem (fun hxk => hki ?_) _
        exact hdx n k i (hle n k hk) (hle n i hi) hxk hxi
      rw [this]
      exact hx n i (hle n i hi)
    · have : D n x = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        exact indicator_of_notMem (fun hxk => hm ⟨k, hk, hxk⟩) _
      rw [this]; simp
  have hcuQ : ∀ᵐ x ∂Q, ∀ n i, i ≤ n → x ∈ E n i → V n i x → F n i x = cu n i x := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro i
    by_cases hi : i ≤ n
    · filter_upwards [(ae_restrict_iff' (hE n i hi)).1 (hcu n i hi)] with x hx _ hm hv
      exact hx hm hv
    · exact ae_of_all _ fun x h => (hi h).elim
  have key : ∀ B : Set Ω, MeasurableSet[J] B →
      ∫ x in B ∩ S, (Y x - c x) ∂Q = 0 := by
    intro B hB
    set A := B ∩ S with hA
    have hAJ : MeasurableSet[J] A := hB.inter hS
    have hAm : MeasurableSet A := hJ A hAJ
    have hterm (n i : ℕ) (hi : i ≤ n) :
        ∫ x in A, g n i x ∂Q = ∫ x in A, (E n i).indicator (fun x => Y x - c x) x ∂Q := by
      rw [hg]
      simp only []
      rw [setIntegral_indicator (hE n i hi), setIntegral_indicator (hE n i hi)]
      have hr : Q.restrict (A ∩ E n i) = (Q.restrict (E n i)).restrict A :=
        (Measure.restrict_restrict hAm).symm
      rw [hr]
      have hFi : Integrable (F n i) (Q.restrict (E n i)) := integrable_condExp
      have hcE : Integrable c (Q.restrict (E n i)) := hci.restrict
      have hYE : Integrable Y (Q.restrict (E n i)) := hYi.restrict
      rw [integral_sub hFi.restrict hcE.restrict, integral_sub hYE.restrict hcE.restrict]
      congr 1
      exact setIntegral_condExp (hJ' n i hi) hYE (hJJ n i hi A hAJ)
    have hsum (n : ℕ) : ∫ x in A, D n x ∂Q = ∫ x in A, (U n).indicator (fun x => Y x - c x) x ∂Q := by
      have hgi (i : ℕ) (hi : i ∈ Finset.range (n+1)) : Integrable (g n i) (Q.restrict A) := by
        refine Integrable.restrict ?_
        refine (integrable_const (2 : ℝ)).mono' (hgm n i (hle n i hi)).aestronglyMeasurable ?_
        filter_upwards [hgb] with x hx using hx n i (hle n i hi)
      have hind (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
          Integrable ((E n i).indicator (fun x => Y x - c x)) (Q.restrict A) :=
        (hdi.indicator (hE n i (hle n i hi))).restrict
      rw [hD]
      simp only []
      rw [integral_finsetSum _ hgi,
        Finset.sum_congr rfl fun i hi => hterm n i (hle n i hi), ← integral_finsetSum _ hind]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hdisj] with x hdx
      rw [hU]
      simp only []
      by_cases hm : ∃ i ∈ Finset.range (n+1), x ∈ E n i
      · obtain ⟨i, hi, hxi⟩ := hm
        have hxU : x ∈ ⋃ i ∈ Finset.range (n+1), E n i := mem_biUnion (s := (Finset.range (n+1) : Set ℕ)) hi hxi
        rw [indicator_of_mem hxU]
        refine (Finset.sum_eq_single i (fun k hk hki => ?_) (fun h => (h hi).elim)).trans
          (indicator_of_mem hxi _)
        refine indicator_of_notMem (fun hxk => hki ?_) _
        exact hdx n k i (hle n k hk) (hle n i hi) hxk hxi
      · have hxU : x ∉ ⋃ i ∈ Finset.range (n+1), E n i := by
          rw [mem_iUnion₂]
          rintro ⟨i, hi, hxi⟩
          exact hm ⟨i, hi, hxi⟩
        rw [indicator_of_notMem hxU]
        exact Finset.sum_eq_zero fun k hk =>
          indicator_of_notMem (fun hxk => hm ⟨k, hk, hxk⟩) _
    -- the two limits
    have hwin : ∀ᵐ x ∂Q.restrict A, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∃ i, i ≤ n ∧ x ∈ E n i ∧ V n i x ∧ ‖cu n i x - c x‖ < ε := by
      filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem hAm] with x hx hxA
      exact hx hxA.2
    have h1 : Tendsto (fun n => ∫ x in A, D n x ∂Q) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (μ := Q.restrict A) (F := D)
        (f := fun _ => (0 : ℂ)) (fun _ => (2 : ℝ))
        (fun n => (Finset.stronglyMeasurable_sum (f := g n) (Finset.range (n+1))
          fun i hi => hgm n i (hle n i hi)).aestronglyMeasurable.congr
            (ae_of_all _ fun x => by rw [hD]; simp [Finset.sum_apply]))
        (integrable_const _)
        (fun n => ae_restrict_of_ae (hDb.mono fun x hx => hx n)) ?_
      · simpa using h
      filter_upwards [hwin, ae_restrict_of_ae hdisj, ae_restrict_of_ae hcuQ] with x hx hdx hcx
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hx ε hε] with n hn
      obtain ⟨i, hi, hxi, hv, hlt⟩ := hn
      have hir : i ∈ Finset.range (n+1) := Finset.mem_range.2 (Nat.lt_succ_iff.2 hi)
      have : D n x = g n i x := by
        refine Finset.sum_eq_single i (fun k hk hki => ?_) (fun h => (h hir).elim)
        refine indicator_of_notMem (fun hxk => hki ?_) _
        exact hdx n k i (hle n k hk) hi hxk hxi
      rw [dist_zero_right, this, hg]
      simp only [indicator_of_mem hxi]
      rw [hcx n i hi hxi hv]
      exact hlt
    have h2 : Tendsto (fun n => ∫ x in A, (U n).indicator (fun x => Y x - c x) x ∂Q) atTop
        (𝓝 (∫ x in A, (Y x - c x) ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun n => (hdi.indicator (hUm n)).aestronglyMeasurable.restrict) (integrable_const _)
        (fun n => ae_of_all _ fun x => ?_) ?_
      · refine (norm_indicator_le_norm_self _ _).trans ?_
        exact (norm_sub_le _ _).trans (by linarith [hYb x, hcb x])
      filter_upwards [hwin] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx 1 one_pos] with n hn
      obtain ⟨i, hi, hxi, -, -⟩ := hn
      have hxU : x ∈ U n := by
        rw [hU]
        exact mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_iff.2 hi), hxi⟩
      rw [indicator_of_mem hxU]
    exact tendsto_nhds_unique h2 (h1.congr hsum)
  have hmain : S.indicator c =ᵐ[Q] Q[S.indicator Y|J] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hJ (hYi.indicator hSm)
      (fun B _ _ => (hci.indicator hSm).integrableOn) (fun B hB _ => ?_)
      (hc.indicator hS).aestronglyMeasurable
    have h := key B hB
    rw [integral_sub hYi.restrict hci.restrict, sub_eq_zero] at h
    rw [setIntegral_indicator hSm, setIntegral_indicator hSm, h]
  filter_upwards [hmain, condExp_indicator (m := J) hYi hS] with x h1 h2 hx
  rw [h2, indicator_of_mem hx, indicator_of_mem hx] at h1
  exact h1.symm

/-- The same passage without a bound on the limit: the bound follows from the winner sets. -/
theorem condExp_of_winners' {Ω : Type*} (J : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] (hJ : J ≤ mΩ) (Y c : Ω → ℂ)
    (hY : AEStronglyMeasurable Y Q) (hYb : ∀ x, ‖Y x‖ ≤ 1) (hc : StronglyMeasurable[J] c)
    (S : Set Ω) (hS : MeasurableSet[J] S)
    (E : ℕ → ℕ → Set Ω) (hE : ∀ n i, i ≤ n → MeasurableSet (E n i))
    (hdisj : ∀ᵐ x ∂Q, ∀ n i k, i ≤ n → k ≤ n → x ∈ E n i → x ∈ E n k → i = k)
    (J' : ℕ → ℕ → MeasurableSpace Ω) (hJ' : ∀ n i, i ≤ n → J' n i ≤ mΩ)
    (hJJ : ∀ n i, i ≤ n → J ≤ J' n i)
    (V : ℕ → ℕ → Ω → Prop) (cu : ℕ → ℕ → Ω → ℂ)
    (hcu : ∀ n i, i ≤ n → ∀ᵐ x ∂Q.restrict (E n i),
      V n i x → ((Q.restrict (E n i))[Y|J' n i]) x = cu n i x)
    (hlim : ∀ᵐ x ∂Q, x ∈ S → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ i, i ≤ n ∧ x ∈ E n i ∧ V n i x ∧ ‖cu n i x - c x‖ < ε) :
    ∀ᵐ x ∂Q, x ∈ S → (Q[Y|J]) x = c x := by
  have hb : ∀ᵐ x ∂Q, x ∈ S → ‖c x‖ ≤ 1 := by
    have h1 : ∀ᵐ x ∂Q, ∀ n i, i ≤ n → x ∈ E n i → V n i x → ‖cu n i x‖ ≤ 1 := by
      rw [ae_all_iff]; intro n
      rw [ae_all_iff]; intro i
      by_cases hi : i ≤ n
      · have h : ∀ᵐ x ∂Q.restrict (E n i), ‖((Q.restrict (E n i))[Y|J' n i]) x‖ ≤ 1 :=
          ae_bdd_norm_condExp_of_ae_bdd_norm (m := J' n i) (ae_of_all _ hYb)
        filter_upwards [(ae_restrict_iff' (hE n i hi)).1 h,
          (ae_restrict_iff' (hE n i hi)).1 (hcu n i hi)] with x hx hx' _ hm hv
        rw [← hx' hm hv]
        exact hx hm
      · exact ae_of_all _ fun x h => (hi h).elim
    filter_upwards [hlim, h1] with x hx h1x hxS
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨n, i, hi, hm, hv, hlt⟩ := (hx hxS ε hε).exists
    calc ‖c x‖ = ‖cu n i x - (cu n i x - c x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖cu n i x‖ + ‖cu n i x - c x‖ := norm_sub_le _ _
      _ < 1 + ε := add_lt_add_of_le_of_lt (h1x n i hi hm hv) hlt
  set c' : Ω → ℂ := fun x => if ‖c x‖ ≤ 1 then c x else 0 with hc'
  have hc'm : StronglyMeasurable[J] c' := by
    refine StronglyMeasurable.ite ?_ hc stronglyMeasurable_const
    exact measurableSet_le hc.norm.measurable measurable_const
  have hc'b (x : Ω) : ‖c' x‖ ≤ 1 := by
    rw [hc']
    dsimp only
    split_ifs with h
    · exact h
    · simp
  have h := condExp_of_winners J Q hJ Y c' hY hYb hc'm hc'b S hS E hE hdisj J' hJ' hJJ V cu hcu (by
    filter_upwards [hlim, hb] with x hx hbx hxS
    have he : c' x = c x := if_pos (hbx hxS)
    rw [he]
    exact hx hxS)
  filter_upwards [h, hb] with x hx hbx hxS
  rw [hx hxS]
  exact if_pos (hbx hxS)

end IGBlueprint.Lib.N34_2
