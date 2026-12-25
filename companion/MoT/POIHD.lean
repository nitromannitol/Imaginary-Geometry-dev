import MoT.POIHC
import MoT.POIHA
import MoT.POIHB

/-!
# part D: the counting theorem
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIH

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The count at one time is a vector of independent Poisson variables of some means. -/
theorem count_isPC {C : ℝ≥0 → Ω → ι → ℕ}
    (zero : ∀ᵐ ω ∂P, C 0 ω = 0) (mono : ∀ᵐ ω ∂P, Monotone (path C ω))
    (stat : ∀ s t, s ≤ t → IdentDistrib (fun ω => C t ω - C s ω) (C (t - s)) P P)
    (indep : HasIndepIncrements C P)
    (small : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ δ > 0, ∀ s t, s ≤ t → t ≤ T → (t : ℝ) - s < δ → ∑ i, (C t ω i - C s ω i) ≤ 1) (t : ℝ≥0) :
    ∃ r : ι → ℝ≥0, IsPC r (fun i ω => (C t ω i : ℝ)) P := by
  have hC : ∀ t, AEMeasurable (C t) P := fun t => by simpa using (stat 0 t zero_le).aemeasurable_snd
  let u : ℕ → ℕ → ℝ≥0 := fun n k => k * (t / n)
  have hu : ∀ n, Monotone (u n) := fun n a b hab => by dsimp only [u]; gcongr
  have hu1 : ∀ n k, u n (k + 1) = u n k + t / n := fun n k => by simp only [u]; push_cast; ring
  refine isPC_of_array (hC t) (Y := fun n k ω => C (u n (k + 1)) ω - C (u n k) ω) (W := fun n => C (t / n)) ?_ ?_ ?_ ?_
  · filter_upwards [zero, mono] with ω h0 hm n hn
    have hn' : (n : ℝ≥0) ≠ 0 := by positivity
    rw [Fin.sum_univ_eq_sum_range (fun k => C (u n (k + 1)) ω - C (u n k) ω),
      Finset.sum_range_tsub (f := fun k => C (u n k) ω) (fun a b hab => hm (hu n hab))]
    have h1 : u n n = t := by simp only [u]; field_simp
    have h2 : u n 0 = 0 := by simp [u]
    rw [h1, h2, h0, tsub_zero]
  · intro n k
    have := stat (u n k) (u n (k + 1)) (hu n k.1.le_succ)
    rwa [hu1, add_tsub_cancel_left, ← hu1] at this
  · intro n
    exact indep n (fun k => u n k) fun a b hab => hu n hab
  · filter_upwards [small] with ω hs
    obtain ⟨δ, hδ, h⟩ := hs t
    have h1 : Tendsto (fun n : ℕ => (t : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [h1.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with n hn hn1 k
    have hn' : (n : ℝ≥0) ≠ 0 := by positivity
    refine h (u n k) (u n (k + 1)) (hu n k.1.le_succ) ?_ ?_
    · have h2 : u n n = t := by simp only [u]; field_simp
      rw [← h2]
      exact hu n k.2
    · rw [hu1]; push_cast; simpa using hn

/-- The increments are vectors of independent Poisson variables with means `l i * (t - s)`. -/
theorem increments_isPC {C : ℝ≥0 → Ω → ι → ℕ}
    (zero : ∀ᵐ ω ∂P, C 0 ω = 0) (mono : ∀ᵐ ω ∂P, Monotone (path C ω))
    (stat : ∀ s t, s ≤ t → IdentDistrib (fun ω => C t ω - C s ω) (C (t - s)) P P)
    (indep : HasIndepIncrements C P)
    (small : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ δ > 0, ∀ s t, s ≤ t → t ≤ T → (t : ℝ) - s < δ → ∑ i, (C t ω i - C s ω i) ≤ 1) :
    ∃ l : ι → ℝ≥0, ∀ s t, s ≤ t → IsPC (fun i => l i * (t - s)) (fun i ω => ((C t ω i - C s ω i : ℕ) : ℝ)) P := by
  have hC : ∀ t, AEMeasurable (C t) P := fun t => by simpa using (stat 0 t zero_le).aemeasurable_snd
  have hCi : ∀ t i, AEMeasurable (fun ω => (C t ω i : ℝ)) P := fun t i =>
    (Measurable.of_discrete (f := fun x : ι → ℕ => (x i : ℝ))).comp_aemeasurable (hC t)
  choose r hr using count_isPC zero mono stat indep small
  have hz : ∀ t i, P.real {ω | C t ω i = 0} = Real.exp (-r t i) := by
    intro t i
    rw [← (hr t).measure_zero (hCi t) i]
    simp only [Nat.cast_eq_zero]
  have hadd : ∀ i s t, r (s + t) i = r s i + r t i := by
    intro i s t
    have h1 : P.real {ω | C (s + t) ω i = 0} = P.real {ω | C s ω i = 0} * P.real {ω | C t ω i = 0} := by
      have h2 := indep.indepFun_sub_sub (zero_le (a := s)) (le_self_add (a := s) (b := t))
      have h3 := h2.measure_inter_preimage_eq_mul {x | x i = 0} {x | x i = 0} .of_discrete .of_discrete
      have h4 : P ((C s - C 0) ⁻¹' {x | x i = 0} ∩ (C (s + t) - C s) ⁻¹' {x | x i = 0}) = P {ω | C (s + t) ω i = 0} := by
        refine measure_congr ?_
        filter_upwards [zero, mono] with ω h0 hm
        have h5 : C s ω i ≤ C (s + t) ω i := hm (le_self_add (a := s) (b := t)) i
        apply propext
        change (C s ω i - C 0 ω i = 0 ∧ C (s + t) ω i - C s ω i = 0) ↔ C (s + t) ω i = 0
        rw [h0]
        simp only [Pi.zero_apply]
        omega
      have h6 : P ((C s - C 0) ⁻¹' {x | x i = 0}) = P {ω | C s ω i = 0} := by
        refine measure_congr ?_
        filter_upwards [zero] with ω h0
        apply propext
        change (C s ω i - C 0 ω i = 0) ↔ C s ω i = 0
        rw [h0]; simp
      have h7 : P ((C (s + t) - C s) ⁻¹' {x | x i = 0}) = P {ω | C t ω i = 0} := by
        have := (stat s (s + t) le_self_add).measure_mem_eq (s := {x | x i = 0}) .of_discrete
        rwa [add_tsub_cancel_left] at this
      rw [h4, h6, h7] at h3
      simp only [measureReal_def, h3, ENNReal.toReal_mul]
    rw [hz, hz, hz, ← Real.exp_add] at h1
    have h2 := Real.exp_injective h1
    have h3 : (r (s + t) i : ℝ) = r s i + r t i := by linarith
    exact_mod_cast h3
  refine ⟨r 1, fun s t hst θ => ?_⟩
  have h1 : ∀ i, r 1 i * (t - s) = r (t - s) i := fun i => (additive_linear (f := fun t => r t i) (hadd i) (t - s)).symm
  simp_rw [h1]
  rw [← hr (t - s) θ]
  exact ((stat s t hst).comp (Measurable.of_discrete
    (f := fun x : ι → ℕ => Complex.exp (∑ i, (θ i * x i : ℝ) * Complex.I)))).integral_eq

omit [Fintype ι] [IsProbabilityMeasure P] in
theorem hasLaw_nat {Z : Ω → ℕ} {a : ℝ≥0} (hZ : AEMeasurable Z P)
    (h : HasLaw (fun ω => (Z ω : ℝ)) ((poissonMeasure a).map (fun k : ℕ => (k : ℝ))) P) : HasLaw Z (poissonMeasure a) P := by
  refine ⟨hZ, Measure.ext_of_singleton fun k => ?_⟩
  have h1 := congrArg (fun μ : Measure ℝ => μ {(k : ℝ)}) h.map_eq
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton _),
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at h1
  rw [Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton _)]
  have e1 : (fun ω => (Z ω : ℝ)) ⁻¹' {(k : ℝ)} = Z ⁻¹' {k} := by ext ω; simp
  have e2 : (fun n : ℕ => (n : ℝ)) ⁻¹' {(k : ℝ)} = {k} := by ext n; simp
  rwa [e1, e2] at h1

omit [Fintype ι] [IsProbabilityMeasure P] in
theorem indep_nat {κ : Type*} {D : κ → Ω → ℕ} (h : iIndepFun (fun p ω => (D p ω : ℝ)) P) : iIndepFun D P := by
  refine (h.comp (fun _ x => ⌊x⌋₊) fun _ => Nat.measurable_floor).congr fun p => ae_of_all _ fun ω => ?_
  simp

/-- The increments over finitely many successive intervals are all independent. -/
theorem indep_cells {C : ℝ≥0 → Ω → ι → ℕ} {l : ι → ℝ≥0} (hCi : ∀ t i, AEMeasurable (fun ω => C t ω i) P)
    (indep : HasIndepIncrements C P)
    (h : ∀ s t, s ≤ t → IsPC (fun i => l i * (t - s)) (fun i ω => ((C t ω i - C s ω i : ℕ) : ℝ)) P)
    {m : ℕ} {e : Fin (m + 1) → ℝ≥0} (he : Monotone e) :
    iIndepFun (fun (p : Fin m × ι) ω => C (e p.1.succ) ω p.2 - C (e p.1.castSucc) ω p.2) P := by
  have hD : ∀ k i, AEMeasurable (fun ω => ((C (e (Fin.succ k)) ω i - C (e (Fin.castSucc k)) ω i : ℕ) : ℝ)) P := fun k i =>
    (Measurable.of_discrete (f := fun x : ℕ × ℕ => ((x.1 - x.2 : ℕ) : ℝ))).comp_aemeasurable ((hCi _ _).prodMk (hCi _ _))
  have h1 : iIndepFun (fun (k : Fin m) ω (i : ι) => ((C (e k.succ) ω i - C (e k.castSucc) ω i : ℕ) : ℝ)) P :=
    (indep m e he).comp (fun _ x i => (x i : ℝ)) fun _ => .of_discrete
  have h2 := isPC_prod (fun k => AEMeasurable.of_eval (hD k)) h1 (fun k => h _ _ (he (Fin.castSucc_lt_succ (i := k)).le))
  exact indep_nat (h2.iIndepFun fun p => hD p.1 p.2)

/-- The coordinates are independent as processes. -/
theorem indep_paths {C : ℝ≥0 → Ω → ι → ℕ} {l : ι → ℝ≥0} (hC : ∀ t, AEMeasurable (C t) P)
    (zero : ∀ᵐ ω ∂P, C 0 ω = 0) (mono : ∀ᵐ ω ∂P, Monotone (path C ω)) (indep : HasIndepIncrements C P)
    (h : ∀ s t, s ≤ t → IsPC (fun i => l i * (t - s)) (fun i ω => ((C t ω i - C s ω i : ℕ) : ℝ)) P) :
    iIndepFun (fun i ω => path (fun t ω => C t ω i) ω) P := by
  classical
  have hCi : ∀ t i, AEMeasurable (fun ω => C t ω i) P := fun t i => (hC t).eval i
  -- a finite set of times which contains zero
  have key : ∀ U : Finset ℝ≥0, 0 ∈ U → iIndepFun (fun i ω (u : U) => C u ω i) P := by
    intro U hU
    obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by have := Finset.card_pos.2 ⟨0, hU⟩; omega⟩
    let e := U.orderIsoOfFin hm
    have he : Monotone fun k => (e k : ℝ≥0) := fun a b hab => e.monotone hab
    have he0 : (e 0 : ℝ≥0) = 0 := by
      have h1 : e 0 ≤ ⟨0, hU⟩ := by
        have := e.monotone (Fin.zero_le (e.symm ⟨0, hU⟩))
        rwa [e.apply_symm_apply] at this
      exact le_antisymm h1 zero_le
    let D : Fin m × ι → Ω → ℕ := fun p ω => C (e p.1.succ) ω p.2 - C (e p.1.castSucc) ω p.2
    have hD : ∀ p, AEMeasurable (D p) P := fun p =>
      (Measurable.of_discrete (f := fun x : ℕ × ℕ => x.1 - x.2)).comp_aemeasurable ((hCi _ _).prodMk (hCi _ _))
    have h4 : iIndepFun D P := indep_cells hCi indep h he
    have h5 := (indep_group hD h4).comp (fun _ x (u : U) => ∑ k : Fin m, if k.castSucc < e.symm u then x k else 0)
      fun _ => .of_discrete
    refine h5.congr fun i => ?_
    filter_upwards [zero, mono] with ω h0 hmo
    funext u
    simp only [Function.comp, D]
    have h6 : ∀ j : Fin (m + 1), ∑ k : Fin m, (if k.castSucc < j then C (e k.succ) ω i - C (e k.castSucc) ω i else 0) =
        C (e j) ω i := by
      intro j
      induction j using Fin.induction with
      | zero => simp [he0, h0]
      | succ j ih =>
        have h7 : ∀ k : Fin m, (if k.castSucc < j.succ then C (e k.succ) ω i - C (e k.castSucc) ω i else 0) =
            (if k.castSucc < j.castSucc then C (e k.succ) ω i - C (e k.castSucc) ω i else 0) +
              if k = j then C (e j.succ) ω i - C (e j.castSucc) ω i else 0 := by
          intro k
          rcases lt_trichotomy k j with hk | hk | hk
          · have a1 : k.castSucc < j.succ := by rw [Fin.lt_def]; have := Fin.lt_def.1 hk; simp; omega
            have a2 : k.castSucc < j.castSucc := by simpa using hk
            simp [a1, a2, hk.ne]
          · subst hk; simp
          · have a1 : ¬ k.castSucc < j.succ := by rw [Fin.lt_def]; have := Fin.lt_def.1 hk; simp; omega
            have a2 : ¬ k.castSucc < j.castSucc := by simpa using hk.le
            simp [a1, a2, hk.ne']
        simp_rw [h7]
        rw [Finset.sum_add_distrib, ih]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact Nat.add_sub_cancel' (hmo (he (Fin.castSucc_lt_succ (i := j)).le) i)
    rw [h6]; simp
  refine iIndepFun.iIndepFun_process₀ (X := fun i t ω => C t ω i) (fun i t => hCi t i) fun I J => ?_
  let U : Finset ℝ≥0 := insert 0 (Finset.univ.biUnion J)
  have hJ : ∀ i, J i ⊆ U := fun i => (Finset.subset_biUnion_of_mem J (Finset.mem_univ i)).trans (Finset.subset_insert _ _)
  exact ((key U (Finset.mem_insert_self _ _)).precomp (g := fun i : I => (i : ι)) Subtype.val_injective).comp
    (fun i x (j : J i) => x ⟨j, hJ i j.2⟩) fun i => .of_discrete

end MoT.POIH
