import IGBlueprint.Lib.N51_3FinLgo

/-!
# Node 51.3: few components of the complement cross an annulus

`few_cross`: let `X` be a compact set which is a finite union of connected sets such that those of them which meet the middle circle stay in the
annulus. Then the number of bounded components of the complement which cross the annulus is at most the number of these sets plus one.
The differences of the logarithms of `z - a` given by the components are constant on each piece; an integer relation between them gives a logarithm of a
product of powers `∏ (z - v i)^(c i)`, which does not exist.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N51_3Fin

open QuantumZipper.CA.Topo

theorem few_cross {ι κ : Type} [Fintype ι] [Fintype κ] {X : Set ℂ} (hX : IsCompact X) {P : κ → Set ℂ} (hP : ∀ k, IsPreconnected (P k))
    (hPX : ∀ k, P k ⊆ X) (hcov : X ⊆ ⋃ k, P k) {a : ℂ} {r1 ρ r2 : ℝ} (hr1 : r1 < ρ) (hr2 : ρ < r2)
    (hsm : ∀ k, (∃ z ∈ P k, ‖z - a‖ = ρ) → ∀ z ∈ P k, r1 ≤ ‖z - a‖ ∧ ‖z - a‖ < r2) {v w : ι → ℂ} (hv : ∀ i, ‖v i - a‖ < r1)
    (hw : ∀ i, r2 ≤ ‖w i - a‖) (hvX : ∀ i, v i ∉ X) (hvw : ∀ i, w i ∈ connectedComponentIn Xᶜ (v i))
    (hb : ∀ i, Bornology.IsBounded (connectedComponentIn Xᶜ (v i))) (hne : ∀ i j, i ≠ j → v j ∉ connectedComponentIn Xᶜ (v i)) :
    Fintype.card ι ≤ Fintype.card κ + 1 := by
  classical
  by_contra! hcard
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h2π := two_pi_I_ne_zero'
  have hwX : ∀ i, w i ∉ X := fun i => connectedComponentIn_subset _ _ (hvw i)
  choose g hg hge using fun i => hasLogOn_of_not_separates hX (hvw i)
  choose l hl hle using fun i => log_ball (hw i)
  choose m hm hme using fun i => log_out (hv i)
  simp only at hge hle hme
  have nv : ∀ i, ∀ z ∈ X, z - v i ≠ 0 := fun i z hz e => hvX i (sub_eq_zero.1 e ▸ hz)
  have nw : ∀ i, ∀ z ∈ X, z - w i ≠ 0 := fun i z hz e => hwX i (sub_eq_zero.1 e ▸ hz)
  have na : ∀ z, r1 ≤ ‖z - a‖ → z - a ≠ 0 := fun z hz e => by
    rw [e, norm_zero] at hz; linarith [norm_nonneg (v i0 - a), hv i0]
  -- the logarithms of `z - a` in the annulus
  let F : ι → ℂ → ℂ := fun i z => g i z + l i z - m i z
  have hin : ∀ i, ∀ z ∈ X, ‖z - a‖ < r2 → exp (g i z + l i z) = z - v i := fun i z hz h => by
    rw [exp_add, hge i z hz, hle i z (by rwa [mem_ball, dist_eq_norm])]
    field_simp [nw i z hz]
  have hFe : ∀ i, ∀ z ∈ X, r1 ≤ ‖z - a‖ → ‖z - a‖ < r2 → exp (F i z) = z - a := fun i z hz h h' => by
    show exp (g i z + l i z - m i z) = _
    rw [exp_sub, hin i z hz h', hme i z h]
    field_simp [nv i z hz, na z h]
  have hY : ∀ k, (∃ z ∈ P k, ‖z - a‖ = ρ) → ∀ i, ContinuousOn (F i) (P k) := fun k hk i =>
    (((hg i).mono (hPX k)).add ((hl i).mono fun z hz => by rw [mem_ball, dist_eq_norm]; exact (hsm k hk z hz).2)).sub
      ((hm i).mono fun z hz => (hsm k hk z hz).1)
  have hN : ∀ i k, ∃ n : ℤ, (∃ z ∈ P k, ‖z - a‖ = ρ) → ∀ z ∈ P k, F i z - F i0 z = n * (2 * π * I) := by
    intro i k
    by_cases hk : ∃ z ∈ P k, ‖z - a‖ = ρ
    · obtain ⟨p, hp, hp'⟩ := id hk
      have e1 : ∀ i, ∀ z ∈ P k, exp (F i z) = z - a := fun i z hz => hFe i z (hPX k hz) (hsm k hk z hz).1 (hsm k hk z hz).2
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((e1 i p hp).trans (e1 i0 p hp).symm)
      refine ⟨n, fun _ z hz => ?_⟩
      rw [QuantumZipper.FieldLawler.flts_sub_const (hP k) (hY k hk i) (hY k hk i0) (fun z hz => (e1 i z hz).trans (e1 i0 z hz).symm) hz hp, hn]
      ring
    · exact ⟨0, fun h => absurd h hk⟩
  choose N hN using hN
  -- an integer relation
  let M : ι → Option κ → ℤ := fun i o => o.elim 1 (N i)
  have hdep : ¬ LinearIndependent ℤ M := fun h => by
    have := h.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_option] at this
    omega
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have key : ∀ c : ι → ℤ, ∑ i, c i • M i = 0 → 0 < c j → False := by
    intro c hc hj
    have c0 : ∑ i, c i = 0 := by
      have := congrFun hc none
      simpa [M] using this
    have cN : ∀ k, ∑ i, c i * N i k = 0 := fun k => by
      have := congrFun hc (some k)
      simpa [M] using this
    have c0' : ∑ i, (c i : ℂ) = 0 := by exact_mod_cast c0
    have cN' : ∀ k, ∑ i, (c i : ℂ) * N i k = 0 := fun k => by exact_mod_cast cN k
    -- on the middle circle the two definitions agree
    have hmid : ∀ z ∈ X, ‖z - a‖ = ρ → ∑ i, (c i : ℂ) * (g i z + l i z) = ∑ i, (c i : ℂ) * m i z := by
      intro z hz hzρ
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hz)
      have h1 : ∀ i, g i z + l i z = m i z + F i0 z + N i k * (2 * π * I) := fun i => by
        have := hN i k ⟨z, hk, hzρ⟩ z hk
        show _ = _
        rw [← this]; show _ = m i z + F i0 z + (g i z + l i z - m i z - F i0 z); ring
      calc ∑ i, (c i : ℂ) * (g i z + l i z) = ∑ i, ((c i : ℂ) * m i z + (c i : ℂ) * F i0 z + (c i : ℂ) * N i k * (2 * π * I)) :=
            Finset.sum_congr rfl fun i _ => by rw [h1 i]; ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, c0', cN' k]; ring
    let G : ℂ → ℂ := fun z => if ‖z - a‖ ≤ ρ then ∑ i, (c i : ℂ) * (g i z + l i z) else ∑ i, (c i : ℂ) * m i z
    have hGo : ∀ z ∈ X, ρ ≤ ‖z - a‖ → G z = ∑ i, (c i : ℂ) * m i z := fun z hz h => by
      show (if _ then _ else _) = _
      split_ifs with h'
      · exact hmid z hz (le_antisymm h' h)
      · rfl
    have hGi : ∀ z, ‖z - a‖ ≤ ρ → G z = ∑ i, (c i : ℂ) * (g i z + l i z) := fun z h => if_pos h
    have hnc : Continuous fun z : ℂ => ‖z - a‖ := by fun_prop
    have hGc : ContinuousOn G X := by
      have h1 : ContinuousOn G (X ∩ {z | ‖z - a‖ ≤ ρ}) := by
        refine ContinuousOn.congr ?_ fun z hz => hGi z hz.2
        refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (((hg i).mono inter_subset_left).add ((hl i).mono fun z hz => ?_))
        rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hz.2 hr2
      have h2 : ContinuousOn G (X ∩ {z | ρ ≤ ‖z - a‖}) := by
        refine ContinuousOn.congr ?_ fun z hz => hGo z hz.1 hz.2
        exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ((hm i).mono fun z hz => hr1.le.trans hz.2)
      have h3 := h1.union_of_isClosed h2 (hX.isClosed.inter (isClosed_le hnc continuous_const)) (hX.isClosed.inter (isClosed_le continuous_const hnc))
      refine h3.mono fun z hz => ?_
      rcases le_total ‖z - a‖ ρ with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    have hsum : ∀ y : ι → ℂ, exp (∑ i, (c i : ℂ) * y i) = ∏ i, exp (y i) ^ c i := fun y => by
      rw [exp_sum]; exact Finset.prod_congr rfl fun i _ => exp_int_mul _ _
    have hGe : ∀ z ∈ X, exp (G z) = ∏ i, (z - v i) ^ c i := by
      intro z hz
      rcases le_total ‖z - a‖ ρ with h | h
      · rw [hGi z h, hsum]
        exact Finset.prod_congr rfl fun i _ => by rw [hin i z hz (h.trans_lt hr2)]
      · have hza := na z (hr1.le.trans h)
        rw [hGo z hz h, hsum]
        have h1 : ∏ i, (z - a) ^ c i = 1 := by
          have := hsum fun _ => Complex.log (z - a)
          rw [← Finset.sum_mul, c0', zero_mul, exp_zero] at this
          rw [this]
          exact Finset.prod_congr rfl fun i _ => by rw [exp_log hza]
        have h2 : ∏ i, exp (m i z) ^ c i = (∏ i, (z - v i) ^ c i) / ∏ i, (z - a) ^ c i := by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun i _ => by rw [hme i z (hr1.le.trans h), div_zpow]
        rw [h2, h1, div_one]
    -- the contradiction at the component `j`
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hj.le
    have hn0 : n ≠ 0 := by rintro rfl; rw [hn] at hj; exact lt_irrefl _ hj
    have hcl : ∀ i, i ≠ j → v i ∉ closure (connectedComponentIn Xᶜ (v j)) := fun i hij h => by
      have h1 : IsOpen (connectedComponentIn Xᶜ (v j)) := hX.isClosed.isOpen_compl.connectedComponentIn
      have h2 := frontier_connectedComponentIn_compl_subset hX.isClosed (v j)
      exact hvX i (h2 (by rw [h1.frontier_eq]; exact ⟨h, hne j i hij.symm⟩))
    refine no_log (q := fun z => ∏ i ∈ Finset.univ.erase j, (z - v i) ^ c i) hn0 hX.isClosed (hvX j) (hb j) ?_ ?_ ⟨G, hGc, fun z hz => ?_⟩
    · refine continuousOn_finsetProd _ fun i hi => ContinuousOn.zpow₀ (by fun_prop) _ fun z hz => Or.inl ?_
      exact sub_ne_zero.2 fun e => hcl i (Finset.ne_of_mem_erase hi) (e ▸ hz)
    · intro z hz
      exact Finset.prod_ne_zero_iff.2 fun i hi => zpow_ne_zero _ (sub_ne_zero.2 fun e => hcl i (Finset.ne_of_mem_erase hi) (e ▸ hz))
    · rw [hGe z hz, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hn]
      simp only [Int.ofNat_eq_natCast, zpow_natCast]
  rcases lt_or_gt_of_ne hj with h | h
  · refine key (fun i => -c i) ?_ (by simpa using h)
    simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
  · exact key c hc h

end IGBlueprint.Lib.N51_3Fin
