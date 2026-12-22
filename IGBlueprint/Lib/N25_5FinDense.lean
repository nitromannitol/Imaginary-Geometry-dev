import IGBlueprint.S25Bank
import LQGMetric.Field.StandardBorelDist

/-! A countable list of tests on a window which is uniformly dense with control of the supports
(Lib for node 25.5). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric TopologicalSpace
open scoped Distributions

namespace IGBlueprint.Lib.N25_5Fin

/-- The generators of the space of distributions are uniformly dense among tests. -/
theorem exists_gen_near (W : Window) (φ : Test W) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ × ℕ, ∀ z, |LQGMetric.distGen W j z - φ z| < ε := by
  obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset W φ.hasCompactSupport.isCompact
    φ.tsupport_subset
  set K : Compacts ℂ := LQGMetric.exhaustK W n with hK
  let ψ : 𝓓^{⊤}_{K}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn h)⟩
  set ι := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ (E := ℂ) (F := ℝ) (n := ⊤) (K := K) with hι
  have hopen : IsOpen {χ : 𝓓^{⊤}_{K}(ℂ, ℝ) | ‖ι (ψ - χ)‖ < ε} :=
    isOpen_lt (continuous_norm.comp (ι.continuous.comp (continuous_const.sub continuous_id)))
      continuous_const
  obtain ⟨k, hk⟩ := (LQGMetric.denseRange_denseSeqK W n).exists_mem_open hopen
    ⟨ψ, show ‖ι (ψ - ψ)‖ < ε by rw [sub_self, map_zero, norm_zero]; exact hε⟩
  refine ⟨(n, k), fun z => ?_⟩
  have h1 : |ψ z - LQGMetric.denseSeqK W n k z| ≤ ‖ι (ψ - LQGMetric.denseSeqK W n k)‖ := by
    rw [← Real.norm_eq_abs]
    exact BoundedContinuousFunction.norm_coe_le_norm (ι (ψ - LQGMetric.denseSeqK W n k)) z
  rw [abs_sub_comm]
  exact h1.trans_lt hk

/-- **The countable list.** -/
theorem exists_testList (U : Window) : ∃ φ : ℕ → Test U, ∀ O : Set ℂ, IsOpen O → O ⊆ points U →
    ∀ Φ : ℂ → ℝ, smooth Φ → HasCompactSupport Φ → tsupport Φ ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∃ i, tsupport (φ i) ⊆ O ∧ ∀ z, |φ i z - Φ z| < ε := by
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis ℂ
  have hbne : b.Nonempty := by
    obtain ⟨v, hv, -⟩ := hb.exists_subset_of_mem_open (mem_univ (0:ℂ)) isOpen_univ
    exact ⟨v, hv⟩
  obtain ⟨B, hB⟩ := hbc.exists_eq_range hbne
  have hBo : ∀ n, IsOpen (B n) := fun n => hb.isOpen (hB ▸ mem_range_self n)
  let W : Finset ℕ → Window := fun l => ⟨(⋃ n ∈ l, B n) ∩ U, (isOpen_biUnion fun n _ => hBo n).inter U.isOpen⟩
  let ψ : Finset ℕ × ℕ × ℕ → Test U := fun p =>
    ⟨LQGMetric.distGen (W p.1) p.2, (LQGMetric.distGen (W p.1) p.2).contDiff,
      (LQGMetric.distGen (W p.1) p.2).hasCompactSupport,
      (LQGMetric.distGen (W p.1) p.2).tsupport_subset.trans inter_subset_right⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ × ℕ × ℕ)
  refine ⟨fun n => ψ (e n), fun O hO hOU Φ hΦ hΦc hΦO ε hε => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : Finset ℕ, (∀ n ∈ l, B n ⊆ O) ∧ tsupport Φ ⊆ ⋃ n ∈ l, B n := by
    obtain ⟨t, ht⟩ := hΦc.isCompact.elim_finite_subcover (fun n : {n // B n ⊆ O} => B n)
      (fun n => hBo n) fun z hz => by
        obtain ⟨v, hv, hzv, hvO⟩ := hb.exists_subset_of_mem_open (hΦO hz) hO
        rw [hB] at hv
        obtain ⟨n, rfl⟩ := hv
        exact mem_iUnion.2 ⟨⟨n, hvO⟩, hzv⟩
    refine ⟨t.image Subtype.val, fun n hn => ?_, fun z hz => ?_⟩
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      exact m.2
    · obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion₂.2 ⟨m, Finset.mem_image_of_mem _ hm, hzm⟩
  let Φ' : Test (W l) := ⟨Φ, hΦ, hΦc, fun z hz => ⟨hl.2 hz, hOU (hΦO hz)⟩⟩
  obtain ⟨j, hj⟩ := exists_gen_near (W l) Φ' hε
  obtain ⟨i, hi⟩ := he (l, j)
  refine ⟨i, ?_, ?_⟩
  · show tsupport (ψ (e i)) ⊆ O
    rw [hi]
    exact (LQGMetric.distGen (W l) j).tsupport_subset.trans
      (inter_subset_left.trans (iUnion₂_subset hl.1))
  · show ∀ z, |ψ (e i) z - Φ z| < ε
    rw [hi]
    exact hj

end IGBlueprint.Lib.N25_5Fin
