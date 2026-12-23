import IGBlueprint.Lib.N4_1DiffSide

/-! # Node 4.1, fact 5: the difference of the tested means is the gap of the active means

`main : MeanDiff`. The tested means `M`, `M'` of the two sides at the final stops `σ`, `s σ` are given
by Brownian integrals of the Poisson kernels (`HasMean`). No relation between the two Brownian motions
is used. A test `χ` of the middle cap is cut into small pieces, each with one stop, read on the two
sides, at which the piece is at a positive distance from the hull (`exists_family`). At such a stop
the tested mean of each side is the integral of its active mean, and the difference of the two is the
integral of the gap (`integral_gap_eq`). As the pieces shrink, the sums of each side tend in measure to
the tested means at the final stops (`tendsto_side`: the energy of the remainder tends to zero), and
the gaps tend to the gap at the final stops, also at the swallowed points, by the linear bound
`GapLinear` (`tendsto_gap_sum`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Integrand IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

/-- **Fact 5 of the split of node 4.1.** -/
theorem main : IGBlueprint.Lib.N4_1Parts.MeanDiff := by
  intro q N A B l r K hq hN hA hB _ Ω mΩ P F X β σ Y s f Q G Z γ hX hI hm hgap M M' hM hM' χ
  obtain ⟨PA, a1, a2, a3, a4, a5⟩ := exists_push hN hA q
  obtain ⟨PB, b1, b2, b3, b4, b5⟩ := exists_push hN hB q
  obtain ⟨ι, hι, χ', T, T', h1, h2, h3, h4, h5, h6⟩ := exists_family hq hN hA hB hX hI hm χ
  have hCA := ev_of_good hX
  have hCB := ev_of_good hm.good
  have hσ' : Stops Q G fun ω => s ω (σ ω) :=
    (hm.stops σ _ (measurable_stop hI.stop) (measurable_end hI)
      (Eventually.of_forall fun ω => ⟨le_rfl, rfl⟩)).1 hI.stop
  -- the side of `A`
  have hSA := tendsto_side (g := localCoord A.embed) (V := N.middle.inside) hq hX hI.stop a3 a4
    (fun k => a5 χ (χ' k) (h1 k) (h2 k)) h3
    (fun k i => by filter_upwards [h5] with ω hω using (hω k i).1) h6 (hM (PA χ))
  -- the side of `B`
  have hSB := tendsto_side (g := localCoord B.embed) (V := N.middle.inside) hq hm.good hσ' b3 b4
    (fun k => b5 χ (χ' k) (h1 k) (h2 k)) h4
    (fun k i => by
      filter_upwards [hm.ac.ae_le h5, hm.chart] with ω hω hch
      rw [(hω k i).2]
      exact hch.mono.monotoneOn (hω k i).1 self_mem_Iic (hω k i).1)
    (by
      filter_upwards [hm.ac.ae_le h5, hm.chart, hm.ac.ae_le h6] with ω hω hch h6ω y hy u hu hyu
      have hIVT : u ∈ s ω '' Icc 0 (σ ω) :=
        intermediate_value_Icc zero_le (hch.cont.mono Icc_subset_Iic_self)
          ⟨by rw [hch.zero]; exact zero_le, hu.le⟩
      obtain ⟨u₀, hu₀, rfl⟩ := hIVT
      have hu₀σ : u₀ < σ ω := (hch.mono.lt_iff_lt hu₀.2 self_mem_Iic).1 hu
      have hya : localCoord A.embed y ∉ (X ω).toDrive.hull u₀ := fun h' =>
        hyu ((hch.hull u₀ hu₀.2 y (middle_subset_outer hN hy)).1 h')
      filter_upwards [h6ω y hy u₀ hu₀σ hya] with k hk i hi
      rw [(hω k i).2]
      exact hch.mono hu₀.2 (hω k i).1 (hk i hi)) (hM' (PB χ))
  -- a common subsequence along which both sides converge almost surely
  obtain ⟨n₁, hn₁, hA1⟩ := hSA.exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, hB1⟩ := (hSB.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  have hTA : ∀ᵐ ω ∂P, ∀ k i, ∀ z ∈ localCoord A.embed '' tsupport (χ' k i),
      z ∉ (X ω).toDrive.hull (T k i ω) := ae_all_iff.2 fun k => ae_all_iff.2 fun i =>
    (h3 k i).notMem hCA (by
      rintro _ ⟨y, hy, rfl⟩; exact coord_mem hN hA ((χ' k i).tsupport_subset hy))
  have hTB : ∀ᵐ ω ∂Q, ∀ k i, ∀ z ∈ localCoord B.embed '' tsupport (χ' k i),
      z ∉ (Z ω).toDrive.hull (T' k i ω) := ae_all_iff.2 fun k => ae_all_iff.2 fun i =>
    (h4 k i).notMem hCB (by
      rintro _ ⟨y, hy, rfl⟩; exact coord_mem hN hB ((χ' k i).tsupport_subset hy))
  filter_upwards [hm.ac.ae_le hA1, hB1, hm.ac.ae_le hTA, hTB, hm.ac.ae_le h5, hm.ac.ae_le h6, hm.chart,
    hgap, hm.ac.ae_le (ae_traced hX), ae_traced hm.good] with ω cA cB sA sB hω h6ω hch hgω tA tB
  have ha := reg_of_traced tA
  have hb := reg_of_traced tB
  have hsafe : ∀ k i, ∀ y ∈ tsupport (χ' k i), localCoord A.embed y ∉ (X ω).toDrive.hull (T k i ω) :=
    fun k i y hy => sA k i _ ⟨y, hy, rfl⟩
  have hlim := tendsto_gap_sum (q := q) hN hA hB ha hb hch hgω χ h1 h2 (fun k i => (hω k i).1) hsafe h6ω
  -- the gaps of the pieces are the differences of the tested active means
  have hsumInt : ∀ (g : ℂ → ℝ), ContinuousOn g (points N.middle.inside) → ∀ k,
      ∑ i, ∫ y, g y * χ' k i y = ∫ y, g y * χ y := fun g hg k => by
    rw [← integral_finsetSum _ fun i _ =>
      integrable_mul_test (χ' k i) (hg.mono (χ' k i).tsupport_subset)]
    congr 1
    funext y
    rw [← Finset.mul_sum, h1]
  have hB2 := hsumInt (fun y => -chi q * B.arg y) (continuousOn_const.mul (continuousOn_arg hN hB))
  have hA2 := hsumInt (fun y => -chi q * A.arg y) (continuousOn_const.mul (continuousOn_arg hN hA))
  have key : ∀ k, ∑ i, ∫ y, meanGap q A B (X ω) (Z ω) (T k i ω) (s ω (T k i ω)) y * χ' k i y =
      ((∑ i, cmT q B.word Z (T' k i) (PB (χ' k i)) ω) + ∫ y, -chi q * B.arg y * χ y) -
      ((∑ i, cmT q A.word X (T k i) (PA (χ' k i)) ω) + ∫ y, -chi q * A.arg y * χ y) := fun k => by
    rw [← hB2 k, ← hA2 k, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(integral_gap_eq hN hA hB ha hb hch (hω k i).1 (χ' k i) (hsafe k i)).2,
      cmT_eq_active ha fun z hz => sA k i z (a3 _ hz), cmT_eq_active hb fun z hz => sB k i z (b3 _ hz),
      a2, b2, (hω k i).2]
  have hsub : Tendsto (fun j => n₁ (n₂ j)) atTop atTop := hn₁.tendsto_atTop.comp hn₂.tendsto_atTop
  have l1 := hlim.comp hsub
  have l2 := (cB.add_const (∫ y, -chi q * B.arg y * χ y)).sub
    ((cA.comp hn₂.tendsto_atTop).add_const (∫ y, -chi q * A.arg y * χ y))
  rw [a1, b1]
  refine tendsto_nhds_unique l2 (l1.congr fun j => ?_)
  exact key (n₁ (n₂ j))

end IGBlueprint.Lib.N4_1Diff
