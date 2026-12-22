import IGBlueprint.Lib.N4_1DiffClock
import IGBlueprint.Lib.N4_1DiffGap
import IGBlueprint.Lib.N4_1DiffTwo

/-! # Node 4.1, fact 5: pieces of a test with common protected stops on the two sides

`exists_family`: a test `χ` of the middle cap is cut at level `k` into pieces of diameter below
`1 / (k + 1)`; each piece has a stop `T` of the side of `A` and the corresponding stop `T' = s T` of
the side of `B`, protecting the pushed piece on both sides, and almost surely every point which is
not swallowed at a time `u < σ` is in the end only in pieces stopped after `u`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Integrand IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ}
  {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {σ : Ω → ℝ≥0} {Y : Ω → Stage}
  {s : Ω → ℝ≥0 → ℝ≥0} {f : Ω → ℝ≥0 → ℂ → ℂ} {Q : Measure Ω} {G : Filtration ℝ≥0 mΩ}
  {Z : Ω → Stage} {β γ : ℝ≥0 → Ω → ℝ}

/-- A small closed ball around a point which is not swallowed is not swallowed. -/
theorem exists_ball_disjoint (hN : N.valid) (hA : A.valid N) {a : Stage} (ha : Reg a) {t : ℝ≥0} {y : ℂ}
    (hy : y ∈ points N.middle.inside) (hya : localCoord A.embed y ∉ a.toDrive.hull t) :
    ∃ ε > 0, Metric.closedBall y ε ⊆ points N.middle.inside ∧
      ∀ y' ∈ Metric.closedBall y ε, localCoord A.embed y' ∉ a.toDrive.hull t := by
  have ho : IsOpen (QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver t) :=
    QuantumZipper.FwdHolo.isOpen_compl_fwdHull (continuous_realDriver ha.W) t.coe_nonneg
  have hV : IsOpen (points N.middle.inside) := N.middle.inside.isOpen
  have h1 : localCoord A.embed ⁻¹' (QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver t) ∈
      𝓝 y := ((continuousOn_coord hN hA).continuousAt (hV.mem_nhds hy)).preimage_mem_nhds
    (ho.mem_nhds ⟨coord_mem hN hA hy, hya⟩)
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (hV.mem_nhds hy) h1)
  exact ⟨ε, hε, fun y' hy' => (hsub hy').1, fun y' hy' => (hsub hy').2.2⟩

theorem exists_family (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hX : Good q A.word P F X β) (h : ImageFamily N A B l r K P F X σ Y s f)
    (hm : Matched q N A B l r K P F X σ s f Q G Z γ) (χ : Test N.middle.inside) :
    ∃ (ι : ℕ → Type) (_ : ∀ k, Fintype (ι k)) (χ' : ∀ k, ι k → Test N.middle.inside)
      (T T' : ∀ k, ι k → Ω → ℝ≥0),
      (∀ k z, ∑ i, χ' k i z = χ z) ∧ (∀ k z, ∑ i, |χ' k i z| = |χ z|) ∧
      (∀ k i, Guard P F A.word X β (localCoord A.embed '' tsupport (χ' k i)) (T k i)) ∧
      (∀ k i, Guard Q G B.word Z γ (localCoord B.embed '' tsupport (χ' k i)) (T' k i)) ∧
      (∀ᵐ ω ∂P, ∀ k i, T k i ω ≤ σ ω ∧ T' k i ω = s ω (T k i ω)) ∧
      ∀ᵐ ω ∂P, ∀ y ∈ points N.middle.inside, ∀ u < σ ω,
        localCoord A.embed y ∉ (X ω).toDrive.hull u → ∀ᶠ k in atTop, ∀ i, χ' k i y ≠ 0 → u < T k i ω := by
  have hCA := ev_of_good hX
  have hCB := ev_of_good hm.good
  obtain ⟨GA, hGA, hexA⟩ := exists_guard_levels hCA hq hA.1
  obtain ⟨GB, hGB, hexB⟩ := exists_guard_levels hCB hq hB.1
  choose ι hι χ' h1 h2 h3 using fun k : ℕ =>
    exists_pieces χ (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  -- the compact sets of the pieces in the two coordinates
  have hV : ∀ k i, tsupport (χ' k i) ⊆ points N.middle.inside := fun k i => (χ' k i).tsupport_subset
  have hcA : ∀ k i, IsCompact (localCoord A.embed '' tsupport (χ' k i)) := fun k i =>
    IsCompact.image_of_continuousOn (χ' k i).hasCompactSupport ((continuousOn_coord hN hA).mono (hV k i))
  have hcB : ∀ k i, IsCompact (localCoord B.embed '' tsupport (χ' k i)) := fun k i =>
    IsCompact.image_of_continuousOn (χ' k i).hasCompactSupport ((continuousOn_coord hN hB).mono (hV k i))
  have hHA : ∀ k i, localCoord A.embed '' tsupport (χ' k i) ⊆ QuantumZipper.H := fun k i => by
    rintro _ ⟨y, hy, rfl⟩; exact coord_mem hN hA (hV k i hy)
  have hHB : ∀ k i, localCoord B.embed '' tsupport (χ' k i) ⊆ QuantumZipper.H := fun k i => by
    rintro _ ⟨y, hy, rfl⟩; exact coord_mem hN hB (hV k i hy)
  have hgA := fun k i => hGA k _ (hcA k i) (hHA k i)
  have hgB := fun k i => hGB k _ (hcB k i) (hHB k i)
  choose T T' hT hT' hTT using fun k i => exists_pair h hm (hgA k i).1 (hgB k i).1
  have hae : ∀ᵐ ω ∂P, ∀ k i, T k i ω ≤ σ ω ∧ T' k i ω = s ω (T k i ω) ∧
      T k i ω ≤ GA k (localCoord A.embed '' tsupport (χ' k i)) ω ∧
      T' k i ω ≤ GB k (localCoord B.embed '' tsupport (χ' k i)) ω ∧
      ∀ t ≤ σ ω, t ≤ GA k (localCoord A.embed '' tsupport (χ' k i)) ω →
        s ω t ≤ GB k (localCoord B.embed '' tsupport (χ' k i)) ω → t ≤ T k i ω :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun i => hTT k i
  refine ⟨ι, hι, χ', T, T', h1, h2, fun k i => ?_, fun k i => ?_, ?_, ?_⟩
  · refine (hgA k i).inf (hHA k i) hCA (hT k i) ?_
    filter_upwards [hTT k i] with ω hω using hω.2.2.1
  · refine (hgB k i).inf (hHB k i) hCB (hT' k i) ?_
    refine hm.ac.ae_le ?_
    filter_upwards [hTT k i] with ω hω using hω.2.2.2.1
  · filter_upwards [hae] with ω hω k i using ⟨(hω k i).1, (hω k i).2.1⟩
  · filter_upwards [hae, hexA, hm.ac'.ae_le hexB, hm.ac'.ae_le hm.chart, ae_traced hX,
      hm.ac'.ae_le (ae_traced hm.good)] with ω hω hA' hB' hch htA htB y hy u hu hyu
    have ha := reg_of_traced htA
    obtain ⟨t, hut, htσ, hyt⟩ := exists_gt_notMem_hull hu (coord_mem hN hA hy) hyu
    obtain ⟨ε, hε, hbV, hbA⟩ := exists_ball_disjoint hN hA ha hy hyt
    have hball : IsCompact (Metric.closedBall y ε) := isCompact_closedBall y ε
    have hlifeA : (t : ℝ≥0∞) < drvζ X ω := lt_of_lt_of_le (by exact_mod_cast htσ) hch.life
    have hlifeB : (s ω t : ℝ≥0∞) < drvζ Z ω := by
      refine lt_of_lt_of_le ?_ hch.life'
      exact_mod_cast hch.mono htσ.le self_mem_Iic htσ
    obtain ⟨n, hn⟩ := hA' t hlifeA (localCoord A.embed '' Metric.closedBall y ε)
      (hball.image_of_continuousOn ((continuousOn_coord hN hA).mono hbV))
      (by rintro _ ⟨y', hy', rfl⟩; exact coord_mem hN hA (hbV hy'))
      (Set.disjoint_left.2 (by rintro _ ⟨y', hy', rfl⟩ h'; exact hbA y' hy' h'))
    obtain ⟨n', hn'⟩ := hB' (s ω t) hlifeB (localCoord B.embed '' Metric.closedBall y ε)
      (hball.image_of_continuousOn ((continuousOn_coord hN hB).mono hbV))
      (by rintro _ ⟨y', hy', rfl⟩; exact coord_mem hN hB (hbV hy'))
      (Set.disjoint_left.2 (by
        rintro _ ⟨y', hy', rfl⟩ h'
        exact gap_hull hN hch htσ.le (hbV hy') (hbA y' hy') h'))
    obtain ⟨n'', hn''⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop n', eventually_ge_atTop n''] with k k1 k2 k3
      i hi
    have hsub : tsupport (χ' k i) ⊆ Metric.closedBall y ε := fun y' hy' => by
      have h4 := (h3 k i).2 y' hy' y (subset_tsupport _ hi)
      refine Metric.mem_closedBall.2 (h4.le.trans (le_trans ?_ hn''.le))
      exact one_div_le_one_div_of_le (by positivity) (by
        have : (n'' : ℝ) ≤ k := by exact_mod_cast k3
        linarith)
    exact hut.trans_le ((hω k i).2.2.2.2 t htσ.le (hn k k1 _ (image_mono hsub))
      (hn' k k2 _ (image_mono hsub)))

end IGBlueprint.Lib.N4_1Diff
