import IGBlueprint.Lib.ExtMillerWuMi
import IGBlueprint.Lib.ExtMillerWuMt
import IGBlueprint.Lib.N6_5FinRead

/-!
# Miller–Wu, intersection dimension: the upper bound for one curve given the other
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region

variable {c y : Curve}

/-- A small set in a covered piece has a small image. -/
theorem Cvr.dim {F : ℂ → ℂ} {α a : ℝ} {J : Set ℝ} (h : Cvr F α a J) : ∃ (M : ℕ) (l r : GI M → ℝ) (d : GI M → ℝ≥0∞),
    (∀ p, l p < r p) ∧ ∑' p, d p * ENNReal.ofReal ((r p - l p) ^ α) ≠ ∞ ∧
    ∀ K, Small l r d K → dimH ((fun s : ℝ => F s) '' (K ∩ J)) ≤ ENNReal.ofReal a := by
  obtain ⟨M, l, r, d, h1, h2, h3⟩ := h
  refine ⟨M, l, r, d, h1, h2, fun K ⟨C, A, δ, hC, hK, hA⟩ => ?_⟩
  have hsub : (fun s : ℝ => F s) '' (K ∩ J) ⊆ (fun s : ℝ => F s) '' C ∪ ⋃ j, (fun s : ℝ => F s) '' (A j ∩ J) := by
    rintro _ ⟨s, ⟨hs, hJ⟩, rfl⟩
    rcases hK hs with h | h
    · exact Or.inl ⟨s, h, rfl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨j, s, ⟨hj, hJ⟩, rfl⟩)
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union, dimH_iUnion, dimH_countable (hC.image _)]
  refine max_le zero_le (iSup_le fun j => h3 _ inter_subset_right (δ j) (hA j).1 ?_)
  refine ne_top_of_le_ne_top (hA j).2 (ENNReal.tsum_le_tsum fun i => ?_)
  refine indicator_le_indicator_of_subset ?_ (fun _ => zero_le) i
  rintro i ⟨h4, x, h5, h6⟩
  exact ⟨h4, x, h5.1, h6⟩

/-- **The common points in the chosen charts.** -/
theorem meet_rep (hg : Good c) (h : Pasted c y .right) {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (hm : z ∈ c.finiteTrace ∩ y.finiteTrace) : ∃ i : Disks .right c, ∃ x : ℝ, x < 0 ∧
      localCoord (representative i).chart x = z ∧ x ∈ ((representative i).branch y).realTrace := by
  obtain ⟨t, ht, he⟩ : pt z ∈ c.run '' unitInterval := hm.1
  have hn : t ∉ contacts .right c := fun hc => shore_not_H hc.2 hz he
  obtain ⟨p, hp, hs, hI⟩ := interval_exists hg ht hn
  obtain ⟨hq, hqs, hd⟩ := rep_info (diskOf hp hs)
  have h1 : t ∈ Icc (representative (diskOf hp hs)).first (representative (diskOf hp hs)).last := by
    rw [← run_mem hq hg.1 ht, hd]
    exact (run_mem hp hg.1 ht).2 (Ioo_subset_Icc_self hI)
  obtain ⟨k1, k2⟩ := left_contacts hq hqs
  have h2 : t ∈ Ioo (representative (diskOf hp hs)).first (representative (diskOf hp hs)).last :=
    ⟨lt_of_le_of_ne h1.1 fun h => hn (h ▸ k1), lt_of_le_of_ne h1.2 fun h => hn (h ▸ k2)⟩
  obtain ⟨x, h3, h4, h5⟩ := meet_at hg h hz hq hqs h2 he hm.2
  exact ⟨_, x, h3, h4, h5⟩

/-- **The upper bound for one curve given the other.** -/
theorem upper_given {k ρ a : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hρ : -2 < ρ) (hρ₂ : k / 2 - 4 < ρ)
    (hρ₃ : ρ < k / 2 - 2) (ha : 0 < a) (hg : Good c) {w : ℝ≥0 → ℝ} {η : ℝ → ℂ} (hD : Drv c w η) (hS : Sums (al k ρ) a w η)
    {wt : Word} (hwt : wt.legal) {P : Measure Curve} (hP : HolderLaw k wt .right ρ c P) :
    ∀ᵐ y ∂P, dimH (c.finiteTrace ∩ y.finiteTrace ∩ QuantumZipper.H) ≤ ENNReal.ofReal a := by
  obtain ⟨hP1, hP2, hP3, -⟩ := hP
  have hcd := countable_disks (σ := .right) hg
  have hα : 0 ≤ al k ρ := by
    unfold al
    have h1 : 0 < ρ + 2 := by linarith
    have h2 : 0 < ρ + 4 - k / 2 := by linarith
    positivity
  have key : ∀ i : Disks .right c, ∀ᵐ y ∂P, dimH ((fun s : ℝ => localCoord (representative i).chart s) ''
      (((representative i).branch y).realTrace ∩ Iio 0 ∩ {s | localCoord (representative i).chart s ∈ QuantumZipper.H})) ≤
        ENNReal.ofReal a := fun i => by
    obtain ⟨hp, hs, -⟩ := rep_info i
    set p := representative i
    have K := pk_of_pocket hg hp hD.tr
    obtain ⟨v, hv, hlaw⟩ := hP3 p hp hs
    obtain ⟨hvl, hvr⟩ := armWord_spec hwt hρ i
    have hlaw' : P.map p.branch = chordal k (armWord wt ρ i) := by
      rw [hlaw.2]; exact N6_5Fin.reads_chordal hk hv hvr
    have hcum : ∀ r, 0 ≤ r → (armWord wt ρ i).cum .left r = ρ := fun r hr => by
      have := hvr.2.1 r hr
      rwa [show p.side.opp = .left by rw [hs]; rfl] at this
    set U : Set ℝ := {s | localCoord p.chart s ∈ QuantumZipper.H} with hU
    have hcov : ∀ s : U, ∃ J ∈ 𝓝 (s : ℝ), Cvr (localCoord p.chart) (al k ρ) a J := fun s =>
      K.cover hD.smp hD.wc (fun t => by simp) hα ha s.2 hS
    choose J hJn hJ using hcov
    obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun s : U => interior (J s)) fun s => isOpen_interior
    have hTc' := hTc.to_subtype
    choose M l r d h1 h2 h3 using fun s => (hJ s).dim
    have hsm : ∀ᵐ c' ∂chordal k (armWord wt ρ i), ∀ s : T, Small (l s) (r s) (d s) (c'.realTrace ∩ Iio 0) :=
      ae_all_iff.2 fun s => chordal_small_neg hk hk4 hρ hρ₂ hρ₃ hvl hcum (h1 s) (d s) (h2 s)
    rw [← hlaw'] at hsm
    filter_upwards [ae_of_ae_map hlaw.1 hsm] with y hy
    have hsub : (fun s : ℝ => localCoord p.chart s) '' ((p.branch y).realTrace ∩ Iio 0 ∩ U) ⊆
        ⋃ s : T, (fun s : ℝ => localCoord p.chart s) '' ((p.branch y).realTrace ∩ Iio 0 ∩ J s) := by
      rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
      have h4 : s ∈ ⋃ s ∈ T, interior (J s) := by
        rw [hT]; exact mem_iUnion.2 ⟨⟨s, hs2⟩, mem_interior_iff_mem_nhds.2 (hJn ⟨s, hs2⟩)⟩
      obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 h4
      exact mem_iUnion.2 ⟨⟨t, ht⟩, s, ⟨hs1, interior_subset hst⟩, rfl⟩
    refine (dimH_mono hsub).trans ?_
    rw [dimH_iUnion]
    exact iSup_le fun s => h3 s _ (hy s)
  filter_upwards [hP2, ae_all_iff.2 key] with y h1 h2
  have hsub : c.finiteTrace ∩ y.finiteTrace ∩ QuantumZipper.H ⊆ ⋃ i : Disks .right c,
      (fun s : ℝ => localCoord (representative i).chart s) ''
      (((representative i).branch y).realTrace ∩ Iio 0 ∩ {s | localCoord (representative i).chart s ∈ QuantumZipper.H}) := by
    rintro z ⟨hz, hzH⟩
    obtain ⟨i, x, h3, h4, h5⟩ := meet_rep hg h1 hzH hz
    exact mem_iUnion.2 ⟨i, x, ⟨⟨h5, h3⟩, (congrArg (· ∈ QuantumZipper.H) h4).mpr hzH⟩, h4⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  exact iSup_le h2

end IGBlueprint.Lib.ExtMillerWu
