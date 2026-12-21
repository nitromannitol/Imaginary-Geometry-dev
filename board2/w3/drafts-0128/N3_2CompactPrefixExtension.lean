import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N3_2

/-- If every finite family of live prefix tests is dominated by
one common law of full paths, the entire live path almost surely
has a single full extension in the conull set of good paths. The
compact comparison avoids choosing different extensions at each
protected horizon. -/
theorem ae_extension_of_finite_prefix_bounds
    {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    [TopologicalSpace Z] [T2Space Z] [OpensMeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} [IsFiniteMeasure ν] [InnerRegularCompactLTTop ν]
    {Y : ℕ→Type} [∀ n,TopologicalSpace (Y n)] [∀ n,T2Space (Y n)]
    {live : ℕ→Ω→Prop} {read : (n : ℕ)→Ω→Y n} {observe : (n : ℕ)→Z→Y n}
    (hObserve : ∀ n,Continuous (observe n))
    {G : Set Z} (hG : MeasurableSet G) (hGc : ν Gᶜ=0)
    (hBound : ∀ K⊆G,IsCompact K→∀ n : ℕ,
      μ {ω | ¬∃ z∈K,∀ i≤n,live i ω→observe i z=read i ω}≤ν Kᶜ) :
    ∀ᵐ ω∂μ,∃ z∈G,∀ i,live i ω→observe i z=read i ω := by
  classical
  rw [ae_iff]
  apply nonpos_iff_eq_zero.1
  have hε (n : ℕ) : ((n:ℝ≥0∞)+1)⁻¹≠0 := by simp
  have hle (n : ℕ) :
      μ {ω | ¬∃ z∈G,∀ i,live i ω→observe i z=read i ω}≤((n:ℝ≥0∞)+1)⁻¹ := by
    obtain ⟨K,hKG,hK,hKsmall⟩ := hG.exists_isCompact_sdiff_lt (measure_ne_top ν G) (hε n)
    let Bad j : Set Ω := {ω | ¬∃ z∈K,∀ i≤j,live i ω→observe i z=read i ω}
    have hmono : Monotone Bad := by
      intro i j hij ω hω
      exact fun ⟨z,hz,he⟩=>hω ⟨z,hz,fun k hki=>he k (hki.trans hij)⟩
    have hsubset : {ω | ¬∃ z∈G,∀ i,live i ω→observe i z=read i ω}⊆⋃ j,Bad j := by
      intro ω hω
      by_contra hn
      have hGood (j : ℕ) : ∃ z∈K,∀ i≤j,live i ω→observe i z=read i ω := by
        by_contra he
        exact hn (mem_iUnion.2 ⟨j,he⟩)
      let F i : Set Z := if live i ω then (observe i) ⁻¹' {read i ω} else univ
      have hF (i : ℕ) : IsClosed (F i) := by
        by_cases h : live i ω
        · simpa [F,h] using isClosed_singleton.preimage (hObserve i)
        · simp [F,h]
      have hFinite (u : Finset ℕ) : (K∩⋂ i∈u,F i).Nonempty := by
        obtain ⟨z,hz,he⟩ := hGood (u.sup id)
        refine ⟨z,hz,mem_iInter.2 fun i=>mem_iInter.2 fun hi=>?_⟩
        by_cases h : live i ω
        · simpa [F,h] using he i (Finset.le_sup (f:=id) hi) h
        · simp [F,h]
      obtain ⟨z,hz,hzF⟩ := hK.inter_iInter_nonempty F hF hFinite
      exact hω ⟨z,hKG hz,fun i hi=>by
        have he := mem_iInter.1 hzF i
        simpa [F,hi] using he⟩
    have hKc : ν Kᶜ≤((n:ℝ≥0∞)+1)⁻¹ := by
      have he : Kᶜ⊆Gᶜ∪(G\K) := by
        intro z hz
        by_cases h : z∈G
        · exact Or.inr ⟨h,hz⟩
        · exact Or.inl h
      calc
        ν Kᶜ≤ν (Gᶜ∪(G\K)) := measure_mono he
        _≤ν Gᶜ+ν (G\K) := measure_union_le _ _
        _≤((n:ℝ≥0∞)+1)⁻¹ := by rw [hGc,zero_add];exact hKsmall.le
    calc
      μ {ω | ¬∃ z∈G,∀ i,live i ω→observe i z=read i ω}≤μ (⋃ j,Bad j) := measure_mono hsubset
      _=⨆ j,μ (Bad j) := hmono.measure_iUnion
      _≤ν Kᶜ := iSup_le fun j=>hBound K hKG hK j
      _≤((n:ℝ≥0∞)+1)⁻¹ := hKc
  have hlim : Tendsto (fun n : ℕ=>((n:ℝ≥0∞)+1)⁻¹) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa using h
  exact ge_of_tendsto' hlim hle

end IGBlueprint.Lib.N3_2
