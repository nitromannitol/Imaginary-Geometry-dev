import IGBlueprint.Lib.N25_2GffLaw
import InteractingSLE.GFF.LocalSets.GermVersion
import Mathlib.Topology.Bases

/-! Harmonicity of a limiting conditional mean is local on the surviving
open domain. Countable compactly supported tests allow one common
full-measure event even when the open domain is random. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1HarmonicLimit

open InteractingSLE InteractingSLE.LocalSets LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovAsm

/-- The finite unions of countable basis sets inside the half plane. -/
abbrev BasisIndex := Finset {s : Set ℂ // s ∈ countableBasis ℂ}

local instance : Countable {s : Set ℂ // s ∈ countableBasis ℂ} := (countable_countableBasis ℂ).to_subtype

def localWindow (i : BasisIndex) : Window :=
  ⟨H ∩ ⋃ s ∈ i, (s.1 : Set ℂ), QuantumZipper.isOpen_H.inter
    (isOpen_biUnion fun s _ => (isBasis_countableBasis ℂ).isOpen s.2)⟩

theorem localWindow_le (i : BasisIndex) : localWindow i ≤ hWin := inter_subset_left

/-- Every compact set in an open subset of the half plane has a
neighborhood from this countable family contained in that subset. -/
theorem exists_localWindow {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hOH : O ⊆ H) :
    ∃ i : BasisIndex, K ⊆ (localWindow i : Set ℂ) ∧ (localWindow i : Set ℂ) ⊆ O := by
  let V := {s : {s : Set ℂ // s ∈ countableBasis ℂ} | s.1 ⊆ O}
  have hcover : K ⊆ ⋃ s : V, s.1.1 := by
    intro z hz
    obtain ⟨s,hs,hzs,hsO⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open (hKO hz) hO
    exact mem_iUnion.2 ⟨⟨⟨s,hs⟩,hsO⟩,hzs⟩
  obtain ⟨g,hg⟩ := hK.elim_finite_subcover (fun s : V => s.1.1)
    (fun s => (isBasis_countableBasis ℂ).isOpen s.1.2) hcover
  let i : BasisIndex := g.image Subtype.val
  refine ⟨i,?_,?_⟩
  · intro z hz
    refine ⟨hOH (hKO hz),?_⟩
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 (hg hz)
    exact mem_iUnion₂.2 ⟨s.1,Finset.mem_image.2 ⟨s,hs,rfl⟩,hzs⟩
  · intro z hz
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 hz.2
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hs
    exact v.2 hzs

/-- Harmonicity on every contained basis window implies harmonicity on the
whole open set, by the countable Laplacian-test characterization. -/
theorem harmonic_of_localWindows {T : HField} {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H)
    (h : ∀ i : BasisIndex, (localWindow i : Set ℂ) ⊆ O → IsHarmonicDistOn T (localWindow i)) :
    IsHarmonicDistOn T O := by
  let U : Window := ⟨O,hO⟩
  refine isHarmonicDistOn_of_lapTest (U := U) hOH fun j => ?_
  let f := toZs (distGen U j)
  obtain ⟨i,hi,hiO⟩ := exists_localWindow f.2.2.1 hO f.2.2.2 hOH
  let g : zsSub (localWindow i : Set ℂ) := ⟨f.1,f.2.1,f.2.2.1,hi⟩
  rw [lapTest_congr hOH (localWindow_le i) f g rfl]
  exact IsHarmonicDistOn.apply_lapTest_eq_zero (localWindow i).isOpen (h i hiO)
    (localWindow_le i) subset_rfl g

/-- A tested almost-sure limit of harmonic distributions is harmonic on
any open subset common to the earlier domains. No measurability of the
random domain or its support condition is needed here. -/
theorem ae_harmonic_tested_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → HField} {Mn : ℕ → Ω → HField} {O : Ω → Set ℂ} {On : ℕ → Ω → Set ℂ}
    (hO : ∀ᵐ ω ∂P, IsOpen (O ω) ∧ O ω ⊆ H)
    (hOn : ∀ n, ∀ᵐ ω ∂P, IsOpen (On n ω) ∧ O ω ⊆ On n ω ∧ IsHarmonicDistOn (Mn n ω) (On n ω))
    (hlim : ∀ φ : HTest, ∀ᵐ ω ∂P, Tendsto (fun n => Mn n ω φ) atTop (𝓝 (M ω φ))) :
    ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (O ω) := by
  have he (i : BasisIndex) (j : ℕ × ℕ) := hlim (lapTest (localWindow i) (toZs (distGen (localWindow i) j)))
  filter_upwards [hO,ae_all_iff.2 hOn,ae_all_iff.2 fun i => ae_all_iff.2 (he i)] with ω h₀ hn ht
  refine harmonic_of_localWindows h₀.1 h₀.2 fun i hi => ?_
  refine isHarmonicDistOn_of_lapTest (localWindow_le i) fun j => ?_
  have hz (n : ℕ) : Mn n ω (lapTest (localWindow i) (toZs (distGen (localWindow i) j))) = 0 :=
    IsHarmonicDistOn.apply_lapTest_eq_zero (hn n).1 (hn n).2.2 (localWindow_le i) (hi.trans (hn n).2.1) _
  exact tendsto_nhds_unique (ht i j) (tendsto_const_nhds.congr fun n => (hz n).symm)

end IGBlueprint.Lib.N42_1HarmonicLimit

#print axioms IGBlueprint.Lib.N42_1HarmonicLimit.exists_localWindow
#print axioms IGBlueprint.Lib.N42_1HarmonicLimit.harmonic_of_localWindows
#print axioms IGBlueprint.Lib.N42_1HarmonicLimit.ae_harmonic_tested_limit
