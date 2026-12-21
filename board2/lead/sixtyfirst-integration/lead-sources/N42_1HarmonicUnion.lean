import IGBlueprint.Lib.N4_1PairFieldCutLinear
import IGBlueprint.Lib.N42_1HarmonicLimit
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N4_5K
import InteractingSLE.Spec.Sec5.Aux61GHistHarmonic

/-! The conditional mean is harmonic on a disjoint union of the new
active component and the old passive components. Harmonicity on the
complement of an observed compact curve is a measurable event. -/

set_option autoImplicit false
noncomputable section

open Set Topology Filter MeasureTheory LQGMetric
open scoped Classical

namespace IGBlueprint.Lib.N42_1HarmonicUnion

open InteractingSLE N42_1HarmonicLimit N4_1

/-- A compactly supported ambient test in a disjoint union of two open
sets is exactly a sum of tests supported in the respective open sets. -/
theorem exists_split_tests {C D : Window} (hdis : Disjoint (points C) (points D))
    {φ : HTest} (hφ : tsupport (φ:ℂ→ℝ) ⊆ points C∪points D) :
    ∃ a b : HTest, a+b=φ ∧ tsupport (a:ℂ→ℝ) ⊆ points C ∧ tsupport (b:ℂ→ℝ) ⊆ points D := by
  let K := tsupport (φ:ℂ→ℝ)
  have he : K∩points C=K\points D := by
    ext z
    constructor
    · exact fun h => ⟨h.1,fun hd => Set.disjoint_left.1 hdis h.2 hd⟩
    · exact fun h => ⟨h.1,(hφ h.1).resolve_right h.2⟩
  have hKC : IsCompact (K∩points C) := by rw [he]; exact φ.hasCompactSupport.isCompact.diff D.isOpen
  obtain ⟨W,hWo,hKW,hWC,hWc⟩ := exists_open_between_and_isCompact_closure hKC C.isOpen inter_subset_right
  obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hWo hKC.isClosed hKW
  have hts : tsupport χ=closure W := by rw [tsupport,hχsupp]
  let u : Test C := ⟨χ,hχ,by rwa [HasCompactSupport,hts],by rwa [hts]⟩
  let a : HTest := activeCut u φ
  let b : HTest := φ-a
  have ha : tsupport (a:ℂ→ℝ) ⊆ points C := activeCut_support u φ
  have hbK : tsupport (b:ℂ→ℝ) ⊆ K := (tsupport_sub _ _).trans
    (union_subset subset_rfl tsupport_mul_subset_right)
  have hbC : tsupport (b:ℂ→ℝ) ⊆ (points C)ᶜ := by
    apply C.isOpen.isClosed_compl.closure_subset_iff.2
    intro z hz
    by_contra hnot
    have hzC : z∈points C := not_not.1 hnot
    have hzero : b z=0 := by
      by_cases hzK : z∈K
      · have hχz := (hχone z).1 ⟨hzK,hzC⟩
        change φ z-χ z*φ z=0
        rw [hχz,one_mul,sub_self]
      · have hφz := image_eq_zero_of_notMem_tsupport hzK
        change φ z-χ z*φ z=0
        simp [hφz]
    exact hz hzero
  refine ⟨a,b,by dsimp [b]; abel,ha,?_⟩
  exact fun z hz => (hφ (hbK hz)).resolve_left (hbC hz)

/-- A distribution harmonic on each of two disjoint open components
is harmonic on their union. -/
theorem harmonic_union {C D : Window} (hdis : Disjoint (points C) (points D)) {T : HField}
    (hC : IsHarmonicDistOn T (points C)) (hD : IsHarmonicDistOn T (points D)) :
    IsHarmonicDistOn T (points C∪points D) := by
  obtain ⟨u,hu,huT⟩ := hC
  obtain ⟨v,hv,hvT⟩ := hD
  let f (z : ℂ) := if z∈points C then u z else v z
  refine ⟨f,?_,?_⟩
  · intro z hz
    rcases hz with hz | hz
    · have he : f=ᶠ[𝓝 z] u := Filter.Eventually.mono (C.isOpen.mem_nhds hz) fun w hw => if_pos hw
      exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hu z hz)
    · have he : f=ᶠ[𝓝 z] v := Filter.Eventually.mono (D.isOpen.mem_nhds hz) fun w hw => if_neg fun h => Set.disjoint_left.1 hdis h hw
      exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hv z hz)
  · intro φ hφ
    obtain ⟨a,b,rfl,ha,hb⟩ := exists_split_tests hdis hφ
    have hfa : (fun z=>f z*a z) = fun z=>u z*a z := by
      funext z
      by_cases hz : z∈points C
      · simp [f,hz]
      · have he := image_eq_zero_of_notMem_tsupport (f := (a:ℂ→ℝ)) (fun hs=>hz (ha hs))
        simp [he]
    have hfb : (fun z=>f z*b z) = fun z=>v z*b z := by
      funext z
      by_cases hz : z∈points D
      · simp [f,show z∉points C from fun h => Set.disjoint_left.1 hdis h hz]
      · have he := image_eq_zero_of_notMem_tsupport (f := (b:ℂ→ℝ)) (fun hs=>hz (hb hs))
        simp [he]
    let a' : Test C := ⟨a,a.contDiff,a.hasCompactSupport,ha⟩
    let b' : Test D := ⟨b,b.contDiff,b.hasCompactSupport,hb⟩
    have hi : Integrable fun z=>u z*a z := N25_2.integrable_mul_test hu.continuousOn a'
    have hj : Integrable fun z=>v z*b z := N25_2.integrable_mul_test hv.continuousOn b'
    have he : (fun z=>f z*(a+b) z) = fun z=>f z*a z+f z*b z := by funext z; simp [mul_add]
    rw [map_add,huT a ha,hvT b hb,he,integral_add (hfa.symm ▸ hi) (hfb.symm ▸ hj),hfa,hfb]

/-- The harmonicity event over an observed curve's complement is Borel.
Only a countable family of fixed open windows is tested. -/
theorem measurable_harmonic_complement {Ω : Type} [MeasurableSpace Ω] {T : Ω → HField}
    {q : Ω → Curve} (hT : Measurable T) (hq : Measurable q) :
    MeasurableSet {ω | IsHarmonicDistOn (T ω) (H \ (q ω).finiteTrace)} := by
  have hsub (i : BasisIndex) : MeasurableSet {ω | (localWindow i:Set ℂ) ⊆ H \ (q ω).finiteTrace} := by
    have he : {ω | (localWindow i:Set ℂ) ⊆ H \ (q ω).finiteTrace} =
        ⋂ n : ℕ, {ω | Disjoint (exhaustK (localWindow i) n : Set ℂ) (q ω).finiteTrace} := by
      ext ω
      simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro h n
        exact Set.disjoint_left.2 fun z hz htrace => (h (exhaustK_subset _ _ hz)).2 htrace
      · intro h z hz
        obtain ⟨n,hn⟩ := exists_exhaustK_superset (localWindow i) isCompact_singleton (singleton_subset_iff.2 hz)
        exact ⟨localWindow_le i hz,fun htrace => Set.disjoint_left.1 (h n) (hn (mem_singleton z)) htrace⟩
    rw [he]
    apply MeasurableSet.iInter
    intro n
    have he : {ω | Disjoint (↑(exhaustK (localWindow i) n) : Set ℂ) (q ω).finiteTrace} =
        q ⁻¹' {c | Disjoint c.finiteTrace ↑(exhaustK (localWindow i) n)} := by
      ext ω
      exact disjoint_comm
    rw [he]
    exact hq (measurableSet_disjoint_finiteTrace (exhaustK (localWindow i) n).isCompact.isClosed)
  have he : {ω | IsHarmonicDistOn (T ω) (H \ (q ω).finiteTrace)} =
      ⋂ i : BasisIndex, {ω | (localWindow i:Set ℂ) ⊆ H \ (q ω).finiteTrace →
        IsHarmonicDistOn (T ω) (localWindow i)} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h i hi
      exact LocalSets.IsHarmonicDistOn.mono h hi
    · exact harmonic_of_localWindows (N4_5K.offTr (q ω)).isOpen sdiff_subset
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hs : MeasurableSet {ω | IsHarmonicDistOn (T ω) (localWindow i)} :=
    hT (InteractingSLE.Sec5.Aux61GHist.measurableSet_isHarmonicDistOn (localWindow_le i))
  exact (hsub i).imp hs

end IGBlueprint.Lib.N42_1HarmonicUnion

#print axioms IGBlueprint.Lib.N42_1HarmonicUnion.harmonic_union
#print axioms IGBlueprint.Lib.N42_1HarmonicUnion.measurable_harmonic_complement
