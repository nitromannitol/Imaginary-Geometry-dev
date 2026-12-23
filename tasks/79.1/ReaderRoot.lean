import HitRoot
import EdgeLineDef

/-!
# (L1) `ReaderExists` from the Borel edge line

`EdgeLineBorel` is proved over group L's tree (`EdgeLineGlue`); `GrowSome` is the hypothesis the root of `HitMoved`
already has. The Borel set of cuts is the union over the countably many levels of the complements of the measurable
hulls of the bad cuts under the law of the grown cut.
-/

noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory
  ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1
  IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

theorem readerExists_of (p : PairParameters) (hg : GrowSome p) (E : EdgeLineBorel p) : ReaderExists BorelReader p := by
  intro I hI x hx
  obtain ⟨hsep, hprob, hlaw, hread⟩ := E
  have := hprob I hI.1
  letI : Nonempty AnnularCut := ⟨I⟩
  have grows : ∀ n, I.grows p (x n) (I.unselectedGrowth p (x n)) := fun n =>
    Classical.epsilon_spec (hg I hI.1 hI.2.1 (x n) (hx n))
  set law : ℕ → Measure AnnularCut := fun n => (I.gaussian p).map (I.unselectedGrowth p (x n)) with hlawdef
  set N : Set AnnularCut := {J | ¬ Good p J} with hN
  set Y : ℕ → Set AnnularCut := fun n => (toMeasurable (law n) N)ᶜ with hY
  set X : Set AnnularCut := ⋃ n, Y n with hXdef
  have hXm : MeasurableSet X := MeasurableSet.iUnion fun n => (measurableSet_toMeasurable _ _).compl
  have hXg : ∀ J ∈ X, Good p J := by
    intro J hJ
    obtain ⟨n, hn⟩ := mem_iUnion.1 hJ
    exact not_not.1 fun hb => hn (subset_toMeasurable _ _ hb)
  have conc : ∀ n, ∀ᵐ J ∂law n, J.separated → J ∈ X := by
    intro n
    have h1 : ∀ᵐ J ∂law n, J.marked ∧ J.outer.matched p := by
      refine hlaw I hI.1 _ (grows n).1 _ ((grows n).2.1.mono fun h hh => ?_)
      obtain ⟨A, -, hc⟩ := hh
      refine ⟨hc.2.1, ?_⟩
      rw [hc.1]
      exact hI.2.2
    have h2 : law n (N ∩ {J | J.separated}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h1)
      intro J hJ hm
      exact hJ.1 ⟨hm.1, hJ.2, hm.2⟩
    have h3 : law n (toMeasurable (law n) N ∩ {J | J.separated}) = 0 := by
      rw [Measure.measure_toMeasurable_inter_of_sFinite hsep]
      exact h2
    refine ae_iff.2 (measure_mono_null (fun J hJ => ?_) h3)
    have hJ' : J.separated ∧ J ∉ X := Classical.not_imp.1 hJ
    refine ⟨not_not.1 fun hn => hJ'.2 (mem_iUnion.2 ⟨n, hn⟩), hJ'.1⟩
  have hR : ∀ i : ℚ × ℚ, ∃ R : AnnularCut × IGBlueprint.Lib.N79_1Field.Code → Curve, Measurable R ∧
      (0 < i.2 → ∀ J ∈ X, 2*(i.2 : ℝ) < min π J.modulus → |J.force - i.1| < i.2 →
        ((J.edgeSteps p i.1 i.2).word p.q (-J.force) (pathAngle p true)).ready →
        ∀ᵐ h ∂J.gaussian p, R (J, IGBlueprint.Lib.N79_1Field.code J.window h) =
          J.edgeLine p true i.1 i.2 J.force h) := by
    intro i
    by_cases hi : 0 < i.2
    · obtain ⟨R, hR, h⟩ := hread X hXm hXg i.1 i.2 hi
      exact ⟨R, hR, fun _ => h⟩
    · have hne : Nonempty Curve := inferInstance
      exact ⟨fun _ => Classical.choice hne, measurable_const, fun h => absurd h hi⟩
  choose R hRm hR using hR
  refine ⟨X, fun i J h => R i (J, IGBlueprint.Lib.N79_1Field.code J.window h),
    ⟨hXm, R, hRm, fun _ _ _ => rfl⟩, fun J hJ => ⟨hXg J hJ, ?_⟩, conc⟩
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ?_
  by_cases ok : EdgeOk p J true (c,ε,J.force)
  · obtain ⟨h0, h1, h2, -, h3⟩ := ok
    have h0' : (0:ℚ) < ε := by exact_mod_cast h0
    filter_upwards [hR (c,ε) h0' J hJ h1 h2 h3] with h hh
    exact fun _ => hh
  · exact ae_of_all _ fun _ c' => absurd c' ok

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.readerExists_of
