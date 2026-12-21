import IGBlueprint.Lib.N25_5BankChartCode
import LQGMetric.Field.StandardBorelDist

/-! Joint observation-measurable inverse of a recorded chart on its actual
image. The image and inverse are assembled from countably many compact
codes, with equality on a single full-measure set. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5BankChartInverse

/-- The compact image event is closed in the space of continuous maps and
physical points. -/
theorem isClosed_mem_range {K : Type} [MetricSpace K] [CompactSpace K] :
    IsClosed {p : C(K,ℂ) × ℂ | p.2 ∈ range p.1} := by
  have h : IsClosed {q : (C(K,ℂ) × ℂ) × K | q.1.1 q.2 = q.1.2} :=
    isClosed_eq (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd
  have he := isClosedMap_fst_of_compactSpace _ h
  convert he using 1
  ext p
  simp only [mem_setOf_eq,mem_image,Prod.exists,exists_and_right,exists_eq_right,mem_range]

/-- Joint inverse observations on one compact part of the chart. -/
theorem exists_recorded_compact_inverse {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G : MeasurableSpace Ω} {f : Ω → ℂ → ℂ} (hf : letI := mΩ; Recorded P G f)
    {K : Set ℂ} (hK : IsCompact K) (hc : ∀ᵐ ω ∂P, ContinuousOn (f ω) K ∧ InjOn (f ω) K) :
    ∃ E : Set (Ω × ℂ), MeasurableSet[(G.prod inferInstance)] E ∧
      ∃ I : Ω × ℂ → ℂ, Measurable[(G.prod inferInstance)] I ∧
        (∀ᵐ ω ∂P, (∀ z, (ω,z) ∈ E ↔ z ∈ f ω '' K) ∧
          ∀ z ∈ K, I (ω,f ω z) = z) := by
  letI := mΩ
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  by_cases hne : Nonempty K
  · letI : Nonempty K := hne
    obtain ⟨F,hFm,hF⟩ := N25_5BankChartCode.exists_recorded_compact_code hf hK (hc.mono fun _ h => h.1)
    obtain ⟨J,hJm,hJ⟩ := N4_6CompactInverse.exists_measurable_compact_inverse (X := K) (Y := ℂ)
    let E : Set (Ω × ℂ) := {p | p.2 ∈ range (F p.1)}
    let I (p : Ω × ℂ) := (J (F p.1,p.2) : ℂ)
    have hm : Measurable[(G.prod inferInstance)] fun p : Ω × ℂ => (F p.1,p.2) :=
      (hFm.comp measurable_fst).prodMk measurable_snd
    refine ⟨E,hm isClosed_mem_range.measurableSet,I,measurable_subtype_coe.comp (hJm.comp hm),?_⟩
    filter_upwards [hc,hF] with ω hω hFω
    have hi : Function.Injective (F ω) := by
      intro z w he
      apply Subtype.ext
      exact hω.2 z.2 w.2 (by simpa only [hFω] using he)
    constructor
    · intro z
      change z ∈ range (F ω) ↔ z ∈ f ω '' K
      constructor
      · rintro ⟨w,rfl⟩
        exact ⟨w,w.2,(hFω w).symm⟩
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨w,hw⟩,hFω ⟨w,hw⟩⟩
    · intro z hz
      change (J (F ω,f ω z) : ℂ) = z
      rw [← hFω ⟨z,hz⟩,hJ (F ω) hi ⟨z,hz⟩]
  · have hKe : K = ∅ := Set.not_nonempty_iff_eq_empty.1 (fun h => hne h.to_subtype)
    have hempty : MeasurableSet[(G.prod inferInstance)] (∅ : Set (Ω × ℂ)) := by
      letI := G
      exact MeasurableSet.empty
    refine ⟨∅,hempty,fun _ => 0,measurable_const,?_⟩
    exact ae_of_all _ fun ω => by simp [hKe]

/-- A joint measurable inverse and actual-image observation, obtained by
selecting the first compact code that contains the physical point. -/
theorem exists_recorded_chart_inverse {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G : MeasurableSpace Ω} {f : Ω → ℂ → ℂ} (hf : letI := mΩ; Recorded P G f)
    {V : Window} (hc : ∀ᵐ ω ∂P, ContinuousOn (f ω) (points V) ∧ InjOn (f ω) (points V)) :
    ∃ E : Set (Ω × ℂ), MeasurableSet[(G.prod inferInstance)] E ∧
      ∃ I : Ω × ℂ → ℂ, Measurable[(G.prod inferInstance)] I ∧
        (∀ᵐ ω ∂P, (∀ z, (ω,z) ∈ E ↔ z ∈ f ω '' points V) ∧
          ∀ z ∈ points V, I (ω,f ω z) = z) := by
  letI := mΩ
  let K (n : ℕ) := (exhaustK V n : Set ℂ)
  have hK (n : ℕ) : K n ⊆ points V := exhaustK_subset V n
  choose E hE I hI he using fun n => exists_recorded_compact_inverse hf (exhaustK V n).isCompact
    (hc.mono fun ω h => ⟨h.1.mono (hK n),h.2.mono (hK n)⟩)
  let S := ⋃ n, E n
  let Pick (p : Ω × ℂ) := Nat.find (show ∃ n, n = 0 ∧ p ∉ S ∨ p ∈ E n from by
    by_cases hp : p ∈ S
    · obtain ⟨n,hn⟩ := mem_iUnion.1 hp
      exact ⟨n,Or.inr hn⟩
    · exact ⟨0,Or.inl ⟨rfl,hp⟩⟩)
  have hS : MeasurableSet[(G.prod inferInstance)] S := MeasurableSet.iUnion hE
  have hpick : Measurable[(G.prod inferInstance)] Pick := by
    apply measurable_find
    intro n
    exact ((MeasurableSet.const (n = 0)).inter hS.compl).union (hE n)
  let J (p : Ω × ℂ) := I (Pick p) p
  have hJ : Measurable[(G.prod inferInstance)] J := by
    letI : MeasurableSpace Ω := G
    have hm : Measurable (fun q : ℕ × (Ω × ℂ) => I q.1 q.2) :=
      measurable_from_prod_countable_right hI
    exact hm.comp (hpick.prodMk measurable_id)
  refine ⟨S,hS,J,hJ,?_⟩
  filter_upwards [ae_all_iff.2 he,hc] with ω hω hcω
  have hfull : ∀ z, (ω,z) ∈ S ↔ z ∈ f ω '' points V := by
    intro z
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.1 hz
      exact image_mono (hK n) ((hω n).1 z |>.1 hn)
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨n,hn⟩ := exists_exhaustK_superset V isCompact_singleton (singleton_subset_iff.2 hw)
      exact mem_iUnion.2 ⟨n,((hω n).1 (f ω w)).2 ⟨w,hn (mem_singleton w),rfl⟩⟩
  refine ⟨hfull,fun z hz => ?_⟩
  have hzS := (hfull (f ω z)).2 ⟨z,hz,rfl⟩
  have hP : (ω,f ω z) ∈ E (Pick (ω,f ω z)) := by
    rcases Nat.find_spec (show ∃ n, n = 0 ∧ (ω,f ω z) ∉ S ∨ (ω,f ω z) ∈ E n from by
      obtain ⟨n,hn⟩ := mem_iUnion.1 hzS
      exact ⟨n,Or.inr hn⟩) with h | h
    · exact (h.2 hzS).elim
    · exact h
  obtain ⟨w,hw,hwz⟩ := ((hω (Pick (ω,f ω z))).1 (f ω z)).1 hP
  have hw_eq : w = z := hcω.2 (hK _ hw) hz hwz
  subst w
  exact (hω (Pick (ω,f ω z))).2 z hw

end IGBlueprint.Lib.N25_5BankChartInverse
