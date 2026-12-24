import IGBlueprint.Lib.N78_MxuStp
import IGBlueprint.Lib.N78_MvkFin
import IGBlueprint.Lib.N59_1FinTrkSpl
import IGBlueprint.Lib.N42_1FinOrder

/-!
# Node 78.1, `StopStep`: a prefix stop followed by the first hit of a closed set

`thruStop S C`: stop at the first hit of `C` or where `S` stops, whichever is first. It is a valid prefix stop (`thru_valid`) and its head is the head of `S`
stopped at `C` (`head_thru`). `atStart`: the stop at the time zero. `meet_meas`: the event that two recorded closed sets meet is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Mxu

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mct (SetRec setRec_trace)
open IGBlueprint.Lib.StrongMarkov (prefix_part prefix_trans prefix_self_part part_zero_one')

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

theorem prefix_trace {a b : Curve} (h : a.Prefix b) : a.trace ⊆ b.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rintro _ ⟨u, hu, rfl⟩
  rw [N17_1Fin.part_run b ht hu]
  exact ⟨_, unitInterval.mul_mem ht hu, rfl⟩

theorem prefix_start {a b : Curve} (h : a.Prefix b) : a.start = b.start := by
  obtain ⟨t, ht, rfl⟩ := h
  show (b.part 0 t).run 0 = b.run 0
  rw [N17_1Fin.part_run b ht ⟨le_rfl, zero_le_one⟩, mul_zero]

theorem through_prefix (c : Curve) (C : Set Sph) : (c.through C).Prefix c := prefix_self_part (N15_3G1Cut.firstTime_mem c C)

/-- Two prefixes of a curve are comparable. -/
theorem prefix_total {a b c : Curve} (ha : a.Prefix c) (hb : b.Prefix c) : a.Prefix b ∨ b.Prefix a := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  rcases le_total s t with h | h
  · exact .inl (prefix_part hs ht h)
  · exact .inr (prefix_part ht hs h)

theorem through_off {c : Curve} {C : Set Sph} (h : ¬(c.trace ∩ C).Nonempty) : c.through C = c := by
  have e : c.firstTime C = 1 := by
    unfold Curve.firstTime
    rw [show {t ∈ I | c.run t ∈ C} = ∅ from eq_empty_iff_forall_notMem.2 fun t ht => h ⟨_, ⟨t, ht.1, rfl⟩, ht.2⟩]
    simp
  show c.part 0 (c.firstTime C) = c
  rw [e, part_zero_one']

/-- A curve and a prefix which meets `C` stop at `C` in the same way. -/
theorem prefix_through {a b : Curve} {C : Set Sph} (hC : IsClosed C) (h : a.Prefix b) (hm : (a.trace ∩ C).Nonempty) : a.through C = b.through C := by
  obtain ⟨t, ht, rfl⟩ := h
  -- the stop of `b` at the first time of the prefix is a stop of `b` at a closed set or its end
  have hρ := N15_3G1Cut.firstTime_mem (b.part 0 t) C
  set ρ := (b.part 0 t).firstTime C with eρ
  have hmem : t * ρ ∈ I := unitInterval.mul_mem ht hρ
  have hit : b.run (t * ρ) ∈ C := by
    rw [← N17_1Fin.part_run b ht hρ]
    rcases (N5_4Fin.firstTime_hit hC (b.part 0 t)).2 with h1 | h1
    · exact h1
    · obtain ⟨_, ⟨u, hu, rfl⟩, h2⟩ := hm
      have h3 : ρ ≤ u := N78_Mvk.time_le hu h2
      rwa [show ρ = u from le_antisymm h3 (hu.2.trans_eq h1.symm)]
  have e : b.firstTime C = t * ρ := by
    refine le_antisymm (N78_Mvk.time_le hmem hit) (not_lt.1 fun h1 => ?_)
    obtain ⟨h2, h3 | h3⟩ := N5_4Fin.firstTime_hit hC b
    · have h0 : 0 < t := by
        rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at h1; exact absurd h2.1 (not_le.2 h1)
        · exact h0
      have h4 : b.firstTime C / t < ρ := (div_lt_iff₀ h0).2 (by rwa [mul_comm])
      have h5 : b.firstTime C / t ∈ I := ⟨div_nonneg h2.1 h0.le, h4.le.trans hρ.2⟩
      refine absurd (N78_Mvk.time_le (Z := b.part 0 t) h5 ?_) (not_le.2 h4)
      rw [N17_1Fin.part_run b ht h5, mul_div_cancel₀ _ h0.ne']
      exact h3
    · exact absurd (h3 ▸ h1) (not_lt.2 hmem.2)
  show (b.part 0 t).part 0 ρ = b.part 0 (b.firstTime C)
  rw [e, N1_1.part_part b ht hρ]

/-- A curve which meets `C`, stopped there, meets `C`. -/
theorem through_meets {c : Curve} {C : Set Sph} (hC : IsClosed C) (h : (c.trace ∩ C).Nonempty) : ((c.through C).trace ∩ C).Nonempty := by
  have hσ := N15_3G1Cut.firstTime_mem c C
  refine ⟨(c.through C).run 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
  rw [N78_Mvk.run_through c C ⟨zero_le_one, le_rfl⟩, mul_one]
  rcases (N5_4Fin.firstTime_hit hC c).2 with h1 | h1
  · exact h1
  · obtain ⟨_, ⟨u, hu, rfl⟩, h2⟩ := h
    have h3 : c.firstTime C ≤ u := N78_Mvk.time_le hu h2
    rwa [show c.firstTime C = u from le_antisymm h3 (hu.2.trans_eq h1.symm)]

/-- Stop at the first hit of `C` or where `S` stops. -/
def thruStop (S : PrefixStop) (C : Set Sph) : PrefixStop := ⟨{c | (c.trace ∩ C).Nonempty} ∪ S.hits, fun c => (headOf S c).through C⟩

theorem head_thru (S : PrefixStop) (C : Set Sph) (c : Curve) : headOf (thruStop S C) c = (headOf S c).through C := by
  by_cases h : c ∈ (thruStop S C).hits
  · exact ite_eq_left h
  · have h1 : ¬(c.trace ∩ C).Nonempty := fun h' => h (.inl h')
    have h2 : headOf S c = c := ite_eq_right fun h' => h (.inr h')
    rw [h2, through_off h1]
    exact ite_eq_right h

/-- **It is a valid prefix stop.** -/
theorem thru_valid {S : PrefixStop} (hS : S.Valid) {C : Set Sph} (hC : IsClosed C) : (thruStop S C).Valid := by
  refine ⟨(setRec_trace.2 C hC).union hS.1, (N78_Mvk.thr_meas hC).comp (head_meas hS), fun c hc => ⟨?_, fun d hd => ?_⟩⟩
  · exact prefix_trans (through_prefix _ _) (head_prefix hS c)
  have hd : ((headOf S c).through C).Prefix d := hd
  show d ∈ (thruStop S C).hits ∧ (headOf S d).through C = (headOf S c).through C
  by_cases hu : ((headOf S c).trace ∩ C).Nonempty
  · have hm := through_meets hC hu
    refine ⟨.inl (hm.mono (inter_subset_inter_left _ (prefix_trace hd))), ?_⟩
    have key : ((headOf S c).through C).Prefix (headOf S d) := by
      by_cases hdh : d ∈ S.hits
      · have e : headOf S d = S.cut d := ite_eq_left hdh
        rcases prefix_total hd (head_prefix hS d) with h | h
        · exact h
        · rw [e] at h
          have h1 := (hS.2.2 d hdh).2 c (prefix_trans h (prefix_trans (through_prefix _ _) (head_prefix hS c)))
          have e2 : headOf S c = headOf S d := (ite_eq_left h1.1).trans (h1.2.trans e.symm)
          rw [e2]
          exact through_prefix _ _
      · rw [show headOf S d = d from ite_eq_right hdh]
        exact hd
    rw [← prefix_through hC key hm]
    exact N77_3Fin.Sup.through_through subset_rfl
  · rw [through_off hu] at hd ⊢
    have hch : c ∈ S.hits := by
      rcases hc with hc | hc
      · by_contra h
        exact hu (by rw [show headOf S c = c from ite_eq_right h]; exact hc)
      · exact hc
    have e : headOf S c = S.cut c := ite_eq_left hch
    rw [e] at hd hu ⊢
    obtain ⟨h1, h2⟩ := (hS.2.2 c hch).2 d hd
    refine ⟨.inr h1, ?_⟩
    rw [show headOf S d = S.cut d from ite_eq_left h1, h2, through_off hu]

/-- The stop at the time zero of the curves from the origin. -/
def atStart : PrefixStop := ⟨{c | c.start = pt 0}, fun _ => Curve.const (pt 0)⟩

theorem start_valid : atStart.Valid := by
  have hm : Measurable fun c : Curve => c.start := N1_1.measurable_run 0
  refine ⟨hm (measurableSet_singleton _), measurable_const, fun c hc => ⟨⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, fun d hd => ⟨?_, rfl⟩⟩⟩
  · rw [N59_1Fin.const_part]
    exact congrArg Curve.const hc
  · show d.start = pt 0
    rw [← prefix_start hd]
    exact N42_1Fin.start_const _

/-! ### Two recorded sets -/

theorem meet_meas {K : Type} [MeasurableSpace K] {A B : K → Set Sph} (hA : SetRec A) (hB : SetRec B) :
    MeasurableSet {k | (A k ∩ B k).Nonempty} := by
  let 𝒞 := TopologicalSpace.countableBasis Sph
  have hc : Countable (Finset 𝒞) := by
    have : Countable 𝒞 := (TopologicalSpace.countable_countableBasis Sph).to_subtype
    infer_instance
  let U : Finset 𝒞 → Set Sph := fun s => ⋃ b ∈ s, (b.1 : Set Sph)
  have hU : ∀ s, IsOpen (U s) := fun s => isOpen_biUnion fun b _ => TopologicalSpace.isOpen_of_mem_countableBasis b.2
  have e : {k | (A k ∩ B k).Nonempty}ᶜ = ⋃ s, {k | (A k ∩ (U s)ᶜ).Nonempty}ᶜ ∩ {k | (B k ∩ closure (U s)).Nonempty}ᶜ := by
    ext k
    simp only [mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_nonempty_iff_eq_empty]
    constructor
    · intro h
      have hn : ∀ x ∈ A k, ∃ b : 𝒞, x ∈ (b.1 : Set Sph) ∧ Disjoint (closure (b.1 : Set Sph)) (B k) := fun x hx => by
        have hx' : x ∈ (B k)ᶜ := fun hB => by have : x ∈ A k ∩ B k := ⟨hx, hB⟩; rw [h] at this; exact this
        obtain ⟨b, hb, h1, h2⟩ := (TopologicalSpace.isBasis_countableBasis Sph).exists_closure_subset ((hB.1 k).isOpen_compl.mem_nhds hx')
        exact ⟨⟨b, hb⟩, h1, disjoint_left.2 fun y hy => h2 hy⟩
      have hn' : ∀ x, ∃ b : 𝒞, x ∈ A k → x ∈ (b.1 : Set Sph) ∧ Disjoint (closure (b.1 : Set Sph)) (B k) := fun x => by
        by_cases hx : x ∈ A k
        · exact (hn x hx).imp fun _ h _ => h
        · obtain ⟨b, hb, -⟩ := (TopologicalSpace.isBasis_countableBasis Sph).exists_subset_of_mem_open (mem_univ x) isOpen_univ
          exact ⟨⟨b, hb⟩, fun h => absurd h hx⟩
      choose b hb using hn'
      obtain ⟨t, ht, hAt⟩ := (hA.1 k).isCompact.elim_nhds_subcover (fun x => ((b x).1 : Set Sph)) fun x hx =>
        (TopologicalSpace.isOpen_of_mem_countableBasis (b x).2).mem_nhds (hb x hx).1
      refine ⟨t.image b, ?_, ?_⟩
      · rw [← sdiff_eq, sdiff_eq_empty]
        intro x hx
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hAt hx)
        exact mem_iUnion₂.2 ⟨b y, Finset.mem_image_of_mem b hy, hxy⟩
      · rw [← disjoint_iff_inter_eq_empty, disjoint_comm]
        show Disjoint (closure (⋃ c ∈ t.image b, (c.1 : Set Sph))) (B k)
        rw [Finset.closure_biUnion, disjoint_iUnion₂_left]
        intro c hc
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
        exact (hb y (ht y hy)).2
    · rintro ⟨s, h1, h2⟩
      refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      by_cases h : x ∈ U s
      · have : x ∈ B k ∩ closure (U s) := ⟨hx.2, subset_closure h⟩
        rw [h2] at this; exact this
      · have : x ∈ A k ∩ (U s)ᶜ := ⟨hx.1, h⟩
        rw [h1] at this; exact this
  rw [← compl_compl {k | (A k ∩ B k).Nonempty}, e]
  exact (MeasurableSet.iUnion fun s => (hA.2 _ (hU s).isClosed_compl).compl.inter (hB.2 _ isClosed_closure).compl).compl

end IGBlueprint.Lib.N78_Mxu
