import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.CurveBorel

/-! Equality of the code laws on the two tails from the couplings at every finite horizon
(Node 27.1, piece 12l). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Transfer

/-- A countable union of decreasing intersections commutes with finite unions. -/
private theorem tail_union {α : Type} (F : ℕ → ℕ → Set α) (h : ∀ m k, F (m + 1) k ⊆ F m k) :
    (⋃ k, ⋂ m, F m k) = ⋃ N, ⋂ m, ⋃ k ∈ Finset.range (N + 1), F m k := by
  have hanti : ∀ k, Antitone fun m => F m k := fun k => antitone_nat_of_succ_le fun m => h m k
  ext x
  simp only [mem_iUnion, mem_iInter, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, fun m => ⟨k, Nat.lt_succ_self k, hk m⟩⟩
  · rintro ⟨N, hN⟩
    by_contra hc
    push Not at hc
    choose f hf using hc
    obtain ⟨k, hkN, hk⟩ := hN ((Finset.range (N + 1)).sup f)
    have hle : f k ≤ (Finset.range (N + 1)).sup f := Finset.le_sup (Finset.mem_range.2 hkN)
    exact hf k (hanti k hle hk)

variable {k : ℝ} {U : Window} {z : ℂ} {θ : ℝ} {g : ℂ → ℂ}
  {L : ℂ → ℂ → ℝ} {V : ℕ → Window} {P Q : Measure Ray} {b d' : Book}

theorem limitMarks (ht : through U z g L V P Q)
    (hb : reads b P U z k θ V id (back g) L)
    (hd : reads d' Q hWin Complex.I k 0 V g id (fun _ _ => 0))
    (i : ℕ) (hf : ∀ m : ℕ, i + 1 < m →
      ∃ M, Coupling M P Q ∧ ∀ᵐ u ∂M, finiteMatch b d' i m u.1 u.2) :
    (P.restrict (b.tail i)).map (b.X i) = (Q.restrict (d'.tail i)).map (d'.X i) := by
  have : IsProbabilityMeasure P := ht.1.1
  have : IsProbabilityMeasure Q := ht.1.2
  obtain ⟨hXm, hTm, hF⟩ := hb.1 i
  obtain ⟨hYm, hTm', hF'⟩ := hd.1 i
  obtain ⟨q, hq⟩ : ∃ q : ℕ → PairQ, Function.Surjective q := exists_surjective_nat PairQ
  -- the finite unions
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → Set Ray,
      G = fun N m => ⋃ j ∈ Finset.range (N + 1), b.F i m (q j) := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G' : ℕ → ℕ → Set Ray,
      G' = fun N m => ⋃ j ∈ Finset.range (N + 1), d'.F i m (q j) := ⟨_, rfl⟩
  have hGm : ∀ N m, MeasurableSet (G N m) := fun N m => by
    rw [hG]
    exact Finset.measurableSet_biUnion _ fun j _ => (hF m (q j)).1
  have hGm' : ∀ N m, MeasurableSet (G' N m) := fun N m => by
    rw [hG']
    exact Finset.measurableSet_biUnion _ fun j _ => (hF' m (q j)).1
  have hGa : ∀ N, Antitone (G N) := fun N => antitone_nat_of_succ_le fun m => by
    rw [hG]
    exact iUnion₂_mono fun j _ => (hF m (q j)).2
  have hGa' : ∀ N, Antitone (G' N) := fun N => antitone_nat_of_succ_le fun m => by
    rw [hG']
    exact iUnion₂_mono fun j _ => (hF' m (q j)).2
  have htail : b.tail i = ⋃ N, ⋂ m, G N m := by
    rw [hG]
    refine Eq.trans ?_ (tail_union (fun m j => b.F i m (q j)) fun m j => (hF m (q j)).2)
    exact (hq.iUnion_comp fun p => ⋂ m, b.F i m p).symm
  have htail' : d'.tail i = ⋃ N, ⋂ m, G' N m := by
    rw [hG']
    refine Eq.trans ?_ (tail_union (fun m j => d'.F i m (q j)) fun m j => (hF' m (q j)).2)
    exact (hq.iUnion_comp fun p => ⋂ m, d'.F i m p).symm
  have hHm : Monotone fun N => ⋂ m, G N m := fun N N' h => iInter_mono fun m => by
    rw [hG]
    exact biUnion_subset_biUnion_left fun j hj =>
      Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.succ_le_succ h))
  have hHm' : Monotone fun N => ⋂ m, G' N m := fun N N' h => iInter_mono fun m => by
    rw [hG']
    exact biUnion_subset_biUnion_left fun j hj =>
      Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.succ_le_succ h))
  -- cylinders
  obtain ⟨cyl, hcyl⟩ : ∃ cyl : Set (Set Code), cyl = {C | ∃ (n : ℕ) (S : ℕ → Set Curve) (T : Set ℝ),
      (∀ l, MeasurableSet (S l)) ∧ MeasurableSet T ∧
        C = {c : Code | (∀ l ≤ n, c.1 l ∈ S l) ∧ c.2 ∈ T}} := ⟨_, rfl⟩
  have hcylm : ∀ C ∈ cyl, MeasurableSet C := by
    intro C hC
    rw [hcyl] at hC
    obtain ⟨n, S, T, hS, hT, rfl⟩ := hC
    have h1 : MeasurableSet {c : Code | ∀ l ≤ n, c.1 l ∈ S l} := by
      have h2 : {c : Code | ∀ l ≤ n, c.1 l ∈ S l} =
          ⋂ l, ⋂ (_ : l ≤ n), (fun c : Code => c.1 l) ⁻¹' S l := by
        ext c; simp
      rw [h2]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        ((measurable_pi_apply l).comp measurable_fst) (hS l)
    exact h1.inter (measurable_snd hT)
  have hcylp : IsPiSystem cyl := by
    intro C hC D hD _
    rw [hcyl] at hC hD ⊢
    obtain ⟨n, S, T, hS, hT, rfl⟩ := hC
    obtain ⟨n', S', T', hS', hT', rfl⟩ := hD
    refine ⟨max n n', fun l => (if l ≤ n then S l else univ) ∩ (if l ≤ n' then S' l else univ),
      T ∩ T', fun l => ?_, hT.inter hT', ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · split_ifs
        exacts [hS l, MeasurableSet.univ]
      · split_ifs
        exacts [hS' l, MeasurableSet.univ]
    · ext c
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨fun l _ => ⟨?_, ?_⟩, h2, h4⟩
        · split_ifs with h
          exacts [h1 l h, mem_univ _]
        · split_ifs with h
          exacts [h3 l h, mem_univ _]
      · rintro ⟨h1, h2, h4⟩
        refine ⟨⟨fun l hl => ?_, h2⟩, fun l hl => ?_, h4⟩
        · have := (h1 l (le_trans hl (le_max_left _ _))).1
          rwa [if_pos hl] at this
        · have := (h1 l (le_trans hl (le_max_right _ _))).2
          rwa [if_pos hl] at this
  have hcylg : (inferInstance : MeasurableSpace Code) = MeasurableSpace.generateFrom cyl := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hcylm)
    have h1 : @Measurable Code (ℕ → Curve) (MeasurableSpace.generateFrom cyl) _ Prod.fst := by
      refine @measurable_pi_lambda Code ℕ (fun _ => Curve) (MeasurableSpace.generateFrom cyl) _
        _ fun l => ?_
      intro S hS
      refine MeasurableSpace.measurableSet_generateFrom ?_
      rw [hcyl]
      refine ⟨l, fun l' => if l' = l then S else univ, univ, fun l' => ?_,
        MeasurableSet.univ, ?_⟩
      · dsimp only
        split_ifs
        exacts [hS, MeasurableSet.univ]
      · ext c
        constructor
        · intro h
          refine ⟨fun l' _ => ?_, mem_univ _⟩
          dsimp only
          split_ifs with h'
          · subst h'; exact h
          · exact mem_univ _
        · intro h
          have := h.1 l le_rfl
          change c.1 l ∈ S
          simpa only [ite_true] using this
    have h2 : @Measurable Code ℝ (MeasurableSpace.generateFrom cyl) _ Prod.snd := by
      intro T hT
      refine MeasurableSpace.measurableSet_generateFrom ?_
      rw [hcyl]
      refine ⟨0, fun _ => univ, T, fun _ => MeasurableSet.univ, hT, ?_⟩
      ext c
      simp
    exact sup_le h1.comap_le h2.comap_le
  have key : ∀ C ∈ cyl, P (b.X i ⁻¹' C ∩ b.tail i) = Q (d'.X i ⁻¹' C ∩ d'.tail i) := by
    intro C hC
    have hCm := hcylm C hC
    rw [hcyl] at hC
    obtain ⟨n, S, T, hS, hT, hCe⟩ := hC
    have hN : ∀ N, P (b.X i ⁻¹' C ∩ ⋂ m, G N m) = Q (d'.X i ⁻¹' C ∩ ⋂ m, G' N m) := by
      intro N
      have hfin : ∀ m, max n (i + 1) < m →
          P (b.X i ⁻¹' C ∩ G N m) = Q (d'.X i ⁻¹' C ∩ G' N m) := by
        intro m hm
        obtain ⟨M, hM, hae⟩ := hf m (lt_of_le_of_lt (le_max_right _ _) hm)
        have h1 : MeasurableSet (b.X i ⁻¹' C ∩ G N m) := (hXm hCm).inter (hGm N m)
        have h2 : MeasurableSet (d'.X i ⁻¹' C ∩ G' N m) := (hYm hCm).inter (hGm' N m)
        rw [← hM.1, ← hM.2, Measure.map_apply measurable_fst h1,
          Measure.map_apply measurable_snd h2]
        refine measure_congr (eventuallyEq_set.2 (hae.mono fun u hu => ?_))
        have hGiff : u.1 ∈ G N m ↔ u.2 ∈ G' N m := by
          rw [hG, hG']
          simp only [mem_iUnion]
          exact exists₂_congr fun j _ => hu.1 (q j)
        have hCiff : u.1 ∈ G N m → (b.X i u.1 ∈ C ↔ d'.X i u.2 ∈ C) := by
          intro h
          rw [hG] at h
          simp only [mem_iUnion] at h
          obtain ⟨j, -, hj⟩ := h
          have hs := hu.2.2 ⟨q j, hj⟩
          have hfirst : ∀ l ≤ n, (b.X i u.1).1 l = (d'.X i u.2).1 l := fun l hl =>
            hu.2.1 l (le_trans hl (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm)))
          rw [hCe]
          change ((∀ l ≤ n, _) ∧ _) ↔ ((∀ l ≤ n, _) ∧ _)
          rw [hs]
          exact and_congr_left' (forall₂_congr fun l hl => by rw [hfirst l hl])
        constructor
        · rintro ⟨h3, h4⟩
          exact ⟨(hCiff h4).1 h3, hGiff.1 h4⟩
        · rintro ⟨h3, h4⟩
          have h5 := hGiff.2 h4
          exact ⟨(hCiff h5).2 h3, h5⟩
      have t1 : Tendsto (fun m => P (b.X i ⁻¹' C ∩ G N m)) atTop
          (𝓝 (P (b.X i ⁻¹' C ∩ ⋂ m, G N m))) := by
        rw [inter_iInter]
        exact tendsto_measure_iInter_atTop
          (fun m => ((hXm hCm).inter (hGm N m)).nullMeasurableSet)
          (fun m m' h => inter_subset_inter_right _ (hGa N h)) ⟨0, measure_ne_top _ _⟩
      have t2 : Tendsto (fun m => Q (d'.X i ⁻¹' C ∩ G' N m)) atTop
          (𝓝 (Q (d'.X i ⁻¹' C ∩ ⋂ m, G' N m))) := by
        rw [inter_iInter]
        exact tendsto_measure_iInter_atTop
          (fun m => ((hYm hCm).inter (hGm' N m)).nullMeasurableSet)
          (fun m m' h => inter_subset_inter_right _ (hGa' N h)) ⟨0, measure_ne_top _ _⟩
      refine tendsto_nhds_unique t1 (t2.congr' ?_)
      filter_upwards [eventually_gt_atTop (max n (i + 1))] with m hm
      exact (hfin m hm).symm
    rw [htail, htail', inter_iUnion, inter_iUnion]
    have m1 : Monotone fun N => b.X i ⁻¹' C ∩ ⋂ m, G N m := fun N N' h =>
      inter_subset_inter_right _ (hHm h)
    have m2 : Monotone fun N => d'.X i ⁻¹' C ∩ ⋂ m, G' N m := fun N N' h =>
      inter_subset_inter_right _ (hHm' h)
    rw [m1.measure_iUnion, m2.measure_iUnion]
    exact iSup_congr hN
  have heq : ∀ C ∈ cyl, (P.restrict (b.tail i)).map (b.X i) C =
      (Q.restrict (d'.tail i)).map (d'.X i) C := by
    intro C hC
    have hCm := hcylm C hC
    rw [Measure.map_apply hXm hCm, Measure.map_apply hYm hCm,
      Measure.restrict_apply (hXm hCm), Measure.restrict_apply (hYm hCm)]
    exact key C hC
  refine ext_of_generate_finite cyl hcylg hcylp heq (heq univ ?_)
  rw [hcyl]
  exact ⟨0, fun _ => univ, univ, fun _ => MeasurableSet.univ, MeasurableSet.univ, by
    ext c; simp⟩

end Transfer
end Items

end IGBlueprint.Lib.N27_1.Q025
