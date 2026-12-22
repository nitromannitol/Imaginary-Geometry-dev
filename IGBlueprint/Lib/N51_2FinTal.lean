import IGBlueprint.Lib.N51_2FinAef

/-!
# Node 51.2: no infinite set of late exits

`tail`: almost surely there is no infinite set of distinct targets on an arc such that each branch leaves the large disc after it has met the arc
to each earlier target of the set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob)

local notation "I" => unitInterval

/-- **The end of an arc**: from some level on, a branch has met the part of the arc between its target and the end. -/
theorem end_ae (h35 : Open35_3) {K : ℝ} (hK : narrow K) {w : Word} (hw : w.branching K) {χ : SphereMap} (hχ : Coord χ) {l u r M : ℝ} (hr : 0 < r)
    (hl : -r ≤ l) (hu : u ≤ r) (hM : 1 < M) (hsp : ∀ q ∈ special w, χ q ∉ realPt '' Ioo l u) {z : ℝ} (y : ℕ → ℝ) :
    ∀ᵐ g ∂w.field K, ∃ m : ℕ, ∀ m' ≥ m, ∀ (i : ℕ) (x : ℝ), χ (realPt (y i)) = realPt x → x ∈ Ioo l u →
      ∀ (α : Type) (_ : Finite α) (Q : α → Set Sph), (∀ a, IsClosed (Q a)) → (∀ a, Q a ⊆ arc χ l u) →
        reach (exitSet χ (M * r)) Q m' (targetBranch K w (realPt (y i)) g) →
        ¬ Disjoint (cut (exitSet χ (M * r)) Q m' (targetBranch K w (realPt (y i)) g)).trace (arc χ (min z x) (max z x)) := by
  have hm := hχ.mob
  have hF : IsClosed (exitSet χ (M * r)) := isClosed_exit hm.cont _
  obtain ⟨q, hq⟩ := hm.bij.2 (realPt z)
  have hzS : ∀ x, q ∈ arc χ (min z x) (max z x) := fun x => ⟨z, ⟨min_le_left _ _, le_max_left _ _⟩, hq.symm⟩
  have hns : ∀ i x, χ (realPt (y i)) = realPt x → x ∈ Ioo l u → realPt (y i) ≠ pt 0 := fun i x h1 h2 h =>
    hsp (pt 0) (Or.inl (Or.inl rfl)) (by rw [← h, h1]; exact ⟨_, h2, rfl⟩)
  by_cases h0 : q = pt 0
  · have h1 : ∀ᵐ g ∂w.field K, ∀ i, realPt (y i) ≠ pt 0 → (targetBranch K w (realPt (y i)) g).run 0 = pt 0 := by
      refine ae_all_iff.2 fun i => ?_
      by_cases h : realPt (y i) = pt 0
      · exact ae_of_all _ fun g h' => absurd h h'
      · filter_upwards [branch_side hK hw (real_front (y i)) h] with g hg _ using hg.1
    filter_upwards [h1] with g hg
    refine ⟨0, fun m' _ i x hx hxI α _ Q _ _ _ => not_disjoint_iff.2 ⟨q, ?_, hzS x⟩⟩
    unfold cut
    rw [N49_3Fin.trace_part _ (lev_mem _ _)]
    exact ⟨0, ⟨le_rfl, (lev_mem _ _).1⟩, by rw [h0]; exact hg i (hns i x hx hxI)⟩
  · have hqf := coord_real hχ hq
    have h1 : ∀ᵐ g ∂w.field K, ∀ i, realPt (y i) ≠ q → (targetBranch K w (realPt (y i)) g).toSplit half (realPt (y i)) q =
        (targetBranch K w q g).toSplit half (realPt (y i)) q := by
      refine ae_all_iff.2 fun i => ?_
      by_cases h : realPt (y i) = q
      · exact ae_of_all _ fun g h' => absurd h h'
      · filter_upwards [N51_1Fin.Tre.split_ae h35 hK hw (frontier_subset_closure (real_front (y i))) (frontier_subset_closure hqf) h] with g hg _ using hg
    filter_upwards [h1] with g hg
    obtain ⟨m, hm0⟩ := no_level (isClosed_arc hm.cont l u) hF (arc_exit hr hl hu hM) (targetBranch K w q g)
    refine ⟨m, fun m' hmm i x hx hxI α _ Q hQ hQs hre hdj => ?_⟩
    refine hm0 α inferInstance Q hQ hQs (reach_anti hmm ?_)
    by_cases h : realPt (y i) = q
    · rw [← h]; exact hre
    · have hd : ∀ a, Disjoint (Q a) (exitSet χ (M * r)) := fun a => (arc_exit hr hl hu hM).mono_left (hQs a)
      have hτ := lev_mem (F := exitSet χ (M * r)) (Q := Q) m' (targetBranch K w (realPt (y i)) g)
      have h2 := couple (hg i h).symm (arc_conn hm (min z x) (max z x)) (arc_half hχ _ _) ⟨x, ⟨min_le_right _ _, le_max_right _ _⟩, hx.symm⟩ (hzS x)
        hτ (by
          unfold cut at hdj
          rw [N49_3Fin.trace_part _ hτ, disjoint_left] at hdj
          exact fun s hs => hdj ⟨s, hs, rfl⟩)
      exact (lev_prefix hF hQ hd h2 (reach_part hF hQ hτ hre le_rfl)).1

/-- The branch leaves through `F` after a visit of the arc to an earlier target. -/
def Late (K : ℝ) (w : Word) (χ : SphereMap) (R : ℝ) (y p : ℕ → ℝ) (g : HField) (i j : ℕ) : Prop :=
  (after (arc χ (min (p i) (p j)) (max (p i) (p j))) (exitSet χ R) (targetBranch K w (realPt (y j)) g)).Nonempty

theorem tail (h35 : Open35_3) {K : ℝ} (hK : narrow K) : ∃ M : ℝ, 1 < M ∧ ∀ (w : Word), w.branching K → ∀ (χ : SphereMap) (l u r : ℝ), Coord χ → 0 < r →
    -r ≤ l → l < u → u ≤ r → (∀ q ∈ special w, χ q ∉ realPt '' Ioo l u) → ∀ (y p : ℕ → ℝ) (D : Set ℕ),
    (∀ i ∈ D, χ (realPt (y i)) = realPt (p i) ∧ p i ∈ Ioo l u) → InjOn y D →
    ∀ᵐ g ∂w.field K, ¬ ∃ S ⊆ D, S.Infinite ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → Late K w χ (M * r) y p g i j := by
  classical
  obtain ⟨M, hM1, hM⟩ := exit_step h35 hK
  refine ⟨M, hM1, fun w hw χ l u r hχ hr hl hlu hu hsp y p D hD hinj => ?_⟩
  have hK0 : 0 < K := by linarith [hK.1]
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hm := hχ.mob
  set F := exitSet χ (M * r) with hFdef
  have hF : IsClosed F := isClosed_exit hm.cont _
  have hy0 : ∀ i ∈ D, y i ≠ 0 := fun i hi h => hsp (pt 0) (Or.inl (Or.inl rfl)) ⟨p i, (hD i hi).2, by rw [← (hD i hi).1, h, ← pt_zero]⟩
  -- the finite families
  let ι : ℕ → Type := fun n => {i : ℕ // i ∈ D ∧ i < n}
  have hfin : ∀ n, Finite (ι n) := fun n => ((finite_lt_nat n).subset fun i (hi : i ∈ D ∧ i < n) => hi.2).to_subtype
  have hft : ∀ n, Fintype (ι n) := fun n => Fintype.ofFinite _
  let x : ∀ n, ι n → ℝ := fun n i => p i.1
  let T : ∀ n, ι n → HField → Curve := fun n i => targetBranch K w (realPt (y i.1))
  have hx : ∀ n i, x n i ∈ Ioo l u := fun n i => (hD i.1 i.2.1).2
  have hxi : ∀ n, Function.Injective (x n) := fun n i j h => Subtype.ext (hinj i.2.1 j.2.1 (real_inj (hm.bij.1 (by
    rw [(hD i.1 i.2.1).1, (hD j.1 j.2.1).1]
    exact congrArg realPt h))))
  have hAr : ∀ n (a : ι n × ι n), Ar χ (x n) a ⊆ arc χ l u := fun n a =>
    arc_mono (le_min (hx n a.1).1.le (hx n a.2).1.le) (max_le (hx n a.1).2.le (hx n a.2).2.le)
  have hArI : ∀ n (a : ι n × ι n), Ar χ (x n) a ⊆ χ ⁻¹' (realPt '' Ioo l u) := fun n a =>
    preimage_mono (image_mono (Icc_subset_Ioo (lt_min (hx n a.1).1 (hx n a.2).1) (max_lt (hx n a.1).2 (hx n a.2).2)))
  have hd : ∀ n (a : ι n × ι n), Disjoint (Ar χ (x n) a) F := fun n a => (arc_exit hr hl hu hM1).mono_left (hAr n a)
  have hQ : ∀ n (a : ι n × ι n), IsClosed (Ar χ (x n) a) := fun n a => isClosed_arc hm.cont _ _
  have hfam : ∀ n, ∀ᵐ g ∂w.field K, Fam χ F (x n) fun i => T n i g := fun n =>
    fam_ae h35 hK hw hχ hr hl hu hM1 hsp (y := fun i : ι n => y i.1) (hx n) (hxi n) fun i => (hD i.1 i.2.1).1
  have hdecay : ∀ n m k, w.field K {g | ∃ i, reach F (Ar χ (x n)) (m + k) (T n i g) ∧ cut F (Ar χ (x n)) m (T n i g) ∈ Bo χ l u (x n i)} ≤
      2 ^ (m + 1) * ENNReal.ofReal (1 / 2) ^ k := fun n m k =>
    decay (T := T n) (fun i => measurable_branch hK hw (hy0 i.1 i.2.1)) hm.cont hF (hd n) (hfam n) (fun i k A hA hAb =>
      hM w χ l u r (x n i) (y i.1) _ inferInstance (Ar χ (x n)) A k hw hχ hr hl hu (hx n i) (hD i.1 i.2.1).1 hsp (hQ n) (hArI n) (hd n) hA
        fun q hq => hAb hq) m k
  -- the ends
  set G : ℕ → Set HField := fun m => {g | ∀ z, z = l ∨ z = u → ∀ (i : ℕ) (x : ℝ), χ (realPt (y i)) = realPt x → x ∈ Ioo l u →
      ∀ (α : Type) (_ : Finite α) (Q : α → Set Sph), (∀ a, IsClosed (Q a)) → (∀ a, Q a ⊆ arc χ l u) →
        reach F Q m (targetBranch K w (realPt (y i)) g) →
        ¬ Disjoint (cut F Q m (targetBranch K w (realPt (y i)) g)).trace (arc χ (min z x) (max z x))} with hG
  have hends : ∀ᵐ g ∂w.field K, ∃ m, g ∈ G m := by
    filter_upwards [end_ae h35 hK hw hχ hr hl hu hM1 hsp (z := l) y, end_ae h35 hK hw hχ hr hl hu hM1 hsp (z := u) y]
      with g h1 h2
    obtain ⟨m₁, h1⟩ := h1
    obtain ⟨m₂, h2⟩ := h2
    refine ⟨max m₁ m₂, ?_⟩
    rintro z (rfl | rfl)
    · exact h1 _ (le_max_left _ _)
    · exact h2 _ (le_max_right _ _)
  set Bad : Set HField := {g | ∃ S ⊆ D, S.Infinite ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → Late K w χ (M * r) y p g i j} with hBad
  have hzero : ∀ m, w.field K (Bad ∩ G m) = 0 := by
    intro m
    have hle : ∀ k, w.field K (Bad ∩ G m) ≤ 2 ^ (m + 1) * ENNReal.ofReal (1 / 2) ^ k := by
      intro k
      set W : ℕ → Set HField := fun n => {g | g ∈ G m ∧ ∃ S : Finset ℕ, (∀ i ∈ S, i ∈ D ∧ i < n) ∧ 2 ^ (m + k + 1) ≤ S.card ∧
        ∀ i ∈ S, ∀ j ∈ S, i < j → Late K w χ (M * r) y p g i j} with hW
      have hWm : Monotone W := fun a b hab g hg => by
        obtain ⟨h1, S, h2, h3⟩ := hg
        exact ⟨h1, S, fun i hi => ⟨(h2 i hi).1, (h2 i hi).2.trans_le hab⟩, h3⟩
      have hsub : Bad ∩ G m ⊆ ⋃ n, W n := by
        rintro g ⟨⟨S, hSD, hS, h1⟩, h2⟩
        obtain ⟨S', hS', hc⟩ := hS.exists_subset_card_eq (2 ^ (m + k + 1))
        refine mem_iUnion.2 ⟨S'.sup id + 1, h2, S', fun i hi => ⟨hSD (hS' hi), Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩, hc.ge,
          fun i hi j hj hij => h1 i (hS' hi) j (hS' hj) hij⟩
      refine (measure_mono hsub).trans ?_
      rw [hWm.measure_iUnion]
      refine iSup_le fun n => le_trans (measure_mono_ae ?_) (hdecay n m k)
      filter_upwards [hfam n] with g hg h
      obtain ⟨h1, S, h2, h3, h4⟩ := h
      have hcard : (S.subtype fun i => i ∈ D ∧ i < n).card = S.card := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem h2]
      obtain ⟨i, hi⟩ := hg.high (ρ := fun i : ι n => i.1) Subtype.val_injective (m + k) (S.subtype fun i => i ∈ D ∧ i < n)
        (fun i hi j hj hij => h4 i.1 (Finset.mem_subtype.1 hi) j.1 (Finset.mem_subtype.1 hj) hij) (by rw [hcard]; exact h3)
      refine ⟨i, hi, ?_⟩
      have hxI := hx n i
      have h5 := h1 l (Or.inl rfl) i.1 (x n i) (hD i.1 i.2.1).1 hxI _ inferInstance (Ar χ (x n)) (hQ n) (hAr n) (reach_anti (Nat.le_add_right m k) hi)
      have h6 := h1 u (Or.inr rfl) i.1 (x n i) (hD i.1 i.2.1).1 hxI _ inferInstance (Ar χ (x n)) (hQ n) (hAr n) (reach_anti (Nat.le_add_right m k) hi)
      rw [min_eq_left hxI.1.le, max_eq_right hxI.1.le] at h5
      rw [min_eq_right hxI.2.le, max_eq_left hxI.2.le] at h6
      exact ⟨h5, h6⟩
    have hlim : Tendsto (fun k : ℕ => (2 : ℝ≥0∞) ^ (m + 1) * ENNReal.ofReal (1 / 2) ^ k) atTop (𝓝 (2 ^ (m + 1) * 0)) := by
      refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) (Or.inr (by finiteness))
      rw [ENNReal.ofReal_lt_one]; norm_num
    rw [mul_zero] at hlim
    exact le_antisymm (ge_of_tendsto' hlim hle) zero_le
  have h1 : w.field K (⋃ m, Bad ∩ G m) = 0 := measure_iUnion_null hzero
  filter_upwards [hends, measure_eq_zero_iff_ae_notMem.1 h1] with g h2 h3 h4
  obtain ⟨m, h5⟩ := h2
  exact h3 (mem_iUnion.2 ⟨m, h4, h5⟩)

end IGBlueprint.Lib.N51_2Fin
