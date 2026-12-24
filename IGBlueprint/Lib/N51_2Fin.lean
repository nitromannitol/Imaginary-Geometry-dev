import IGBlueprint.Lib.N51_2FinSfx

/-!
# Node 51.2: uniform approximation of boundary branches

`n51_2_of`: the statement of node 51.2, given 35.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- Failure of the first clause gives a sequence of distinct labels with large suffixes, each cut after the earlier labels of the sequence. -/
theorem bad_seq {T : BoundaryTree} {e : ℕ → Sph} (hTe : ∀ i j, e i = e j → T i = T j) {f : SphereMap} {ε : ℝ} (hε : 0 < ε)
    (h : ¬ ∀ᶠ m in atTop, ∀ i, m ≤ i → sDiam (f '' (T.suffix m i).trace) < ε) :
    ∃ s a : ℕ → ℕ, StrictMono s ∧ (∀ n' n, n' < n → s n' < a n) ∧ (∀ n, ∀ k < s n, e k ≠ e (s n)) ∧
      ∀ n, ε ≤ sDiam (f '' (T.suffix (a n) (s n)).trace) := by
  classical
  have h1 : ∀ m : ℕ, ∃ i, m ≤ i ∧ ε ≤ sDiam (f '' (T.suffix m i).trace) ∧ ∀ k < i, e k ≠ e i := by
    intro m
    rw [eventually_atTop] at h
    push Not at h
    obtain ⟨m', hm', i, hi, h2⟩ := h m
    -- a larger number of earlier labels makes the suffix smaller
    have h3 : ε ≤ sDiam (f '' (T.suffix m i).trace) := by
      refine h2.trans ?_
      refine diam_le (Real.sSup_nonneg ?_) ?_
      · rintro _ ⟨x, _, y, _, rfl⟩; exact sdist_nonneg x y
      · have hsub : f '' (T.suffix m' i).trace ⊆ f '' (T.suffix m i).trace := by
          rw [trace_suffix, trace_suffix]
          refine image_mono (image_mono (Icc_subset_Icc_left ?_))
          refine csSup_le_csSup (ce_bdd T m' i) (insert_nonempty _ _) (insert_subset_insert ?_)
          rintro x ⟨hx, j, hj, hp⟩
          exact ⟨hx, j, hj.trans_le hm', hp⟩
        exact fun x hx y hy => le_diam (hsub hx) (hsub hy)
    have hex : ∃ k, e k = e i := ⟨i, rfl⟩
    have h4 := Nat.find_spec hex
    have h5 : T (Nat.find hex) = T i := hTe _ _ h4
    refine ⟨Nat.find hex, ?_, ?_, fun k hk hk' => Nat.find_min hex hk (hk'.trans h4)⟩
    · by_contra hlt
      exact absurd ((h3.trans (diam_dup T (not_le.1 hlt) h5 f)).trans_lt hε) (lt_irrefl _)
    · have h6 : T.suffix m (Nat.find hex) = T.suffix m i := by
        unfold BoundaryTree.suffix BoundaryTree.commonEnd
        rw [h5]
      rw [h6]; exact h3
  choose J hJ1 hJ2 hJ3 using h1
  let a : ℕ → ℕ := fun n => Nat.rec 0 (fun _ b => J b + 1) n
  have ha : ∀ n, a (n + 1) = J (a n) + 1 := fun n => rfl
  have ham : Monotone a := monotone_nat_of_le_succ fun n => by rw [ha]; exact (hJ1 _).trans (Nat.le_succ _)
  have hsa : ∀ n' n, n' < n → J (a n') < a n := fun n' n hn => lt_of_lt_of_le (by rw [ha]; exact Nat.lt_succ_self _) (ham (Nat.succ_le_of_lt hn))
  exact ⟨fun n => J (a n), a, strictMono_nat_of_lt_succ fun n => (hsa n (n + 1) (Nat.lt_succ_self n)).trans_le (hJ1 _), hsa,
    fun n => hJ3 _, fun n => hJ2 _⟩

/-- **Node 51.2**, given 35.3. -/
theorem n51_2_of (h35 : Open35_3) : Statement := by
  classical
  intro K w e U a b f hK hw2 he _ hf
  have hw : w.branching K := ⟨hw2.1, fun s r hr => (hw2.2 s r hr).trans (by unfold avoid; linarith [hK.1])⟩
  have hef : ∀ i, e i ∈ frontier half := fun i => he.1 ⟨i, rfl⟩
  obtain ⟨M, hM1, hM⟩ := tail h35 hK
  -- real coordinates of the labels
  have hy : ∀ i, ∃ y : ℝ, e i ≠ pole → e i = realPt y := fun i => by
    rcases N17_2Far.frontier_half_cases (hef i) with h | ⟨x, h⟩
    · exact ⟨0, fun h' => absurd h h'⟩
    · exact ⟨x, fun _ => h⟩
  choose y hy using hy
  set D : Jx w → Set ℕ := fun j => {i | e i ≠ pole ∧ chartOf j (e i) ∈ realPt '' Ioo (loOf j) (hiOf j) ∧ ∀ k < i, e k ≠ e i} with hD
  have hp : ∀ (j : Jx w) (i : ℕ), ∃ s : ℝ, i ∈ D j → chartOf j (realPt (y i)) = realPt s ∧ s ∈ Ioo (loOf j) (hiOf j) := fun j i => by
    by_cases h : i ∈ D j
    · obtain ⟨h1, ⟨s, hs, h2⟩, _⟩ := h
      exact ⟨s, fun _ => ⟨by rw [← hy i h1]; exact h2.symm, hs⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose p hp using hp
  have hinj : ∀ j, InjOn y (D j) := fun j i hi i' hi' h => by
    have h1 : e i = e i' := by rw [hy i hi.1, hy i' hi'.1, h]
    rcases lt_trichotomy i i' with h2 | h2 | h2
    · exact absurd h1 (hi'.2.2 i h2)
    · exact h2
    · exact absurd h1.symm (hi.2.2 i' h2)
  -- the almost sure properties
  have aC : ∀ᵐ g ∂w.field K, ∀ j : Jx w, adm j → ¬ ∃ S ⊆ D j, S.Infinite ∧ ∀ i ∈ S, ∀ i' ∈ S, i < i' →
      Late K w (chartOf j) (M * radOf j) y (p j) g i i' := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : adm j
    · have h1 := adm_ends hj
      filter_upwards [hM w hw (chartOf j) (loOf j) (hiOf j) (radOf j) (chart_coord j) hj.1 h1.1 h1.2.1 h1.2.2 hj.2 y (p j) (D j) (fun i hi => hp j i hi)
        (hinj j)] with g hg _ using hg
    · exact ae_of_all _ fun g h => absurd h hj
  have aA : ∀ᵐ g ∂w.field K, ∀ i, e i ≠ pt 0 → (targetBranch K w (e i) g).run 1 = e i ∧ (targetBranch K w (e i) g).trace ⊆ closure half := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h : e i = pt 0
    · exact ae_of_all _ fun g h' => absurd h h'
    · filter_upwards [N51_1Fin.Tre.branch_runs hK hw (hef i) h, branch_side hK hw (hef i) h] with g h1 h2 _ using ⟨h1.1.1, h2.2⟩
  have aB : ∀ᵐ g ∂w.field K, ∀ i j, e i ≠ e j →
      (targetBranch K w (e i) g).toSplit half (e i) (e j) = (targetBranch K w (e j) g).toSplit half (e i) (e j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases h : e i = e j
    · exact ae_of_all _ fun g h' => absurd h h'
    · filter_upwards [N51_1Fin.Tre.split_ae h35 hK hw (frontier_subset_closure (hef i)) (frontier_subset_closure (hef j)) h] with g hg _ using hg
  filter_upwards [aC, aA, aB] with g hC hA hB
  set T : BoundaryTree := boundaryTree K w e g with hT
  have hTi : ∀ i, T i = targetBranch K w (e i) g := fun i => rfl
  have hend : ∀ i, (T i).run 1 ∈ frontier half := fun i => by
    rw [hTi]
    by_cases h : e i = pt 0
    · have h1 : targetBranch K w (e i) g = Curve.const (pt 0) := by unfold targetBranch; rw [ite_eq_left h]
      have h2 : (Curve.const (pt 0)).run 1 = pt 0 := N5_2Fin.run_const (F := fun _ => pt 0) (fun _ => rfl) 1 ⟨zero_le_one, le_rfl⟩
      rw [h1, h2, ← h]
      exact hef i
    · rw [(hA i h).1]; exact hef i
  -- the first clause
  have h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ i, m ≤ i → sDiam (f '' (T.suffix m i).trace) < ε := by
    intro ε hε
    by_contra hcon
    obtain ⟨s, a', hs, hsa, hfirst, hbad⟩ := bad_seq (e := e) (fun i j h => by rw [hTi, hTi, h]) hε hcon
    have hqi : Function.Injective fun n => e (s n) := fun n n' h => by
      rcases lt_trichotomy n n' with h2 | h2 | h2
      · exact absurd h (hfirst n' _ (hs h2))
      · exact h2
      · exact absurd h.symm (hfirst n _ (hs h2))
    obtain ⟨p₀, hp₀, hclus⟩ := (isClosed_frontier (s := half)).isCompact.exists_mapClusterPt (f := atTop) (u := fun n => e (s n))
      (tendsto_principal.2 (Eventually.of_forall fun n => hef (s n)))
    rw [mapClusterPt_iff_frequently] at hclus
    -- a neighbourhood where the chart varies little
    have hcf : ContinuousWithinAt f (closure half) p₀ := hf.1.1.2 p₀ (frontier_subset_closure hp₀)
    have hVn : {x | sdist (f x) (f p₀) < ε / 3} ∈ 𝓝[closure half] p₀ := by
      have h2 : Continuous fun z : Sph => sdist z (f p₀) := N17_2Moves.continuous_sdist.comp (continuous_id.prodMk continuous_const)
      have h3 := h2.continuousAt.comp_continuousWithinAt hcf
      refine h3.eventually_lt continuousWithinAt_const ?_
      show sdist (f p₀) (f p₀) < ε / 3
      rw [IGBlueprint.Lib.sdist_self]; positivity
    obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hVn
    obtain ⟨j, hj, hjV, hjN⟩ := select w hM1 hp₀ hV (q := fun n => e (s n)) (fun n => hef _) hqi hclus
    set N := {n | chartOf j (e (s n)) ∈ realPt '' Ioo (loOf j) (hiOf j)} with hN
    have hSD : s '' N ⊆ D j := by
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨fun h => hj.2 pole (Or.inl (Or.inr rfl)) (h ▸ hn), hn, hfirst n⟩
    refine hC j hj ⟨s '' N, hSD, hjN.image hs.injective.injOn, ?_⟩
    rintro _ ⟨n', hn', rfl⟩ _ ⟨n, hn, rfl⟩ hlt
    have hnn : n' < n := hs.lt_iff_lt.1 hlt
    have hi := hSD ⟨n', hn', rfl⟩
    have hi' := hSD ⟨n, hn, rfl⟩
    have e1 := hy _ hi.1
    have e2 := hy _ hi'.1
    have c1 := hp j _ hi
    have c2 := hp j _ hi'
    have hne0 : e (s n) ≠ pt 0 := fun h => hj.2 (pt 0) (Or.inl (Or.inl rfl)) (h ▸ hn)
    have hAn := hA (s n) hne0
    set S := arc (chartOf j) (min (p j (s n')) (p j (s n))) (max (p j (s n')) (p j (s n))) with hSdef
    have m1 : e (s n') ∈ S := ⟨p j (s n'), ⟨min_le_left _ _, le_max_left _ _⟩, by rw [e1]; exact c1.1.symm⟩
    have m2 : e (s n) ∈ S := ⟨p j (s n), ⟨min_le_right _ _, le_max_right _ _⟩, by rw [e2]; exact c2.1.symm⟩
    have hSc : IsClosed S := isClosed_arc (chart_coord j).mob.cont _ _
    have hce : (T (s n)).firstTime S ≤ T.commonEnd (a' n) (s n) := by
      refine ce_ge T (hsa n' n hnn) fun t ht hmiss => ?_
      exact couple (hB (s n) (s n') (fun h => hnn.ne (hqi h.symm))).symm (arc_conn (chart_coord j).mob _ _) (arc_half (chart_coord j) _ _) m2 m1 ht hmiss
    have hhit : (T (s n)).run ((T (s n)).firstTime S) ∈ S :=
      run_ft hSc ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hTi, hAn.1]; exact m2⟩
    have hex : ∃ t ∈ Icc (T.commonEnd (a' n) (s n)) 1, (T (s n)).run t ∈ exitSet (chartOf j) (M * radOf j) := by
      by_contra hno
      push Not at hno
      refine absurd (hbad n) (not_le.2 (diam_near (p := p₀) hε ?_))
      rw [trace_suffix]
      rintro _ ⟨t, ht, rfl⟩
      exact hVs ⟨hjV _ (hno t ht), hAn.2 ⟨t, ⟨(ce_mem T _ _).1.trans ht.1, ht.2⟩, rfl⟩⟩
    obtain ⟨t, ht, hF⟩ := hex
    have h0 := N15_4Fin.ft_mem S (T (s n))
    refine ⟨t, ⟨(ce_mem T _ _).1.trans ht.1, ht.2⟩, ?_, (T (s n)).firstTime S, ⟨h0.1, hce.trans ht.1⟩, ?_⟩
    · rw [← e2]; exact hF
    · rw [← e2]; exact hhit
  exact ⟨h1, clause_two hf hend h1⟩

end IGBlueprint.Lib.N51_2Fin
