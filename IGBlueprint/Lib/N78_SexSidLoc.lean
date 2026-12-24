import IGBlueprint.Lib.N78_SideFree
import IGBlueprint.Lib.N78_PlaneAccess
import IGBlueprint.Lib.N77_2FinTai
import IGBlueprint.Lib.N77_2FinCor

/-!
# 78.1, `SideStep`: the second line near the past of the first

`f` is the first line, `k` the second one, between `f` and its next translate. `Pinch f k T x`: at `x` the line `k` meets the past of `f` and the past of
the next translate, both up to the time `T`.

* `loc`: where there is no pinch, the points of `k` off the past lie locally in one connected set off the past.
* `chain`: the same along an open interval of times without a pinch.
* `ex_after`: after the last pinch the points of `k` off the past are in the exterior.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_SexSid

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin

variable {f k : ℝ → ℂ} {T τ : ℝ}

/-- `k` meets the past of `f` and the past of the next translate. -/
def Pinch (f k : ℝ → ℂ) (T x : ℝ) : Prop := (∃ s ≤ T, k x = f s) ∧ ∃ s ≤ T, k x = deck 1 (f s)

theorem deck_form (n : ℤ) (z : ℂ) : deck n z = z + (n : ℂ) * (2 * Real.pi * Complex.I) := by
  simp only [deck, fullTurn]; push_cast; ring

/-- Without a pinch the past is near `k τ` only on one side. -/
theorem one_side (h : Mid f k) (hP : ¬ Pinch f k T τ) :
    (∀ n : ℤ, 1 ≤ n → ∀ s ≤ T, k τ ≠ deck n (f s)) ∨ ∀ n : ℤ, n ≤ 0 → ∀ s ≤ T, k τ ≠ deck n (f s) := by
  by_contra! hn
  obtain ⟨⟨n, hn1, σ, hσ, e⟩, m, hm, v, hv, e'⟩ := hn
  have hf := h.cf.line
  have hk := h.ck.line
  obtain ⟨y₀, h0⟩ : k τ ∈ range f := by
    refine mem_range_of_notMem hf ?_ (h.lo.up hk τ)
    rw [e']
    have := (h.cf.le hm).down (proper_deck hf m) v
    rwa [deck_zero_comp] at this
  obtain ⟨y₁, h1⟩ : k τ ∈ range (deck 1 ∘ f) := by
    refine mem_range_of_notMem (proper_deck hf 1) (h.up.down hk τ) ?_
    rw [e]; exact (h.cf.le hn1).up (proper_deck hf n) σ
  refine hP ⟨⟨y₀, ?_, h0.symm⟩, y₁, ?_, h1.symm⟩
  · by_contra hy
    push Not at hy
    rcases hm.lt_or_eq with hm | rfl
    · exact h.cf.order (n := n) (m := -m) (by omega) (by omega) (hσ.trans hy.le) (hv.trans hy.le) (h0.trans e) (by rw [neg_neg]; exact h0.trans e')
    · have : f y₀ = f v := by rw [h0, e']; simp [deck]
      exact absurd (hf.inj this) (hv.trans_lt hy).ne'
  · by_contra hy
    push Not at hy
    have aux : ∀ {j : ℤ} {w : ℝ}, k τ = deck j (f w) → f y₁ = deck (j - 1) (f w) := fun {j w} ew => by
      have h2 := congrArg (deck (-1)) (h1.trans ew)
      simp only [Function.comp] at h2
      rw [deck_cancel, deck_add] at h2
      rw [h2]; congr 1; ring
    rcases hn1.lt_or_eq with hn1 | rfl
    · exact h.cf.order (n := n - 1) (m := -(m - 1)) (by omega) (by omega) (hσ.trans hy.le) (hv.trans hy.le) (aux e) (by rw [neg_neg]; exact aux e')
    · have : f y₁ = f σ := by rw [aux e]; simp [deck]
      exact absurd (hf.inj this) (hσ.trans_lt hy).ne'

/-- `D` is a side of `k` off the turns of the past which come near `k τ`. -/
theorem side_loc (hk : ProperLine k) (hf : ProperLine f) {D : Set ℂ}
    (loc : ∀ s, ∀ N ∈ 𝓝 (k s), ∃ M ∈ 𝓝 (k s), ∃ V : Set ℂ, IsPreconnected V ∧ D ∩ M ⊆ V ∧ V ⊆ D ∩ N)
    (cl : ∀ s, k s ∈ closure D)
    (hD : ∀ n : ℤ, (∀ s ≤ T, deck n (f s) ∉ D) ∨ ∀ s ≤ T, k τ ≠ deck n (f s)) {N : Set ℂ} (hN : N ∈ 𝓝 (Complex.exp (k τ))) :
    ∃ C ⊆ N, IsPreconnected C ∧ Disjoint C (seg (Complex.exp ∘ f) T) ∧
      ∀ᶠ t in 𝓝 τ, Complex.exp (k t) ∉ seg (Complex.exp ∘ f) T → Complex.exp (k t) ∈ C := by
  set K : Set ℤ := {n | ∀ s ≤ T, k τ ≠ f s + (n : ℂ) * (2 * Real.pi * Complex.I)} with hK
  have far := N78_SideFree.turns_far hf T (k τ) K fun n hn => hn
  have hN1 : Complex.exp ⁻¹' N ∩ {w | ∀ n ∈ K, ∀ s ≤ T, w ≠ f s + (n : ℂ) * (2 * Real.pi * Complex.I)} ∈ 𝓝 (k τ) :=
    inter_mem (Complex.continuous_exp.continuousAt.preimage_mem_nhds hN) far
  obtain ⟨M, hM, V, hV, h1, h2⟩ := loc τ _ hN1
  set S : Set ℂ := {w | w ∈ range k ∧ w ∈ interior M ∧ w ∈ interior (Complex.exp ⁻¹' N) ∧ Complex.exp w ∉ seg (Complex.exp ∘ f) T} with hS
  have hScl : S ⊆ closure V := by
    rintro w ⟨⟨s, rfl⟩, hwM, -, -⟩
    refine closure_mono (?_ : interior M ∩ D ⊆ V) (isOpen_interior.inter_closure ⟨hwM, cl s⟩)
    exact fun z hz => h1 ⟨hz.2, interior_subset hz.1⟩
  refine ⟨Complex.exp '' (V ∪ S), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw | hw, rfl⟩
    · exact (h2 hw).2.1
    · exact (interior_subset hw.2.2.1 : w ∈ Complex.exp ⁻¹' N)
  · exact (hV.subset_closure subset_union_left (union_subset subset_closure hScl)).image _ Complex.continuous_exp.continuousOn
  · rw [disjoint_left]
    rintro _ ⟨w, hw | hw, rfl⟩ hstub
    swap
    · exact hw.2.2.2 hstub
    obtain ⟨n, s, hs, rfl⟩ := exp_mem_seg.1 hstub
    rcases hD n with h3 | h3
    · exact h3 s hs (h2 hw).1
    · exact (h2 hw).2.2 n (fun s hs => by rw [← deck_form]; exact h3 s hs) s hs (deck_form _ _)
  · have ho : ∀ A ∈ 𝓝 (k τ), ∀ᶠ t in 𝓝 τ, k t ∈ interior A := fun A hA => hk.cont.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hA)
    filter_upwards [ho M hM, ho _ (Complex.continuous_exp.continuousAt.preimage_mem_nhds hN)] with t ht1 ht2 ht3
    exact ⟨k t, Or.inr ⟨mem_range_self t, ht1, ht2, ht3⟩, rfl⟩

/-- **Where there is no pinch the free part is locally connected.** -/
theorem loc (h : Mid f k) (hP : ¬ Pinch f k T τ) {N : Set ℂ} (hN : N ∈ 𝓝 (Complex.exp (k τ))) :
    ∃ C ⊆ N, IsPreconnected C ∧ Disjoint C (seg (Complex.exp ∘ f) T) ∧
      ∀ᶠ t in 𝓝 τ, Complex.exp (k t) ∉ seg (Complex.exp ∘ f) T → Complex.exp (k t) ∈ C := by
  have hf := h.cf.line
  have hk := h.ck.line
  have d1 : ∀ n : ℤ, 1 ≤ n → ∀ s, deck n (f s) ∉ downSet k := fun n hn s => (h.up.trans (h.cf.le hn)).up (proper_deck hf n) s
  have d0 : ∀ n : ℤ, n ≤ 0 → ∀ s, deck n (f s) ∉ upSet k := fun n hn s => by
    have h1 := h.cf.le hn
    rw [deck_zero_comp] at h1
    exact (h1.trans h.lo).down (proper_deck hf n) s
  rcases one_side h hP with h1 | h1
  · refine side_loc hk hf (fun s N hN => N78_SideLoc.up_loc hk s hN) (N78_PlaneAccess.mem_closure_upSet hk) (fun n => ?_) hN
    rcases le_or_gt n 0 with hn | hn
    · exact Or.inl fun s _ => d0 n hn s
    · exact Or.inr (h1 n hn)
  · refine side_loc hk hf (fun s N hN => N78_SideLoc.down_loc hk s hN) (N78_SideFree.mem_closure_downSet hk) (fun n => ?_) hN
    rcases le_or_gt n 0 with hn | hn
    · exact Or.inr (h1 n hn)
    · exact Or.inl fun s _ => d1 n hn s

/-- **Along an interval without a pinch** the free points lie in one connected set off the past. -/
theorem chain (h : Mid f k) {J : Set ℝ} (hJ : IsPreconnected J) (hP : ∀ t ∈ J, ¬ Pinch f k T t) {N : Set ℂ}
    (hN : ∀ t ∈ J, N ∈ 𝓝 (Complex.exp (k t))) :
    ∃ C ⊆ N, IsPreconnected C ∧ Disjoint C (seg (Complex.exp ∘ f) T) ∧
      ∀ t ∈ J, Complex.exp (k t) ∉ seg (Complex.exp ∘ f) T → Complex.exp (k t) ∈ C := by
  have hex : ∀ t : ℝ, ∃ C : Set ℂ, t ∈ J → C ⊆ N ∧ IsPreconnected C ∧ Disjoint C (seg (Complex.exp ∘ f) T) ∧
      ∀ᶠ s in 𝓝 t, Complex.exp (k s) ∉ seg (Complex.exp ∘ f) T → Complex.exp (k s) ∈ C := fun t => by
    by_cases ht : t ∈ J
    · obtain ⟨C, h1, h2, h3, h4⟩ := loc h (hP t ht) (hN t ht)
      exact ⟨C, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, fun h => absurd h ht⟩
  choose C hC using hex
  refine ⟨⋃ t ∈ J, C t, iUnion₂_subset fun t ht => (hC t ht).1, ?_, ?_, fun t ht hfree => ?_⟩
  · refine IsPreconnected.biUnion_of_reflTransGen (fun t ht => (hC t ht).2.1) fun x hx y hy => ?_
    have key : Relation.ReflTransGen (fun i j => (C i ∩ C j).Nonempty ∧ i ∈ J ∧ j ∈ J) x y := by
      refine hJ.induction₂ (fun a b => Relation.ReflTransGen (fun i j => (C i ∩ C j).Nonempty ∧ i ∈ J ∧ j ∈ J) a b) (fun t ht => ?_)
        (fun a b c _ _ _ h1 h2 => h1.trans h2) (fun a b _ _ h1 => ?_) hx hy
      · have h4 := eventually_eventually_nhds.2 (hC t ht).2.2.2
        filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with s hs hsJ
        obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hs.and (hC s hsJ).2.2.2)
        obtain ⟨u, hu, hug⟩ := h.dense (show s < s + ε by linarith)
        obtain ⟨h5, h6⟩ := hb (show dist u s < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
        have hfree := Mid.gap_off h.cf hug T
        exact .single ⟨⟨_, h5 hfree, h6 hfree⟩, ht, hsJ⟩
      · induction h1 with
        | refl => exact .refl
        | tail _ h2 ih => exact .head ⟨by rw [inter_comm]; exact h2.1, h2.2.2, h2.2.1⟩ (ih h2.2.1)
    clear hx hy
    induction key with
    | refl => exact .refl
    | tail _ h2 ih => exact ih.tail ⟨h2.1, h2.2.1⟩
  · simp only [disjoint_iUnion_left]
    exact fun t ht => (hC t ht).2.2.1
  · exact mem_iUnion₂.2 ⟨t, ht, (hC t ht).2.2.2.self_of_nhds hfree⟩

/-- **After the last pinch** the free points are in the exterior. -/
theorem ex_after (h : Mid f k) {J : Set ℝ} (hJ : IsPreconnected J) (hP : ∀ t ∈ J, ¬ Pinch f k T t) (hinf : ∀ᶠ t in atTop, t ∈ J)
    {t : ℝ} (ht : t ∈ J) (hfree : Complex.exp (k t) ∉ seg (Complex.exp ∘ f) T) : pt (Complex.exp (k t)) ∈ Ex (Complex.exp ∘ f) T := by
  obtain ⟨C, -, h2, h3, h4⟩ := chain h hJ hP (N := univ) fun _ _ => univ_mem
  obtain ⟨M, hM⟩ := (hinf.and (h.ck.ginf.eventually (far_ex h.cf.gcont h.cf.gzero T))).exists_forall_of_atTop
  obtain ⟨u, hu, hug⟩ := h.dense (show M < M + 1 by linarith)
  obtain ⟨h5, h6⟩ := hM u hu.1.le
  exact subset_ex h2 h3 (h4 u h5 (Mid.gap_off h.cf hug T)) h6 ⟨_, h4 t ht hfree, rfl⟩

end IGBlueprint.Lib.N78_SexSid
