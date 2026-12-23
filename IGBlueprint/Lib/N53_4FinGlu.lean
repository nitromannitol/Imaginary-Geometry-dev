import IGBlueprint.Lib.N48_4FinFrn

/-!
# Node 53.4: gluing small connected sets along a path

`glue`: if at each time there is a small connected set in the open set `Ω` which contains the later points of the path at a dense set of times, then the
path is a uniform limit of paths in `Ω`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N53_4Fin

variable {S : ℝ → ℂ} {Ω : Set ℂ} {D : Set ℝ} {s u : ℝ}

/-- One more piece. -/
theorem glue_step {a b ε : ℝ} (hsa : s ≤ a) (hab : a < b) {v : ℝ → ℂ} (h1 : ContinuousOn v (Icc s a)) (h2 : MapsTo v (Icc s a) Ω)
    (h3 : ∀ r ∈ Icc s a, dist (v r) (S r) < ε) (h4 : v a = S a) (hJ : JoinedIn (Ω ∩ {w | ∀ r ∈ Icc a b, dist w (S r) < ε}) (S a) (S b)) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Icc s b) ∧ MapsTo v (Icc s b) Ω ∧ (∀ r ∈ Icc s b, dist (v r) (S r) < ε) ∧ v b = S b := by
  obtain ⟨γ, hγ⟩ := hJ
  have hba : 0 < b - a := sub_pos.2 hab
  set q : ℝ → ℂ := fun r => γ.extend ((r - a) / (b - a)) with hq
  have hqc : Continuous q := γ.continuous_extend.comp (by fun_prop)
  have hqa : q a = S a := by simp [hq]
  have hqb : q b = S b := by simp [hq, div_self hba.ne']
  have hqm : ∀ r, q r ∈ Ω ∩ {w | ∀ r ∈ Icc a b, dist w (S r) < ε} := fun r => by
    have : q r ∈ range γ := by rw [← γ.extend_range]; exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := this
    rw [← ht]; exact hγ t
  refine ⟨fun r => if r ≤ a then v r else q r, ?_, fun r hr => ?_, fun r hr => ?_, ?_⟩
  · have e : Icc s b = Icc s a ∪ Icc a b := (Icc_union_Icc_eq_Icc hsa hab.le).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed (h1.congr fun r hr => ite_eq_left hr.2) (hqc.continuousOn.congr fun r hr => ?_) isClosed_Icc isClosed_Icc
    show (if r ≤ a then v r else q r) = q r
    split_ifs with h
    · rw [le_antisymm h hr.1, h4, hqa]
    · rfl
  · show (if r ≤ a then v r else q r) ∈ Ω
    split_ifs with h
    · exact h2 ⟨hr.1, h⟩
    · exact (hqm r).1
  · show dist (if r ≤ a then v r else q r) (S r) < ε
    split_ifs with h
    · exact h3 r ⟨hr.1, h⟩
    · exact (hqm r).2 r ⟨(not_le.1 h).le, hr.2⟩
  · show (if b ≤ a then v b else q b) = S b
    rw [ite_eq_right (not_le.2 hab), hqb]

/-- **Gluing along a path.** -/
theorem glue (hS : Continuous S) (hΩ : IsOpen Ω) (hsu : s < u) (hD : ∀ a b, s ≤ a → a < b → ∃ t ∈ Ioo a b, t ∈ D)
    (loc : ∀ τ, s ≤ τ → ∀ ε : ℝ, 0 < ε → ∃ W ⊆ ball (S τ) ε, IsPreconnected W ∧ W ⊆ Ω ∧ ∀ᶠ t in 𝓝[Ici s] τ, t ∈ D → S t ∈ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Icc s u) ∧ MapsTo v (Icc s u) Ω ∧ ∀ r ∈ Icc s u, dist (v r) (S r) < ε := by
  have h1 : ∀ τ ∈ Icc s u, ∃ N : Set ℝ, IsOpen N ∧ τ ∈ N ∧ (∀ t ∈ N, dist (S t) (S τ) < ε / 2) ∧
      ∀ t ∈ N ∩ D, ∀ t' ∈ N ∩ D, s ≤ t → s ≤ t' → JoinedIn (Ω ∩ ball (S τ) (ε / 2)) (S t) (S t') := by
    intro τ hτ
    obtain ⟨W, hW, hWc, hWΩ, hWt⟩ := loc τ hτ.1 (ε / 2) (half_pos hε)
    obtain ⟨N, hN, hNo, hNτ⟩ := _root_.eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1 hWt).and
      (hS.continuousAt.eventually_mem (ball_mem_nhds (S τ) (half_pos hε))))
    refine ⟨N, hNo, hNτ, fun t ht => (hN t ht).2, fun t ht t' ht' hs hs' => ?_⟩
    have a1 : S t ∈ W := (hN t ht.1).1 hs ht.2
    have a2 : S t' ∈ W := (hN t' ht'.1).1 hs' ht'.2
    have hO : IsOpen (Ω ∩ ball (S τ) (ε / 2)) := hΩ.inter isOpen_ball
    have a3 : S t ∈ Ω ∩ ball (S τ) (ε / 2) := ⟨hWΩ a1, hW a1⟩
    have a4 : IsPathConnected (connectedComponentIn (Ω ∩ ball (S τ) (ε / 2)) (S t)) :=
      (hO.connectedComponentIn.isConnected_iff_isPathConnected).1 (isConnected_connectedComponentIn_iff.2 a3)
    have a5 : W ⊆ Ω ∩ ball (S τ) (ε / 2) := fun w hw => ⟨hWΩ hw, hW hw⟩
    exact (a4.joinedIn _ (mem_connectedComponentIn a3) _ (hWc.subset_connectedComponentIn a1 a5 a2)).mono
      (connectedComponentIn_subset _ _)
  choose! N hNo hNτ hNd hNJ using h1
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (s := Icc s u) (c := fun τ : Icc s u => N τ) isCompact_Icc (fun τ => hNo τ τ.2)
    fun τ hτ => mem_iUnion.2 ⟨⟨τ, hτ⟩, hNτ τ hτ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((u - s) / δ)
  have hn0 : (0 : ℝ) < n := (div_pos (sub_pos.2 hsu) hδ).trans hn
  set h : ℝ := (u - s) / n with hh
  have h0 : 0 < h := div_pos (sub_pos.2 hsu) hn0
  have hhδ : h < δ := by rw [hh, div_lt_iff₀ hn0]; rwa [div_lt_iff₀ hδ, mul_comm] at hn
  have hhn : s + n * h = u := by rw [hh]; field_simp; ring
  have hk0 : ∀ k : ℕ, 0 ≤ (k : ℝ) * h := fun k => by positivity
  have hex : ∀ k : ℕ, ∃ t ∈ Ioo (s + k * h) (s + (k + 1) * h), t ∈ D := fun k => hD _ _ (by linarith [hk0 k]) (by nlinarith)
  choose d hd hdD using hex
  have hds : ∀ k, s < d k := fun k => by linarith [(hd k).1, hk0 k]
  have hdd : ∀ k, d k < d (k + 1) := fun k => by have := (hd (k + 1)).1; push_cast at this; linarith [(hd k).2]
  have key : ∀ k : ℕ, k < n → ∃ v : ℝ → ℂ, ContinuousOn v (Icc s (d k)) ∧ MapsTo v (Icc s (d k)) Ω ∧
      (∀ r ∈ Icc s (d k), dist (v r) (S r) < ε) ∧ v (d k) = S (d k) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨⟨τ, hτ⟩, hB⟩ := hL s ⟨le_rfl, hsu.le⟩
      have h2 : ∀ r ∈ Icc s (d 0), r ∈ N τ := fun r hr => hB (by
        have := (hd 0).2
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> push_cast at this <;> linarith [hr.1, hr.2])
      have h3 := h2 (d 0) ⟨(hds 0).le, le_rfl⟩
      have h4 := hNJ τ hτ (d 0) ⟨h3, hdD 0⟩ (d 0) ⟨h3, hdD 0⟩ (hds 0).le (hds 0).le
      refine ⟨fun _ => S (d 0), continuousOn_const, fun _ _ => h4.source_mem.1, fun r hr => ?_, rfl⟩
      have h5 := dist_triangle_right (S (d 0)) (S r) (S τ)
      linarith [hNd τ hτ _ h3, hNd τ hτ r (h2 r hr)]
    | succ k ih =>
      intro hk
      obtain ⟨v, h1, h2, h3, h4⟩ := ih (Nat.lt_of_succ_lt hk)
      have hkn : ((k : ℝ) + 1) * h ≤ n * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h0.le
      obtain ⟨⟨τ, hτ⟩, hB⟩ := hL (s + (k + 1) * h) ⟨by nlinarith [hk0 k], by linarith⟩
      have h5 : ∀ r ∈ Icc (d k) (d (k + 1)), r ∈ N τ := fun r hr => hB (by
        have a1 := (hd (k + 1)).2
        have a2 := (hd k).1
        push_cast at a1
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
      refine glue_step (hds k).le (hdd k) h1 h2 h3 h4 ((hNJ τ hτ (d k) ⟨h5 _ ⟨le_rfl, (hdd k).le⟩, hdD k⟩ (d (k + 1))
        ⟨h5 _ ⟨(hdd k).le, le_rfl⟩, hdD _⟩ (hds k).le (hds _).le).mono fun w hw => ⟨hw.1, fun r hr => ?_⟩)
      have h6 := dist_triangle_right w (S r) (S τ)
      have h7 : dist w (S τ) < ε / 2 := hw.2
      linarith [hNd τ hτ r (h5 r hr)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 0 < n := by exact_mod_cast hn0
                                                 omega⟩
  obtain ⟨v, h1, h2, h3, h4⟩ := key m (Nat.lt_succ_self m)
  have hdu : d m < u := by have := (hd m).2; push_cast at hhn; linarith
  obtain ⟨⟨τ, hτ⟩, hB⟩ := hL u ⟨hsu.le, le_rfl⟩
  have h5 : ∀ r ∈ Icc (d m) u, r ∈ N τ := fun r hr => hB (by
    have a2 := (hd m).1
    push_cast at hhn
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have h6 := h5 (d m) ⟨le_rfl, hdu.le⟩
  refine ⟨fun r => v (min r (d m)), h1.comp (by fun_prop) fun r hr => ⟨le_min hr.1 (hds m).le, min_le_right _ _⟩,
    fun r hr => h2 ⟨le_min hr.1 (hds m).le, min_le_right _ _⟩, fun r hr => ?_⟩
  rcases le_total r (d m) with h | h
  · show dist (v (min r (d m))) (S r) < ε
    rw [min_eq_left h]; exact h3 r ⟨hr.1, h⟩
  · show dist (v (min r (d m))) (S r) < ε
    rw [min_eq_right h, h4]
    have h7 := dist_triangle_right (S (d m)) (S r) (S τ)
    linarith [hNd τ hτ _ h6, hNd τ hτ r (h5 r ⟨h, hr.2⟩)]

end IGBlueprint.Lib.N53_4Fin
