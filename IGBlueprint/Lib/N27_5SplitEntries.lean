import IGBlueprint.Lib.N27_5Defs

/-! Countably many planar windows separate the last entries of two arcs that meet
(Node 27.5). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5

private def oball (d : ℕ × ℕ) : Set ℂ :=
  ball (TopologicalSpace.denseSeq ℂ d.1) (1 / ((d.2 : ℝ) + 1))

private def cball (d : ℕ × ℕ) : Set ℂ :=
  closedBall (TopologicalSpace.denseSeq ℂ d.1) (1 / ((d.2 : ℝ) + 1))

/-- A countable ball minus finitely many countable closed balls. -/
private def holed (c : (ℕ × ℕ) × Finset (ℕ × ℕ)) : Window :=
  ⟨oball c.1 \ ⋃ d ∈ c.2, cball d,
    isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)⟩

private theorem exists_small (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ × ℕ, p ∈ oball d ∧ cball d ⊆ ball p ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt p
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  refine ⟨(m, n), hm, closedBall_subset_ball' ?_⟩
  change 1 / ((n : ℝ) + 1) + dist (TopologicalSpace.denseSeq ℂ m) p < ε
  rw [dist_comm]
  linarith

private theorem isConnected_compl_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball c r)ᶜ := by
  have h : (ball c r)ᶜ
      = (fun p : ℝ × ℝ => c + p.1 * Complex.exp (p.2 * Complex.I)) '' (Ici r ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      refine ⟨(‖x - c‖, (x - c).arg), ⟨?_, mem_univ _⟩, ?_⟩
      · rw [mem_Ici, ← dist_eq_norm]
        exact not_lt.1 hx
      · simp only [Complex.norm_mul_exp_arg_mul_I]
        ring
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have ht' : r ≤ t := ht
      rw [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hr.le.trans ht')]
      exact not_lt.2 ht'
  rw [h]
  refine (isConnected_Ici.prod isConnected_univ).image _ ?_
  exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
    c + p.1 * Complex.exp (p.2 * Complex.I)).continuousOn

/-- The last time a path ending in `W` is outside `W`. -/
private theorem lastExit {f : ℝ → ℂ} {lo hi : ℝ} (hlt : lo < hi)
    (hf : ContinuousOn f (Icc lo hi)) {W B : Set ℂ} (hW : IsOpen W) (hB : IsClosed B)
    (hWB : W ⊆ B) (hlo : f lo ∉ B) (hhi : f hi ∈ W) :
    ∃ x ∈ Ioo lo hi, f x ∉ W ∧ MapsTo f (Ioc x hi) W ∧
      ∀ y ∈ Icc lo hi, f y ∉ W → y ≤ x := by
  set S := Icc lo hi ∩ f ⁻¹' Wᶜ with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc hW.isClosed_compl) inter_subset_left
  have hSne : S.Nonempty := ⟨lo, left_mem_Icc.2 hlt.le, fun h => hlo (hWB h)⟩
  obtain ⟨x, hxS, hxmax⟩ := hSc.exists_isGreatest hSne
  have hxhi : x < hi := lt_of_le_of_ne hxS.1.2 fun h => hxS.2 (h ▸ hhi)
  have hlox : lo < x := by
    have h1 : ∀ᶠ y in 𝓝[>] lo, f y ∉ B := by
      have h := (hf lo (left_mem_Icc.2 hlt.le)).preimage_mem_nhdsWithin
        (hB.isOpen_compl.mem_nhds hlo)
      exact (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hlt)) h
    have h2 : ∀ᶠ y in 𝓝[>] lo, y ∈ Ioo lo hi := Ioo_mem_nhdsGT hlt
    obtain ⟨y, hyB, hy⟩ := (h1.and h2).exists
    exact hy.1.trans_le (hxmax ⟨Ioo_subset_Icc_self hy, fun h => hyB (hWB h)⟩)
  refine ⟨x, ⟨hlox, hxhi⟩, hxS.2, fun y hy => ?_, fun y hy h => hxmax ⟨hy, h⟩⟩
  by_contra h
  exact absurd (hxmax ⟨⟨hlox.le.trans hy.1.le, hy.2⟩, h⟩) (not_le.2 hy.1)

theorem splitEntries {D : Window} (hd : Disk D) :
    ∃ V : ℕ → Window,
      (∀ i, V i ≤ D ∧ IsCompact (closure (points (V i))) ∧
        IsConnected ((points (V i))ᶜ)) ∧
      ∀ (a b : ℝ → ℂ) (l s m t : ℝ), l < s → m < t →
        ContinuousOn a (Icc l s) → InjOn a (Icc l s) →
        ContinuousOn b (Icc m t) → InjOn b (Icc m t) →
        a s = b t → a s ∈ points D →
        (∀ u ∈ Ioo l s, ¬ a '' Icc u s ⊆ b '' Icc m t) →
        ∃ i x y, x ∈ Ioo l s ∧ y ∈ Ioo m t ∧ a x ≠ b y ∧
          a x ∉ points (V i) ∧ b y ∉ points (V i) ∧
          MapsTo a (Ioc x s) (points (V i)) ∧ MapsTo b (Ioc y t) (points (V i)) := by
  classical
  obtain ⟨w₀, r₀, -, hD⟩ := hd
  obtain ⟨code, hcode⟩ := exists_surjective_nat ((ℕ × ℕ) × Finset (ℕ × ℕ))
  let Good : (ℕ × ℕ) × Finset (ℕ × ℕ) → Prop := fun c =>
    cball c.1 ⊆ points D ∧ IsConnected (points (holed c))ᶜ
  refine ⟨fun i => if Good (code i) then holed (code i) else ⊥, fun i => ?_, ?_⟩
  · by_cases h : Good (code i)
    · simp only [if_pos h]
      have hsub : points (holed (code i)) ⊆ cball (code i).1 :=
        diff_subset.trans ball_subset_closedBall
      exact ⟨hsub.trans h.1, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (closure_minimal hsub isClosed_closedBall), h.2⟩
    · simp only [if_neg h]
      have h0 : points (⊥ : Window) = ∅ := rfl
      refine ⟨bot_le, ?_, ?_⟩
      · rw [h0, closure_empty]
        exact isCompact_empty
      · rw [h0, compl_empty]
        exact isConnected_univ
  intro a b l s m t hls hmt ha hai hb hbi hab hpD hfresh
  set p := a s with hp
  set K := b '' Icc m t with hK
  have hpK : p ∈ K := ⟨t, right_mem_Icc.2 hmt.le, hab.symm⟩
  have hal : a l ≠ p := fun h =>
    hls.ne (hai (left_mem_Icc.2 hls.le) (right_mem_Icc.2 hls.le) h)
  have hbm : b m ≠ p := by
    rw [hab]
    exact fun h => hmt.ne (hbi (left_mem_Icc.2 hmt.le) (right_mem_Icc.2 hmt.le) h)
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 D.isOpen p hpD
  set ε := min ρ (min (dist (a l) p) (dist (b m) p)) with hεdef
  have hε : 0 < ε := lt_min hρ (lt_min (dist_pos.2 hal) (dist_pos.2 hbm))
  obtain ⟨c0, hpc0, hc0⟩ := exists_small p hε
  have hc0D : cball c0 ⊆ points D := hc0.trans ((ball_subset_ball (min_le_left _ _)).trans hρD)
  have hal' : a l ∉ cball c0 := fun h =>
    lt_irrefl _ ((mem_ball.1 (hc0 h)).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hbm' : b m ∉ cball c0 := fun h =>
    lt_irrefl _ ((mem_ball.1 (hc0 h)).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  -- a whole final piece of `a` lies in the ball
  obtain ⟨δ, hδ, hδa⟩ := Metric.mem_nhdsWithin_iff.1
    ((ha s (right_mem_Icc.2 hls.le)).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds hpc0))
  set u := max (s - δ / 2) ((l + s) / 2) with hu
  have hlu : l < u := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hus : u < s := max_lt (by linarith) (by linarith)
  have hauball : ∀ x ∈ Icc u s, a x ∈ oball c0 := by
    intro x hx
    refine hδa ⟨?_, hlu.le.trans hx.1, hx.2⟩
    have h1 : s - δ / 2 ≤ x := (le_max_left _ _).trans hx.1
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.2]
  obtain ⟨z, ⟨w, hw, rfl⟩, hzK⟩ := not_subset.1 (hfresh u ⟨hlu, hus⟩)
  -- join that point to infinity off the arc `b`
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hb
  have hKo : IsOpen Kᶜ := hKc.isClosed.isOpen_compl
  have hKpc : IsPathConnected Kᶜ := hKo.isConnected_iff_isPathConnected.1
    (InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc hmt hb hbi)
  have hcc : IsCompact (cball c0) := isCompact_closedBall _ _
  obtain ⟨R, hR⟩ := (hKc.union hcc).isBounded.subset_closedBall (0 : ℂ)
  set z' : ℂ := ((|R| + 1 : ℝ) : ℂ) with hz'def
  have hz' : z' ∉ K ∪ cball c0 := by
    intro h
    have h1 := mem_closedBall_zero_iff.1 (hR h)
    rw [hz'def, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    linarith [le_abs_self R]
  have hj : JoinedIn Kᶜ (a w) z' := hKpc.joinedIn _ hzK _ fun h => hz' (Or.inl h)
  set T := range hj.somePath with hT
  have hTc : IsCompact T := isCompact_range hj.somePath.continuous
  have hTK : T ⊆ Kᶜ := by
    rintro y ⟨τ, rfl⟩
    exact hj.somePath_mem τ
  have hwT : a w ∈ T := ⟨0, hj.somePath.source⟩
  have hz'T : z' ∈ T := ⟨1, hj.somePath.target⟩
  -- finitely many closed balls around the path, missing the arc `b`
  let I := {d : ℕ × ℕ // cball d ⊆ Kᶜ ∧ (cball d ∩ T).Nonempty}
  have hcover : T ⊆ ⋃ d : I, oball d.1 := by
    intro y hy
    obtain ⟨ρ', hρ', hρ'K⟩ := Metric.isOpen_iff.1 hKo y (hTK hy)
    obtain ⟨d, hyd, hd'⟩ := exists_small y hρ'
    exact mem_iUnion.2 ⟨⟨d, hd'.trans hρ'K, y, ball_subset_closedBall hyd, hy⟩, hyd⟩
  obtain ⟨F, hF⟩ := hTc.elim_finite_subcover (fun d : I => oball d.1) (fun _ => isOpen_ball) hcover
  set C := F.image Subtype.val with hC
  set U := ⋃ d ∈ C, cball d with hU
  have hCI : ∀ d ∈ C, cball d ⊆ Kᶜ ∧ (cball d ∩ T).Nonempty := by
    intro d hd'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd'
    exact j.2
  have hTU : T ⊆ U := by
    intro y hy
    obtain ⟨j, hj', hyj⟩ := mem_iUnion₂.1 (hF hy)
    exact mem_iUnion₂.2 ⟨j.1, Finset.mem_image_of_mem _ hj', ball_subset_closedBall hyj⟩
  have hUK : ∀ y ∈ U, y ∉ K := by
    intro y hy
    obtain ⟨d, hd', hyd⟩ := mem_iUnion₂.1 hy
    exact (hCI d hd').1 hyd
  have hTpc : IsPreconnected T := (isConnected_range hj.somePath.continuous).isPreconnected
  have hUc : IsConnected U := by
    refine ⟨⟨_, hTU hwT⟩, isPreconnected_of_forall (a w) fun y hy => ?_⟩
    obtain ⟨d, hd', hyd⟩ := mem_iUnion₂.1 hy
    have hdU : cball d ⊆ U := fun v hv => mem_iUnion₂.2 ⟨d, hd', hv⟩
    obtain ⟨v, hvd, hvT⟩ := (hCI d hd').2
    exact ⟨T ∪ cball d, union_subset hTU hdU, Or.inl hwT, Or.inr hyd,
      hTpc.union v hvT hvd (convex_closedBall _ _).isPreconnected⟩
  -- the holed ball
  have hVc : (points (holed (c0, C)))ᶜ = (oball c0)ᶜ ∪ U := by
    change (oball c0 \ U)ᶜ = _
    rw [diff_eq, compl_inter, compl_compl]
  have hGood : Good (c0, C) := by
    refine ⟨hc0D, ?_⟩
    rw [hVc]
    refine IsConnected.union ⟨z', fun h => hz' (Or.inr (ball_subset_closedBall h)), hTU hz'T⟩
      (isConnected_compl_ball _ (by positivity)) hUc
  obtain ⟨i, hi⟩ := hcode (c0, C)
  have hVi : (if Good (code i) then holed (code i) else ⊥) = holed (c0, C) := by
    rw [hi, if_pos hGood]
  -- the last exits
  have hpV : p ∈ points (holed (c0, C)) := ⟨hpc0, fun h => hUK p h hpK⟩
  have hVsub : points (holed (c0, C)) ⊆ cball c0 := diff_subset.trans ball_subset_closedBall
  obtain ⟨x, hx, hxV, hxm, hxmax⟩ :=
    lastExit hls ha (holed (c0, C)).isOpen isClosed_closedBall hVsub hal' hpV
  obtain ⟨y, hy, hyV, hym, -⟩ :=
    lastExit hmt hb (holed (c0, C)).isOpen isClosed_closedBall hVsub hbm' (hab ▸ hpV)
  have hwx : w ≤ x := hxmax w ⟨hlu.le.trans hw.1, hw.2⟩ fun h => h.2 (hTU hwT)
  have hxU : a x ∈ U := by
    by_contra h
    exact hxV ⟨hauball x ⟨hw.1.trans hwx, hx.2.le⟩, h⟩
  refine ⟨i, x, y, hx, hy, fun h => ?_, ?_⟩
  · exact hUK _ hxU (h ▸ ⟨y, Ioo_subset_Icc_self hy, rfl⟩)
  · simp only [hVi]
    exact ⟨hxV, hyV, hxm, hym⟩

end IGBlueprint.Lib.N27_5
