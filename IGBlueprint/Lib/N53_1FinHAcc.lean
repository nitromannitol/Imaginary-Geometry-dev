import IGBlueprint.Lib.N53_1FinHPth
import IGBlueprint.Lib.N53_1FinHDefs
import IGBlueprint.Lib.HarmRemovable

/-!
# Node 53.1, `OrderStep`: the banks of a complementary component

`bank_of_arc`: a connected open set, whose frontier is near an inner point of a simple arc a part of the arc, contains a half disk at a bank of the arc.
**`exists_bank`**: a connected open set, whose frontier is contained in the points of two arms, contains a half disk at a bank of a piece of an arm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Arcy slit_spec slit_real pt_mem_closure)

/-- **A half disk at a bank.** -/
theorem bank_of_arc {e : Curve} {u : ℝ → ℂ} {t₁ t₂ : ℝ} (A : Arc e u t₁ t₂) {C : Set ℂ} (hC : IsOpen C) (hCE : Disjoint C (u '' Icc t₁ t₂)) {c : ℂ}
    (hc : c ∈ closure C) (hcE : c ∈ u '' Icc t₁ t₂) (h1 : c ≠ u t₁) (h2 : c ≠ u t₂) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : frontier C ∩ ball c ρ ⊆ u '' Icc t₁ t₂) : ∃ x r : ℝ, 0 < r ∧ r < |x| ∧ bankDisk e x r ⊆ pt '' C := by
  obtain ⟨hE, f0, f1, -⟩ := slit_spec A.simple A.off
  set f := e.slitChart with hf
  have hoff : ∀ w, w ∉ u '' Icc t₁ t₂ → pt w ∈ e.traceᶜ := fun w hw => by
    rw [A.tr]; rintro ⟨w', h3, h4⟩; exact hw (OnePoint.coe_injective h4 ▸ h3)
  have hct : pt c ∈ e.trace := by rw [A.tr]; exact mem_image_of_mem _ hcE
  -- the inverse images of the points of `C`
  have hg : ∀ w : ℂ, ∃ z : Sph, w ∈ C → z ∈ half ∧ f z = pt w := fun w => by
    by_cases hw : w ∈ C
    · obtain ⟨z, hz, h3⟩ := hE.1.2.2.1.surjOn (hoff w (Set.disjoint_left.1 hCE hw))
      exact ⟨z, fun _ => ⟨hz, h3⟩⟩
    · exact ⟨pole, fun h => absurd h hw⟩
  choose g hg using hg
  have : (𝓝[C] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
  have hgm : ∀ᶠ w in 𝓝[C] c, g w ∈ closure half := by
    filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (hg w hw).1
  obtain ⟨z₀, hz₀, hcl⟩ := (isClosed_closure (s := half)).isCompact.exists_clusterPt (f := map g (𝓝[C] c)) (le_principal_iff.2 hgm)
  have hfz : f z₀ = pt c := by
    have : (𝓝 z₀ ⊓ map g (𝓝[C] c)).NeBot := hcl
    have a1 : Tendsto f (𝓝 z₀ ⊓ map g (𝓝[C] c)) (𝓝 (f z₀)) := (hE.2 z₀ hz₀).mono_left (le_inf inf_le_left (inf_le_right.trans (le_principal_iff.2 hgm)))
    have a2 : Tendsto f (𝓝 z₀ ⊓ map g (𝓝[C] c)) (𝓝 (pt c)) := by
      refine Tendsto.mono_left ?_ inf_le_right
      rw [tendsto_map'_iff]
      refine ((OnePoint.continuous_coe.tendsto c).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hg w hw).2.symm
    exact tendsto_nhds_unique a1 a2
  have hnh : z₀ ∉ half := fun h => hE.1.2.2.1.mapsTo h (hfz ▸ hct)
  -- the limit is a real point which is not zero
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z₀ = pt x := by
    induction z₀ using OnePoint.rec with
    | infty => exact absurd (OnePoint.coe_injective (hfz.symm.trans (f1.trans A.fi))) h2
    | coe w =>
      have h3 : 0 ≤ w.im := by
        have h4 : w ∈ closure H := by
          rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact hz₀
        have h5 : w ∈ closure {w : ℂ | 0 < w.im} := h4
        rwa [Complex.closure_setOfPred_lt_im] at h5
      have h4 : w.im = 0 := le_antisymm (not_lt.1 fun h => hnh ⟨w, h, rfl⟩) h3
      exact ⟨w.re, congrArg pt (Complex.ext rfl (by rw [h4]; rfl))⟩
  have hx : x ≠ 0 := by
    rintro rfl
    rw [Complex.ofReal_zero, f0, A.st] at hfz
    exact h1 (OnePoint.coe_injective hfz).symm
  -- a small half disk
  have hB : IsOpen (pt '' ball c ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hN : f ⁻¹' (pt '' ball c ρ) ∈ 𝓝[closure half] (pt x) := hE.2 _ hz₀ (by rw [hfz]; exact hB.mem_nhds ⟨c, mem_ball_self hρ, rfl⟩)
  obtain ⟨V, hV, hxV, hVs⟩ := mem_nhdsWithin.1 hN
  obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.isOpen_iff.1 (hV.preimage OnePoint.continuous_coe) (x : ℂ) hxV
  set r := min r₀ (|x| / 2) with hr
  have hax : 0 < |x| := abs_pos.2 hx
  have hr0 : 0 < r := lt_min hr₀ (by linarith)
  have hmem : ∀ z ∈ halfDisk r, pt (z + x) ∈ half ∧ f (pt (z + x)) ∈ pt '' ball c ρ := fun z hz => by
    have h3 : pt (z + x) ∈ half := ⟨z + x, by
      have : 0 < z.im := hz.1
      show 0 < (z + x).im
      simpa using this, rfl⟩
    refine ⟨h3, hVs ⟨hr₀V ?_, subset_closure h3⟩⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact (mem_ball_zero_iff.1 hz.2).trans_le (min_le_left _ _)
  refine ⟨x, r, hr0, (min_le_right _ _).trans_lt (by linarith), ?_⟩
  have hpre : IsPreconnected (bankDisk e x r) := by
    refine (hd_conv r).isPreconnected.image _ ?_
    refine hE.1.2.2.2.1.comp ?_ fun z hz => (hmem z hz).1
    exact (OnePoint.continuous_coe.comp (continuous_id.add continuous_const)).continuousOn
  have o1 : IsOpen (pt '' C) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hC
  have o2 : IsOpen (pt '' (closure C)ᶜ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isClosed_closure.isOpen_compl
  refine hpre.subset_left_of_subset_union o1 o2 ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h3⟩
    exact hw' (OnePoint.coe_injective h3 ▸ subset_closure hw)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h3, w, hw, h4⟩ := hmem z hz
    by_cases hwC : w ∈ closure C
    · left
      refine ⟨w, ?_, h4⟩
      by_contra h5
      have h6 := hF ⟨⟨hwC, by rwa [hC.interior_eq]⟩, hw⟩
      have h7 := hE.1.2.2.1.mapsTo h3
      rw [← h4] at h7
      exact h7 (by rw [A.tr]; exact mem_image_of_mem _ h6)
    · exact .inr ⟨w, hwC, h4⟩
  · -- a point of `C`
    have hU : pt '' ball (x : ℂ) r ∈ 𝓝 (pt x) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hr0, rfl⟩
    have h3 : ∃ᶠ w in 𝓝[C] c, g w ∈ pt '' ball (x : ℂ) r := by
      have := (clusterPt_iff_frequently.1 hcl) _ hU
      exact frequently_map.1 this
    obtain ⟨w, ⟨w', hw', h4⟩, hw⟩ := (h3.and_eventually self_mem_nhdsWithin).exists
    obtain ⟨h5, h6⟩ := hg w hw
    refine ⟨pt w, ⟨w' - x, ⟨?_, ?_⟩, ?_⟩, ⟨w, hw, rfl⟩⟩
    · rw [← h4] at h5
      obtain ⟨w₂, h7, h8⟩ := h5
      have h9 : 0 < w'.im := OnePoint.coe_injective h8 ▸ h7
      show 0 < (w' - x).im
      simpa using h9
    · rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hw'
    · show f (pt (w' - x + x)) = _
      rw [sub_add_cancel, h4, h6]

/-- Near a point of an arm there are other points of the arm. -/
theorem arm_acc {a : OffRay} (ha : Arcy a) {c : ℂ} (hc : c ∈ armPts a) {ρ : ℝ} (hρ : 0 < ρ) : ∃ c' ∈ armPts a, c' ≠ c ∧ c' ∈ ball c ρ := by
  obtain ⟨t, ht, rfl⟩ := hc
  have ht : 0 ≤ t := ht
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (ha.1.continuousAt (x := t)) ρ hρ
  obtain ⟨d, hd, -, hi⟩ := ha.locArc (q := t + δ / 2) (by linarith)
  set η := min d (δ / 4) with hη
  have h2 : 0 < η := lt_min hd (by linarith)
  have h3 : η ≤ δ / 4 := min_le_right _ _
  have h4 : η ≤ d := min_le_left _ _
  have hne : a.u (t + δ / 2) ≠ a.u (t + δ / 2 + η) := fun h => by
    have := hi ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
    linarith
  have hn : ∀ s, t < s → s < t + δ → a.u s ∈ ball (a.u t) ρ := fun s h5 h6 => h1 (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  by_cases h5 : a.u (t + δ / 2) = a.u t
  · exact ⟨_, ⟨t + δ / 2 + η, mem_Ici.2 (by linarith), rfl⟩, fun h => hne (h5.trans h.symm), hn _ (by linarith) (by linarith)⟩
  · exact ⟨_, ⟨t + δ / 2, mem_Ici.2 (by linarith), rfl⟩, h5, hn _ (by linarith) (by linarith)⟩

/-- **The bank of a component.** -/
theorem exists_bank {a b : OffRay} (ha : Arcy a) (hb : Arcy b) (h0 : a.u 0 = b.u 0) {C : Set ℂ} (hC : IsOpen C) (hCB : Disjoint C (armPts a ∪ armPts b))
    (hF : frontier C ⊆ armPts a ∪ armPts b) (hne : (frontier C).Nonempty) :
    ∃ t₁ t₂ x r : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ 0 < r ∧ r < |x| ∧
      ((InjOn a.u (Icc t₁ t₂) ∧ bankDisk (N28_2Fin.arc a.u t₁ t₂) x r ⊆ pt '' C) ∨
        (InjOn b.u (Icc t₁ t₂) ∧ bankDisk (N28_2Fin.arc b.u t₁ t₂) x r ⊆ pt '' C)) := by
  set F := frontier C with hFd
  have hFc : IsClosed F := isClosed_frontier
  -- the frontier has no isolated point
  have perf : ∀ c ∈ F, ∀ ρ > 0, ∃ c' ∈ F, c' ≠ c ∧ c' ∈ ball c ρ := fun c hc ρ hρ => by
    by_contra hcon
    push Not at hcon
    have h1 : IsPreconnected (ball c ρ \ {c}) := InteractingSLE.isPreconnected_diff_singleton_of_ball_subset (convex_ball c ρ).isPreconnected hρ subset_rfl
    obtain ⟨c₁, h2, h3, h4⟩ : ∃ c' ∈ armPts a ∪ armPts b, c' ≠ c ∧ c' ∈ ball c ρ := by
      rcases hF hc with h | h
      · obtain ⟨c', h2, h3⟩ := arm_acc ha h hρ; exact ⟨c', .inl h2, h3⟩
      · obtain ⟨c', h2, h3⟩ := arm_acc hb h hρ; exact ⟨c', .inr h2, h3⟩
    obtain ⟨c₂, h5, h6⟩ := Metric.mem_closure_iff.1 hc.1 ρ hρ
    have h7 : c₂ ≠ c := fun h => Set.disjoint_left.1 hCB h5 (h ▸ hF hc)
    have h9' : c₂ ∈ ball c ρ \ {c} := ⟨by rwa [mem_ball, dist_comm], h7⟩
    have h8 : ball c ρ \ {c} ⊆ C := h1.subset_left_of_subset_union hC isClosed_closure.isOpen_compl
      (Set.disjoint_left.2 fun w hw hw' => hw' (subset_closure hw)) (fun w hw => by
        by_cases hwC : w ∈ closure C
        · left; by_contra h9
          exact hcon w (show w ∈ frontier C from ⟨hwC, by rwa [hC.interior_eq]⟩) hw.2 hw.1
        · exact .inr hwC) ⟨c₂, h9', h5⟩
    exact Set.disjoint_left.1 hCB (h8 (show c₁ ∈ ball c ρ \ {c} from ⟨h4, h3⟩)) h2
  -- the cover by simple pieces
  let γ : Bool → OffRay := fun i => cond i a b
  have hγ : ∀ i, Arcy (γ i) := fun i => by cases i; exacts [hb, ha]
  let S : Option (Bool × ℚ × ℚ) → Set ℂ := fun o => o.elim {a.u 0} fun q =>
    {z | 0 ≤ (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < q.2.2 ∧ InjOn (γ q.1).u (Icc (q.2.1 : ℝ) q.2.2) ∧ z ∈ (γ q.1).u '' Icc (q.2.1 : ℝ) q.2.2}
  have hSc : ∀ o, IsClosed (S o) := fun o => by
    rcases o with _ | q
    · exact isClosed_singleton
    · by_cases h : 0 ≤ (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < q.2.2 ∧ InjOn (γ q.1).u (Icc (q.2.1 : ℝ) q.2.2)
      · have e : S (some q) = (γ q.1).u '' Icc (q.2.1 : ℝ) q.2.2 := by
          ext z; exact ⟨fun h => h.2.2.2, fun h' => ⟨h.1, h.2.1, h.2.2, h'⟩⟩
        rw [e]; exact (isCompact_Icc.image (hγ _).1).isClosed
      · have e : S (some q) = ∅ := by
          ext z; exact ⟨fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩, fun h => h.elim⟩
        rw [e]; exact isClosed_empty
  have hcov : ∀ i, ∀ z ∈ armPts (γ i), ∃ o, z ∈ S o := by
    rintro i _ ⟨t, ht, rfl⟩
    have ht : 0 ≤ t := ht
    rcases ht.lt_or_eq with h | rfl
    · obtain ⟨d, hd, -, hi⟩ := (hγ i).locArc h
      obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show max 0 (t - d) < t from max_lt h (by linarith))
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show t < t + d by linarith)
      refine ⟨some (i, p, q), (le_max_left _ _).trans p1.le, p2.trans q1, hi.mono (Icc_subset_Icc ((le_max_right _ _).trans p1.le) q2.le), t, ⟨p2.le, q1.le⟩, rfl⟩
    · refine ⟨none, ?_⟩
      cases i
      · exact h0.symm
      · rfl
  have : CompleteSpace F := hFc.completeSpace_coe
  have : Nonempty F := hne.to_subtype
  obtain ⟨o, ⟨c, hcF⟩, hco⟩ := nonempty_interior_of_iUnion_of_closed (f := fun o => ((↑) : F → ℂ) ⁻¹' S o)
    (fun o => (hSc o).preimage continuous_subtype_val) (by
      refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      rcases hF z.2 with h | h
      · exact hcov true _ h
      · exact hcov false _ h)
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 isOpen_interior _ hco
  have hS : ∀ z ∈ F, z ∈ ball c ρ → z ∈ S o := fun z hz hzc => by
    have h : (⟨z, hz⟩ : F) ∈ ((↑) : F → ℂ) ⁻¹' S o := interior_subset (hρS (show (⟨z, hz⟩ : F) ∈ ball _ _ from hzc))
    exact h
  obtain ⟨c₁, h1, h2, h3⟩ := perf c hcF ρ hρ
  obtain ⟨c₂, h4, h5, h6⟩ := perf c₁ h1 (min (ρ - dist c₁ c) (dist c₁ c)) (lt_min (sub_pos.2 h3) (dist_pos.2 h2))
  have h7 : c₂ ∈ ball c ρ := by
    have := dist_triangle c₂ c₁ c
    have := (mem_ball.1 h6).trans_le (min_le_left _ _)
    rw [mem_ball]; linarith
  have h8 : c₂ ≠ c := by
    rintro rfl
    have := (mem_ball.1 h6).trans_le (min_le_right _ _)
    rw [dist_comm] at this; exact lt_irrefl _ this
  rcases o with _ | ⟨i, p, q⟩
  · exact absurd ((hS _ h1 h3).trans (hS _ hcF (mem_ball_self hρ)).symm) h2
  obtain ⟨g1, g2, g3, -⟩ := hS _ hcF (mem_ball_self hρ)
  have A := arc_arc (hγ i).1 g2 g3
  -- one of the three points is an inner point
  obtain ⟨c', k1, k2, k3, k4⟩ : ∃ c' ∈ F, c' ∈ ball c ρ ∧ c' ≠ (γ i).u p ∧ c' ≠ (γ i).u q := by
    by_contra hcon
    push Not at hcon
    have j0 := hcon c hcF (mem_ball_self hρ)
    have j1 := hcon c₁ h1 h3
    have j2 := hcon c₂ h4 h7
    by_cases e0 : c = (γ i).u p
    · have e1 := j1 (e0 ▸ h2)
      have e2 := j2 (e0 ▸ h8)
      exact h5 (e2.trans e1.symm)
    · have e0' := j0 e0
      by_cases e1 : c₁ = (γ i).u p
      · exact h8 ((j2 (e1 ▸ h5)).trans e0'.symm)
      · exact h2 ((j1 e1).trans e0'.symm)
  have hsub : (γ i).u '' Icc (p : ℝ) q ⊆ armPts a ∪ armPts b := by
    have : (γ i).u '' Icc (p : ℝ) q ⊆ armPts (γ i) := image_mono fun t ht => g1.trans ht.1
    cases i
    · exact this.trans subset_union_right
    · exact this.trans subset_union_left
  obtain ⟨x, r, l1, l2, l3⟩ := bank_of_arc A hC (hCB.mono_right hsub) k1.1 (hS _ k1 k2).2.2.2 k3 k4 (ρ := ρ - dist c' c) (sub_pos.2 k2)
    fun z hz => (hS z hz.1 (by
      have := dist_triangle z c' c
      have := mem_ball.1 hz.2
      rw [mem_ball]; linarith)).2.2.2
  refine ⟨p, q, x, r, g1, g2, l1, l2, ?_⟩
  cases i
  · exact .inr ⟨g3, l3⟩
  · exact .inl ⟨g3, l3⟩

end IGBlueprint.Lib.N53_1Fin
