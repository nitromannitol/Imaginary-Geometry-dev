import IGBlueprint.Lib.N51_1FinTreDet
import IGBlueprint.Lib.N36_2FinTarEnd

/-!
# Node 51.1, the branches: a branch to a boundary point stays off the cell of the target

`Fwd T v`: after each time the curve `T` stays in the closure of a connected set at `v` off its past. `av_open`: availability persists for a
short time. `Cut.miss`: a boundary branch does not enter the cell of the cut. `cell_face`: the cell is a component off the skeleton.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_1Fin.Tre

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (part_run)
open IGBlueprint.Lib.N36_2Fin (exists_near isOpen_half Past isClosed_past)
open IGBlueprint.Lib.N49_3Fin (trace_part trace_prefix)
open IGBlueprint.Lib.StrongMarkov (prefix_part)

local notation "I" => unitInterval

/-- After each time `s < 1` the curve stays in the closure of a connected set at `v` off its past. -/
def Fwd (T : Curve) (v : Sph) : Prop := ∀ s ∈ Ico (0:ℝ) 1, ∃ W ⊆ half \ Past T s, IsPreconnected W ∧ v ∈ closure W ∧
  ∀ t ∈ Icc s 1, T.run t ∈ closure W

theorem trace_past (T : Curve) {s : ℝ} (hs : s ∈ I) : (T.part 0 s).trace = Past T s := trace_part T hs

/-- **Availability persists for a short time.** -/
theorem av_open {T : Curve} {v : Sph} {q : ℂ} (hv : v ∈ closure half) (hq : q ∈ H) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1)
    (h : Av v (pt q) (T.part 0 s)) : ∃ t ∈ Ioc s 1, Av v (pt q) (T.part 0 t) := by
  have hsI : s ∈ I := ⟨hs.1, hs.2.le⟩
  set P := Past T s with hP
  have eP : (T.part 0 s).trace = P := trace_past T hsI
  obtain ⟨h1, h2⟩ := (av_iff hq h.2.1).1 h
  have hqP := h.2.1
  rw [eP] at h1 hqP
  set V := (T.part 0 s).atPoint q with hV
  have hVs : V ⊆ half \ P := fun x hx => by have := atPoint_sub hx; rwa [eP] at this
  have hVq : pt q ∈ V := mem_atPoint hq h.2.1
  -- a closed neighbourhood of `v` off the past
  obtain ⟨Z, hZ, hZc, hZP⟩ := exists_mem_nhds_isClosed_subset ((isClosed_past T s).isOpen_compl.mem_nhds h1)
  obtain ⟨N, n1, n2, n3, n4⟩ := exists_near hv isOpen_interior (mem_interior_iff_mem_nhds.2 hZ)
  have hNZ : N ⊆ Z := n1.trans interior_subset
  obtain ⟨p, hp, hpV⟩ := mem_closure_iff.1 h2 N n2 n3
  -- a path from the target to this neighbourhood
  have hi : Function.Injective pt := OnePoint.coe_injective
  have hVr : V ⊆ range pt := fun x hx => by obtain ⟨z, -, e⟩ := (hVs hx).1; exact ⟨z, e⟩
  have c1 : IsOpen (pt ⁻¹' V) := atPoint_open.preimage OnePoint.continuous_coe
  have c2 : IsPreconnected (pt ⁻¹' V) := (isPreconnected_connectedComponentIn (F := half \ (T.part 0 s).trace) (x := pt q)).preimage_of_isOpenMap
    hi OnePoint.isOpenEmbedding_coe.isOpenMap hVr
  obtain ⟨b, rfl⟩ := hVr hpV
  have c3 : IsPathConnected (pt ⁻¹' V) := (c1.isConnected_iff_isPathConnected).1 ⟨⟨q, hVq⟩, c2⟩
  obtain ⟨γ, hγ⟩ := c3.joinedIn q hVq b hpV
  set K₁ : Set Sph := pt '' range γ with hK₁
  have k1 : IsCompact K₁ := (isCompact_range γ.continuous).image OnePoint.continuous_coe
  have k2 : IsPreconnected K₁ := (isPreconnected_range γ.continuous).image _ OnePoint.continuous_coe.continuousOn
  have k3 : K₁ ⊆ half \ P := by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact hVs (hγ x)
  have kq : pt q ∈ K₁ := ⟨q, ⟨0, γ.source⟩, rfl⟩
  have kb : pt b ∈ K₁ := ⟨b, ⟨1, γ.target⟩, rfl⟩
  have hoff : T.run s ∉ K₁ ∪ Z := fun h' => by
    have hsP : T.run s ∈ P := ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
    rcases h' with h' | h'
    · exact (k3 h').2 hsP
    · exact hZP h' hsP
  have ho : IsOpen (T.run ⁻¹' (K₁ ∪ Z)ᶜ) := (k1.isClosed.union hZc).isOpen_compl.preimage (N17_2Window.continuous_run T)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho s hoff
  set t := min 1 (s + δ / 2) with ht
  have t1 : s < t := lt_min hs.2 (by linarith)
  have t2 : t ≤ 1 := min_le_left _ _
  have htI : t ∈ I := ⟨hs.1.trans t1.le, t2⟩
  have hP' : ∀ x ∈ K₁ ∪ Z, x ∉ Past T t := by
    rintro x hx ⟨r, hr, rfl⟩
    rcases le_total r s with h3 | h3
    · have hrP : T.run r ∈ P := ⟨r, ⟨hr.1, h3⟩, rfl⟩
      rcases hx with hx | hx
      · exact (k3 hx).2 hrP
      · exact hZP hx hrP
    · refine hball ?_ hx
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      have := hr.2.trans (min_le_right _ _)
      linarith
  have hq' : pt q ∉ (T.part 0 t).trace := by rw [trace_past T htI]; exact hP' _ (Or.inl kq)
  refine ⟨t, ⟨t1, t2⟩, (av_iff hq hq').2 ⟨by rw [trace_past T htI]; exact hP' _ (Or.inr (hNZ n3)), ?_⟩⟩
  have hC : K₁ ∪ N ∩ half ⊆ (T.part 0 t).atPoint q := by
    have hu : IsPreconnected (K₁ ∪ N ∩ half) := k2.union (pt b) kb ⟨hp, (hVs hpV).1⟩ n4
    refine hu.subset_connectedComponentIn (Or.inl kq) ?_
    rintro x (hx | hx)
    · exact ⟨(k3 hx).1, by rw [trace_past T htI]; exact hP' _ (Or.inl hx)⟩
    · exact ⟨hx.2, by rw [trace_past T htI]; exact hP' _ (Or.inr (hNZ hx.1))⟩
  rw [mem_closure_iff]
  intro O hO hvO
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hv _ (hO.inter n2) ⟨hvO, n3⟩
  exact ⟨y, hy.1, hC (Or.inr ⟨hy.2, hy'⟩)⟩

/-- At the split the targets are not available together. -/
theorem split_none {T : Curve} {v : Sph} {q : ℂ} (hv : v ∈ closure half) (hq : q ∈ H) (hE : N36_2Fin.Ends T v) : ¬ Av v (pt q) (T.toSplit half v (pt q)) := by
  intro h
  obtain ⟨h1, h2⟩ := N36_2Fin.split_facts T v (pt q)
  set σ := sSup (insert 0 {t ∈ I | availableTogether half v (pt q) T t}) with hσ
  have h : Av v (pt q) (T.part 0 σ) := h
  rcases h1.2.lt_or_eq with h3 | h3
  · obtain ⟨t, ht, h4⟩ := av_open hv hq ⟨h1.1, h3⟩ h
    exact absurd (h2 t ⟨h1.1.trans ht.1.le, ht.2⟩ (av_time.2 h4)) (not_le.2 ht.1)
  · rw [h3, N1_1.part_zero_one] at h
    exact h.1 ⟨1, ⟨zero_le_one, le_rfl⟩, hE.1⟩

variable {c A : Curve} {q : ℂ}

/-- **A boundary branch does not enter the cell of the cut.** -/
theorem Cut.miss (h : Cut c A q) {T : Curve} {v : Sph} (hv : v ∈ frontier half) (hE : N36_2Fin.Ends T v) (hF : Fwd T v)
    (hs : T.toSplit half v (pt q) = c.toSplit half v (pt q)) : Disjoint (A.atPoint q) T.trace := by
  have hvc := frontier_subset_closure hv
  have hn := split_none hvc h.hq hE
  obtain ⟨h1, -⟩ := N36_2Fin.split_facts T v (pt q)
  -- the split is before the cut
  have hP : (T.toSplit half v (pt q)).trace ⊆ A.trace := by
    rw [hs]
    obtain ⟨a, ha, e⟩ := h.pre
    obtain ⟨h1', -⟩ := N36_2Fin.split_facts c v (pt q)
    have : sSup (insert 0 {t ∈ I | availableTogether half v (pt q) c t}) ≤ a := by
      refine csSup_le ⟨0, Or.inl rfl⟩ ?_
      rintro t (rfl | ⟨ht, hav⟩)
      · exact ha.1
      · exact h.time hv ha e ht (av_time.1 hav)
    have h2 := trace_prefix (prefix_part (c := c) h1' ha this)
    rwa [e] at h2
  set σ := sSup (insert 0 {t ∈ I | availableTogether half v (pt q) T t}) with hσ
  have eP : (T.toSplit half v (pt q)).trace = Past T σ := trace_past T h1
  have hqP : pt q ∉ (T.toSplit half v (pt q)).trace := fun h' => h.off (hP h')
  rw [disjoint_left]
  rintro y hy ⟨t, ht, rfl⟩
  have hyA := (atPoint_sub hy).2
  rcases le_or_gt t σ with h3 | h3
  · exact hyA (hP (eP ▸ ⟨t, ⟨ht.1, h3⟩, rfl⟩))
  · have hσ1 : σ < 1 := h3.trans_le ht.2
    obtain ⟨W, w1, w2, w3, w4⟩ := hF σ ⟨h1.1, hσ1⟩
    obtain ⟨p, hp, hpW⟩ := mem_closure_iff.1 (w4 t ⟨h3.le, ht.2⟩) _ atPoint_open hy
    have hsub : A.atPoint q ∪ W ⊆ (T.toSplit half v (pt q)).atPoint q := by
      refine ((isPreconnected_connectedComponentIn (F := half \ A.trace) (x := pt q)).union p hp hpW w2).subset_connectedComponentIn
        (Or.inl h.mem) (union_subset (fun x hx => ⟨(atPoint_sub hx).1, fun h' => (atPoint_sub hx).2 (hP h')⟩) ?_)
      rw [eP]; exact w1
    refine hn ((av_iff h.hq hqP).2 ⟨?_, closure_mono (subset_union_right.trans hsub) w3⟩)
    rw [eP]
    rintro ⟨r, hr, e⟩
    exact absurd (hE.2 r ⟨hr.1, hr.2.trans h1.2⟩ e) (hr.2.trans_lt hσ1).ne

/-- **The cell of the cut is a component off the skeleton.** -/
theorem cell_face (h : Cut c A q) {T : BoundaryTree} (h1 : A.trace ⊆ T.skeleton) (h2 : ∀ i, Disjoint (A.atPoint q) (T i).trace) :
    A.atPoint q = T.face q := by
  have hd : Disjoint (A.atPoint q) T.skeleton := by
    refine Disjoint.closure_right ?_ atPoint_open
    rw [disjoint_union_right, disjoint_iUnion_right]
    refine ⟨?_, h2⟩
    rw [disjoint_left]
    intro x hx hx'
    rw [isOpen_half.frontier_eq] at hx'
    exact hx'.2 (atPoint_sub hx).1
  have hq : pt q ∈ T.skeletonᶜ := fun h' => disjoint_left.1 hd h.mem h'
  have hF : frontier half ⊆ T.skeleton := subset_union_left.trans subset_closure
  -- the component stays in the half-plane
  have h3 : connectedComponentIn T.skeletonᶜ (pt q) ⊆ half := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_half isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) ⟨pt q, mem_connectedComponentIn hq, ⟨q, h.hq, rfl⟩⟩
    by_cases hx' : x ∈ half
    · exact Or.inl hx'
    · refine Or.inr fun h' => connectedComponentIn_subset _ _ hx (hF ?_)
      rw [isOpen_half.frontier_eq]; exact ⟨h', hx'⟩
  refine Subset.antisymm ?_ ?_
  · refine fun x hx => ⟨?_, (atPoint_sub hx).1⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn h.mem (fun y hy hy' => disjoint_left.1 hd hy hy') hx
  · rintro x ⟨hx, -⟩
    have h4 : connectedComponentIn T.skeletonᶜ (pt q) ⊆ half \ A.trace := fun y hy =>
      ⟨h3 hy, fun h' => connectedComponentIn_subset _ _ hy (h1 h')⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hq) h4 hx

end IGBlueprint.Lib.N51_1Fin.Tre
