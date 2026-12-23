import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N21_3Kern
import IGBlueprint.CounterBands

/-!
# Node 47.2, FillStep: the holes of a chord are open to the real line

`Unholed c`: every point of a countable dense set which is off the curve `c` is joined to a real point off `c`. This is a measurable
property of one curve (`measurable_unholed`). `fill_of_unholed`: then `c` fills every gap of two walks which lie on `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N47_2Fin.Fil

open IGBlueprint IGBlueprint.Lib

/-- A closed ball with rational data. -/
def Bl (p : (ℚ × ℚ) × ℚ) : Set ℂ := closedBall (⟨(p.1.1 : ℝ), (p.1.2 : ℝ)⟩ : ℂ) (p.2 : ℝ)

/-- A finite union of closed balls with rational data. -/
def Cov (F : Finset ((ℚ × ℚ) × ℚ)) : Set Sph := pt '' ⋃ p ∈ F, Bl p

theorem closed_cov (F : Finset ((ℚ × ℚ) × ℚ)) : IsClosed (Cov F) :=
  ((F.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

/-- The union contains a connected set from `z` to the real line. -/
def Esc (F : Finset ((ℚ × ℚ) × ℚ)) (z : ℂ) : Prop :=
  ∃ A : Set ℂ, IsPreconnected A ∧ z ∈ A ∧ (∃ x : ℝ, (x : ℂ) ∈ A) ∧ pt '' A ⊆ Cov F

/-- Every hole of the curve is open to the real line, tested at the points of a dense sequence. -/
def Unholed (c : Curve) : Prop :=
  ∀ n, TopologicalSpace.denseSeq ℂ n ∈ H → pt (TopologicalSpace.denseSeq ℂ n) ∈ c.trace ∨
    ∃ F, Esc F (TopologicalSpace.denseSeq ℂ n) ∧ ¬(c.trace ∩ Cov F).Nonempty

theorem measurable_unholed : MeasurableSet {c : Curve | Unholed c} := by
  have e : {c : Curve | Unholed c} = ⋂ n, ({c | TopologicalSpace.denseSeq ℂ n ∈ H}ᶜ ∪
      ({c : Curve | (c.trace ∩ {pt (TopologicalSpace.denseSeq ℂ n)}).Nonempty} ∪
        ⋃ F, ({c | Esc F (TopologicalSpace.denseSeq ℂ n)} ∩ {c : Curve | (c.trace ∩ Cov F).Nonempty}ᶜ))) := by
    ext c
    simp only [Unholed, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff,
      inter_singleton_nonempty, imp_iff_not_or]
  rw [e]
  refine MeasurableSet.iInter fun n => (MeasurableSet.const _).compl.union
    ((N43_3Fin.Cho.measurableSet_meets isClosed_singleton).union (MeasurableSet.iUnion fun F => (MeasurableSet.const _).inter
      (N43_3Fin.Cho.measurableSet_meets (closed_cov F)).compl))

/-- A compact set off the curve lies in a finite union of balls off the curve. -/
theorem exists_cov {c : Curve} {A : Set ℂ} (hA : IsCompact A) (h : Disjoint (pt '' A) c.trace) :
    ∃ F, pt '' A ⊆ Cov F ∧ ¬(c.trace ∩ Cov F).Nonempty := by
  have hcl : IsClosed (pt ⁻¹' c.trace) := (N19_2.isCompact_trace c).isClosed.preimage OnePoint.continuous_coe
  have key : ∀ a ∈ A, ∃ p : (ℚ × ℚ) × ℚ, a ∈ ball (⟨(p.1.1 : ℝ), (p.1.2 : ℝ)⟩ : ℂ) (p.2 : ℝ) ∧ Disjoint (Bl p) (pt ⁻¹' c.trace) := by
    intro a ha
    have h1 : a ∈ (pt ⁻¹' c.trace)ᶜ := fun h2 => disjoint_left.1 h (mem_image_of_mem _ ha) h2
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl a h1
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
    obtain ⟨q1, h2, h3⟩ := exists_rat_btwn (show a.re - r / 2 < a.re by linarith)
    obtain ⟨q2, h4, h5⟩ := exists_rat_btwn (show a.im - r / 2 < a.im by linarith)
    have hd : dist a (⟨(q1 : ℝ), (q2 : ℝ)⟩ : ℂ) < r := by
      rw [Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [Complex.sub_re, Complex.sub_im, abs_of_pos (by simpa using h3), abs_of_pos (by simpa using h5)]
      simp only
      linarith
    refine ⟨((q1, q2), r), hd, disjoint_left.2 fun y hy h6 => hsub (?_ : y ∈ ball a ε) h6⟩
    have hy' : dist y (⟨(q1 : ℝ), (q2 : ℝ)⟩ : ℂ) ≤ r := hy
    have := dist_triangle_right y a (⟨(q1 : ℝ), (q2 : ℝ)⟩ : ℂ)
    exact mem_ball.2 (by linarith)
  choose! p hp hd using key
  obtain ⟨t, ht, hcov⟩ := hA.elim_nhds_subcover (fun a => ball (⟨((p a).1.1 : ℝ), ((p a).1.2 : ℝ)⟩ : ℂ) ((p a).2 : ℝ))
    fun a ha => isOpen_ball.mem_nhds (hp a ha)
  refine ⟨t.image p, image_mono fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hcov ha)
    exact mem_iUnion₂.2 ⟨p b, Finset.mem_image_of_mem _ hb, ball_subset_closedBall hab⟩
  · rintro ⟨_, h1, y, hy, rfl⟩
    obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
    exact disjoint_left.1 (hd b (ht b hb)) hy h1

/-- A component of the complement which reaches a real point off the curve gives a way out. -/
theorem exists_way {S : Set ℂ} (hS : IsClosed S) {z : ℂ} (hz : z ∈ H \ S) {x : ℝ} (hx : (x : ℂ) ∉ S)
    (h : (x : ℂ) ∈ closure (connectedComponentIn (H \ S) z)) :
    ∃ A : Set ℂ, IsCompact A ∧ IsPreconnected A ∧ z ∈ A ∧ (x : ℂ) ∈ A ∧ Disjoint A S := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hS.isOpen_compl _ hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 h ε hε
  have ho : IsOpen (connectedComponentIn (H \ S) z) := (QuantumZipper.isOpen_H.sdiff hS).connectedComponentIn
  have hp : IsPathConnected (connectedComponentIn (H \ S) z) :=
    ho.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hz)
  obtain ⟨γ, hγ⟩ := hp.joinedIn z (mem_connectedComponentIn hz) y hy
  have hseg : segment ℝ y (x : ℂ) ⊆ ball (x : ℂ) ε :=
    (convex_ball _ _).segment_subset (by rw [mem_ball, dist_comm]; exact hxy) (mem_ball_self hε)
  refine ⟨range γ ∪ segment ℝ y (x : ℂ), (isCompact_range γ.continuous).union ?_, ?_, Or.inl ⟨0, γ.source⟩,
    Or.inr (right_mem_segment _ _ _), ?_⟩
  · rw [← Path.range_segment]
    exact isCompact_range (Path.segment y (x : ℂ)).continuous
  · exact (isPreconnected_range γ.continuous).union y ⟨1, γ.target⟩ (left_mem_segment _ _ _)
      (convex_segment _ _).isPreconnected
  · rw [disjoint_union_left]
    refine ⟨disjoint_left.2 ?_, disjoint_left.2 fun a ha h1 => hsub (hseg ha) h1⟩
    rintro _ ⟨t, rfl⟩ h1
    exact (connectedComponentIn_subset _ _ (hγ t)).2 h1

/-- **The holes are open to the real line**, from the two side regions and the filled middle. -/
theorem unholed_of {c : Curve} (h : ∀ z ∈ H, pt z ∈ c.trace ∨ ∃ x : ℝ, (x : ℂ) ∉ c.finiteTrace ∧
    (x : ℂ) ∈ closure (connectedComponentIn (H \ c.finiteTrace) z)) : Unholed c := by
  intro n hn
  refine or_iff_not_imp_left.2 fun hz => ?_
  obtain ⟨x, hx, hcl⟩ := (h _ hn).resolve_left hz
  obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_way (N9_8.isClosed_finiteTrace c) ⟨hn, hz⟩ hx hcl
  obtain ⟨F, h6, h7⟩ := exists_cov (c := c) h1 (disjoint_left.2 (by
    rintro _ ⟨a, ha, rfl⟩ h8; exact disjoint_left.1 h5 ha h8))
  exact ⟨F, ⟨A, h2, h3, ⟨x, h4⟩, h6⟩, h7⟩

/-- **Such a curve fills the gaps of two walks on it.** -/
theorem fill_of_unholed {c L R : Curve} (hc : Unholed c) (hL : L.trace ⊆ c.trace) (hR : R.trace ⊆ c.trace) {C : Chamber}
    (hC : C.gap L R) (hU : C.U ⊆ half) (ho : IsOpen C.U) : closure C.U ⊆ c.trace := by
  have hcl : IsClosed c.trace := (N19_2.isCompact_trace c).isClosed
  refine closure_minimal (fun p hp => ?_) hcl
  by_contra hn
  have hfr : frontier C.U ⊆ c.trace := by
    rw [hC.2.2.2.2.1]
    exact union_subset ((between_sub hC.2.2.1).trans hL) ((between_sub hC.2.2.2.1).trans hR)
  have hV : IsOpen (pt ⁻¹' (C.U \ c.trace)) := (ho.sdiff hcl).preimage OnePoint.continuous_coe
  obtain ⟨z, -, rfl⟩ := hU hp
  obtain ⟨_, hz, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ hV ⟨z, hp, hn⟩
  obtain ⟨w, hw, he⟩ := hU hz.1
  obtain ⟨F, ⟨A, h1, h2, ⟨x, h3⟩, h4⟩, h5⟩ := (hc n (OnePoint.coe_injective he ▸ hw)).resolve_left hz.2
  have h6 : (frontier C.U ∩ pt '' A).Nonempty := by
    rw [inter_comm]
    refine N21_3.inter_frontier_nonempty_of_isPreconnected (h1.image _ OnePoint.continuous_coe.continuousOn)
      (mem_image_of_mem _ h2) hz.1 (mem_image_of_mem _ h3) fun h7 => ?_
    obtain ⟨y, hy, h8⟩ := hU h7
    rw [OnePoint.coe_injective h8] at hy
    have h9 : (0 : ℝ) < ((x : ℂ)).im := hy
    simp at h9
  obtain ⟨q, h7, h8⟩ := h6
  exact h5 ⟨q, hfr h7, h4 h8⟩

end IGBlueprint.Lib.N47_2Fin.Fil
