import IGBlueprint.Lib.N47_2FinAsm
import IGBlueprint.Lib.N30_1Subparts

/-!
# Node 47.2: the assembly, second part

`statement_of`: the statement of 47.2 from the two open inputs 35.3, 42.2 and the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (radialTarget interiorTarget interiorGraph)

/-- The steps which are still to be used. -/
structure StepList : Prop where
  fuse : FuseStep
  span : SpanStep
  stable : StableStep
  off : OffStep
  split : SplitStep
  pass : PassStep
  edge : EdgeStep
  cover : CoverStep
  place : PlaceStep
  band : BandStep
  slit : SlitStep
  walk : WalkStep
  fill : FillStep
  piece : PieceStep
  law : LawStep
  tip : TipStep

variable {K : ℝ} {w : Word} {u : ℂ}

theorem real_front (x : ℝ) : realPt x ∈ frontier half := by
  rw [N1_2.isRegion_half.1.frontier_eq]
  refine ⟨mem_chalf.2 (by simp), ?_⟩
  rintro ⟨z, hz, h⟩
  have h1 : (0 : ℝ) < z.im := hz
  rw [OnePoint.coe_injective h] at h1; simp at h1

/-! ### The cuts -/

theorem exists_cuts (S : StepList) (h35 : Open35_3) (h42 : Open42_2) (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) :
    ∃ B, comparisons K w u B := by
  have hfr : ∀ q : ℚ, realPt q ∈ frontier half := fun q => real_front q
  have hne : ∀ q : {q : ℚ // q ≠ 0}, realPt (q.1 : ℝ) ≠ pt 0 := fun q h => q.2 (by
    have := OnePoint.coe_injective h
    exact_mod_cast this)
  choose B hBc hBv hBt using fun q : {q : ℚ // q ≠ 0} => S.tip h35 h42 K w u (realPt (q.1 : ℝ)) hK hw hu (hfr q.1) (hne q)
  refine ⟨⋃ q, B q, countable_iUnion hBc, ?_, ?_⟩
  · intro d hd
    obtain ⟨q, hq⟩ := mem_iUnion.1 hd
    exact (hBv q d hq).2
  · filter_upwards [radial_facts h35 S.fuse S.span hK hw hu, ae_all_iff.2 hBt,
      ae_all_iff.2 fun q : {q : ℚ // q ≠ 0} => split_facts h35 S.fuse S.span hK hw hu (hfr q.1)] with g h1 h2 h3
    intro r s t hst hb
    obtain ⟨q, hq, h4⟩ := S.split K w u r t hu h1.1 (h1.2.2 t hb)
    obtain ⟨τ, hτ, h5⟩ := h4 _ (h3 ⟨q, hq⟩)
    obtain ⟨σ, hσ, h6⟩ := prefixStep r _ τ s t h1.1 hτ h5 hst
    obtain ⟨d, hd, hav, hft⟩ := h2 ⟨q, hq⟩ σ τ hσ.1 hσ.2 hτ.2
    obtain ⟨v, hv, h7⟩ := h6 _ hft
    refine ⟨v, hv, d, mem_iUnion.2 ⟨_, hd⟩, hav, h7.trans ?_⟩
    show _ = ((targetBranch K w d.e g).map (roundIn u)).part 0 (((targetBranch K w d.e g).map (roundIn u)).firstTime {d.tip K w u g})
    rw [(hBv _ d hd).1]

/-! ### The edges of the band are pieces of the rays -/

theorem cut_pieces (S : StepList) (h42 : Open42_2) (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) {z : ℕ → ℂ}
    (hz : denseList hWin z) {d : Candidate} (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → originalPieces K w u z g (cut d K w u g) := by
  filter_upwards [word_facts h42 S.slit S.walk S.fill S.band S.place hK hw hu hd, S.piece K w u z d hK hw hu hz hd] with g h1 h2 ha
  obtain ⟨⟨-, -, hb, -⟩, hst⟩ := h1 ha
  intro s a hs k G p hp q hq
  have h0 : (cut d K w u g).start ∉ disc := by
    rw [hst]
    rintro ⟨x, hx, he⟩
    rw [OnePoint.coe_injective he] at hx
    have h1 := mem_ball_zero_iff.1 hx
    unfold cis at h1
    rw [Complex.norm_exp_ofReal_mul_I] at h1
    exact lt_irrefl _ h1
  obtain ⟨p', hp', q', hq', he⟩ := S.edge K _ _ hb h0 s a hs p hp q hq
  have h3 : ((d.banks K w u g s).part p' q').trace ⊆ disc := by
    rw [he]
    exact (N30_1Subparts.trace_part_subset hp.1.le hq.1.le hq.2.le).trans fun x hx => (hs.2.2.1 hx).1
  obtain ⟨i, n, r, hr, t, ht, h4⟩ := h2 ha s p' hp' q' hq' h3
  exact ⟨i, n, r, hr, t, ht, h4.trans he⟩

/-! ### The fresh times -/

theorem fresh_pieces (S : StepList) {z : ℕ → ℂ} {g : HField} {r : Radial} (hr : Whole r) {t : ℝ≥0} (ht : 0 < t)
    (hs : r.stableAt t) (hc : ∀ s < t, ∃ v ∈ Ioo s t, originalPieces K w u z g (r.arc v)) :
    originalPieces K w u z g (r.arc t) := by
  intro s a ha
  have hcl : IsCompact a.trace := N19_2.isCompact_trace a
  have hx : pt (r.tip t) ∉ a.trace := fun h => (ha.2.2.1 h).2 (hr.arc_finish t).symm
  have h1 : (pt ⁻¹' a.trace)ᶜ ∈ 𝓝 (r.tip t) :=
    (hcl.isClosed.preimage OnePoint.continuous_coe).isOpen_compl.mem_nhds hx
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  have h2 := hs δ hδ
  have h3 : ∀ᶠ v in 𝓝 t, r.tip v ∈ Metric.closedBall (r.tip t) δ :=
    hr.tip_cont.continuousAt.eventually (Metric.closedBall_mem_nhds _ hδ)
  obtain ⟨s', hs', h4⟩ := exists_Ioc_subset_of_mem_nhds (h2.and h3) ⟨0, ht⟩
  obtain ⟨v, hv, h5⟩ := hc s' hs'
  obtain ⟨⟨h6, -, h7⟩, h8⟩ := h4 ⟨hv.1, hv.2.le⟩
  refine h5 s a (S.pass _ _ _ ?_ (hr.arc_prefix hv.2.le) h6.1 h7 ?_ s a ha ?_)
  · exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  · rw [hr.arc_finish]; exact mem_image_of_mem _ h8
  · rw [Set.disjoint_left]
    rintro _ hy ⟨x, hx, rfl⟩
    exact hsub hx hy

/-! ### The statement -/

theorem statement_of (S : StepList) (h35 : Open35_3) (h42 : Open42_2) : Statement := by
  intro K w u z E hK hw hu hz hEc hEv
  obtain ⟨B, hB⟩ := exists_cuts S h35 h42 hK hw hu
  have hv : ∀ d ∈ E ∪ B, d.valid K w := fun d hd => hd.elim (hEv d) (hB.2.1 d)
  have hcount : (E ∪ B).Countable := hEc.union hB.1
  have hpc : ∀ᵐ g ∂w.field K, ∀ d ∈ E ∪ B, d.available K w g → originalPieces K w u z g (cut d K w u g) :=
    (ae_ball_iff hcount).2 fun d hd => cut_pieces S h42 hK hw hu hz (hv d hd)
  have hfa := radial_facts h35 S.fuse S.span hK hw hu
  refine ⟨?_, B, hB, fun d hd => S.law h42 K w u d hK hw hu (hv d hd), ?_⟩
  · filter_upwards [hfa, hpc, hB.2.2] with g h1 h2 h3
    refine ⟨h1.2.1, fun t hb => ⟨h1.2.2 t hb, fun hf => ⟨S.stable _ h1.1 t hf, ?_⟩⟩⟩
    refine fresh_pieces S h1.1 hf.1 (S.stable _ h1.1 t hf) fun s hs => ?_
    obtain ⟨v, hv', d, hd, h4⟩ := h3 s t hs hb
    refine ⟨v, hv', ?_⟩
    rw [h4.2]
    exact h2 d (Or.inr hd) h4.1
  · have hwf : ∀ᵐ g ∂w.field K, ∀ d ∈ E ∪ B, d.available K w g →
        comparison d K w u g ∧ (cut d K w u g).start = pt (cis (2*u.arg)) :=
      (ae_ball_iff hcount).2 fun d hd => word_facts h42 S.slit S.walk S.fill S.band S.place hK hw hu (hv d hd)
    filter_upwards [hfa, hpc, hwf] with g h1 h2 h3 d hd ha
    obtain ⟨h4, h5⟩ := h3 d hd ha
    refine ⟨h4, h2 d hd ha, fun t hr hb => ?_⟩
    refine S.cover K _ _ u hu h4.2.2.1 h5 ?_
    rw [h4.2.2.1.2.1, ← hr.2]
    exact S.off _ _ t h1.1 (h1.2.2 t hb)

end IGBlueprint.Lib.N47_2Fin
