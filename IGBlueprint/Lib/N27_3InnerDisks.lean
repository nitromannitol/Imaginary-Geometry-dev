import IGBlueprint.Lib.N27_3JointDefs
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Foundations.Topology.SimplyConnected

/-! Step A1 of `indexedJoint` (27.3): countably many inner disks of a bounded window
with connected complement catch every compact connected subset. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- A component of a bounded open set with connected complement is simply connected. -/
private theorem simplyConnected_component {V : Set ℂ} (hV : IsOpen V)
    (hc : IsCompact (closure V)) (hn : IsConnected Vᶜ) {a : ℂ} (ha : a ∈ V) :
    IsSimplyConnected (connectedComponentIn V a) := by
  set W : Set ℂ := connectedComponentIn V a with hW
  have hWo : IsOpen W := hV.connectedComponentIn
  have hWc : IsConnected W := isConnected_connectedComponentIn_iff.2 ha
  have hVu : ¬ Bornology.IsBounded Vᶜ := by
    intro h
    have h1 : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self (closure V)]
      exact hc.isBounded.union (h.subset (compl_subset_compl.2 subset_closure))
    exact NormedSpace.unbounded_univ ℝ ℂ h1
  refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded hWo hWc ?_
  intro b hb hbdd
  have hVW : Vᶜ ⊆ Wᶜ := compl_subset_compl.2 (connectedComponentIn_subset V a)
  obtain ⟨S, hSc, hbS, hSW, hSV⟩ : ∃ S : Set ℂ, IsPreconnected S ∧ b ∈ S ∧ S ⊆ Wᶜ ∧
      Vᶜ ⊆ S := by
    by_cases hbV : b ∈ V
    · set W' : Set ℂ := connectedComponentIn V b with hW'
      have hW'o : IsOpen W' := hV.connectedComponentIn
      have hbW' : b ∈ W' := mem_connectedComponentIn hbV
      have hdis : Disjoint W' W := by
        rw [Set.disjoint_left]
        intro y hy hyW
        apply hb
        rw [hW, connectedComponentIn_eq hyW, ← connectedComponentIn_eq hy]
        exact hbW'
      have hclW : closure W' ⊆ Wᶜ :=
        closure_minimal (subset_compl_iff_disjoint_right.2 hdis) hWo.isClosed_compl
      have hfr : (frontier W').Nonempty := by
        apply nonempty_frontier_iff.2
        refine ⟨⟨b, hbW'⟩, fun h => ?_⟩
        have h1 : Bornology.IsBounded W' :=
          hc.isBounded.subset ((connectedComponentIn_subset V b).trans subset_closure)
        rw [h] at h1
        exact NormedSpace.unbounded_univ ℝ ℂ h1
      obtain ⟨c, hcf⟩ := hfr
      have hcV : c ∉ V := by
        intro hcV
        have hcW' : c ∉ W' := fun h => by
          rw [hW'o.frontier_eq] at hcf; exact hcf.2 h
        have hco : IsOpen (connectedComponentIn V c) := hV.connectedComponentIn
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (frontier_subset_closure hcf) _ hco
          (mem_connectedComponentIn hcV)
        apply hcW'
        rw [hW', connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
        exact mem_connectedComponentIn hcV
      refine ⟨closure W' ∪ Vᶜ, ?_, Or.inl (subset_closure hbW'),
        union_subset hclW hVW, subset_union_right⟩
      exact IsPreconnected.union c (frontier_subset_closure hcf) hcV
        isPreconnected_connectedComponentIn.closure hn.isPreconnected
    · exact ⟨Vᶜ, hn.isPreconnected, hbV, hVW, Subset.rfl⟩
  exact hVu (hbdd.subset (hSV.trans (hSc.subset_connectedComponentIn hbS hSW)))

theorem innerDisks (V : Window) (hc : IsCompact (closure (points V)))
    (hn : IsConnected (points V)ᶜ) : ∃ L, DiskList V L := by
  have hVo : IsOpen (points V) := V.isOpen
  have hmap : ∀ a ∈ points V, ∃ f : ℂ → ℂ,
      SupercriticalConformalCovariance.IsConformalBijection f (ball 0 1) (connectedComponentIn (points V) a) := by
    intro a ha
    have hne : connectedComponentIn (points V) a ≠ univ := by
      intro h
      have h1 : Bornology.IsBounded (connectedComponentIn (points V) a) :=
        hc.isBounded.subset ((connectedComponentIn_subset _ a).trans subset_closure)
      rw [h] at h1
      exact NormedSpace.unbounded_univ ℝ ℂ h1
    obtain ⟨f, hf, -, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto
      hVo.connectedComponentIn (isConnected_connectedComponentIn_iff.2 ha)
      (simplyConnected_component hVo hc hn ha) hne (mem_connectedComponentIn ha)
    exact ⟨f, hf⟩
  have hmap' : ∀ n : ℕ, ∃ f : ℂ → ℂ, denseSeq ℂ n ∈ points V →
      SupercriticalConformalCovariance.IsConformalBijection f (ball 0 1)
        (connectedComponentIn (points V) (denseSeq ℂ n)) := by
    intro n
    by_cases h : denseSeq ℂ n ∈ points V
    · obtain ⟨f, hf⟩ := hmap _ h
      exact ⟨f, fun _ => hf⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose f hf using hmap'
  -- the image of a smaller disk is open
  have hopen : ∀ n, denseSeq ℂ n ∈ points V → ∀ r : ℝ, r < 1 → IsOpen (f n '' ball 0 r) := by
    intro n hnV r hr
    have han : AnalyticOnNhd ℂ (f n) (ball 0 1) := (hf n hnV).1.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | h
    · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have h1 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real]
        norm_num
      have := (hf n hnV).2.injOn h0 h1 ((hw _ h0).trans (hw _ h1).symm)
      norm_num at this
    · exact h _ (ball_subset_ball hr.le) isOpen_ball
  refine ⟨{U : Window | ∃ n, ∃ r : ℚ, 0 < r ∧ r < 1 ∧ denseSeq ℂ n ∈ points V ∧
      points U = f n '' ball 0 (r : ℝ)}, ?_, ?_, ?_⟩
  · refine (countable_range (fun p : ℕ × ℚ =>
      (⟨interior (f p.1 '' ball 0 (p.2 : ℝ)), isOpen_interior⟩ : Window))).mono ?_
    rintro U ⟨n, r, hr0, hr1, hnV, hU⟩
    refine ⟨(n, r), ?_⟩
    apply Opens.ext
    change interior (f n '' ball 0 (r : ℝ)) = points U
    rw [(hopen n hnV r (by exact_mod_cast hr1)).interior_eq, hU]
  · rintro U ⟨n, r, hr0, hr1, hnV, hU⟩
    have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr1
    have hsub : closedBall (0 : ℂ) (r : ℝ) ⊆ ball 0 1 := closedBall_subset_ball hr1'
    have hcpt : IsCompact (f n '' closedBall 0 (r : ℝ)) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((hf n hnV).1.continuousOn.mono hsub)
    have hcl : closure (points U) ⊆ f n '' closedBall 0 (r : ℝ) := by
      rw [hU]
      exact closure_minimal (image_mono ball_subset_closedBall) hcpt.isClosed
    have hsubV : f n '' closedBall 0 (r : ℝ) ⊆ points V :=
      ((image_mono hsub).trans (hf n hnV).2.image_eq.subset).trans
        (connectedComponentIn_subset _ _)
    refine ⟨hcpt.of_isClosed_subset isClosed_closure hcl, hcl.trans hsubV,
      fun z => f n (((r : ℝ) : ℂ) * z), ?_, ?_, ?_, ?_⟩
    all_goals
      have hD : ∀ z ∈ closure D, ((r : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) (r : ℝ) := by
        intro z hz
        have hz1 : ‖z‖ ≤ 1 := by
          have := closure_ball_subset_closedBall (x := (0 : ℂ)) (ε := 1) hz
          simpa using this
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0'.le]
        exact mul_le_of_le_one_right hr0'.le hz1
    · refine (hf n hnV).1.comp (by fun_prop) ?_
      intro z hz
      exact hsub (hD z (subset_closure hz))
    · refine (hf n hnV).1.continuousOn.comp (by fun_prop) ?_
      intro z hz
      exact hsub (hD z hz)
    · intro z hz w hw h
      have h1 := (hf n hnV).2.injOn (hsub (hD z hz)) (hsub (hD w hw)) h
      exact mul_left_cancel₀ (by exact_mod_cast hr0'.ne') h1
    · rw [hU]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨((r : ℝ) : ℂ) * z, ?_, rfl⟩
        have hz1 : ‖z‖ < 1 := by simpa [D] using hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0'.le]
        exact mul_lt_of_lt_one_right hr0' hz1
      · rintro ⟨w, hw, rfl⟩
        have hr0c : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0'.ne'
        refine ⟨w / ((r : ℝ) : ℂ), ?_, by simp only []; rw [mul_div_cancel₀ _ hr0c]⟩
        have hw1 : ‖w‖ < (r : ℝ) := mem_ball_zero_iff.1 hw
        have : ‖w / ((r : ℝ) : ℂ)‖ < 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0'.le, div_lt_one hr0']
          exact hw1
        simpa [D] using this
  · intro K hK hKc hKV
    obtain ⟨x, hx⟩ := hKc.nonempty
    set W : Set ℂ := connectedComponentIn (points V) x with hW
    have hKW : K ⊆ W := hKc.isPreconnected.subset_connectedComponentIn hx hKV
    have hWo : IsOpen W := hVo.connectedComponentIn
    obtain ⟨n, hnW⟩ := (denseRange_denseSeq ℂ).exists_mem_open hWo ⟨x, hKW hx⟩
    have hnV : denseSeq ℂ n ∈ points V := connectedComponentIn_subset _ _ hnW
    have hcomp : connectedComponentIn (points V) (denseSeq ℂ n) = W :=
      (connectedComponentIn_eq hnW).symm
    have hbij := (hf n hnV).2
    rw [hcomp] at hbij
    let I := {r : ℚ // 0 < r ∧ r < 1}
    have hIne : Nonempty I := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    have hcover : K ⊆ ⋃ r : I, f n '' ball 0 ((r.1 : ℚ) : ℝ) := by
      intro y hy
      obtain ⟨w, hw, hwy⟩ := hbij.surjOn (hKW hy)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (mem_ball_zero_iff.1 hw)
      have hr0 : (0 : ℝ) < r := (norm_nonneg w).trans_lt hr1
      exact mem_iUnion.2 ⟨⟨r, by exact_mod_cast hr0, by exact_mod_cast hr2⟩,
        w, mem_ball_zero_iff.2 hr1, hwy⟩
    obtain ⟨r, hr⟩ := hK.elim_directed_cover (fun r : I => f n '' ball 0 ((r.1 : ℚ) : ℝ))
      (fun r => hopen n hnV _ (by exact_mod_cast r.2.2)) hcover
      (by
        intro r s
        refine ⟨⟨max r.1 s.1, lt_max_of_lt_left r.2.1, max_lt r.2.2 s.2.2⟩, ?_, ?_⟩
        · exact image_mono (ball_subset_ball (by exact_mod_cast le_max_left r.1 s.1))
        · exact image_mono (ball_subset_ball (by exact_mod_cast le_max_right r.1 s.1)))
    exact ⟨⟨f n '' ball 0 ((r.1 : ℚ) : ℝ), hopen n hnV _ (by exact_mod_cast r.2.2)⟩,
      ⟨n, r.1, r.2.1, r.2.2, hnV, rfl⟩, hr⟩

end IGBlueprint.Lib.N27_3
