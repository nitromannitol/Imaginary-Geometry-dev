import IGBlueprint.Lib.N46_1ReadoutDefs
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Foundations.Topology.Jordan.Complex

/-! Node 46.1, piece 11: the past is the side of the two packed arms which does not contain
the other end of the chord. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N34_3

theorem range_packedC_of (z : ℂ) (h : |z.re| + |z.im| < 1) : z ∈ range packedC := by
  have h1 : |z.re| < 1 := by linarith [abs_nonneg z.im]
  have h2 : 0 < 1 - |z.re| := by linarith
  have h3 : |z.im / (1 - |z.re|)| < 1 := by
    rw [abs_div, abs_of_pos h2, div_lt_one h2]; linarith
  refine ⟨⟨Real.tan (π * z.re / 2), Real.tan (π * (z.im / (1 - |z.re|)) / 2)⟩, ?_⟩
  refine Complex.ext ?_ ?_
  · rw [packedC_re]; exact squeeze_tan h1
  · rw [packedC_im, squeeze_tan h1, squeeze_tan h3]
    exact mul_div_cancel₀ _ h2.ne'

theorem diamond_of_range {z : ℂ} (h : z ∈ range packedC) : |z.re| + |z.im| < 1 := by
  obtain ⟨w, rfl⟩ := h
  rw [packedC_re, packedC_im, abs_mul,
    abs_of_pos (by linarith [abs_squeeze_lt w.re] : (0:ℝ) < 1 - |squeeze w.re|)]
  have h1 := abs_squeeze_lt w.re
  have h2 := abs_squeeze_lt w.im
  nlinarith

private theorem unbounded_ray {z : ℂ} (hz : z ≠ 0) :
    ¬ Bornology.IsBounded ((fun s : ℝ => (s:ℂ) * z) '' Ici 1) := by
  intro h
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set t : ℝ := max 1 (C/‖z‖ + 1) with ht
  have h1t : (1:ℝ) ≤ t := by rw [ht]; exact le_max_left _ _
  have h2t : C/‖z‖ + 1 ≤ t := by rw [ht]; exact le_max_right _ _
  have h1 := hC _ ⟨t, mem_Ici.2 h1t, rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h1t)] at h1
  have h2 : (C/‖z‖ + 1) * ‖z‖ ≤ t * ‖z‖ := mul_le_mul_of_nonneg_right h2t hn.le
  rw [add_mul, div_mul_cancel₀ _ hn.ne', one_mul] at h2
  linarith

theorem side_of_past {J : Set ℂ} (hJc : IsClosed J) (hJ : J ⊆ range packedC ∪ {1})
    {G : Region} (hG : JordanDisk G) (hfr : frontier G = pt '' J) (hpast : pt (-1) ∉ closure G) :
    ∃ O : Set ℂ, G = pt '' O ∧ IsOpen O ∧ O.Nonempty ∧ O ⊆ range packedC ∧
      ∀ q, q ∈ O ↔ q ∉ J ∧ q ∉ connectedComponentIn Jᶜ (-1) := by
  obtain ⟨f, ⟨⟨-, hGr, hbij, -, -⟩, hfc⟩, hinj⟩ := hG
  have hGo : IsOpen G := hGr.1
  have hGne : G.Nonempty := hGr.2.nonempty
  have hcd : closure disc = pt '' closedBall (0:ℂ) 1 := by
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image continuous_pt).isClosed) ?_
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact image_closure_subset_closure_image continuous_pt
  have hsub : disc ⊆ closure disc := subset_closure
  have himg : f '' closure disc = closure G := by
    refine Subset.antisymm ?_ ?_
    · rw [← hbij.image_eq]; exact hfc.image_closure
    · refine closure_minimal ?_
        ((isClosed_closure.isCompact.image_of_continuousOn hfc).isClosed)
      rw [← hbij.image_eq]; exact image_mono hsub
  have hS : closure disc \ disc = pt '' sphere (0:ℂ) 1 := by
    rw [hcd, show disc = pt '' ball (0:ℂ) 1 from rfl, ← image_diff pt_injective,
      closedBall_diff_ball]
  have hfS : pt '' J = f '' (pt '' sphere (0:ℂ) 1) := by
    rw [← hfr, ← hS, hinj.image_diff_subset hsub, himg, hbij.image_eq, frontier,
      hGo.interior_eq]
  have hsph : ∀ z ∈ sphere (0:ℂ) 1, pt z ∈ closure disc := fun z hz => by
    rw [hcd]; exact ⟨z, sphere_subset_closedBall hz, rfl⟩
  set γ : ℂ → ℂ := fun z => value (f (pt z)) with hγd
  have hγ : ∀ z ∈ sphere (0:ℂ) 1, f (pt z) = pt (γ z) ∧ γ z ∈ J := by
    intro z hz
    have h1 : f (pt z) ∈ pt '' J := by rw [hfS]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨j, hj, e⟩ := h1
    have h2 : γ z = j := by simp only [hγd, ← e]; rfl
    exact ⟨by rw [h2, e], h2 ▸ hj⟩
  have hjc : LQGMetric.JordanMap.IsJordanCurve J := by
    refine ⟨γ, ?_, ?_, ?_⟩
    · refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
      have h1 : ContinuousOn (fun z => f (pt z)) (sphere (0:ℂ) 1) :=
        hfc.comp continuous_pt.continuousOn hsph
      exact h1.congr fun z hz => ((hγ z hz).1).symm
    · intro z hz w hw h
      have h1 : f (pt z) = f (pt w) := by rw [(hγ z hz).1, (hγ w hw).1, h]
      exact pt_injective (hinj (hsph z hz) (hsph w hw) h1)
    · refine Subset.antisymm ?_ fun j hj => ?_
      · rintro _ ⟨z, hz, rfl⟩; exact (hγ z hz).2
      · have h1 : pt j ∈ f '' (pt '' sphere (0:ℂ) 1) := by rw [← hfS]; exact ⟨j, hj, rfl⟩
        obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h1
        refine ⟨z, hz, pt_injective ?_⟩
        rw [← (hγ z hz).1, e]
  obtain ⟨x1, hx1, x0, hx0, hb, hub, hdisj, hun, hfr1, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hjc
  set B := connectedComponentIn Jᶜ x1 with hBd
  set U := connectedComponentIn Jᶜ x0 with hUd
  have hBo : IsOpen B := hJc.isOpen_compl.connectedComponentIn
  have hUo : IsOpen U := hJc.isOpen_compl.connectedComponentIn
  have hout : ∀ R : Set ℂ, IsPreconnected R → ¬ Bornology.IsBounded R → R ⊆ Jᶜ → R ⊆ U := by
    intro R hR hRu hRJ
    rcases hR.subset_or_subset hBo hUo hdisj (hun ▸ hRJ) with h | h
    · exact absurd (hb.subset h) hRu
    · exact h
  have h1r : ∀ z : ℂ, z ∈ range packedC → |z.re| < 1 := fun z hz => by
    linarith [diamond_of_range hz, abs_nonneg z.im]
  have hneg : (-1 : ℂ) ∈ U := by
    refine hout ((fun s : ℝ => (s:ℂ) * (-1)) '' Ici 1) (isPreconnected_Ici.image _
      (Complex.continuous_ofReal.mul continuous_const).continuousOn) (unbounded_ray (by norm_num)) ?_ ⟨1, self_mem_Ici, by simp⟩
    rintro _ ⟨s, hs, rfl⟩ h
    have hs1 : (1:ℝ) ≤ s := hs
    rcases hJ h with h | h
    · have := h1r _ h
      simp at this
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    · have := congrArg Complex.re (mem_singleton_iff.1 h)
      simp at this
      linarith
  have hray : ∀ z : ℂ, z ∉ range packedC → z ≠ 1 → z ∈ U := by
    intro z hz hz1
    have hge : 1 ≤ |z.re| + |z.im| := not_lt.1 fun h => hz (range_packedC_of z h)
    have hz0 : z ≠ 0 := fun h => by
      rw [h] at hge; norm_num at hge
    refine hout ((fun s : ℝ => (s:ℂ) * z) '' Ici 1) (isPreconnected_Ici.image _
      (Complex.continuous_ofReal.mul continuous_const).continuousOn) (unbounded_ray hz0) ?_ ⟨1, self_mem_Ici, by simp⟩
    rintro _ ⟨s, hs, rfl⟩ h
    have hs1 : (1:ℝ) ≤ s := hs
    have hs0 : 0 ≤ s := by linarith
    rcases hJ h with h | h
    · have h2 := diamond_of_range h
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul,
        abs_of_nonneg hs0, ← mul_add] at h2
      exact absurd h2 (not_lt.2 (one_le_mul_of_one_le_of_one_le hs1 hge))
    · have h2 : (s:ℂ) * z = 1 := h
      have hre := congrArg Complex.re h2
      have him := congrArg Complex.im h2
      rw [Complex.re_ofReal_mul, Complex.one_re] at hre
      rw [Complex.im_ofReal_mul, Complex.one_im] at him
      have him0 : z.im = 0 := by
        rcases mul_eq_zero.1 him with h | h
        · linarith
        · exact h
      have hre0 : 0 < z.re := by nlinarith
      rw [him0, abs_zero, add_zero, abs_of_pos hre0] at hge
      have hs2 : s = 1 := by nlinarith
      refine hz1 (Complex.ext ?_ him0)
      rw [hs2, one_mul] at hre
      exact hre
  have hGJ : ∀ y ∈ G, y ∉ pt '' J := fun y hy h => by
    have h1 := hGo.inter_frontier_eq
    rw [hfr] at h1
    exact (Set.eq_empty_iff_forall_notMem.1 h1 y) ⟨hy, h⟩
  have hclop : ∀ S : Set Sph, IsPreconnected S → (∀ y ∈ S, y ∉ pt '' J) → (S ∩ G).Nonempty →
      S ⊆ G := by
    intro S hS1 hS2 hne
    refine hS1.subset_of_closure_inter_subset hGo hne ?_
    rintro y ⟨hy1, hy2⟩
    rw [closure_eq_self_union_frontier, hfr] at hy1
    exact hy1.resolve_right (hS2 y hy2)
  set SB : Set Sph := pt '' B with hSB
  set SU : Set Sph := pt '' U ∪ {pole} with hSU
  have hclB : closure B = B ∪ J := by rw [closure_eq_self_union_frontier, hfr1]
  have hBJ : ∀ z ∈ B, z ∉ J := fun z hz => connectedComponentIn_subset _ _ hz
  have hUJ : ∀ z ∈ U, z ∉ J := fun z hz => connectedComponentIn_subset _ _ hz
  have hSBo : IsOpen SB := OnePoint.isOpenEmbedding_coe.isOpenMap _ hBo
  have hSUe : SU = (pt '' closure B)ᶜ := by
    ext y
    induction y using OnePoint.rec with
    | infty =>
      refine ⟨fun _ => ?_, fun _ => Or.inr rfl⟩
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    | coe z =>
      show pt z ∈ SU ↔ pt z ∉ pt '' closure B
      rw [pt_injective.mem_set_image, hclB]
      constructor
      · rintro (h | h)
        · rw [pt_injective.mem_set_image] at h
          rintro (h' | h')
          · exact Set.disjoint_left.1 hdisj h' h
          · exact hUJ z h h'
        · exact absurd h (OnePoint.coe_ne_infty z)
      · intro h
        have h2 : z ∈ B ∪ U := hun ▸ fun h' => h (Or.inr h')
        exact Or.inl ⟨z, h2.resolve_left fun h' => h (Or.inl h'), rfl⟩
  have hSUo : IsOpen SU := by
    rw [hSUe]
    have h1 : IsCompact (closure B) := hb.isCompact_closure
    exact (h1.image continuous_pt).isClosed.isOpen_compl
  have hSd : Disjoint SB SU := by
    rw [hSUe]
    exact disjoint_compl_right_iff_subset.2 (image_mono subset_closure)
  have hGsub : G ⊆ SB ∪ SU := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact Or.inr (Or.inr rfl)
    | coe z =>
      have h1 : z ∈ B ∪ U := hun ▸ fun h' => hGJ _ hy ⟨z, h', rfl⟩
      rcases h1 with h | h
      · exact Or.inl ⟨z, h, rfl⟩
      · exact Or.inr (Or.inl ⟨z, h, rfl⟩)
  have hGB : G ⊆ SB := by
    rcases (show IsPreconnected G from hGr.2.isPreconnected).subset_or_subset
      hSBo hSUo hSd hGsub with h | h
    · exact h
    have hpole : (pole : Sph) ∈ closure (pt '' U) := by
      by_contra hc
      have h1 := isClosed_closure.isOpen_compl (s := closure (pt '' U))
      have h2 := ((OnePoint.isOpen_iff_of_mem (show OnePoint.infty ∈
        (closure (pt '' U))ᶜ from hc)).1 h1).2
      rw [preimage_compl, compl_compl] at h2
      refine hub (h2.isBounded.subset fun z hz => ?_)
      exact subset_closure ⟨z, hz, rfl⟩
    have hSUc : IsPreconnected SU := by
      have h1 : IsPreconnected (pt '' U) :=
        isPreconnected_connectedComponentIn.image _ continuous_pt.continuousOn
      exact h1.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 hpole))
    have h1 : SU ⊆ G := by
      refine hclop SU hSUc ?_ ?_
      · rintro y (⟨z, hz, rfl⟩ | rfl)
        · rw [pt_injective.mem_set_image]; exact hUJ z hz
        · rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
      · obtain ⟨y, hy⟩ := hGne
        exact ⟨y, h hy, hy⟩
    exact absurd (subset_closure (h1 (Or.inl ⟨-1, hneg, rfl⟩))) hpast
  have hBG : SB ⊆ G := by
    refine hclop SB (isPreconnected_connectedComponentIn.image _ continuous_pt.continuousOn) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [pt_injective.mem_set_image]; exact hBJ z hz
    · obtain ⟨y, hy⟩ := hGne
      exact ⟨y, hGB hy, hy⟩
  have hUc : connectedComponentIn Jᶜ (-1) = U := (connectedComponentIn_eq hneg).symm
  refine ⟨B, Subset.antisymm hGB hBG, hBo, ⟨x1, mem_connectedComponentIn hx1⟩, ?_, fun q => ?_⟩
  · intro z hz
    by_contra hzr
    by_cases hz1 : z = 1
    · obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.1 hBo z hz
      set w : ℂ := 1 + (ε/2 : ℝ) with hw
      have hwB : w ∈ B := by
        refine he ?_
        rw [mem_ball, hz1, hw, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      have hwre : w.re = 1 + ε/2 := by rw [hw, Complex.add_re, Complex.one_re, Complex.ofReal_re]
      have hwr : w ∉ range packedC := fun h => by
        have := h1r w h
        rw [hwre, abs_of_pos (by linarith)] at this
        linarith
      have hw1 : w ≠ 1 := fun h => by
        rw [h, Complex.one_re] at hwre; linarith
      exact Set.disjoint_left.1 hdisj hwB (hray w hwr hw1)
    · exact Set.disjoint_left.1 hdisj hz (hray z hzr hz1)
  · rw [hUc]
    constructor
    · exact fun h => ⟨hBJ q h, Set.disjoint_left.1 hdisj h⟩
    · rintro ⟨h1, h2⟩
      exact (show q ∈ B ∪ U from hun ▸ h1).resolve_right h2

end IGBlueprint.Lib.N46_1
