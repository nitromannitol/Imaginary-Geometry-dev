import IGBlueprint.Lib.N30_1Disk
import InteractingSLE.WangWu.ChamberJordan
import IGBlueprint.Lib.N27_3HalfTrack

/-!
The pole of the half plane chart: a boundary point of the disk, from a countable set, which the
side of a crosscut containing a given point reaches. In the half plane with this point at
infinity, that side is unbounded.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn)

theorem exists_rat_pole {a b : ℂ} (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1)
    (hab : a ≠ b) {w : ℝ → ℂ} (hw : IsArcFrom w a b) (hwi : arcInt w ⊆ ball 0 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 \ arc w) :
    ∃ q : ℚ, cis q ≠ a ∧ cis q ≠ b ∧
      cis q ∈ closure (connectedComponentIn (ball (0 : ℂ) 1 \ arc w) z) := by
  obtain ⟨u, v, hu, hv, huv, hsph, H⟩ := N30_1Disk.disk_crosscut ha hb hab
  obtain ⟨hsplit, -, hcu, hcv, -⟩ := H w hw hwi
  have key : ∀ (u v : ℝ → ℂ), IsArcFrom u a b → IsArcFrom v a b → arc u ∩ arc v ⊆ {a, b} →
      arc u ∪ arc v = sphere 0 1 →
      (∀ y ∈ jordanIn (arc u ∪ arc w),
        connectedComponentIn (ball 0 1 \ arc w) y = jordanIn (arc u ∪ arc w)) →
      z ∈ jordanIn (arc u ∪ arc w) →
      ∃ q : ℚ, cis q ≠ a ∧ cis q ≠ b ∧
        cis q ∈ closure (connectedComponentIn (ball (0 : ℂ) 1 \ arc w) z) := by
    intro u v hu hv huv hsph hcomp hzu
    have hus : arc u ⊆ sphere (0 : ℂ) 1 := hsph ▸ subset_union_left
    have huw : arc u ∩ arc w ⊆ {a, b} := by
      rintro y ⟨hyu, t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h | h0
      · left
        rw [← h]
        exact hw.2.2.1
      rcases ht.2.lt_or_eq with h1 | h
      · have := hwi (mem_image_of_mem w ⟨h0, h1⟩)
        exact absurd (mem_ball_zero_iff.1 this)
          (by rw [mem_sphere_zero_iff_norm.1 (hus hyu)]; exact lt_irrefl _)
      · right
        rw [h]
        exact hw.2.2.2
    have hJ := isJordanCurve_arc_union hu hw huw
    have hfr := InteractingSLE.WangWu.frontier_jordanIn hJ
    have hopen : IsOpen ((fun θ : ℝ => cis θ) ⁻¹' (arc v)ᶜ) :=
      (isCompact_Icc.image_of_continuousOn hv.1).isClosed.isOpen_compl.preimage
        (by unfold cis; fun_prop)
    have hne : ((fun θ : ℝ => cis θ) ⁻¹' (arc v)ᶜ).Nonempty := by
      have hmid : u (1 / 2) ∈ arc u := mem_image_of_mem u ⟨by norm_num, by norm_num⟩
      have hnv : u (1 / 2) ∉ arc v := by
        intro h
        rcases huv ⟨hmid, h⟩ with h' | h'
        · have := hu.2.1 (x₁ := 1 / 2) ⟨by norm_num, by norm_num⟩
            (left_mem_Icc.2 zero_le_one) (h'.trans hu.2.2.1.symm)
          norm_num at this
        · rw [mem_singleton_iff] at h'
          have := hu.2.1 (x₁ := 1 / 2) ⟨by norm_num, by norm_num⟩
            (right_mem_Icc.2 zero_le_one) (h'.trans hu.2.2.2.symm)
          norm_num at this
      have h1 : ‖u (1 / 2)‖ = 1 := mem_sphere_zero_iff_norm.1 (hus hmid)
      refine ⟨(u (1 / 2)).arg, ?_⟩
      have h2 : cis (u (1 / 2)).arg = u (1 / 2) := by
        have := norm_mul_exp_arg_mul_I (u (1 / 2))
        rwa [h1, ofReal_one, one_mul] at this
      show cis _ ∉ arc v
      rw [h2]
      exact hnv
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen hne
    have hqs : cis q ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact norm_exp_ofReal_mul_I _
    have hqu : cis q ∈ arc u := by
      rw [← hsph] at hqs
      exact hqs.resolve_right hq
    refine ⟨q, ?_, ?_, ?_⟩
    · intro h
      refine hq ?_
      show cis q ∈ arc v
      rw [h]
      exact ⟨0, left_mem_Icc.2 zero_le_one, hv.2.2.1⟩
    · intro h
      refine hq ?_
      show cis q ∈ arc v
      rw [h]
      exact ⟨1, right_mem_Icc.2 zero_le_one, hv.2.2.2⟩
    · rw [hcomp z hzu]
      refine frontier_subset_closure ?_
      rw [hfr]
      exact Or.inl hqu
  rcases (hsplit ▸ hz : z ∈ jordanIn (arc u ∪ arc w) ∪ jordanIn (arc v ∪ arc w)) with h | h
  · exact key u v hu hv huv hsph hcu h
  · exact key v u hv hu (by rwa [inter_comm]) (by rwa [union_comm]) hcv h

/-- With the pole on the closure of a side of the crosscut, the side is unbounded in the half
plane. -/
theorem not_isBounded_of_pole {c τ z : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.im) {A K : Set ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 \ A)
    (hcl : c ∈ closure (connectedComponentIn (ball (0 : ℂ) 1 \ A) z))
    (hK : ∀ y ∈ K, 0 ≤ y.im → startMob c τ y ∈ A) :
    ¬IsBounded (connectedComponentIn (H \ K) (startInv c τ z)) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have hne : ∀ y ∈ ball (0 : ℂ) 1, y ≠ c := by
    intro y hy h
    have := mem_ball_zero_iff.1 hy
    rw [h, hc] at this
    exact lt_irrefl _ this
  set B := connectedComponentIn (ball (0 : ℂ) 1 \ A) z with hB
  have hBsub : B ⊆ ball (0 : ℂ) 1 \ A := connectedComponentIn_subset _ _
  have hmob : ∀ y ∈ B, startMob c τ (startInv c τ y) = y := fun y hy =>
    startMob_startInv hc0 hτ (hne y (hBsub hy).1)
  have hfH : ∀ y ∈ B, startInv c τ y ∈ H := by
    intro y hy
    have hyc := hne y (hBsub hy).1
    show 0 < (startInv c τ y).im
    rw [startInv_im hc hyc]
    have h1 := mem_ball_zero_iff.1 (hBsub hy).1
    have h2 : normSq y < 1 := by
      rw [normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
    exact div_pos (mul_pos hτ (sub_pos.2 h2)) (normSq_pos.2 (sub_ne_zero.2 hyc))
  have hfc : ContinuousOn (startInv c τ) B :=
    (continuousOn_startInv c τ).mono fun y hy => hne y (hBsub hy).1
  have hsub : startInv c τ '' B ⊆ connectedComponentIn (H \ K) (startInv c τ z) := by
    refine (isPreconnected_connectedComponentIn.image _ hfc).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hfH y hy, fun h => (hBsub hy).2 ?_⟩
    have := hK _ h (le_of_lt (hfH y hy))
    rwa [hmob y hy] at this
  intro hbd
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  set S : Set ℂ := closedBall 0 R ∩ {y | 0 ≤ y.im} with hS
  have hScpt : IsCompact S :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_im)
  have himg : IsClosed (startMob c τ '' S) :=
    (hScpt.image_of_continuousOn ((continuousOn_startMob hτ).mono inter_subset_right)).isClosed
  have hBS : B ⊆ startMob c τ '' S := by
    intro y hy
    refine ⟨startInv c τ y, ⟨hR (hsub (mem_image_of_mem _ hy)), ?_⟩, hmob y hy⟩
    exact le_of_lt (show 0 < (startInv c τ y).im from hfH y hy)
  obtain ⟨y, hy, hyc⟩ := closure_minimal hBS himg hcl
  have hsτ : y - conj τ ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have h1 := congrArg Complex.im h
    rw [conj_im] at h1
    have h2 : 0 ≤ y.im := hy.2
    linarith
  unfold startMob at hyc
  rw [div_eq_iff hsτ] at hyc
  have h3 := mul_left_cancel₀ hc0 hyc
  have h4 := congrArg Complex.im (sub_right_inj.1 h3)
  rw [conj_im] at h4
  linarith

end IGBlueprint.Lib.N27_3
