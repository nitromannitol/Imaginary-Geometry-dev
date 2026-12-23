import IGBlueprint.Lib.N34_4BounceCorner

/-!
# Node 34.4, the corner for two arcs on the preimage of a flat disc

`two_arc_corner_flat`: `two_arc_corner_at` with the round disc replaced by the preimage of a disc under a
homeomorphism of the plane, so that the sides of the wall can be read in the flat picture.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function Bornology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_2P5
open InteractingSLE.WangWu
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

theorem flat_bdd (F : ℂ ≃ₜ ℂ) (r : ℝ) : IsBounded (F ⁻¹' ball 0 r) := by
  refine ((isCompact_closedBall (0 : ℂ) r).image F.symm.continuous).isBounded.subset fun z hz => ?_
  exact ⟨F z, ball_subset_closedBall hz, F.symm_apply_apply z⟩

theorem sub_flat_of_off (F : ℂ ≃ₜ ℂ) {S : Set ℂ} {z : ℂ} {r : ℝ} (hS : IsPreconnected S)
    (hoff : Disjoint S (F ⁻¹' sphere 0 r)) (hz : z ∈ S) (hzr : z ∈ F ⁻¹' ball 0 r) : S ⊆ F ⁻¹' ball 0 r := by
  intro y hy
  refine sub_ball_of_off (hS.image F F.continuous.continuousOn) ?_ (mem_image_of_mem F hz) hzr
    (mem_image_of_mem F hy)
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ h
  exact disjoint_left.1 hoff hx h

theorem two_circle_arcs_flat (F : ℂ ≃ₜ ℂ) {a b : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ∈ F ⁻¹' sphere 0 r)
    (hb : b ∈ F ⁻¹' sphere 0 r) (hab : a ≠ b) :
    ∃ u v : ℝ → ℂ, IsArcFrom u a b ∧ IsArcFrom v a b ∧ arc u ∩ arc v ⊆ {a, b} ∧ arc u ∪ arc v = F ⁻¹' sphere 0 r := by
  obtain ⟨u, v, hu, hv, huv, hs⟩ := two_circle_arcs hr ha hb (F.injective.ne hab)
  have arcs : ∀ t : ℝ → ℂ, IsArcFrom t (F a) (F b) → IsArcFrom (F.symm ∘ t) a b := fun t ht =>
    ⟨F.symm.continuous.comp_continuousOn ht.1, F.symm.injective.comp_injOn ht.2.1,
      by simp [ht.2.2.1], by simp [ht.2.2.2]⟩
  have im : ∀ t : ℝ → ℂ, arc (F.symm ∘ t) = F.symm '' arc t := fun t => by
    unfold arc
    rw [image_comp]
  refine ⟨_, _, arcs u hu, arcs v hv, ?_, ?_⟩
  · rw [im, im, ← image_inter F.symm.injective]
    rintro _ ⟨z, hz, rfl⟩
    rcases huv hz with h | h
    · exact Or.inl (by rw [h, F.symm_apply_apply])
    · exact Or.inr (by rw [mem_singleton_iff.1 h, F.symm_apply_apply]; rfl)
  · rw [im, im, ← image_union, hs]
    rw [F.image_symm]

theorem two_arc_corner_flat (F : ℂ ≃ₜ ℂ) {Q : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ') {α β : ℝ → ℂ}
    (αc : ContinuousOn α (Icc 0 1)) (αi : InjOn α (Icc 0 1)) (α0 : α 0 = Q)
    (αin : ∀ x ∈ Ico (0 : ℝ) 1, α x ∈ (F ⁻¹' ball 0 ρ')) (α1 : α 1 ∈ (F ⁻¹' sphere 0 ρ'))
    (βc : ContinuousOn β (Icc 0 1)) (βi : InjOn β (Icc 0 1)) (β0 : β 0 = Q)
    (βin : ∀ x ∈ Ico (0 : ℝ) 1, β x ∈ (F ⁻¹' ball 0 ρ')) (β1 : β 1 ∈ (F ⁻¹' sphere 0 ρ'))
    (meet : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, α x = β y → x = 0 ∧ y = 0)
    {P : Set ℂ} (Pcl : IsClosed P) (Pconn : IsPreconnected P) (αP : α '' Icc 0 1 ⊆ P) (βP : β '' Icc 0 1 ⊆ P)
    {u₀ : ℂ} (u₀mem : u₀ ∈ (F ⁻¹' ball 0 ρ') \ (α '' Icc 0 1 ∪ β '' Icc 0 1)) {E : Set ℂ}
    (hE : E = connectedComponentIn ((F ⁻¹' ball 0 ρ') \ (α '' Icc 0 1 ∪ β '' Icc 0 1)) u₀)
    {D : Set ℂ} (Dopen : IsOpen D) (Dc : IsPreconnected Dᶜ) (Dsub : D ⊆ (F ⁻¹' ball 0 ρ'))
    {N : Set ℂ} (hfree : Disjoint N (P ∩ E)) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε < 1)
    (hsm : ∀ x ∈ Icc (0 : ℝ) ε, α x ∈ interior N ∩ D ∧ β x ∈ interior N ∩ D)
    {p : ℝ → ℂ} {τ b : ℝ} (lt : τ < b) (pc : ContinuousOn p (Icc τ b)) (p0 : p τ = Q)
    (pm : ∀ v ∈ Ioc τ b, (p v ∈ E ∧ p v ∉ P) ∨ p v ∈ α '' Icc 0 1 ∪ β '' Icc 0 1)
    (hsmall : ∀ v ∈ Icc τ b, p v ∈ (interior N ∩ D) ∩ ((α '' Icc ε 1)ᶜ ∩ (β '' Icc ε 1)ᶜ)) :
    ∃ (Γ : Set ℂ) (j : ℝ → ℂ), Corner D (P ∪ Γ) Γ E j p τ b ∧ D \ (P ∪ Γ) = D \ P ∧ j 0 = Q ∧
      (∀ r ≤ 0, j r = α (-r * ε)) ∧ ∀ r, 0 < r → j r = β (r * ε) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hab : α 1 ≠ β 1 := fun h => one_ne_zero (meet 1 h11 1 h11 h).1
  -- the crosscut
  set w : ℝ → ℂ := fun x => if x ≤ 1 / 2 then α (1 - 2 * x) else β (2 * x - 1) with hw
  have wl : ∀ x : ℝ, x ≤ 1 / 2 → w x = α (1 - 2 * x) := fun x hx => ite_eq_left hx
  have wr : ∀ x : ℝ, 1 / 2 < x → w x = β (2 * x - 1) := fun x hx => ite_eq_right hx.not_ge
  have wcont : ContinuousOn w (Icc 0 1) := by
    have h1 : ContinuousOn w (Icc 0 (1 / 2)) := by
      refine (αc.comp (by fun_prop : Continuous fun x : ℝ => 1 - 2 * x).continuousOn fun x hx => ?_).congr
        fun x hx => wl x hx.2
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 : ContinuousOn w (Icc (1 / 2) 1) := by
      refine (βc.comp (by fun_prop : Continuous fun x : ℝ => 2 * x - 1).continuousOn fun x hx => ?_).congr
        fun x hx => ?_
      · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rcases hx.1.lt_or_eq with h | h
        · exact wr x h
        · rw [wl x h.ge, ← h]
          norm_num [α0, β0]
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have wim : arc w = α '' Icc 0 1 ∪ β '' Icc 0 1 := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro z ⟨x, hx, rfl⟩
      rcases le_or_gt x (1 / 2) with h | h
      · rw [wl x h]
        exact Or.inl (mem_image_of_mem α ⟨by linarith, by linarith [hx.1]⟩)
      · rw [wr x h]
        exact Or.inr (mem_image_of_mem β ⟨by linarith, by linarith [hx.2]⟩)
    · rintro z ⟨x, hx, rfl⟩
      refine ⟨(1 - x) / 2, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      rw [wl _ (by linarith [hx.1])]
      congr 1
      ring
    · rintro z ⟨x, hx, rfl⟩
      rcases hx.1.lt_or_eq with h | h
      · refine ⟨(1 + x) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
        rw [wr _ (by linarith)]
        congr 1
        ring
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [wl _ le_rfl, ← h]
        norm_num [α0, β0]
  have winj : InjOn w (Icc 0 1) := by
    intro x hx y hy h
    have left : ∀ z ∈ Icc (0 : ℝ) 1, z ≤ 1 / 2 → 1 - 2 * z ∈ Icc (0 : ℝ) 1 := fun z hz h =>
      ⟨by linarith, by linarith [hz.1]⟩
    have right : ∀ z ∈ Icc (0 : ℝ) 1, 1 / 2 < z → 2 * z - 1 ∈ Icc (0 : ℝ) 1 := fun z hz h =>
      ⟨by linarith, by linarith [hz.2]⟩
    rcases le_or_gt x (1 / 2) with h1 | h1 <;> rcases le_or_gt y (1 / 2) with h2 | h2
    · rw [wl x h1, wl y h2] at h
      have := αi (left x hx h1) (left y hy h2) h
      linarith
    · rw [wl x h1, wr y h2] at h
      have := (meet _ (left x hx h1) _ (right y hy h2) h).2
      linarith
    · rw [wr x h1, wl y h2] at h
      have := (meet _ (left y hy h2) _ (right x hx h1) h.symm).2
      linarith
    · rw [wr x h1, wr y h2] at h
      have := βi (right x hx h1) (right y hy h2) h
      linarith
  have wfrom : IsArcFrom w (α 1) (β 1) := by
    refine ⟨wcont, winj, ?_, ?_⟩
    · rw [wl 0 (by norm_num)]
      norm_num
    · rw [wr 1 (by norm_num)]
      norm_num
  have wint : arcInt w ⊆ (F ⁻¹' ball 0 ρ') := by
    rintro z ⟨x, hx, rfl⟩
    rcases le_or_gt x (1 / 2) with h | h
    · rw [wl x h]
      exact αin _ ⟨by linarith, by linarith [hx.1]⟩
    · rw [wr x h]
      exact βin _ ⟨by linarith, by linarith [hx.2]⟩
  -- the circle
  obtain ⟨u, v, hu, hv, huv, hsph⟩ := two_circle_arcs_flat F hρ' α1 β1 hab
  have hends : ∀ t : ℝ → ℂ, arc t ⊆ (F ⁻¹' sphere 0 ρ') → arc t ∩ arc w ⊆ {α 1, β 1} := by
    rintro t ht z ⟨hz, x, hx, rfl⟩
    have hs := ht hz
    rcases hx.1.lt_or_eq with h0 | h0
    · rcases hx.2.lt_or_eq with h1 | h1
      · have := wint ⟨x, ⟨h0, h1⟩, rfl⟩
        exact absurd (mem_sphere.1 hs) (mem_ball.1 this).ne
      · rw [h1, wfrom.2.2.2]
        exact Or.inr rfl
    · rw [← h0, wfrom.2.2.1]
      exact Or.inl rfl
  have usph : arc u ⊆ (F ⁻¹' sphere 0 ρ') := hsph ▸ subset_union_left
  have vsph : arc v ⊆ (F ⁻¹' sphere 0 ρ') := hsph ▸ subset_union_right
  have ballin : ∀ z ∈ (F ⁻¹' ball 0 ρ'), z ∈ jordanIn ((F ⁻¹' sphere 0 ρ')) := by
    intro z hz
    have hzs : z ∉ (F ⁻¹' sphere 0 ρ') := fun h => (mem_ball.1 hz).ne (mem_sphere.1 h)
    refine ⟨hzs, (flat_bdd F ρ').subset (sub_flat_of_off F isPreconnected_connectedComponentIn ?_
      (mem_connectedComponentIn hzs) hz)⟩
    exact disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy
  have hin : arcInt w ⊆ jordanIn (arc u ∪ arc v) := hsph.symm ▸ fun z hz => ballin z (wint hz)
  obtain ⟨hdec, hd1, hd2, -⟩ := theta_curve hu hv wfrom huv (hends u usph) (hends v vsph) hin
  -- the side
  have key : ∀ t : ℝ → ℂ, IsArcFrom t (α 1) (β 1) → arc t ⊆ (F ⁻¹' sphere 0 ρ') → u₀ ∈ jordanIn (arc t ∪ arc w) →
      jordanIn (arc t ∪ arc w) ⊆ (arc u ∪ arc v ∪ arc w)ᶜ → jordanIn (arc t ∪ arc w) = E := by
    intro t ht tsph hu₀ hsub
    have hJ := isJordanCurve_arc_union ht wfrom (hends t tsph)
    have hball : jordanIn (arc t ∪ arc w) ⊆ (F ⁻¹' ball 0 ρ') := by
      refine sub_flat_of_off F (isPreconnected_jordanIn hJ) (disjoint_left.2 fun y hy hys => ?_) hu₀ u₀mem.1
      exact hsub hy (Or.inl (hsph.symm ▸ hys))
    rw [hE]
    refine Subset.antisymm ((isPreconnected_jordanIn hJ).subset_connectedComponentIn hu₀ fun y hy => ?_) ?_
    · exact ⟨hball hy, fun h => hsub hy (Or.inr (wim.symm ▸ h))⟩
    · rw [← connectedComponentIn_eq_jordanIn hJ hu₀]
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn u₀mem) fun y hy => ?_
      have h1 := connectedComponentIn_subset _ _ hy
      rintro (h | h)
      · exact (mem_ball.1 h1.1).ne (mem_sphere.1 (tsph h))
      · exact h1.2 (wim ▸ h)
  have pick : ∃ t : ℝ → ℂ, IsArcFrom t (α 1) (β 1) ∧ arc t ⊆ (F ⁻¹' sphere 0 ρ') ∧ E = jordanIn (arc t ∪ arc w) := by
    have hu₀ : u₀ ∈ (arc u ∪ arc v ∪ arc w)ᶜ := by
      rw [hsph, wim]
      rintro (h | h)
      · exact (mem_ball.1 u₀mem.1).ne (mem_sphere.1 h)
      · exact u₀mem.2 h
    rw [hdec] at hu₀
    rcases hu₀ with (h | h) | h
    · rw [hsph] at h
      exact absurd (ballin u₀ u₀mem.1).2 h.2
    · refine ⟨u, hu, usph, (key u hu usph h ?_).symm⟩
      rw [hdec]
      exact subset_union_right.trans subset_union_left
    · refine ⟨v, hv, vsph, (key v hv vsph h ?_).symm⟩
      rw [hdec]
      exact subset_union_right
  obtain ⟨t, ht, tsph, hEt⟩ := pick
  set Γ := arc t ∪ arc w with hΓ
  have hJ : IsJordanCurve Γ := isJordanCurve_arc_union ht wfrom (hends t tsph)
  -- the arc through the corner
  set j : ℝ → ℂ := fun r => if r ≤ 0 then α (-r * ε) else β (r * ε) with hj
  have jl : ∀ r : ℝ, r ≤ 0 → j r = α (-r * ε) := fun r hr => ite_eq_left hr
  have jr : ∀ r : ℝ, 0 < r → j r = β (r * ε) := fun r hr => ite_eq_right hr.not_ge
  have pl : ∀ r ∈ Icc (-1 : ℝ) 0, -r * ε ∈ Icc (0 : ℝ) ε := fun r hr =>
    ⟨mul_nonneg (by linarith [hr.2]) ε0.le, mul_le_of_le_one_left ε0.le (by linarith [hr.1])⟩
  have pr : ∀ r ∈ Icc (0 : ℝ) 1, r * ε ∈ Icc (0 : ℝ) ε := fun r hr =>
    ⟨mul_nonneg hr.1 ε0.le, mul_le_of_le_one_left ε0.le hr.2⟩
  have eI : Icc (0 : ℝ) ε ⊆ Icc 0 1 := Icc_subset_Icc_right ε1.le
  have j0 : j 0 = Q := by rw [jl 0 le_rfl]; simpa using α0
  have jα : ∀ r ∈ Icc (-1 : ℝ) 0, j r ∈ α '' Icc 0 1 := fun r hr => by
    rw [jl r hr.2]
    exact mem_image_of_mem α (eI (pl r hr))
  have jβ : ∀ r ∈ Icc (0 : ℝ) 1, j r ∈ β '' Icc 0 1 := fun r hr => by
    rcases hr.1.lt_or_eq with h | h
    · rw [jr r h]
      exact mem_image_of_mem β (eI (pr r hr))
    · rw [← h, j0]
      exact ⟨0, h01, β0⟩
  have jS : ∀ r ∈ Icc (-1 : ℝ) 1, j r ∈ arc w := fun r hr => by
    rw [wim]
    rcases le_or_gt r 0 with h | h
    · exact Or.inl (jα r ⟨hr.1, h⟩)
    · exact Or.inr (jβ r ⟨h.le, hr.2⟩)
  have jin : ∀ r ∈ Icc (-1 : ℝ) 1, j r ∈ interior N ∩ D := fun r hr => by
    rcases le_or_gt r 0 with h | h
    · rw [jl r h]
      exact (hsm _ (pl r ⟨hr.1, h⟩)).1
    · rw [jr r h]
      exact (hsm _ (pr r ⟨h.le, hr.2⟩)).2
  have jc : ContinuousOn j (Icc (-1) 1) := by
    have h1 : ContinuousOn j (Icc (-1) 0) := by
      refine (αc.comp (by fun_prop : Continuous fun r : ℝ => -r * ε).continuousOn fun r hr => ?_).congr
        fun r hr => jl r hr.2
      exact eI (pl r hr)
    have h2 : ContinuousOn j (Icc 0 1) := by
      refine (βc.comp (by fun_prop : Continuous fun r : ℝ => r * ε).continuousOn fun r hr => ?_).congr
        fun r hr => ?_
      · exact eI (pr r hr)
      · rcases hr.1.lt_or_eq with h | h
        · exact jr r h
        · rw [← h, j0]
          simp [β0]
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have ji : InjOn j (Icc (-1) 1) := by
    intro x hx y hy h
    have mix : ∀ r ∈ Icc (-1 : ℝ) 0, ∀ s ∈ Icc (0 : ℝ) 1, 0 < s → j r ≠ j s := by
      intro r hr s hs s0 e
      rw [jl r hr.2, jr s s0] at e
      have h1 := (meet _ (eI (pl r hr)) _ (eI (pr s hs)) e).2
      exact (mul_pos s0 ε0).ne' h1
    rcases le_or_gt x 0 with h1 | h1 <;> rcases le_or_gt y 0 with h2 | h2
    · rw [jl x h1, jl y h2] at h
      have := αi (eI (pl x ⟨hx.1, h1⟩)) (eI (pl y ⟨hy.1, h2⟩)) h
      have := mul_right_cancel₀ ε0.ne' this
      linarith
    · exact absurd h (mix x ⟨hx.1, h1⟩ y ⟨h2.le, hy.2⟩ h2)
    · exact absurd h.symm (mix y ⟨hy.1, h2⟩ x ⟨h1.le, hx.2⟩ h1)
    · rw [jr x h1, jr y h2] at h
      have := βi (eI (pr x ⟨h1.le, hx.2⟩)) (eI (pr y ⟨h2.le, hy.2⟩)) h
      exact mul_right_cancel₀ ε0.ne' this
  have αj : ∀ x ∈ Ico (0 : ℝ) ε, α x ∈ j '' Ioo (-1) 1 := by
    intro x hx
    have h1 : x / ε < 1 := (div_lt_one ε0).2 hx.2
    have h2 : 0 ≤ x / ε := div_nonneg hx.1 ε0.le
    refine ⟨-(x / ε), ⟨by linarith, by linarith⟩, ?_⟩
    rw [jl _ (by linarith), neg_neg, div_mul_cancel₀ _ ε0.ne']
  have βj : ∀ x ∈ Ico (0 : ℝ) ε, β x ∈ j '' Ioo (-1) 1 := by
    intro x hx
    rcases hx.1.lt_or_eq with h | h
    · have h1 : x / ε < 1 := (div_lt_one ε0).2 hx.2
      have h2 : 0 < x / ε := div_pos h ε0
      refine ⟨x / ε, ⟨by linarith, h1⟩, ?_⟩
      rw [jr _ h2, div_mul_cancel₀ _ ε0.ne']
    · refine ⟨0, by norm_num, ?_⟩
      rw [j0, ← h, β0]
  -- a neighbourhood which sees only the first pieces of the arcs
  have far : ∀ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) → InjOn γ (Icc 0 1) → γ 0 = Q →
      IsClosed (γ '' Icc ε 1) ∧ Q ∉ γ '' Icc ε 1 := by
    intro γ γc γi γ0
    refine ⟨(isCompact_Icc.image_of_continuousOn
      (γc.mono (Icc_subset_Icc_left ε0.le))).isClosed, ?_⟩
    rintro ⟨x, hx, e⟩
    have := γi ⟨ε0.le.trans hx.1, hx.2⟩ h01 (e.trans γ0.symm)
    linarith [hx.1]
  have hΓS : Γ ∩ D ⊆ α '' Icc 0 1 ∪ β '' Icc 0 1 := by
    rintro z ⟨h | h, hz⟩
    · have h1 := mem_sphere.1 (tsph h)
      have h2 := mem_ball.1 (Dsub hz)
      linarith
    · exact wim ▸ h
  have hcut : D \ (P ∪ Γ) = D \ P := by
    refine Subset.antisymm (sdiff_subset_sdiff_right subset_union_left) fun z hz => ⟨hz.1, ?_⟩
    rintro (h | h)
    · exact hz.2 h
    · exact hz.2 (union_subset αP βP (hΓS ⟨h, hz.1⟩))
  have QΓ : Q ∈ Γ := j0 ▸ Or.inr (jS 0 (by norm_num))
  have QP : Q ∈ P := αP ⟨0, h01, α0⟩
  have hEΓ : Disjoint E Γ := hEt ▸ disjoint_left.2 fun z hz => hz.1
  have rest : Γ \ j '' Ioo (-1) 1 = arc t ∪ (α '' Icc ε 1 ∪ β '' Icc ε 1) := by
    have jball : j '' Ioo (-1) 1 ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      exact (jin r (Ioo_subset_Icc_self hr)).2
    have αout : ∀ x ∈ Icc ε 1, α x ∉ j '' Ioo (-1) 1 := by
      rintro x hx ⟨r, hr, e⟩
      have xI : x ∈ Icc (0 : ℝ) 1 := ⟨ε0.le.trans hx.1, hx.2⟩
      rcases le_or_gt r 0 with h | h
      · have pr' := pl r ⟨hr.1.le, h⟩
        rw [jl r h] at e
        have := αi (eI pr') xI e
        have h2 : -r * ε < 1 * ε := mul_lt_mul_of_pos_right (by linarith [hr.1]) ε0
        linarith [hx.1]
      · rw [jr r h] at e
        have := (meet x xI _ (eI (pr r ⟨h.le, hr.2.le⟩)) e.symm).1
        linarith [hx.1]
    have βout : ∀ x ∈ Icc ε 1, β x ∉ j '' Ioo (-1) 1 := by
      rintro x hx ⟨r, hr, e⟩
      have xI : x ∈ Icc (0 : ℝ) 1 := ⟨ε0.le.trans hx.1, hx.2⟩
      rcases le_or_gt r 0 with h | h
      · rw [jl r h] at e
        have := (meet _ (eI (pl r ⟨hr.1.le, h⟩)) x xI e).2
        linarith [hx.1]
      · rw [jr r h] at e
        have := βi (eI (pr r ⟨h.le, hr.2.le⟩)) xI e
        have h2 : r * ε < 1 * ε := mul_lt_mul_of_pos_right hr.2 ε0
        linarith [hx.1]
    refine Subset.antisymm ?_ (union_subset (fun z hz => ?_) (union_subset ?_ ?_))
    · rintro z ⟨h | h, hn⟩
      · exact Or.inl h
      rw [wim] at h
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rcases lt_or_ge x ε with h | h
        · exact absurd (αj x ⟨hx.1, h⟩) hn
        · exact Or.inr (Or.inl ⟨x, ⟨h, hx.2⟩, rfl⟩)
      · rcases lt_or_ge x ε with h | h
        · exact absurd (βj x ⟨hx.1, h⟩) hn
        · exact Or.inr (Or.inr ⟨x, ⟨h, hx.2⟩, rfl⟩)
    · refine ⟨Or.inl hz, fun h => ?_⟩
      have h1 := mem_sphere.1 (tsph hz)
      have h2 := mem_ball.1 (Dsub (jball h))
      linarith
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨Or.inr (wim.symm ▸ Or.inl (mem_image_of_mem α ⟨ε0.le.trans hx.1, hx.2⟩)), αout x hx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨Or.inr (wim.symm ▸ Or.inr (mem_image_of_mem β ⟨ε0.le.trans hx.1, hx.2⟩)), βout x hx⟩
  refine ⟨Γ, j, ?_, hcut, j0, jl, jr⟩
  exact
    { Dopen := Dopen
      Dc := Dc
      Dbdd := (flat_bdd F ρ').subset Dsub
      Wcl := Pcl.union ((isCompact_Icc.image_of_continuousOn ht.1).isClosed.union
        (isCompact_Icc.image_of_continuousOn wcont).isClosed)
      Wconn := Pconn.union Q QP QΓ (IsPreconnected.union (α 1)
        ⟨0, h01, ht.2.2.1⟩ ⟨0, h01, wfrom.2.2.1⟩
        (isPreconnected_Icc.image t ht.1) (isPreconnected_Icc.image w wcont))
      Wout := fun h => by
        have h1 := mem_ball.1 (Dsub (h (Or.inr (Or.inr (wfrom.2.2.1 ▸ mem_image_of_mem w h01)))))
        rw [mem_sphere.1 α1] at h1
        linarith
      jor := hJ
      side := Or.inl hEt
      sub := subset_union_right
      jc := jc
      ji := ji
      jΓ := fun r hr => Or.inr (jS r hr)
      rest := rest ▸ (isCompact_Icc.image_of_continuousOn ht.1).isClosed.union
        ((far α αc αi α0).1.union (far β βc βi β0).1)
      jD := fun r hr => (jin r (Ioo_subset_Icc_self hr)).2
      free := fun r hr h => by
        have h1 : interior N ∩ (P ∪ Γ) ∩ E = ∅ := by
          refine eq_empty_of_forall_notMem fun z hz => ?_
          rcases hz.1.2 with h2 | h2
          · exact disjoint_left.1 hfree (interior_subset hz.1.1) ⟨h2, hz.2⟩
          · exact disjoint_left.1 hEΓ hz.2 h2
        obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 h (interior N) isOpen_interior
          (jin r (Ioo_subset_Icc_self hr)).1
        exact eq_empty_iff_forall_notMem.1 h1 z ⟨⟨hz, hz'.1⟩, hz'.2⟩
      lt := lt
      pc := pc
      p0 := p0.trans j0.symm
      pm := fun v hv => by
        have h1 := hsmall v ⟨hv.1.le, hv.2⟩
        refine ⟨h1.1.2, ?_⟩
        rcases pm v hv with ⟨h2, h3⟩ | h2
        · refine Or.inl ⟨h2, ?_⟩
          rintro (h | h)
          · exact h3 h
          · exact disjoint_left.1 hEΓ h2 h
        · refine Or.inr ?_
          rcases h2 with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
          · rcases lt_or_ge x ε with h | h
            · exact e ▸ αj x ⟨hx.1, h⟩
            · exact absurd ⟨x, ⟨h, hx.2⟩, e⟩ h1.2.1
          · rcases lt_or_ge x ε with h | h
            · exact e ▸ βj x ⟨hx.1, h⟩
            · exact absurd ⟨x, ⟨h, hx.2⟩, e⟩ h1.2.2 }

end IGBlueprint.Lib.N34_4
