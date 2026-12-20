import IGBlueprint.Lib.N30_1CollarDomain
import IGBlueprint.Lib.N30_1CollarSizing

/-! A neighborhood of a boundary point of a circular region is covered by the boundary of
an extended disk collar. The only extra boundary is an interior crosscut. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N30_1LocalCollar

open N30_1Arc (u₀ v₀ isArc_v₀ up_mem)
open N30_1MobiusCollar (collarMap side_collarMap differentiableAt_collarMap injOn_collarMap)
open N30_1CollarSizing (dist_collarMap_le exists_ball_inter_sphere_subset_image_diameter)

private theorem v₀_closed {t : ℝ} (ht : t ∈ Icc 0 1) : v₀ t ∈ closedBall (0 : ℂ) 1 :=
  sphere_subset_closedBall (up_mem (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))

private theorem v₀_upper {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < (v₀ t).im := by
  change 0 < √(1 - (2 * t - 1) ^ 2)
  apply Real.sqrt_pos.2
  have h := mul_pos ht.1 (sub_pos.mpr ht.2)
  nlinarith

private theorem u₀_closed {t : ℝ} (ht : t ∈ Icc 0 1) : u₀ t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, N30_1Arc.u₀, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem frontier_in_local_shape {O T : Set ℂ} {p : ℂ} {ρ : ℝ} (hO : IsOpen O)
    (hT : IsOpen T) (he : O ∩ ball p ρ = T ∩ ball p ρ) :
    frontier O ∩ ball p ρ ⊆ frontier T := by
  rintro x ⟨hx, hxb⟩
  have hB := isOpen_ball.mem_nhds hxb
  have hloc : 𝓝[O] x = 𝓝[T] x := by
    rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hB), he,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hB)]
  rw [hT.frontier_eq]
  refine ⟨?_, fun hxT => (hO.frontier_eq ▸ hx).2 ((he.symm ▸ ⟨hxT, hxb⟩ : x ∈ O ∩ ball p ρ).1)⟩
  rw [mem_closure_iff_nhdsWithin_neBot, ← hloc, ← mem_closure_iff_nhdsWithin_neBot]
  exact frontier_subset_closure hx

/-- In a neighborhood where one side of one circle determines the region, a cut disk covers
part of the region frontier and adds only a crosscut with open part in the region. -/
theorem exists_collar_of_local_shape {O : Set ℂ} {a p : ℂ} {R ρ : ℝ} (hO : IsOpen O)
    (hR : 0 < R) (hρ : 0 < ρ) (hp : p ∈ sphere a R)
    (hshape : O ∩ ball p ρ = ball p ρ ∩ ball a R ∨
      O ∩ ball p ρ = ball p ρ \ closedBall a R) :
    ∃ (K : Set ℂ) (G : SphereMap) (w : ℝ → ℂ) (ε : ℝ),
      K ⊆ O ∧ Extended G disc (pt '' K) ∧ 0 < ε ∧
      frontier O ∩ ball p ε ⊆ frontier K ∧
      frontier K ⊆ frontier O ∪ w '' Icc 0 1 ∧ w '' Icc 0 1 ⊆ frontier K ∧
      ContinuousOn w (Icc 0 1) ∧ InjOn w (Icc 0 1) ∧ MapsTo w (Ioo 0 1) O := by
  have hpR : ‖p - a‖ = R := by simpa [dist_eq_norm] using mem_sphere.mp hp
  have hpne : p ≠ a := sub_ne_zero.mp (norm_pos_iff.mp (hpR.symm ▸ hR))
  let d := min (1 / 2 : ℝ) (ρ / (8 * R))
  have hd : 0 < d := by positivity
  have hd2 : d ≤ 1 / 2 := min_le_left _ _
  have hsmall : ∀ c : ℝ, |c| = d → ∀ z ∈ closedBall (0 : ℂ) 1, collarMap a p c z ∈ ball p ρ := by
    intro c hc z hz
    have hle := dist_collarMap_le (a := a) (p := p) (hc.symm ▸ hd2) hz
    rw [hpR, hc] at hle
    apply mem_ball.mpr
    refine hle.trans_lt ?_
    have hr := (le_div_iff₀ (by positivity : 0 < 8 * R)).mp
      (show d ≤ ρ / (8 * R) from min_le_right _ _)
    nlinarith
  obtain ⟨c, habs, hside, hnear, hnot⟩ : ∃ c : ℝ, |c| = d ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, 0 < z.im → collarMap a p c z ∈ O) ∧
      frontier O ∩ ball p ρ ⊆ sphere a R ∧ Disjoint O (sphere a R ∩ ball p ρ) := by
    rcases hshape with h | h
    · have he : O ∩ ball p ρ = ball a R ∩ ball p ρ := h.trans (inter_comm _ _)
      refine ⟨d, abs_of_pos hd, ?_, ?_, ?_⟩
      · intro z hz him
        have hn := (side_collarMap ((abs_of_pos hd).symm ▸ hd2.trans_lt (by norm_num)) hpne hz).1
        have hzB : collarMap a p d z ∈ ball a R := by
          rw [mem_ball, dist_eq_norm, ← hpR]
          exact hn.mpr (mul_pos hd him)
        exact (he.symm ▸ ⟨hzB, hsmall d (abs_of_pos hd) z hz⟩ : collarMap a p d z ∈ O ∩ ball p ρ).1
      · rw [← frontier_ball a hR.ne']
        exact frontier_in_local_shape hO isOpen_ball he
      · rw [disjoint_left]
        rintro z hz ⟨hzS, hzB⟩
        have hzD : z ∈ ball a R := (he ▸ ⟨hz, hzB⟩ : z ∈ ball a R ∩ ball p ρ).1
        exact (mem_ball.mp hzD).ne (mem_sphere.mp hzS)
    · have he : O ∩ ball p ρ = (closedBall a R)ᶜ ∩ ball p ρ := by
        rw [h, Set.sdiff_eq, inter_comm]
      have hneg : |(-d : ℝ)| = d := by rw [abs_neg, abs_of_pos hd]
      refine ⟨-d, hneg, ?_, ?_, ?_⟩
      · intro z hz him
        have hn := (side_collarMap (hneg.symm ▸ hd2.trans_lt (by norm_num)) hpne hz).2.2
        have hzB : collarMap a p (-d) z ∉ closedBall a R := by
          rw [mem_closedBall, dist_eq_norm, ← hpR, not_le]
          exact hn.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) him)
        exact (he.symm ▸ ⟨hzB, hsmall (-d) hneg z hz⟩ : collarMap a p (-d) z ∈ O ∩ ball p ρ).1
      · have hf := frontier_in_local_shape hO isClosed_closedBall.isOpen_compl he
        rw [frontier_compl] at hf
        exact hf.trans frontier_closedBall_subset_sphere
      · rw [disjoint_left]
        rintro z hz ⟨hzS, hzB⟩
        exact (he ▸ ⟨hz, hzB⟩ : z ∈ (closedBall a R)ᶜ ∩ ball p ρ).1 (sphere_subset_closedBall hzS)
  have hc : |c| < 1 := habs.symm ▸ hd2.trans_lt (by norm_num)
  have hc0 : c ≠ 0 := abs_pos.mp (habs.symm ▸ hd)
  let e := collarMap a p c
  let K := e '' (H ∩ D)
  let w : ℝ → ℂ := e ∘ v₀
  have hK : K ⊆ O := fun _ ⟨z, hz, he⟩ => he ▸ hside z (ball_subset_closedBall hz.2) hz.1
  obtain ⟨hfr, G, hG⟩ := N30_1CollarDomain.exists_extended_collar hc hc0 hpne
  obtain ⟨η, hη, hcover⟩ := exists_ball_inter_sphere_subset_image_diameter hc hc0 hpne
  let ε := min η ρ
  refine ⟨K, G, w, ε, hK, hG, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxb⟩
    have hxS := hnear ⟨hx, ball_subset_ball (min_le_right _ _) hxb⟩
    exact hfr.symm ▸ Or.inl (hcover ⟨ball_subset_ball (min_le_left _ _) hxb, hpR.symm ▸ hxS⟩)
  · intro x hx
    rcases (hfr ▸ hx : x ∈ e '' arc u₀ ∪ e '' arc v₀) with ⟨z, hz, rfl⟩ | hxv
    · left
      have hcl : e z ∈ closure O := closure_mono hK (frontier_subset_closure hx)
      obtain ⟨t, ht, rfl⟩ := hz
      have htD := u₀_closed ht
      have heq : ‖e (u₀ t) - a‖ = R := hpR ▸
        (side_collarMap hc hpne htD).2.1.mpr (by simp [N30_1Arc.u₀])
      have hs : e (u₀ t) ∈ sphere a R := mem_sphere.mpr (by rwa [dist_eq_norm])
      rw [hO.frontier_eq]
      exact ⟨hcl, fun ho => disjoint_left.mp hnot ho ⟨hs, hsmall c habs _ htD⟩⟩
    · obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hxv
      exact Or.inr ⟨t, ht, rfl⟩
  · rintro x ⟨t, ht, rfl⟩
    exact hfr.symm ▸ Or.inr ⟨v₀ t, ⟨t, ht, rfl⟩, rfl⟩
  · have he : ContinuousOn e (closedBall (0 : ℂ) 1) := fun z hz =>
      (differentiableAt_collarMap hc hz).continuousAt.continuousWithinAt
    exact he.comp isArc_v₀.1 (fun _ ht => v₀_closed ht)
  · exact (injOn_collarMap hc hc0 hpne).comp isArc_v₀.2.1 (fun _ ht => v₀_closed ht)
  · exact fun _ ht => hside _ (v₀_closed (Ioo_subset_Icc_self ht)) (v₀_upper ht)

end IGBlueprint.Lib.N30_1LocalCollar
