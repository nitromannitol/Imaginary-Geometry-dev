import IGBlueprint.Lib.N50_2FinJor
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Node 50.2: paths to infinity off a region

`Ray A`: from each point off `A` there is a path to infinity which is off the closure of `A` after its start. True for the image of a disk (`ray_disc`,
by the theorem of Schoenflies) and for the preimage of such a region under `exp` (`ray_exp`). `exp_lift`: a logarithm on a retract of the plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open LQGMetric.JordanMap (IsJordanCurve)

/-- From each point off `A` a path goes to infinity off the closure of `A`. -/
def Ray' (A : Set ℂ) : Prop := ∀ q ∉ A, ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = q ∧ (∀ t > 0, c t ∉ closure A) ∧ Tendsto (fun t => ‖c t‖) atTop atTop

theorem esc_of_ray {A : Set ℂ} (h : Ray' A) : Esc A := by
  intro P hP q hq hne
  obtain ⟨c, h1, h2, h3, h4⟩ := h q hq
  have hc : ∀ t ∈ Ici (0:ℝ), t = 0 ∨ 0 < t := fun t ht => (mem_Ici.1 ht).eq_or_lt.imp Eq.symm id
  refine ⟨c '' Ici 0, isPreconnected_Ici.image _ h1.continuousOn, fun hb => ?_, ⟨0, self_mem_Ici, h2⟩, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hb.exists_norm_le
    obtain ⟨t, ht1, ht2⟩ := ((h4.eventually_gt_atTop M).and (eventually_ge_atTop 0)).exists
    exact absurd (hM _ ⟨t, ht2, rfl⟩) (not_le.2 ht1)
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ hA
    rcases hc t ht with rfl | h
    · exact hq (h2 ▸ hA)
    · exact h3 t h (subset_closure hA)
  · rintro ⟨t, ht, e⟩
    rcases hc t ht with rfl | h
    · exact hne (h2.symm.trans e)
    · exact h3 t h (e ▸ hP)

/-- **A logarithm on a retract of the plane.** -/
theorem exp_lift {S : Set ℂ} {r f : ℂ → ℂ} (hr : Continuous r) (hS : ∀ z, r z ∈ S) (hrS : ∀ z ∈ S, r z = z) (hf : ContinuousOn f S)
    (h0 : ∀ z ∈ S, f z ≠ 0) {a e : ℂ} (ha : a ∈ S) (he : Complex.exp e = f a) :
    ∃ F : ℂ → ℂ, Continuous F ∧ F a = e ∧ ∀ z ∈ S, Complex.exp (F z) = f z := by
  let φ : C(ℂ, ℂ) := ⟨f ∘ r, hf.comp_continuous hr hS⟩
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts φ (a₀ := a) (e₀ := e)
    (by show _ = f (r a); rw [hrS a ha]; exact he) (fun z => h0 _ (hS z))
  exact ⟨F, F.continuous, h1, fun z hz => by
    have := congrFun h2 z
    show (Complex.exp ∘ F) z = _
    rw [this]; show f (r z) = _; rw [hrS z hz]⟩

/-- **The image of a disk.** -/
theorem ray_disc {m : ℂ → ℂ} (hc : ContinuousOn m (closedBall 0 1)) (hi : InjOn m (closedBall 0 1)) (ho : IsOpen (m '' ball 0 1)) :
    Ray' (m '' ball 0 1) := by
  set A := m '' ball 0 1 with hA
  set Γ := m '' sphere 0 1 with hΓd
  have hΓ : IsJordanCurve Γ := ⟨m, hc.mono sphere_subset_closedBall, hi.mono sphere_subset_closedBall, rfl⟩
  obtain ⟨h, hs, hb⟩ := InteractingSLE.WangWu.exists_homeomorph_jordanIn hΓ
  have hAc : IsPreconnected A := (convex_ball (0:ℂ) 1).isPreconnected.image _ (hc.mono ball_subset_closedBall)
  have hcl : closure A = A ∪ Γ := by
    have h1 : A ∪ Γ = m '' closedBall 0 1 := by rw [hA, hΓd, ← image_union, ball_union_sphere]
    rw [h1]
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ((hc z hz).mono ball_subset_closedBall).mem_closure_image ?_
    rwa [closure_ball _ one_ne_zero]
  have hdis : Disjoint A Γ := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have := hi (sphere_subset_closedBall hw) (ball_subset_closedBall hz) e
    rw [this] at hw
    exact absurd (mem_sphere_zero_iff_norm.1 hw) (mem_ball_zero_iff.1 hz).ne
  have hbd : Bornology.IsBounded A := ((isCompact_closedBall _ _).image_of_continuousOn hc).isBounded.subset (image_mono ball_subset_closedBall)
  -- `A` is the inside
  have hin : A = h '' ball 0 1 := by
    have h1 : A ⊆ Γᶜ := subset_compl_iff_disjoint_right.2 hdis
    have hne : A.Nonempty := ⟨m 0, 0, mem_ball_self one_pos, rfl⟩
    have h2 : ∀ S : Set ℂ, IsPreconnected S → S ⊆ Γᶜ → (S ∩ A).Nonempty → S ⊆ A := fun S hS hSΓ hn => by
      refine hS.subset_left_of_subset_union (v := (closure A)ᶜ) ho isClosed_closure.isOpen_compl ?_ ?_ hn
      · exact disjoint_left.2 fun w hw hw' => hw' (subset_closure hw)
      · intro w hw
        by_cases h3 : w ∈ A
        · exact Or.inl h3
        · exact Or.inr fun h4 => by rw [hcl] at h4; exact h4.elim h3 (hSΓ hw)
    rw [hb]
    rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hΓ hAc hdis with h3 | h3
    · obtain ⟨w, hw⟩ := hne
      exact h3.antisymm (h2 _ (InteractingSLE.WangWu.isPreconnected_jordanIn hΓ) (InteractingSLE.WangWu.jordanIn_subset_compl _) ⟨w, h3 hw, hw⟩)
    · exfalso
      obtain ⟨w, hw⟩ := hne
      have h4 := h2 _ (InteractingSLE.WangWu.isPreconnected_jordanOut hΓ) (InteractingSLE.WangWu.jordanOut_subset_compl _) ⟨w, h3 hw, hw⟩
      refine (h3 hw).2 (hbd.subset (Subset.trans ?_ h4))
      intro z hz
      refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
      rw [← connectedComponentIn_eq hz]; exact (h3 hw).2
  have hcl' : closure A = h '' closedBall 0 1 := by rw [hcl, hin, ← hs, ← image_union, ball_union_sphere]
  intro q hq
  obtain ⟨p, rfl⟩ := h.surjective q
  have hp : 1 ≤ ‖p‖ := by
    by_contra hn
    exact hq (hin ▸ ⟨p, mem_ball_zero_iff.2 (not_le.1 hn), rfl⟩)
  refine ⟨fun t => h (((1 + t : ℝ) : ℂ) * p), h.continuous.comp (by fun_prop), by simp, fun t ht hmem => ?_, ?_⟩
  · rw [hcl'] at hmem
    obtain ⟨w, hw, e⟩ := hmem
    rw [h.injective e, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hw
    nlinarith
  · have h1 : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ) * p) atTop (cocompact ℂ) := by
      refine tendsto_norm_atTop_iff_cobounded.1 ?_ |>.mono_right (by rw [Metric.cobounded_eq_cocompact])
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_left atTop 1 tendsto_id)
      rw [norm_mul, Complex.norm_real]
      have h2 : 1 + id t ≤ ‖1 + t‖ := le_abs_self _
      nlinarith [norm_nonneg (1 + t)]
    exact tendsto_norm_cocompact_atTop.comp (h.isClosedEmbedding.tendsto_cocompact.comp h1)

/-- **The preimage under `exp`.** -/
theorem ray_exp {A : Set ℂ} (h : Ray' A) (h0 : (0:ℂ) ∈ A) : Ray' (Complex.exp ⁻¹' A) := by
  intro q hq
  obtain ⟨c, h1, h2, h3, h4⟩ := h _ hq
  have hc0 : ∀ t ≥ 0, c t ≠ 0 := fun t ht e => by
    rcases ht.eq_or_lt with h5 | h5
    · exact hq (by show Complex.exp q ∈ A; rw [← h2, h5, e]; exact h0)
    · exact h3 t h5 (e ▸ subset_closure h0)
  let φ : C(ℝ, ℂ) := ⟨fun t => c |t|, h1.comp continuous_abs⟩
  obtain ⟨F, ⟨f1, f2⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts φ (a₀ := 0) (e₀ := q)
    (by show _ = c |0|; rw [abs_zero, h2]) (fun t => hc0 _ (abs_nonneg t))
  have hF : ∀ t ≥ 0, Complex.exp (F t) = c t := fun t ht => by
    have : Complex.exp (F t) = c |t| := congrFun f2 t
    rw [this, abs_of_nonneg ht]
  refine ⟨F, F.continuous, f1, fun t ht hm => h3 t ht ?_, ?_⟩
  · rw [← hF t ht.le]
    exact map_mem_closure Complex.continuous_exp hm fun x hx => hx
  · refine tendsto_atTop_mono' _ ?_ (Real.tendsto_log_atTop.comp h4)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    show Real.log ‖c t‖ ≤ ‖F t‖
    rw [← hF t ht, Complex.norm_exp, Real.log_exp]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

end IGBlueprint.Lib.N50_2Fin
