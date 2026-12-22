import IGBlueprint.Lib.N30_1FinKoebeResidue
import QuantumZipper.Proofs.Complex.BasicsMontel
import QuantumZipper.Proofs.Complex.BasicsHurwitz

/-!
# Tools for the limit of the Koebe iteration

Limits of circle integrals, a derivative bound on a circle, the identity theorem on a connected open
set, the maximum principle on a filled ring, and connectedness of the complement of finitely many
disjoint closed discs (radius `0` is allowed).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

/-- Dominated convergence for circle integrals. -/
theorem lim_circle {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {s C : ℝ} (hs : 0 ≤ s)
    (hc : ∀ᶠ k in atTop, ContinuousOn (f k) (sphere 0 s))
    (hb : ∀ᶠ k in atTop, ∀ ζ ∈ sphere (0 : ℂ) s, ‖f k ζ‖ ≤ C)
    (hl : ∀ ζ ∈ sphere (0 : ℂ) s, Tendsto (fun k => f k ζ) atTop (𝓝 (g ζ))) :
    Tendsto (fun k => ∮ ζ in C(0, s), f k ζ) atTop (𝓝 (∮ ζ in C(0, s), g ζ)) := by
  have hm : ∀ θ, circleMap 0 s θ ∈ sphere (0 : ℂ) s := fun θ => circleMap_mem_sphere _ hs θ
  have cd : Continuous fun θ => deriv (circleMap 0 s) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap _ _).mul continuous_const
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => s * C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hc] with k hk
    exact (cd.smul (hk.comp_continuous (continuous_circleMap _ _) hm)).aestronglyMeasurable
  · filter_upwards [hb] with k hk
    refine Eventually.of_forall fun θ _ => ?_
    rw [norm_smul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hk _ (hm θ)) hs
  · exact Eventually.of_forall fun θ _ => (hl _ (hm θ)).const_smul _

/-- A bound for the derivative on a circle in the ring, uniform over all bounded maps. -/
theorem lim_deriv_bound {q s R : ℝ} (h1 : 1 < s) (h2 : s < q) : ∃ M : ℝ, ∀ a : ℂ → ℂ,
    DifferentiableOn ℂ a (Ann 1 q) → (∀ ζ ∈ Ann 1 q, ‖a ζ‖ ≤ R) →
      ∀ ζ ∈ sphere (0 : ℂ) s, ‖deriv a ζ‖ ≤ M := by
  obtain ⟨d, hd, hd1, hd2⟩ : ∃ d > 0, 1 < s - d ∧ s + d < q := by
    refine ⟨min (s - 1) (q - s) / 2, half_pos (lt_min (by linarith) (by linarith)), ?_, ?_⟩
    · linarith [min_le_left (s - 1) (q - s)]
    · linarith [min_le_right (s - 1) (q - s)]
  refine ⟨R / d, fun a ha hR ζ hζ => ?_⟩
  rw [mem_sphere_zero_iff_norm] at hζ
  have hsub : closedBall ζ d ⊆ Ann 1 q := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h3 := norm_sub_norm_le ζ w
    have h4 := norm_sub_norm_le w ζ
    rw [norm_sub_rev] at h3
    exact ⟨by linarith, by linarith⟩
  refine norm_deriv_le_of_forall_mem_sphere_norm_le hd ?_ fun w hw =>
    hR w (hsub (sphere_subset_closedBall hw))
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball ζ hd.ne']
  exact ha.mono hsub

/-- The identity theorem: two holomorphic maps which agree on a nonempty open part agree. -/
theorem lim_ident {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D) {z : ℂ} (hz : z ∈ D)
    (h : f =ᶠ[𝓝 z] g) : EqOn f g D :=
  AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hf.analyticOnNhd hD) (hg.analyticOnNhd hD)
    hc hz h

/-- **Maximum principle on a filled ring.** -/
theorem Ring.max_le {K : Set ℂ} {q s C : ℝ} {a f : ℂ → ℂ} (hR : Ring K q a) (h1 : 1 < s) (h2 : s < q)
    (hf : DifferentiableOn ℂ f (K ∪ a '' Ann 1 q)) (hC : ∀ ζ ∈ sphere (0 : ℂ) s, ‖f (a ζ)‖ ≤ C) :
    ∀ z ∈ K, ‖f z‖ ≤ C := by
  intro z hz
  set O := K ∪ a '' Ann 1 s with hO
  set E := K ∪ a '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s} with hE
  have hOo : IsOpen O := hR.opn s h1 h2.le
  have hEc : IsCompact E := hR.cpt s h1 h2
  have hOE : O ⊆ E := union_subset_union_right _ (image_mono fun ζ hζ => ⟨hζ.1, hζ.2.le⟩)
  have hcl : closure O ⊆ E := closure_minimal hOE hEc.isClosed
  have hEq : E ⊆ K ∪ a '' Ann 1 q :=
    union_subset_union_right _ (image_mono fun ζ hζ => ⟨hζ.1, hζ.2.trans_lt h2⟩)
  refine norm_le_of_forall_mem_frontier_norm_le (hEc.isBounded.subset hOE)
    (DifferentiableOn.diffContOnCl (hf.mono (hcl.trans hEq))) (fun w hw => ?_)
    (subset_closure (Or.inl hz))
  rw [hOo.frontier_eq] at hw
  rcases hcl hw.1 with h | ⟨ζ, hζ, rfl⟩
  · exact absurd (Or.inl h) hw.2
  · refine hC ζ (mem_sphere_zero_iff_norm.2 (le_antisymm hζ.2 ?_))
    by_contra hlt
    exact hw.2 (Or.inr ⟨ζ, ⟨hζ.1, not_le.1 hlt⟩, rfl⟩)

theorem lim_ann_conn (z : ℂ) {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {w : ℂ | a < ‖w - z‖ ∧ ‖w - z‖ < b} := by
  have e : {w : ℂ | a < ‖w - z‖ ∧ ‖w - z‖ < b} =
      (fun p : ℝ × ℝ => z + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo a b ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(‖w - z‖, Complex.arg (w - z)), ⟨⟨h1, h2⟩, mem_univ _⟩, ?_⟩
      simp only [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨t, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have ht : 0 < t := ha.trans_lt h1
      have hn : ‖z + (t : ℂ) * Complex.exp (θ * Complex.I) - z‖ = t := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht]
      exact ⟨hn.symm ▸ h1, hn.symm ▸ h2⟩
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      z + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)).continuousOn

/-- Removing one closed disc from a connected open set does not disconnect it. -/
theorem lim_remove {A : Set ℂ} (hA : IsPreconnected A) (hAo : IsOpen A) {z : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hsub : closedBall z r ⊆ A) : IsPreconnected (A \ closedBall z r) := by
  obtain ⟨e, he, hth⟩ := (isCompact_closedBall z r).exists_thickening_subset_open hAo hsub
  have hB : ball z (r + e) ⊆ A := by
    refine subset_trans ?_ hth
    rw [thickening_closedBall he hr, add_comm]
  have hann : {w : ℂ | r < ‖w - z‖ ∧ ‖w - z‖ < r + e} ⊆ A \ closedBall z r := fun w hw =>
    ⟨hB (by rw [mem_ball, dist_eq_norm]; exact hw.2), by
      rw [mem_closedBall, dist_eq_norm]; exact not_le.2 hw.1⟩
  have key : ∀ U V : Set ℂ, IsOpen U → IsOpen V → A \ closedBall z r ⊆ U ∪ V →
      Disjoint U V → {w : ℂ | r < ‖w - z‖ ∧ ‖w - z‖ < r + e} ⊆ U →
      A \ closedBall z r ⊆ U ∨ A \ closedBall z r ⊆ V := by
    intro U V hU hV hc hd hU'
    -- the set `A ∩ V` off the disc is open and closed in `A`
    have h1 : IsOpen (V \ closedBall z r) := hV.sdiff isClosed_closedBall
    have h2 : IsOpen (U ∪ ball z (r + e)) := hU.union isOpen_ball
    have hcov : A ⊆ (U ∪ ball z (r + e)) ∪ (V \ closedBall z r) := by
      intro w hw
      by_cases hwb : w ∈ closedBall z r
      · exact Or.inl (Or.inr (closedBall_subset_ball (by linarith) hwb))
      · rcases hc ⟨hw, hwb⟩ with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨h, hwb⟩
    have hdis : Disjoint (U ∪ ball z (r + e)) (V \ closedBall z r) := by
      rw [disjoint_left]
      rintro w (hw | hw) ⟨hw2, hw3⟩
      · exact disjoint_left.1 hd hw hw2
      · refine disjoint_left.1 hd (hU' ⟨?_, ?_⟩) hw2
        · rw [mem_closedBall, dist_eq_norm] at hw3; exact not_le.1 hw3
        · rw [mem_ball, dist_eq_norm] at hw; exact hw
    rcases isPreconnected_iff_subset_of_disjoint.1 hA _ _ h2 h1 hcov
      (by rw [hdis.inter_eq, inter_empty]) with h | h
    · left
      rintro w ⟨hw, hwb⟩
      rcases h hw with h' | h'
      · exact h'
      · rw [mem_ball, dist_eq_norm] at h'
        rw [mem_closedBall, dist_eq_norm] at hwb
        exact hU' ⟨not_le.1 hwb, h'⟩
    · right
      intro w hw
      exact (h hw.1).1
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hc hd
  -- cut `U` and `V` down to the open set `A \ closedBall z r`
  have ho : IsOpen (A \ closedBall z r) := hAo.sdiff isClosed_closedBall
  have hd' : Disjoint (U ∩ (A \ closedBall z r)) (V ∩ (A \ closedBall z r)) := by
    rw [disjoint_left]
    rintro w ⟨h1, h2⟩ ⟨h3, -⟩
    have : w ∈ A \ closedBall z r ∩ (U ∩ V) := ⟨h2, h1, h3⟩
    rw [hd] at this
    exact this
  have hc' : A \ closedBall z r ⊆ U ∩ (A \ closedBall z r) ∪ V ∩ (A \ closedBall z r) :=
    fun w hw => (hc hw).imp (fun h => ⟨h, hw⟩) fun h => ⟨h, hw⟩
  have hann' := isPreconnected_iff_subset_of_disjoint.1 (lim_ann_conn z (b := r + e) hr) U V hU hV
    (hann.trans hc) (by
      rw [eq_empty_iff_forall_notMem]
      rintro w ⟨h1, h2⟩
      have : w ∈ A \ closedBall z r ∩ (U ∩ V) := ⟨hann h1, h2⟩
      rw [hd] at this
      exact this)
  rcases hann' with h | h
  · exact (key _ _ (hU.inter ho) (hV.inter ho) hc' hd' fun w hw => ⟨h hw, hann hw⟩).imp
      (fun h => h.trans inter_subset_left) fun h => h.trans inter_subset_left
  · exact (key _ _ (hV.inter ho) (hU.inter ho) (hc'.trans (union_comm _ _).subset) hd'.symm
      fun w hw => ⟨h hw, hann hw⟩).symm.imp
      (fun h => h.trans inter_subset_left) fun h => h.trans inter_subset_left

/-- **The complement of finitely many disjoint closed discs is connected.** -/
theorem lim_discs_conn {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hd : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) :
    IsPreconnected (dom fun j => closedBall (c j) (r j)) := by
  classical
  have key : ∀ S : Finset (Fin n), IsPreconnected (⋃ j ∈ S, closedBall (c j) (r j))ᶜ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using isPreconnected_univ
    | insert j S hj ih =>
      have e : (⋃ l ∈ insert j S, closedBall (c l) (r l))ᶜ =
          (⋃ l ∈ S, closedBall (c l) (r l))ᶜ \ closedBall (c j) (r j) := by
        rw [Finset.set_biUnion_insert, compl_union, inter_comm, sdiff_eq]
      rw [e]
      refine lim_remove ih (S.finite_toSet.isClosed_biUnion fun l _ =>
        isClosed_closedBall).isOpen_compl (hr j) fun w hw hw' => ?_
      simp only [mem_iUnion] at hw'
      obtain ⟨l, hl, hwl⟩ := hw'
      exact disjoint_left.1 (hd j l fun e => hj (e ▸ hl)) hw hwl
  simpa [dom] using key Finset.univ

end IGBlueprint.Lib.N30_1FinKoebe
