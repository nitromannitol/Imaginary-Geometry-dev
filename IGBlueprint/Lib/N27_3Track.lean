import Mathlib

/-!
The preimage in the closed disk of an arm piece which leaves the boundary of a domain at one
tip with a single preimage.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N27_3

theorem exists_disk_track {Ω : Set ℂ} {F G : ℂ → ℂ} (hΩ : IsOpen Ω)
    (hF : BijOn F (ball 0 1) Ω) (hG : ContinuousOn G (closedBall 0 1))
    (heq : EqOn G F (ball 0 1)) (hmaps : MapsTo G (sphere 0 1) (frontier Ω))
    {g : ℝ → ℂ} {u r : ℝ} (hg : ContinuousOn g (Icc u r))
    (hinj : InjOn g (Icc u r)) (hin : MapsTo g (Ioc u r) Ω) (hgu : g u ∉ Ω) {x : ℂ}
    (hx : x ∈ sphere (0 : ℂ) 1) (hGx : G x = g u)
    (huniq : ∀ y ∈ closedBall (0 : ℂ) 1, G y = g u → y = x) :
    ∃ P : ℝ → ℂ, ContinuousOn P (Icc u r) ∧ InjOn P (Icc u r) ∧ P u = x ∧
      MapsTo P (Ioc u r) (ball 0 1) ∧ ∀ t ∈ Icc u r, G (P t) = g t := by
  set P : ℝ → ℂ := fun t => if t = u then x else invFunOn F (ball 0 1) (g t) with hP
  have hne : ∀ t ∈ Ioc u r, t ≠ u := fun t ht => ht.1.ne'
  have hPin : ∀ t ∈ Ioc u r, P t ∈ ball (0 : ℂ) 1 ∧ F (P t) = g t := by
    intro t ht
    have h : ∃ a ∈ ball (0 : ℂ) 1, F a = g t := hF.surjOn (hin ht)
    simp only [hP, if_neg (hne t ht)]
    exact invFunOn_pos h
  have hPu : P u = x := if_pos rfl
  have hsplit : ∀ t ∈ Icc u r, t = u ∨ t ∈ Ioc u r := fun t ht =>
    ht.1.eq_or_lt.imp Eq.symm fun h => ⟨h, ht.2⟩
  have hmem : ∀ t ∈ Icc u r, P t ∈ closedBall (0 : ℂ) 1 := by
    intro t ht
    rcases hsplit t ht with h | h
    · rw [h, hPu]
      exact sphere_subset_closedBall hx
    · exact ball_subset_closedBall (hPin t h).1
  have hGP : ∀ t ∈ Icc u r, G (P t) = g t := by
    intro t ht
    rcases hsplit t ht with h | h
    · rw [h, hPu, hGx]
    · rw [heq (hPin t h).1, (hPin t h).2]
  refine ⟨P, ?_, ?_, hPu, fun t ht => (hPin t ht).1, hGP⟩
  · intro t ht
    refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
      (eventually_nhdsWithin_of_forall hmem) fun y hy hclu => ?_
    have hGy : G y = g t := by
      haveI : NeBot (𝓝[Icc u r] t) := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure ht)
      have h1 : Tendsto P (𝓝[Icc u r] t ⊓ comap P (𝓝 y)) (𝓝[closedBall (0 : ℂ) 1] y) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_comap.mono_left inf_le_right, ?_⟩
        exact (eventually_nhdsWithin_of_forall hmem).filter_mono inf_le_left
      have h2 : Tendsto (fun s => G (P s)) (𝓝[Icc u r] t ⊓ comap P (𝓝 y)) (𝓝 (G y)) :=
        (hG y hy).tendsto.comp h1
      have h3 : Tendsto (fun s => G (P s)) (𝓝[Icc u r] t ⊓ comap P (𝓝 y)) (𝓝 (g t)) := by
        refine ((hg t ht).tendsto.mono_left inf_le_left).congr' ?_
        exact ((eventually_nhdsWithin_of_forall hGP).filter_mono inf_le_left).mono
          fun s hs => hs.symm
      have : NeBot (𝓝[Icc u r] t ⊓ comap P (𝓝 y)) := by
        rw [← map_neBot_iff P, Filter.push_pull, inf_comm]
        exact hclu
      exact tendsto_nhds_unique h2 h3
    rcases hsplit t ht with h | h
    · rw [h, hPu]
      rw [h] at hGy
      exact huniq y hy hGy
    · have hyD : y ∈ ball (0 : ℂ) 1 := by
        rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h' | h'
        · exact mem_ball_zero_iff.2 h'
        · have hf := hmaps (mem_sphere_zero_iff_norm.2 h')
          rw [hGy, hΩ.frontier_eq] at hf
          exact absurd (hin h) hf.2
      refine hF.injOn hyD (hPin t h).1 ?_
      rw [(hPin t h).2, ← heq hyD, hGy]
  · intro a ha b hb hab
    refine hinj ha hb ?_
    rw [← hGP a ha, ← hGP b hb, hab]

end IGBlueprint.Lib.N27_3
