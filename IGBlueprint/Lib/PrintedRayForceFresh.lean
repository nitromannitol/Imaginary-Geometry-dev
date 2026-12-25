import IGBlueprint.Lib.N24_3FinMean
import IGBlueprint.Lib.PrintedP5S6aSides
import IGBlueprint.Lib.PrintedP5S6aOld
import IGBlueprint.Lib.N27_5FinRegion

/-!
# The force point is not a fresh point of the tip arc

A boundary point of the current domain lies outside every simple late arc, so by `force_mem` the force point is in the
trace at the start of that arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

theorem force_ne_fresh {e : PlaneRay} {q s r u : ℝ} (hg : e.canonicalTo q) (hsu : s < u) (huq : u < q) (hqr : q < r)
    (hinj : InjOn e.η (Icc s r))
    (hc : ContinuousOn e.η (Icc s r)) (h0 : ∀ t ≤ q, e.η t ≠ 0) {x : ℂ} (hx : x ∉ e.trace u) :
    e.inv q (cpt (-(e.V q))) ≠ pt x := by
  have h := hull_trace hg.1 (le_refl q)
  set K := e.trace q with hK
  set A := e.η '' Icc u q with hA
  have hAK : A ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_insert_of_mem _ ⟨t, ht.2, rfl⟩
  have h0A : (0 : ℂ) ∉ A := by
    rintro ⟨t, ht, h1⟩
    exact h0 t ht.2 h1
  have hout : ∃ y ∈ K, y ∈ closure (ext K) ∧ y ∉ A := by
    by_contra! hall
    have hAc : IsPreconnected Aᶜ := N27_5Fin.compl_arc hsu huq.le hqr hc hinj
    have hO : IsOpen (ext K) := h.isOpen_ext
    have hsub : ext K ⊆ Aᶜ := fun z hz hzA => Hull.ext_disjoint hz (hAK hzA)
    have hne : (ext K).Nonempty := by
      rw [← h.F_image]
      have : (2⁻¹ : ℂ) ∈ (IGBlueprint.Lib.N21_3.puncDisc : Set ℂ) := mem_punc.2 ⟨by norm_num, by norm_num⟩
      exact ⟨_, _, this, rfl⟩
    have hcl : closure (ext K) ∩ Aᶜ ⊆ ext K := by
      rintro y ⟨hy, hyA⟩
      have hyK : y ∉ K := fun hm => hyA (hall y hm hy)
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h.comp.isClosed.isOpen_compl y hyK
      obtain ⟨z, hzb, hz⟩ := mem_closure_iff.1 hy _ isOpen_ball (mem_ball_self hδ)
      have hpre : IsPreconnected (pt '' ball y δ) :=
        (convex_ball y δ).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
      have hin : pt '' ball y δ ⊆ (pt '' K)ᶜ := by
        rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
        exact hb hw (OnePoint.coe_injective he ▸ hw')
      have h3 := hpre.subset_connectedComponentIn ⟨z, hzb, rfl⟩ hin ⟨y, mem_ball_self hδ, rfl⟩
      show pt y ∈ unboundedComp K
      have h4 : unboundedComp K = connectedComponentIn (pt '' K)ᶜ (pt z) := connectedComponentIn_eq hz
      rw [h4]
      exact h3
    have hall' := hAc.subset_of_closure_inter_subset hO ((hne.mono (subset_inter hsub Subset.rfl))) hcl
    exact Hull.ext_disjoint (hall' h0A) (mem_insert _ _)
  obtain ⟨y, hyK, hyc, hyA⟩ := hout
  obtain ⟨a, ha, haF⟩ := hull_circle h hyK hyc
  have hf := force_mem hg huq ha (haF.symm ▸ hyA)
  intro hbad
  have h1 : e.inv q = mapOf K := (IGBlueprint.Lib.N24_3Fin.ray_trace hg.1 (le_refl q)).1
  have h2 : ‖cis (-(e.V q))‖ = 1 := by simp [cis, norm_exp]
  rw [h1, cpt, h.mapOf_eq h2.le (norm_ne_zero_iff.1 (by rw [h2]; exact one_ne_zero))] at hbad
  rw [← OnePoint.coe_injective hbad] at hx
  exact hx hf

end IGBlueprint.PrintedP5
