import IGBlueprint.Lib.PrintedP4Full
import IGBlueprint.Lib.PrintedP4FullStart
import IGBlueprint.Lib.PrintedP4FullTrace
import IGBlueprint.Lib.PrintedP4FullFollow
import IGBlueprint.Lib.PrintedP4UnionFullThm
import IGBlueprint.Lib.PrintedP4UnionFullTipThm
import IGBlueprint.Lib.PrintedP4UnionMeanFullDef
import IGBlueprint.Lib.PrintedP4UMFValues
import IGBlueprint.Lib.N6_3Line

/-!
# IG IV, Theorem 1.8 in the upper half plane, full form, from the statements about the lines

`commutationHalfPlaneFullNarrow_of` gives the full statement with narrow gaps between boundary lines
from two statements taken as hypotheses: the mean is known to the record (`UnionMeanFull`) and the
free tip among stopped and whole lines (`UnionTipGermFull`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

theorem commutationHalfPlaneFullNarrow_of (hMean : UnionMeanFull) (hTip : UnionTipGermFull) :
    CommutationHalfPlaneFullNarrow := by
  intro Ω _ P _ k b h hk hb hh hlaw p q x φ z θ η ζ γ hη hγ _ hgap N ξ σ ρ w hm hσζ hinl hfull
    hmono rec₁ before hsl hsr zs C hzs hC record geo seen all rest others
  have hσ : ∀ j, AEMeasurable (σ j) P := fun j => (hm j).1
  have hρ : ∀ j, AEMeasurable (ρ j) P := fun j => (hm j).2
  obtain ⟨hR, M, _, _, hharm, hgreen⟩ := unionLawFull_record unionLawFull_holds hMean P k hk b hb
    h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ w hσ hρ hσζ hsl hsr hgap
  have hvals := union_values_full (readSigma P record) P
    (MeasurableSpace.generateFrom_le fun _ hA => hA.1) k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ
    (fun i ω => completedTrace (η i ω) (ζ i ω))
    (fun i => IGBlueprint.Lib.N6_3Line.aemeasurable_completed hk.1 (hη i))
    (fun _ => ae_of_all _ fun _ => rfl) ξ σ ρ w hσζ hR le_rfl M hharm hgreen
  have hcl : ∀ j ω, IsClosed (seen j ω) := fun j ω => by
    dsimp only [seen]
    rcases ξ j with i | i
    · exact isClosed_closure
    · dsimp only [Sum.elim_inr]
      split_ifs <;> exact isClosed_closure
  -- a full line stays full
  have hnf : ∀ j l : Fin N, l ≤ j → ξ l = ξ j → w j = false → w l = false := by
    intro j l hlj hx hj
    rcases hlj.lt_or_eq with h1 | h1
    swap
    · rw [h1, hj]
    by_contra h2
    have h3 := hfull l j h1 hx (by simpa using h2)
    rw [hj] at h3
    exact Bool.false_ne_true h3
  have hmo : ∀ᵐ ω ∂P, ∀ j l : Fin N, l < j → ξ l = ξ j → w j = false →
      σ l ω ≤ σ j ω ∧ ρ l ω ≤ ρ j ω := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases hc : l < j ∧ ξ l = ξ j ∧ w j = false
    · exact (hmono l j hc.1 hc.2.1 hc.2.2).mono fun ω h1 _ _ _ => h1
    · exact ae_of_all _ fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  have hfr := full_follows_ray P k b h hk hb hh hlaw φ z θ γ hγ ξ ρ seen hcl zs C hzs hC
  have hfl := full_follows_line P k b h hk hb hlaw x φ θ η ζ hη ξ σ seen hcl zs C hzs hC
  have hfu := full_follows_unstopped P k b h hk hb hh hlaw φ z θ γ hγ seen hcl zs C hzs hC
  have hgr := ae_all_iff.2 fun i => interior_line_graph k b h (z i) (θ i) (γ i) hk hb (hγ i)
  have htip : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inr i → w j = false → (∀ l, ξ l = ξ j → l ≤ j) →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ others j ω →
        tipGerm (z i) (γ i ω) k (θ i) (h ω) (others j ω) (rest ω) (ρ j ω) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    by_cases hc : ξ j = .inr i ∧ w j = false ∧ ∀ l, ξ l = ξ j → l ≤ j
    swap
    · exact ae_of_all _ fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
    obtain ⟨hj, hw, hl⟩ := hc
    have h1 := hTip P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ w hσ hρ hσζ hsl hsr
      (fun a c hac e _ hc => (hmono a c hac e hc).mono fun _ h => h.2) j i hj
      (fun l hjl e => absurd (hl l (e.trans hj.symm)) (not_le.2 hjl))
      (fun l e => hnf j l (hl l (e.trans hj.symm)) (e.trans hj.symm) hw)
    filter_upwards [h1] with ω h1 _ _ _
    intro A hI hoff
    have ho : others j ω = otherSeenFull η z γ k θ ξ σ ρ w i ω := by
      show (⋃ (l) (_ : ξ l ≠ ξ j), seen l ω) = _
      rw [hj]
      rfl
    rw [ho] at hoff ⊢
    exact h1 hI hoff
  refine ⟨hR, M, hharm, hgreen, ?_, halfPlane_mixture k z θ η ζ γ ξ σ ρ w
    (fun i => ae_line_continuous (hη i)) (fun i => ae_ray_fine hk hb (hγ i)) hσζ hR hgreen⟩
  filter_upwards [hvals, hmo, htip, hfr, hfl, hfu, hgr] with ω hv hm' ht hr hl hu hg
  refine ⟨hv.1, hv.2.1, hv.2.2, ?_, ?_, ?_⟩
  · intro j i hj hw hlast A hI hoff
    refine ⟨ht j i hj hw hlast hI hoff, ?_⟩
    have hown : seen j ω = raySeen (z i) (γ i) k (θ i) (ρ j) ω := by
      show Sum.elim _ _ (ξ j) = _
      rw [hj]
      simp [hw]
    have hsub : ∀ l, ξ l = ξ j → seen l ω ⊆ seen j ω := by
      intro l e
      rcases (hlast l e).lt_or_eq with h1 | h1
      swap
      · rw [h1]
      have hwl := hnf j l h1.le e hw
      have hown' : seen l ω = raySeen (z i) (γ i) k (θ i) (ρ l) ω := by
        show Sum.elim _ _ (ξ l) = _
        rw [e, hj]
        simp [hwl]
      rw [hown, hown']
      exact closure_mono (image_mono (inter_subset_inter_right _
        (Iic_subset_Iic.2 (hm' j l h1 e hw).2)))
    exact hr j i hj hown hsub
  · intro j i hj hlast
    have hown : ∀ l, ξ l = .inl i → seen l ω = lineSeen (η i) (σ l) ω := fun l e => by
      show Sum.elim _ _ (ξ l) = _
      rw [e]
      rfl
    refine hl j i hj (hown j hj) fun l e => ?_
    rcases (hlast l e).lt_or_eq with h1 | h1
    swap
    · rw [h1]
    rw [hown j hj, hown l (e.trans hj)]
    exact closure_mono (image_mono fun t htl => le_trans htl (hm' j l h1 e (hinl j i hj)).1)
  · intro i _ hz A
    have hclosed : IsClosed (all ω) := isClosed_iUnion_of_finite fun j => hcl j ω
    exact ⟨hg i (all ω) hclosed hz, hu i⟩

/-- The same, with the free tip proved: only the statement about the mean remains. -/
theorem commutationHalfPlaneFullNarrow_of_mean (hMean : UnionMeanFull) :
    CommutationHalfPlaneFullNarrow :=
  commutationHalfPlaneFullNarrow_of hMean unionTipGermFull_holds

end IGBlueprint.PrintedIV
