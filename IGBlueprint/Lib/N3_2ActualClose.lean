import IGBlueprint.Lib.N3_2ActualBoth
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N25_2Pin

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint N5_3

/-- The actual two adjacent boundary words differ by exactly (b+2)λ. -/
theorem adjacent_diffBy (k a b : ℝ) :
    DiffBy k ((b+2)*lam k) (Word.adjacent a (b+2)) (Word.adjacent (a+b+2) 0) := by
  intro x hx
  rw [N6_3Nest.adj_heights,N6_3Nest.adj_heights]
  split_ifs <;> simp [lam,InteractingSLE.sleLambda] <;> ring

/-- For a common field and the actual paired paths, the two conditional
relative branch laws suffice for the exact unweighted rectangle. -/
theorem adjacent_rectangle_of_actual_branch_paths {k a b : ℝ} (hk : flowing k) (ha : -2<a) (hb : -2<b)
    (hread : let w := Word.adjacent a (b+2)
      let v := Word.adjacent (a+b+2) 0
      let d := (b+2)*lam k
      let P := w.field k
      ∀ (L R : HField→Curve) (K₁ K₂ : Curve→Measure HField),
        PathOf k w P id L → PathOf k v P (fun H=>shift H (-d)) R →
        Given P L id K₁ → Given P R (fun H=>shift H (-d)) K₂ →
        (∀ᵐ c ∂P.map L,PocketFields k w c (K₁ c)) →
        (∀ᵐ c ∂P.map R,PocketFields k v c (K₂ c)) →
        (∀ᵐ H ∂P,Pasted (L H) (R H) .right ∧ Pasted (R H) (L H) .left) →
        (∀ᵐ c ∂P.map L,∀ i : SideDisks .right c,
          PathOf k (secondPocketWord k d b w (sideRepresentative i)) (K₁ c)
            (fun H=>(sideRepresentative i).inPocket k (shift H (-d)))
            (fun H=>(sideRepresentative i).branch (graphPath k v (shift H (-d))))) ∧
        (∀ᵐ c ∂P.map R,∀ i : SideDisks .left c,
          PathOf k (secondPocketWord k (-d) b v (sideRepresentative i)) (K₂ c)
            (fun H=>(sideRepresentative i).inPocket k (shift H d))
            (fun H=>(sideRepresentative i).branch (graphPath k w (shift H d))))) :
    AdjacentRectangle k a b := by
  let w := Word.adjacent a (b+2)
  let v := Word.adjacent (a+b+2) 0
  let d := (b+2)*lam k
  let P := w.field k
  haveI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (w.field k)
    haveI := N4_1.isProbabilityMeasure_paired hk.1 (ordered_adj a (b+2))
    rw [←N4_1.paired_snd' hk.1 (ordered_adj a (b+2))]
    infer_instance
  have hlegal (l r : ℝ) (hl : -2<l) (hr : -2<r) : (Word.adjacent l r).legal := by
    refine ⟨ordered_adj _ _,fun s t ht=>?_⟩
    rw [cum_adjacent_side _ _ _ ht]
    cases s
    · exact hl
    · exact hr
  have hw : w.legal := hlegal a (b+2) ha (by linarith)
  have hv : v.legal := hlegal (a+b+2) 0 (by linarith) (by norm_num)
  obtain ⟨L,R,hPL,hPR,⟨K₁,hK₁,hP₁⟩,⟨K₂,hK₂,hP₂⟩,hPaste⟩ := adjacent_actual_both_pastes hk ha hb
  obtain ⟨hread₁,hread₂⟩ := hread L R K₁ K₂ hPL hPR hK₁ hK₂ hP₁ hP₂ hPaste
  have hd : DiffBy k d w v := adjacent_diffBy k a b
  have hd' : DiffBy k (-d) v w := by
    intro x hx
    have h := hd x (by rwa [union_comm])
    linarith
  have hsep₁ : Side.right.sign*lam k-d= -Side.right.sign*lam k*(1+b) := by simp [Side.sign,d]; ring
  have hsep₂ : Side.left.sign*lam k-(-d)= -Side.left.sign*lam k*(1+b) := by simp [Side.sign,d]; ring
  have hcancel : (fun H : HField=>shift (shift H (-d)) (-(-d)))=id := by
    funext H
    rw [N25_2Pin.shift_shift,neg_neg,neg_add_cancel,N25_2Pin.shift_zero]
    rfl
  have hPL' : PathOf k w P (fun H=>shift (shift H (-d)) (-(-d))) L := by rw [hcancel]; exact hPL
  have hL : HasLawOn P L (adjLaw k a (b+2)) := chordal_of_actual_path hk.1 hw.1 hPL
  have hR : HasLawOn P R (adjLaw k (a+b+2) 0) := chordal_of_actual_path hk.1 hv.1 hPR
  have hRL := conditional_holder_of_actual_branch_paths ⟨hk.1,hk.2.le⟩ hw hv hd hb hsep₁ hK₁ hPR hL hP₁
    (hPaste.mono fun _ h=>h.1) hread₁
  have hLR := conditional_holder_of_actual_branch_paths ⟨hk.1,hk.2.le⟩ hv hw hd' hb hsep₂ hK₂ hPL' hR hP₂
    (hPaste.mono fun _ h=>h.2) (by simpa only [neg_neg] using hread₂)
  intro A B hA hB
  exact adjacent_rectangle_of_holder_reads hk ha hb hL hR hRL hLR hA hB

end IGBlueprint.Lib.N3_2
