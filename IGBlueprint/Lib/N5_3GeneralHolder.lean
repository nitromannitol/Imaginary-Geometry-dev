import IGBlueprint.Lib.N5_3GeneralSample
import IGBlueprint.Lib.N3_2SampleRead

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2

/-- Given legal component read laws, the physical countable paste realizes
the complete holder law, including independence in arbitrary charts. -/
theorem holder_of_pieces {k b : ℝ} {w : Word} {side : Side} {c : Curve}
    (hc : c.Simple ∧ halfChord c) (hm : SideThin side c)
    {P : Measure (SideDisks side c → Curve)} [IsProbabilityMeasure P]
    (hP : ∀ᵐ Y ∂P, ∀ i, SidePiece side c i (Y i))
    (hreads : ∀ p : Pocket, ∀ hp : p.ofChord c, ∀ hs : p.side = side,
      ∃ v, p.readsWord w v b ∧ HasLawOn P (fun Y => pullArc p (Y (sideDiskOf hp hs))) (chordal k v))
    (hi : ∀ n : ℕ, ∀ p : Fin n → Pocket, ∀ hp : ∀ i, (p i).ofChord c ∧ (p i).side = side,
      Function.Injective (Pocket.dom ∘ p) →
        iIndepFun (fun i Y => pullArc (p i) (Y (sideDiskOf (hp i).1 (hp i).2))) P) :
    ∃ Q, HolderLaw k w side b c Q := by
  letI := countable_disks (side := side) hc
  obtain ⟨F,hF,hgood⟩ := sample_map hc P hP
  have he (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      (fun Y => pullArc p (Y (sideDiskOf hp hs))) =ᵐ[P] p.branch ∘ F := by
    filter_upwards [hgood] with Y hy
    obtain ⟨hY,ey⟩ := hy
    rw [Function.comp_apply,ey,Pocket.branch,between_pasted hc hY hp hs]
    rfl
  have hl (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      ∃ v, p.readsWord w v b ∧ HasLawOn (P.map F) p.branch (chordal k v) := by
    obtain ⟨v,hread,hlaw⟩ := hreads p hp hs
    exact ⟨v,hread,law_factor hF hlaw (he p hp hs)⟩
  refine ⟨P.map F,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance,?_,hl,?_⟩
  · apply AeFactor.ae_map_of_ae hF
    filter_upwards [hgood] with Y hy
    obtain ⟨hY,ey⟩ := hy
    rw [ey]
    exact pasted hc hY hm
  · intro n p hp hinj
    exact across_factor hF (fun i => (hl _ (hp i).1 (hp i).2).choose_spec.2.1)
      (hi n p hp hinj) (fun i => he _ (hp i).1 (hp i).2)

end IGBlueprint.Lib.N5_3
