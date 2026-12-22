import IGBlueprint.Lib.N6_3CondCore
import IGBlueprint.Lib.N6_3PairedCoupling
import IGBlueprint.Lib.N5_2PairedComparison

/-!
# Node 6.3: the merger event charges almost every conditional law over the cover

IG.tex 2394-2407. On the paired law of the first line `c` and the field (word `b.word k u θ`),
for almost every `c` in a set `E` on which `c` has a right pocket over `y = v - u` carrying a
subarc `(q1, q2)` after which `c` misses `I = [-M, y-e]`, and whose field has its boundary law
under the conditional law given `c` (for an eligible pocket this is node 4.5,
`N6_3PocketRecords.pocket_gff_of_eligible`), the conditional law of the field given `c` charges
the merger event of `c` and the second line recentred at `y`.

The pocket fields and ambient records come from node 5.2 (`fixed_conditional_comparison`); the
almost sure facts about the second line (it ends at the target off the strip, and it follows `c`
after a contact) pass from the paired law to almost every conditional law
(`N6_3PairedCoupling.ae_condKernel_of_ae`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N6_3CondAll
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N6_3Interval

/-- **The merger event charges almost every conditional law over the cover.** -/
theorem ae_cond_merge_pos {k u v θ : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) {b : Steps}
    (hb : b.valid) {y : ℝ} (hyuv : v - u = y) (hu : (b.word k u θ).ready) (hv : (b.word k v θ).ready)
    (hB : ∀ s : Side, -2 < (b.word k v θ).cum s 0)
    [IsProbabilityMeasure (paired k (b.word k u θ))]
    (hLaw : HasLawOn ((b.word k u θ).field k) (pullAdd hWin (fun z => z + (y : ℝ)) (fun _ => 0))
      ((b.word k v θ).field k))
    {M e q1 q2 : ℝ} (he : 0 < e)
    (hBf : ∀ᵐ z ∂paired k (b.word k u θ),
      let C := graphPath k (b.word k v θ)
        (pullAdd hWin (fun x => x + (y : ℝ)) (fun _ => 0) z.2)
      (∃ n : ℕ, C ∈ MissS (Strip (-M - y) (-e) (N6_3.rad n))) →
        (C.map (translate ((y : ℝ) : ℂ))).finish = pole)
    (hmerge : ∀ᵐ z ∂paired k (b.word k u θ),
      let C := graphPath k (b.word k v θ)
        (pullAdd hWin (fun x => x + (y : ℝ)) (fun _ => 0) z.2)
      z.1.finish = pole → z.1.Simple → (C.map (translate ((y : ℝ) : ℂ))).Simple →
        ∀ sB rA : ℝ, sB ∈ unitInterval → rA ∈ unitInterval →
        (C.map (translate ((y : ℝ) : ℂ))).run sB = z.1.run rA →
        (C.map (translate ((y : ℝ) : ℂ))).run sB ≠ pole →
        (C.map (translate ((y : ℝ) : ℂ))).run sB ≠ (C.map (translate ((y : ℝ) : ℂ))).run 0 →
        (C.map (translate ((y : ℝ) : ℂ))).trace ⊆
          (C.map (translate ((y : ℝ) : ℂ))).run '' Icc 0 sB ∪ z.1.run '' Icc rA 1 ∪ {pole})
    {E : Set Curve}
    (hE : ∀ᵐ c ∂(paired k (b.word k u θ)).fst, c ∈ E →
      PocketFields k (b.word k u θ) c ((paired k (b.word k u θ)).condKernel c) → ∃ p : Pocket,
      p.ofChord c ∧
      InteractingSLE.IsGFFWithBoundaryData ((paired k (b.word k u θ)).condKernel c) (p.inPocket k)
        (N5_2.wordSteps k (N5_3.pocketWord p (b.word k u θ) (-2))).value
        (N5_2.wordSteps k (N5_3.pocketWord p (b.word k u θ) (-2))).changes ∧
      p.side = .right ∧ p.chart (realPt 1) = realPt y ∧
      p.first < q1 ∧ q1 < q2 ∧ q2 < p.last ∧ c.Simple ∧ c.finish = pole ∧
      realPt y ∉ c.trace ∧ Disjoint (c.run '' Icc q1 1) (realPt '' Icc (-M) (y - e))) :
    ∀ᵐ c ∂(paired k (b.word k u θ)).fst, c ∈ E →
      0 < (paired k (b.word k u θ)).condKernel c
        {H | (c, N6_3CondLine.secondLine k (b.word k v θ) y H) ∈
          N6_3MeetEvent.mergeEvent M y e} := by
  subst hyuv
  obtain ⟨Fset, hFc, hF, G, hG, hcond⟩ := N5_2.fixed_conditional_comparison hk h41 hu hv hLaw
  filter_upwards [hcond, N6_3PairedCoupling.ae_condKernel_of_ae hBf,
    N6_3PairedCoupling.ae_condKernel_of_ae hmerge, hE] with c hc hbf hm hEc hcE
  obtain ⟨hQ, hAmb⟩ := hc
  obtain ⟨p, hp, hg, hs, h0, h1, h12, h2, hcs, hcf, hy, hafter⟩ := hEc hcE hQ
  have hm' : ∀ᵐ H ∂(paired k (b.word k u θ)).condKernel c,
      let C := graphPath k (b.word k v θ) (pullAdd hWin (fun z => z + (v - u : ℝ)) (fun _ => 0) H)
      (C.map (translate ((v - u : ℝ) : ℂ))).Simple → ∀ sB rA : ℝ, sB ∈ unitInterval →
        rA ∈ unitInterval → (C.map (translate ((v - u : ℝ) : ℂ))).run sB = c.run rA →
        (C.map (translate ((v - u : ℝ) : ℂ))).run sB ≠ pole →
        (C.map (translate ((v - u : ℝ) : ℂ))).run sB ≠ (C.map (translate ((v - u : ℝ) : ℂ))).run 0 →
        (C.map (translate ((v - u : ℝ) : ℂ))).trace ⊆
          (C.map (translate ((v - u : ℝ) : ℂ))).run '' Icc 0 sB ∪ c.run '' Icc rA 1 ∪ {pole} := by
    filter_upwards [hm] with H hH
    exact hH hcf hcs
  exact N6_3CondCore.cond_merge_pos hk hb hFc hF G hG hp hs h0 hB hv hg hAmb he h1 h12 h2 hcs hcf
    hy hafter hbf hm'

end IGBlueprint.Lib.N6_3CondAll
