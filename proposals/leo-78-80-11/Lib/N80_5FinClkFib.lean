import IGBlueprint.Lib.N80_5FinStb

/-!
# Node 80.5, `Clock`: the fibres of the entrance law

`fibres`: almost every fibre of a tail coupled entrance law has the properties `Fib`, and on it the regions of the listed cuts
exhaust the outer region off `0`. (The first part is the beginning of the proof of `levelStubs`.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinClk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinStb

theorem fibres {p : PairParameters} {M : OuterObservation} (hMm : M.matched p) {s : ℕ → ℝ} {μ : ℕ → Measure AnnularCut}
    (hsel : selectedTransitions p M s μ) {R : Measure (markedHistory M)} (hR : unselectedEntrance p M s μ R) {ζ : Measure ℝ}
    (L : Kernel ℝ (markedHistory M)) (hRL : R = Measure.bind ζ L)
    (hfib : ∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i))))
    (hT : ∀ᵐ c ∂ζ, TailCoupled p M s (L c)) :
    ∀ᵐ c ∂ζ, Fib p M s (L c) ∧ ∀ᵐ x ∂L c, (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
  have h1 : ∀ n, ∀ᵐ x ∂ R, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n := by
    intro n
    refine ae_of_ae_map (p := fun I : AnnularCut => I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n) (meas_cut n).aemeasurable ?_
    rw [(hR.1 n).1]
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact (hsel.2.2.1 n).2.mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hgood : ∀ᵐ x ∂ R, ((∀ n, Good p (x.1 n) ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n ∧ (x.1 n).window ≤ big M) ∧
      ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    filter_upwards [ae_all_iff.2 h1, hR.2.2.1] with x hx hx2
    refine ⟨⟨fun n => ⟨⟨(hx n).1, (hx n).2.1, ?_⟩, (hx n).2.2.1, (hx n).2.2.2, ?_⟩, hx2.2.2⟩, hx2.2.1⟩
    · rw [(hx n).2.2.1]; exact hMm
    · exact interior_mono (preimage_mono ((subset_iUnion (fun n => (x.1 n).region) n).trans hx2.2.1.subset))
  filter_upwards [hfib, hT, ae_part L hRL hgood] with c hc hTc hg
  exact ⟨⟨hc.1, hsel.1, hsel.2.1, hg.mono fun x h => h.1.1, hg.mono fun x h => h.1.2, hc.2.2.1, hTc⟩, hg.mono fun x h => h.2⟩

end IGBlueprint.Lib.N80_5FinClk
