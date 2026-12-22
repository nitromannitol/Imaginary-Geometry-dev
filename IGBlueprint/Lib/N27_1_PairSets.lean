import IGBlueprint.Lib.N27_1_BothVersions

/-! Node 27.1, piece 13k: the Borel sets of pairs for the successive trials. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ}
variable {K : Kernel (Fld d.b.U) (ℕ → Ray)}
  {R : Kernel Rc (Input d.b)} {ρ : Ray → Rc}

-- 13k
theorem pairSets (hv : d.valid k)
    (hK : IsMarkovKernel K) (hg : Given d.P d.h d.γ K)
    (hR : IsMarkovKernel R) (hG : Given d.P d.rc d.raw R)
    (hm : Measurable ρ) (hr : ∀ᵐ x ∂d.P, ρ (d.γ x 0) = d.rc x)
    (hρ : ∀ᵐ r ∂d.P.map d.rc, ∀ᵐ x ∂R r, ρ x.2 = r) (j : ℕ) :
    ∃ A : ℕ → Set (Ray × Ray), (∀ n, MeasurableSet (A n)) ∧
      (∀ᵐ x ∂d.P, d.eligible k x → ∀ n,
        ((d.γ x 0, d.γ x (d.i x n)) ∈ A n ↔
         d.realTrial k j (d.rc x) n (d.γ x 0) (d.γ x (d.i x n)))) ∧
      ∀ᵐ r ∂d.P.map d.rc, r.2.2.1 < r.1.1 → ∀ᵐ x ∂R r, ∀ n, ∀ᵐ w ∂K x.1,
        ((x.2,w (r.2.2.2 n)) ∈ A n ↔ d.realTrial k j r n x.2 (w (r.2.2.2 n))) := by
  choose B hB h1 h2 using fun n => bothVersions hv hK hg hR hG j n
  refine ⟨fun n => (fun p : Ray × Ray => ((ρ p.1, p.1, p.2) : Joint)) ⁻¹' B n, fun n => ?_, ?_, ?_⟩
  · exact ((hm.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd)) (hB n)
  · filter_upwards [ae_all_iff.2 h1, hr] with x hx hρx hel n
    have h := hx n hel.1
    change (ρ (d.γ x 0), d.γ x 0, d.γ x (d.i x n)) ∈ B n ↔ _
    rw [hρx]
    exact h
  · filter_upwards [ae_all_iff.2 h2, hρ] with r hx hρr hs
    filter_upwards [ae_all_iff.2 fun n => hx n hs, hρr] with x hw hρx n
    filter_upwards [hw n] with w h
    change (ρ x.2, x.2, w (r.2.2.2 n)) ∈ B n ↔ _
    rw [hρx]
    exact h

end Versions
end Items

end IGBlueprint.Lib.N27_1.Q025
