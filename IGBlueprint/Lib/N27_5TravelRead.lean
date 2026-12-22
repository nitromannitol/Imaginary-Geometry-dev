import IGBlueprint.Lib.N27_5Sites
import IGBlueprint.Lib.N5_3EquivalentInput
import IGBlueprint.Lib.CurveBorel

/-!
# Every test with the sites property is read by every countable family of local exit kernels
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N21_2 N21_3 N20_0 InteractingSLE.GFF

theorem site_reading {k : ℝ} (hk : flowing k) {R : Test} (hr : Sites k R) (Bf Of A : ℕ → Window)
    (hBO : ∀ n, 0 ∈ points (Bf n) ∧ IsConnected (points (Bf n)) ∧ insideCompactly (Bf n) (Of n) ∧
      Bornology.IsBounded (points (Of n)))
    (hcov : ∀ K G : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → IsOpen G → K ⊆ G →
      ∃ n, K ⊆ points (Bf n) ∧ closure (points (Of n)) ⊆ G)
    (κ : ∀ n, Kernel (Fld (A n)) PlaneRay) (hκ : ∀ n, IsMarkovKernel (κ n))
    (hκc : ∀ n a, ∀ᵐ e ∂κ n a, e ∈ planeCont)
    (hgiv : ∀ n (U : Window) (m : ℂ → ℝ), properData U m → Of n ≤ U →
      Given (exitJoint (Seed.flow k 0 0) m (Bf n) U) Prod.snd Prod.fst
        (fun f => κ n (restrictDist (A n) f)))
    {U D : Window} (hU : Disk U) (hD : Disk D) (hDU : insideCompactly D U)
    {z : ℂ} (hz : z ∈ points D) (β : ℝ) :
    ∀ᵐ f ∂(maximal (.flow k 0 0) (around U z) (fun _ => β * chi k)).map Prod.snd,
      ∀ J : Curve, J.Simple → J.Nontrivial →
        (R D (moveField D (-z) 0 f) z J ↔
          ∃ n, (∀ w ∈ closure (points (Of n)), w + z ∈ points D) ∧
            0 < κ n (restrictDist (A n) f)
              {e | Runs D ((pathAt (Bf n) e).map (translate z)) J}) := by
  obtain ⟨_, hW, _, _⟩ := flow_data hk hU hDU hz β
  have hp : (Seed.flow k 0 0).good := ⟨hk.1, by
    show -2 < 2 - k + fullTurn * 0 / lam k
    rw [mul_zero, zero_div]
    linarith [hk.2]⟩
  obtain ⟨_, hμp, _, _⟩ := maximal_exit_law hp hW
  haveI := hμp
  obtain ⟨K, hK, h⟩ := kernel_reading hk Bf Of A hBO hcov κ hκ hκc hgiv hU hD hDU hz β
  obtain ⟨K', hK', h'⟩ := hr.2 U D hU hD hDU z hz β
  have he := N5_3.given_kernel_unique hK hK'
  filter_upwards [h, h', he] with f hf hf' hfe J hJ hJn
  rw [hf' J hJ hJn, hf J hJ hJn, hfe]

end IGBlueprint.Lib.N27_5
