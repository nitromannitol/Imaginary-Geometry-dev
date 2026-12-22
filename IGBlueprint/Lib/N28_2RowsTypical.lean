import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.N27_3_Confined
import IGBlueprint.Lib.N27_1_ArcSample
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1_FamilyLog
import IGBlueprint.Lib.N27_5_SameSide
import IGBlueprint.Lib.N27_5SeedFields

/-! The reserved helpers are regular arcs from their base points and lie in every
almost sure helper test. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5 (Lab Draw)

variable {p : Seed}

theorem regular_rows {F : Frame} (hv : F.valid p) : ∀ᵐ v ∂F.law, F.Regular p v.2 := by
  obtain ⟨-, -, -, -, -, -, hens⟩ := hv
  have hall : ∀ᵐ v ∂F.law, ∀ i : Lab, N27_3.Arc (points F.V) (F.ray p v.2 i) ∧
      Tendsto (F.ray p v.2 i).pos atBot (𝓝 (F.z i.1 i.2.1)) := by
    rw [ae_all_iff]
    intro i
    have ho : OrdinaryFamily (Background.proper F.V (fun _ => 0)) p.q F.law
        (fun _ : ℕ => F.z i.1 i.2.1) (fun _ => F.θ p i.1) Prod.fst
        (fun v n => v.2 (i.1, i.2.1, i.2.2 + n)) :=
      N27_5.family_select hens.1 (fun n : ℕ => (i.1, i.2.1, i.2.2 + n)) (fun m n h => by
        have := (Prod.mk.inj (Prod.mk.inj h).2).2
        omega)
    obtain ⟨a1, a2, a3⟩ := N27_1.LabelRegular ho 0
    filter_upwards [a1, a2, N27_1.FamilyLog ho] with v h1 h2 h3
    exact ⟨N27_3.arc_ray (h3 0) h2 a3 h1, (N27_1.ArcSample (h3 0) p.q (F.θ p i.1)).1.2.2.2.2.1⟩
  exact hall

theorem typical_rows {F : Frame} (hv : F.valid p) {B : HelperTest}
    (hB : typicalHelper p.q B) : ∀ᵐ v ∂F.law, F.Typical p B v.1 v.2 := by
  obtain ⟨hD, -, -, -, -, -, hens⟩ := hv
  obtain ⟨htop, hadm, hconn⟩ := N27_5.disk_facts hD
  obtain ⟨-, -, -, -, hsam, -⟩ := hens.1
  have hall : ∀ᵐ v ∂F.law, ∀ i : Lab, (v.2 i, moveField (around F.V (F.z i.1 i.2.1))
      (F.z i.1 i.2.1) (F.θ p i.1 * chi p.q) v.1) ∈ B F.V (F.z i.1 i.2.1) (F.θ p i.1) := by
    rw [ae_all_iff]
    intro i
    obtain ⟨hz, -, hs⟩ := hsam i
    dsimp only at hs
    split_ifs at hs with h
    · exact absurd h htop
    have e : maximal (.flow p.q 0 0) (around F.V (F.z i.1 i.2.1))
        (fun w => (Background.proper F.V (fun _ => 0)).m (w + F.z i.1 i.2.1) +
          F.θ p i.1 * (Seed.flow p.q 0 0).σ) =
        maximal (.flow p.q 0 0) (around F.V (F.z i.1 i.2.1)) (fun _ => F.θ p i.1 * chi p.q) := by
      congr 1
      funext w
      exact zero_add _
    have h1 := hB F.V (F.z i.1 i.2.1) (F.θ p i.1) hz ⟨⟨_, hz⟩, hadm⟩ hconn
    rw [← e] at h1
    exact ae_of_ae_map hs.1 (by rw [hs.2]; exact h1)
  exact hall

end IGBlueprint.Lib.N28_2
