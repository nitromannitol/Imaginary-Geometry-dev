import IGBlueprint.Lib.N63_1FinCor
import IGBlueprint.Lib.N63_1FinPos
import IGBlueprint.Lib.N32_3FinCl
import IGBlueprint.Lib.N29_12FinStrip
import IGBlueprint.Lib.N59_1FinInr

/-!
# Node 63.1: the rays of the list

`rys_host`: each ray of the list is the sequence of a simple plane ray, and two rays with one angle satisfy the merging rule at each common point.
`pair_host`: each pair of rays of the list satisfies the contact rule of 62.8.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every hst lst)
open IGBlueprint.Lib.N28_4Fin (plaw sd Nice CR good isProb_plaw fits_plane)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

/-- The passage of the ray of the side `s` from the label `i`. -/
def Pw (d : Host) (i : ℕ) (s : Side) : Passage := Passage.ray ⊤ (d.b.label i) (d.b.ray i s) (dual d.K) s.opp.θ

/-- The rays of the list are simple rays with the merging rule. -/
def Rys (d : Host) : Prop := ∃ e : ℕ → Side → PlaneRay, (∀ i s, Nice (e i s) ∧ ∃ n : ℤ, d.b.ray i s = ((e i s).addIndex n).sequence) ∧
  ∀ i i' s a b, N28_4Fin.pos (e i s) (d.b.label i) a = N28_4Fin.pos (e i' s) (d.b.label i') b →
    CR (N28_4Fin.pos (e i s) (d.b.label i)) (N28_4Fin.pos (e i' s) (d.b.label i')) a b

theorem opp_l : Side.left.opp.θ = -π/2 := by simp [Side.opp, Side.θ, Side.sign]
theorem opp_r : Side.right.opp.θ = π/2 := by simp [Side.opp, Side.θ, Side.sign]

theorem smp_host {K : ℝ} {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hR : Rays K z L R) (i : ℕ) (s : Side) :
    N32_3Fin.Smp (dual K) (z i) s.opp.θ fun h => s.select (R i h) (L i h) := by
  cases s with
  | left => rw [opp_l]; exact (hR.two i).2
  | right => rw [opp_r]; exact (hR.two i).1

theorem rys_host : Every Rys := by
  intro K z L R hK hR
  have hk := dual_flow hK
  have hG := N28_4Fin.graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk
  obtain ⟨F, hF⟩ := hG.2.1
  have h1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ (i : ℕ) (s : Side), ∃ n : ℤ, s.select (R i h) (L i h) = ((N28_4Fin.ray F (s.opp.θ) (z i) h).addIndex n).sequence :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun s => N28_4Fin.sample_ray hk hF ⟨aemeasurable_id, Measure.map_id⟩ ((smp_host hR i s).ray hk)
  have h2 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ (i : ℕ) (s : Side), Nice (N28_4Fin.ray F (s.opp.θ) (z i) h) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun s => N28_4Fin.ae_ray hk hF _ _
  have h3 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ (i i' : ℕ) (s : Side), ∀ a b, N28_4Fin.ln F s.opp.θ (z i) h a = N28_4Fin.ln F s.opp.θ (z i') h b →
      CR (N28_4Fin.ln F s.opp.θ (z i) h) (N28_4Fin.ln F s.opp.θ (z i') h) a b :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun i' => ae_all_iff.2 fun s => (N28_4Fin.ae_contact N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk hG.1 hF s.opp.θ (z i) (z i')).mono fun h hh a b hab => (hh a b hab).1
  filter_upwards [h1, h2, h3] with h a1 a2 a3 i j _
  exact ⟨fun i s => N28_4Fin.ray F (s.opp.θ) (z i) h, fun i s => ⟨a2 i s, a1 i s⟩, fun i i' s a b hab => a3 i i' s a b hab⟩

theorem pair_host {S : ℝ → Set Sample} (hS : ∀ K, narrow K → Carrier (dual K) (S K)) :
    Every fun d => ∀ i i' s s', PairOk (dual d.K) (S d.K) d.b.h (Pw d i s) (Pw d i' s') := by
  intro K z L R hK hR
  have hk := dual_flow hK
  have hf : SameField (.plane (sd (dual K)).r) (dual K) (plaw (sd (dual K))) (fun i : ℕ × Side => z i.1) (fun i => i.2.opp.θ) id
      fun h i => i.2.select (R i.1 h) (L i.1 h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun i => (smp_host hR i.1 i.2).ray hk⟩
  filter_upwards [pair_ae hk (hS K hK) _ _ _ _ _ _ hf] with h hh i j _ l l' s s'
  exact hh (l, s) (l', s')

end IGBlueprint.Lib.N63_1Fin
