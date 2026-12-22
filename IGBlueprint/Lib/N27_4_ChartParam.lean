import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4_CoverParam

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper.RS (shiftDrive)

theorem chart_param {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {Q : Stage}
    {P f : ℂ → ℂ} {K S : Set ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ : ℝ} {e : Side}
    {h : HeldCut e.opp.sign Q P f K S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {G : ℂ → ℂ}
    (c : CapChart h K' (localRec_F Ψ j w) G)
    (ha : a = fun u => value ((Ψ w).1.run u)) (hb : b = fun u => value ((Ψ w).2.run u))
    (hs : localRec_sRec Ψ j w = s₀) (ht : localRec_tRec Ψ j w = t₁)
    (hp : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)) :
    CoverParam e Ψ j w := by
  have hsub : closure (halfDisk 2) ⊆ shoreDisk 4 :=
    (closure_halfDisk_subset 2).trans (closedHalf_subset (by norm_num))
  have hext : localRec_Fext Ψ j w = extH (localRec_F Ψ j w) := localRec_Fext_eq_extH
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hext]; exact c.ext_cont.mono hsub
  · rw [hext]; exact c.ext_inj.mono hsub
  · rw [hext, hs, c.ext_zero, ← h.land, ha]
  · rw [hext, ht, c.ext_zero, hb]
  · obtain ⟨x, hx, hev⟩ := c.front_param
    rw [hs]
    refine ⟨x, hx, hev.mono fun u hu => ⟨hu.2.1, ?_⟩⟩
    rw [hext, hu.2.2, ha]
  · obtain ⟨y, hy, hev⟩ := c.back_param
    rw [ht]
    refine ⟨y, hy, hev.mono fun v hv => ⟨?_, ?_⟩⟩
    · have h1 := hv.2.1
      change 0 < e.sign * y v
      cases e <;> simp only [Side.opp, Side.sign] at h1 ⊢ <;> linarith
    · rw [hext, hv.2.2, hb]

end IGBlueprint.Lib.N27_4
