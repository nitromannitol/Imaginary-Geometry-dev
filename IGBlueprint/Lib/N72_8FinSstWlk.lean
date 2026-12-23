import IGBlueprint.Lib.N72_8FinSstLaw
import IGBlueprint.Lib.N72_7FinAbnAsm
import IGBlueprint.Lib.N72_7FinAcvCut
import IGBlueprint.Lib.N72_7FinAcnNear

/-!
# Node 72.8, `StartStage`: the walks as held stages

`walkFam_of : AbsBankN → WalkFam`. The walks are those of `AbvSideN`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Acn

theorem walkFam_of (hB : AbsBankN) : WalkFam := by
  intro p hp hc
  obtain ⟨A, hA, h1⟩ := abvSideN_of absCut absNear hB p hp hc
  obtain ⟨P, hP, h2⟩ := fam_ae hp hc hA
  refine ⟨w0 p, _, P, read_gt hp hc rfl .left, fun r hr => w0_cum hp hc hr, hP, fun Γ hΓ S hS => ?_⟩
  filter_upwards [h2 Γ hΓ, h1 S hS, abvTurnN p hp hc S hS] with x a1 a2 a3 b1 b2 d hd t ht et v₀ hv₀
  obtain ⟨v₁, hv₁, c1⟩ := a3 b1 b2 d hd t ht et
  obtain ⟨v, y, ρ, f, e1, e2, e3, e4, e5⟩ := a2 b1 b2 d hd t ht et (max v₀ v₁) (max_lt hv₀ hv₁)
  obtain ⟨a, ha, hb, -⟩ := c1 v y ρ f ((le_max_right _ _).trans_lt e1) e2 e3 e4
  obtain ⟨n, g, g1, g2, g3, g4⟩ := a1 v y ρ f a e2 e3 ha hb
  obtain ⟨k1, k2, k3⟩ := e5 a ha hb _ g2 g3
  refine ⟨v, y, ρ, f, a, (le_max_left _ _).trans_lt e1, e2, e3, e4, n, g, g1, ⟨ha, ?_, by rw [g4]; exact k1, by rw [g4]; exact k2, by rw [g4]; exact k3⟩⟩
  have : Fact (points cap).Nonempty := cap_ne
  have : Fact (points hWin).Nonempty := ⟨cap_ne.out.mono Abf.cap_le⟩
  rw [← g3, ← N21_2Fin.restrict_shift Abf.cap_le]
  exact congrArg _ (shift_back g (c0 p)).1.symm

end IGBlueprint.Lib.N72_8Fin.Sst
