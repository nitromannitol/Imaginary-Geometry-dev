import IGBlueprint.Lib.N46_1Forward

/-! 46.1, piece B5 of the band order: from its first contact with its facing wall on, each arm runs forward along that
wall. The premise `hsticks` is the conclusion of the piece `arm_sticks`; `htrace` is the conclusion of the piece
`grounded_trace` (it says that the walls are lines). The conclusion is the word `WallFrom`, written out. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

theorem wall_forward_of_arm_sticks (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12)
    (htrace : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep) ∧
      (highProjection K p x.rep).trace = expPacked '' packedSector p (sectorWalls p x.rep))
    (hsticks : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      Sticks (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      Sticks (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (∀ T : ℝ, 0 < T → (∀ t ∈ Ico 0 T, (regularArms p x.rep u).1.u t ∈ sectorInterior p (sectorWalls p x.rep)) →
        (regularArms p x.rep u).1.u T ∈ (wallLines p (sectorWalls p x.rep)).1.pos ''
          (wallLines p (sectorWalls p x.rep)).1.I →
        ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧ ∀ t ≥ T,
          σ t ∈ (wallLines p (sectorWalls p x.rep)).1.I ∧
            (regularArms p x.rep u).1.u t = (wallLines p (sectorWalls p x.rep)).1.pos (σ t)) ∧
      (∀ T : ℝ, 0 < T → (∀ t ∈ Ico 0 T, (regularArms p x.rep u).2.u t ∈ sectorInterior p (sectorWalls p x.rep)) →
        (regularArms p x.rep u).2.u T ∈ (wallLines p (sectorWalls p x.rep)).2.pos ''
          (wallLines p (sectorWalls p x.rep)).2.I →
        ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧ ∀ t ≥ T,
          σ t ∈ (wallLines p (sectorWalls p x.rep)).2.I ∧
            (regularArms p x.rep u).2.u t = (wallLines p (sectorWalls p x.rep)).2.pos (σ t)) := by
  have hq : p.q < 4 := by
    rw [hp.2.1]
    unfold dual
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hline : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (wallLines p (sectorWalls p x.rep)).1.line ∧ (wallLines p (sectorWalls p x.rep)).2.line := by
    filter_upwards [htrace] with x hx _
    exact ⟨hx.1.1, hx.1.2.1⟩
  filter_upwards [wall_forward_of_sticks p hp.2.2.1 hq u h29 hline hsticks] with x hf hin
  obtain ⟨f1, f2⟩ := hf hin
  exact ⟨fun T hT _ hc => f1 T hT hc, fun T hT _ hc => f2 T hT hc⟩

end IGBlueprint.Lib.N46_1
