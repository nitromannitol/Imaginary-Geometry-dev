import IGBlueprint.Lib.N65_3FinRul

/-!
# Node 65.3: the crossing at the joint, from the arrival

`Arrives d`: a listed ray comes along the new part to the joint and meets the listed ray along the old bank there with the height gap zero.
`crosses_right`: then it goes on along the old bank, by the contact rule (`merge_ae`), so it crosses the joint.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (part_start)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1)

local notation "I" => unitInterval

/-- **The arrival at the joint.** For each listed ray `i` along the old bank through the joint there is a listed ray `j` which follows the new part
into the joint and meets the ray `i` there with the height gap zero. -/
def Arrives (d : Fusion) : Prop := ∀ i, planeList i ∈ H → ∀ x ∈ Ioo (0 : ℝ) 1, (oldBanks d (col d .right)).run x = joint d →
  ∀ τ, (lray d (col d .right) i).localArc τ → Runs (lray d (col d .right) i) (coverOut d.u ∘ (oldBanks d (col d .right)).run) x τ →
    ∃ j, planeList j ∈ H ∧ ∃ (β : ℝ) (e : Side), Comes (lray d (col d .right) j) (coverOut d.u ∘ (newPart d .right).run) β ∧
      (lray d (col d .right) i).signed (lray d (col d .right) j) (dual d.K) τ β e 0

/-- **The arrival at the joint**, almost surely. -/
def ArriveStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
  glue d → (∀ e, Fits d e) → (∀ e, coverOut u (spotOf d e) ∈ half) → Arrives d

/-- The old bank behind the joint starts at an inner time of the old bank. -/
theorem joint_time {d : Fusion} (h : glue d) (hF : Fits d .right) (_hin : coverOut d.u (joint d) ∈ half) :
    ∃ x ∈ Ioo (0 : ℝ) 1, (oldBanks d (col d .right)).run x = joint d ∧ rest d .right = (oldBanks d (col d .right)).part x 1 := by
  obtain ⟨x, hx, e⟩ := rest_old h .right
  have h1 : (oldBanks d (col d .right)).run x = joint d := by
    have := part_start (oldBanks d (col d .right)) x 1
    rw [← e] at this
    exact this.symm.trans hF.start
  have h2 : (oldBanks d (col d .right)).start = rPlus d := (h.2.2.1.1.2.2.1 _).1
  have h3 : rPlus d ≠ joint d := fun e' => by
    have h4 := upp_inj h (frontier_subset_closure N17_2Far.pole_mem_frontier) (frontier_subset_closure (foot_front h)) ((upp_pole h).trans e')
    have h5 := h.1.2.1.2
    have h6 : (rootedArm d .right).number (matchTime d) = lapOf pole := congrArg lapOf h4.symm
    rw [h6, show lapOf pole = 0 by show coverLap (0 : ℂ).re = 0; simp [coverLap]] at h5
    exact lt_irrefl _ h5
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun e0 => h3 ?_, lt_of_le_of_ne hx.2 fun e1 => ?_⟩, h1, e⟩
  · rw [← h1, ← e0]; exact h2.symm
  · have h7 : ∀ s ∈ I, (rest d .right).run s = (rest d .right).run 0 := fun s hs => by
      have h8 : (rest d .right).trace = {(oldBanks d (col d .right)).run 1} := by
        rw [e, e1, N60_4Fin.part_tr _ zero_le_one le_rfl le_rfl, Icc_self, image_singleton]
      have h9 : ∀ r ∈ I, (rest d .right).run r = (oldBanks d (col d .right)).run 1 := fun r hr => h8.subset ⟨r, hr, rfl⟩
      rw [h9 s hs, h9 0 mem0]
    exact one_ne_zero (hF.simple mem1 mem0 (h7 1 mem1))

/-- **The crossing at the joint, from the arrival.** -/
theorem crossRight_of (h47 : N47_2Fin.Statement) (hA : ArriveStep) : CrossStep .right := by
  intro K w u hK hw hu
  filter_upwards [hA K w u hK hw hu, oldRay h47 hK hw hu, merge_ae (w := w) u hK] with g h1 h2 h3
  intro d h hF hin
  have hu' : d.u ∈ H := hu
  obtain ⟨x, hx, e1, e2⟩ := joint_time h (hF .right) (hin .right)
  obtain ⟨i, hi, τ, hτ, hR⟩ := h2 h (col d .right) x hx (by rw [e1]; exact hin .right)
  obtain ⟨j, hj, β, e, hC, hs⟩ := h1 h hF hin i hi x hx e1 τ hτ hR
  obtain ⟨v, hv, σ, s0, s1, s2, s3⟩ := h3 (col d .right) i j hi hj τ β e hs
  exact crosses_of hu' (hF .right) hj hs.1.2.1 hC (goes_of (h.2.2.1.1.2.1.1.1 _).1 ⟨hx.1.le, hx.2⟩ e2 hR hv s0 s1 s2 s3)

end IGBlueprint.Lib.N65_3Fin
