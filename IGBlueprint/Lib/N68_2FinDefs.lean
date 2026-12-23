import IGBlueprint.S68OrderData
import IGBlueprint.LowStopsData
import IGBlueprint.Lib.N67_1FinDefs
import IGBlueprint.Lib.N51_3FinDefs
import IGBlueprint.Lib.N56_9FinArmTop

/-!
# Node 68.2: the statement, and the steps

`Statement` is the 68.2 of the shared main (`S68OrderData.lean`) over `N56_9Fin.stoppedArm`.

Inputs: `N56_9Fin.Used66_3`, `N67_1Fin.BankMatch`, `N65_4Fin.RideStep`, `N56_9Fin.Open67_1`, `Open35_3`. Not used: 64.5, 64.7, 47.2.

The proof. `F = coverIn u`, `Z` the geometric banks, `path Z u s t = F (Z s t)`.
* `ArcStep`: at interior times in the half-plane the projected banks are local arcs; two passages with a common arc have the same colour and
  the same direction
  (31.5 and the local description by rays).
* `PoleStep`: the projected banks do not visit infinity.
* `FlankStep` (deterministic): a generic point of the frontier of a component is visited by one passage only, since the index of the band is 0 or 1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (stoppedLoop exteriorClose regularFlanks)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (properShape geometricBanks stoppedBank stopCandidates matchingAccess stoppedArm stoppingLaw)

/-! ### The statement -/

section Rep

/-- **68.2**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.stoppedProfile K) (_hu : u ∈ H),
  ∀ᵐ g ∂w.field K, regularFlanks K w u g

end Rep

/-! ### The steps -/

section Steps

open IGBlueprint.Lib.N28_2Fin (LocArc Co neg)

/-- The projected bank, in the plane. -/
def path (Z : BankPair) (u : ℂ) (s : Side) (t : ℝ) : ℂ := value (coverIn u ((Z s).run t))

/-- **Local arcs, and the rule for common arcs.** -/
structure Arcs (γ : Side → ℝ → ℂ) : Prop where
  loc : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, γ s t ∈ H → LocArc (γ s) t
  same : ∀ s r, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioo (0 : ℝ) 1, γ s t ∈ H → γ s t = γ r τ → Co (γ s) (γ r) t τ → s = r
  dir : ∀ s r, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioo (0 : ℝ) 1, γ s t ∈ H → γ s t = γ r τ → ¬ Co (γ s) (neg (γ r)) t (-τ)

/-- **The banks run along rays, so they satisfy the rule.** -/
def ArcStep : Prop := N67_1Fin.BankMatch → N65_4Fin.RideStep → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  (∀ᵐ g ∂w.field K, properShape K w u g (geometricBanks K w u g)) → ∀ᵐ g ∂w.field K, Arcs (path (geometricBanks K w u g) u)

/-- **The projected banks do not visit infinity.** -/
def PoleStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.stoppedProfile K → u ∈ H →
  ∀ᵐ g ∂w.field K, properShape K w u g (geometricBanks K w u g) → pole ∉ coverIn u '' (geometricBanks K w u g).rim

/-- The loop of two arms. -/
def loop (X : Side → Curve) (E : Curve) : Curve := ((X .right).join E).join (X .left).rev

/-- The flank of the component `C`. -/
def Flank (X : Side → Curve) (C : Region) : Prop :=
  ∃ s : Side, ∃ r ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo r 1,
      let A := (X s).part r t
      A.Simple ∧ A.trace ⊆ half ∩ frontier C ∧
      Disjoint A.openTrace ((X s.opp).trace ∪
        ((X s).part 0 r).trace ∪ ((X s).part t 1).trace) ∧
      ∀ E : Curve, (E.start = (X .right).finish ∧ E.finish = (X .left).finish ∧ E.openTrace ⊆ halfᶜ ∧ pt 0 ∈ E.trace ∧ pole ∉ E.trace) → ∀ z ∈ H,
        pt z ∈ A.openTrace →
          ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧
            z ∈ closure V ∩ closure W ∧ Disjoint V W ∧
            (∀ v ∈ V, ∀ y ∈ W, (loop X E).indexAt v = (loop X E).indexAt y + 1) ∧
            pt '' (V ∪ W) ⊆ half \ ((X .left).trace ∪ (X .right).trace) ∧
            (pt '' V ⊆ C ∨ pt '' W ⊆ C)

/-- **The flanks** (deterministic). The arms are the images of the banks up to the times `τ`, at which they are on the real line. -/
def FlankStep : Prop := ∀ (Z : BankPair) (X : Curve) (u : ℂ), u ∈ H → Z.occupiedAt u X → X.start = pole → X.finish = pt 0 →
  pole ∉ coverIn u '' Z.rim → Arcs (path Z u) →
  ∀ (τ : Side → ℝ) (Y : Side → Curve), (∀ s, τ s ∈ Ioo (0 : ℝ) 1 ∧ coverIn u ((Z s).run (τ s)) ∉ half ∧ Y s = ((Z s).part 0 (τ s)).map (coverIn u)) →
    ∀ C ∈ componentsOf (half \ ((Y .left).trace ∪ (Y .right).trace)), Flank Y C

/-! ### The assembly -/

/-- A stopped arm ends on the real line. -/
theorem arm_real {K : ℝ} {w : Word} {u : ℂ} {g : HField} (hl : stoppingLaw K w u g) (s : Side) : ∃ τ ∈ Ioo (0 : ℝ) 1,
    coverIn u ((geometricBanks K w u g s).run τ) ∉ half ∧ stoppedArm K w u g s = ((geometricBanks K w u g s).part 0 τ).map (coverIn u) := by
  obtain ⟨⟨hm, -, t, ht, hv, -, hp⟩, -, -⟩ := hl s
  refine ⟨t, ht, ?_, hp⟩
  rw [← hv, hm.2.2.2.1]
  intro h
  have := N17_2Chart.mem_half.1 h
  simp at this

theorem statement_of (hA : ArcStep) (hP : PoleStep) (hF : FlankStep) (h66 : N56_9Fin.Used66_3) (hB : N67_1Fin.BankMatch) (hR : N65_4Fin.RideStep)
    (h67 : N56_9Fin.Open67_1) (h35 : Open35_3) : Statement := by
  intro K w u hK hw hu
  have hb : w.branching K := N56_9Fin.branching_of hK.1 hw
  obtain ⟨⟨-, -, h1⟩, -⟩ := h66 K w u hK hb hu
  have h2 : ∀ᵐ g ∂w.field K, properShape K w u g (geometricBanks K w u g) := h1.mono fun g hg => hg.1
  filter_upwards [h2, hA hB hR K w u hK hb hu h2, hP h35 K w u hK hw hu, (h67 K w u hK hw hu).2.2] with g g1 g2 g3 g4
  choose τ t1 t2 t3 using arm_real g4.1
  exact hF _ _ u hu g1.2.2.2.2 g1.1.2.1 g1.2.1 (g3 g1) g2 τ (stoppedArm K w u g) fun s => ⟨t1 s, t2 s, t3 s⟩

end Steps

end IGBlueprint.Lib.N68_2Fin
