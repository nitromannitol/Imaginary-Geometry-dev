import IGBlueprint.Lib.N57_2FinAer

/-!
# Node 57.2, `EarlyStep`: the assembly

`MeasStep`: the banks and the lift of the rooted path are measurable. `ProdStep`: the product of the components given the banks. `RayStep`: the first
part of a bank is the ordinary ray. `earlyStep_of`: with the existence of the banks (`geo_ae`) these give `EarlyStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N49_2Fin (RR JR)

local notation "I" => unitInterval

/-- **The banks are measurable.** -/
def MeasStep : Prop := Open35_3 → Used50_2 → ∀ (K : ℝ) (s : Side), narrow K → ∀ v ∈ H,
  AEMeasurable (geometricBanks K (s.rootWord K) v) (JR K s) ∧ AEMeasurable (fullLift K (s.rootWord K) v) (JR K s)

/-- **The components given the banks.** -/
def ProdStep : Prop := Open35_3 → Used50_2 → MeasStep → ∀ (K : ℝ) (s : Side), narrow K → ∀ v ∈ H, properProduct K (s.rootWord K) v

/-- **The first part of a bank is the ordinary ray.** -/
def RayStep : Prop := Open35_3 → Used50_2 → ∀ (K : ℝ) (s : Side), narrow K → ∀ v ∈ H, ∀ᵐ g ∂JR K s, ∀ t : Side,
  ((geometricBanks K (s.rootWord K) v g t).map (coverOut v)).through (frontier half) = (outwardArrival K (s.rootWord K) v (t.θ + π) g).stem

/-- The bank along a disk runs against the curve. -/
theorem back_across {Z : BankPair} {X : Curve} (h : Z.ordered X) {C : Chamber} (hC : C ∈ Z.disks) (s : Side) : BackwardsOn X (Z.across C s) := by
  have hP := pre_of_ordered h
  have hs := (hP.walk s).1
  have hp := hC.2.2.1 s
  obtain ⟨τ, hτ⟩ : ∃ τ, Rest (Z s) (Z.across C s) ((Z s).firstTime {C.leave}) ((Z s).firstTime {C.enter}) τ := by
    refine exists_rest (simple_move hs) (fmem _ _) (fmem _ _) (hp.2.2.lt_of_ne fun e => ?_)
    exact disk_ne hC (first_inj hp.1 hp.2.1 e)
  refine ⟨hτ.trace_sub.trans (hP.back s).1, fun x hx y hy => ?_⟩
  have hx' := hτ.trace_sub hx
  have hy' := hτ.trace_sub hy
  rw [← (hP.back s).2 x hx' y hy']
  exact hτ.prec hx' (hτ.first_mem hs hx) hy' (hτ.first_mem hs hy)

/-- **The assembly.** -/
theorem earlyStep_of (h1 : MeasStep) (h2 : ProdStep) (h3 : RayStep) : EarlyStep := fun h35 h50 K s hK v hv => by
  have hg := geo_ae h35 h50 hK s hv
  obtain ⟨m1, m2⟩ := h1 h35 h50 K s hK v hv
  refine ⟨⟨m1, m2, ?_⟩, h2 h35 h50 h1 K s hK v hv, ?_⟩
  · filter_upwards [hg] with g h
    obtain ⟨-, Z, -, hp, e, hu⟩ := h
    rw [show IGBlueprint.geometricBanks K (s.rootWord K) v g = Z from e]; exact ⟨hp, hu⟩
  · filter_upwards [hg, h3 h35 h50 K s hK v hv] with g h hr
    obtain ⟨e1, Z, hZ, -, e, -⟩ := h
    dsimp only
    rw [show IGBlueprint.fullLift K (s.rootWord K) v g = _ from e1, show IGBlueprint.geometricBanks K (s.rootWord K) v g = Z from e]
    refine ⟨hZ.ord, fun C hC s => back_across hZ.ord hC s, fun t => ?_⟩
    rw [← e]; exact hr t

end IGBlueprint.Lib.N57_2Fin
