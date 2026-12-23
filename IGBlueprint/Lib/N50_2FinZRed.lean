import IGBlueprint.Lib.N50_2FinTyp
import IGBlueprint.Lib.N50_2FinExs
import IGBlueprint.Lib.N50_2FinFld
import IGBlueprint.Lib.N50_2FinAsm

/-!
# Node 50.2, step `LastStep`: the reduction

`pnt d p A B` is the host with the first label of `d` and with the point `p`, whose rays are `A`, `B`. `HostStep`: for a fixed target `u` and
each clean host `d`, some choice of rays from the point `p = inC u` gives a host with the target `u` and the field of `d`.
`last_of`: this is enough for `LastStep`. The target and the field of a clean host are independent (`typStep`), and there are clean hosts (`exStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

/-- **The host at a point**: the first label of `d` and the point `p` with the rays `A` (left) and `B` (right). -/
def pnt (d : Host) (p : ℂ) (A B : Ray) : Host :=
  ⟨d.K, ⟨fun n => if n = 0 then d.z else p, d.b.h, fun n s => if n = 0 then d.b.ray d.i s else s.select B A⟩, 0, 1⟩

/-- The point of the plane which the target `u` has in the upper disk. -/
def plc (d : Host) (u : ℂ) : ℂ := value (d.inC (pt u))

/-- **The host of a fixed target**, for each clean host. -/
def HostStep : Prop := Inp → ∀ K, narrow K → (∀ u ∈ H, earlyBanks K .bare u) → ∀ u ∈ H, ∀ z L R, Rays K z L R → Cln K z L R fun d =>
  ∃ A B, (pnt d (plc d u) A B).clean ∧ (pnt d (plc d u) A B).q = u ∧ (pnt d (plc d u) A B).g = d.g ∧ Hst (pnt d (plc d u) A B)

/-- What the steps give for one host is enough for `actual`. -/
theorem act_of {d : Host} (hK : narrow d.K) (hc : d.clean) (h : Hst d) : ∃ A : IntersectionHost, actual A d.K d.q d.g := by
  obtain ⟨hS, hr, F, C, hF, hP, Z, hB⟩ := h
  obtain ⟨α, ha, he⟩ := fldStep d F C hK hc hS hr hF
  obtain ⟨A, -, hA⟩ := host_of hc hS hr hF ha he hP hB
  exact ⟨A, hA⟩

/-- **The reduction.** -/
theorem last_of (h : HostStep) : LastStep := by
  intro I K hK hE _ u hu
  have h1 : ∀ z L R, Rays K z L R → Cln K z L R fun d => ∃ B : IntersectionHost, actual B K u d.g := fun z L R hR => by
    filter_upwards [h I K hK hE u hu z L R hR] with x hx i j hc
    obtain ⟨A, B, h1, h2, h3, h4⟩ := hx i j hc
    obtain ⟨Y, hY⟩ := act_of (show narrow (pnt (hst K z L R x i j) (plc (hst K z L R x i j) u) A B).K from hK) h1 h4
    rw [h2, h3] at hY
    exact ⟨Y, hY⟩
  obtain ⟨z, -, hz⟩ := exStep I K (fun _ => ∀ᵐ g ∂Word.bare.field K, ∃ B : IntersectionHost, actual B K u g) hK fun z L R hR =>
    typStep I K (fun _ g => ∃ B : IntersectionHost, actual B K u g) hK h1 z L R hR
  exact hz 0

end IGBlueprint.Lib.N50_2Fin
