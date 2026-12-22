import IGBlueprint.Lib.N34_4ClipHull
import IGBlueprint.Lib.N34_4ArcGerm
import IGBlueprint.Lib.N34_4LateDefs
import IGBlueprint.Lib.N34_4BdryTopo
import IGBlueprint.Lib.N34_4CapOfGeom
import IGBlueprint.Lib.N34_4LateBox
import IGBlueprint.Lib.N34_4LateGerm
import IGBlueprint.Lib.N34_4PoleChoice
import IGBlueprint.Lib.N34_4LateMine
import IGBlueprint.Lib.N34_4ClipNear
import IGBlueprint.Lib.N34_4LineIncreasing
import IGBlueprint.Lib.N34_4ClipVisible

/-! The geometry at a late contact (node 34.4): `late_geom44`. The germ of the free side
(`late_germ`), the disk and the pole (`pole_choice`) and the two clipped obstacles
(`clip_near`, `clip_visible`, `line_increasing`) give all clauses of `LateGeom44`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

/-- The geometry at a late contact, in the words of `CoversAll.lean`. -/
theorem late_geom44 {k d : ℝ} {e : Side} {a b : Passage} (hS : Site44 k e a b d)
    (C : GateChart) (O : Window) (hC : C.good O) {s t : ℝ} (hq : (s,t) ∈ a.gateContacts b)
    (hs : a.pos s ∈ points C.cap) {u v r : ℝ} (hu : s < u) (hv : t < v) (hau : a.gateArc u)
    (hbv : b.gateArc v) (hr : 0 < r) :
    ∃ g : LateData44, LateGeom44 C e a b s t u v r g := by
  have hca : ContinuousOn a.pos (Icc 0 u) :=
    hS.conta.mono fun x hx => ⟨hx.1, hx.2.trans_lt hau.2.1⟩
  have hcb : ContinuousOn b.pos (Icc 0 v) :=
    hS.contb.mono fun x hx => ⟨hx.1, hx.2.trans_lt hbv.2.1⟩
  obtain ⟨E, e₀, hE, hEc, he, hEd, hg⟩ := late_germ hS hq hu hv hau hbv
  obtain ⟨c, M, P, S, δ, hG, hP⟩ :=
    pole_choice hC hs hq hu hv hau hbv hca hcb hr hE hEc he hEd hg
  obtain ⟨hnear, hlate, -, hext⟩ := late_mine44 hS hC hq hu hv hau hbv hG hP
  refine late_assemble hC hq hu hv hau hbv hca hcb hG hP ?_ ?_ ?_
  · intro ρ hρ
    obtain ⟨δ', h1, h2⟩ := hnear ρ hρ
    exact ⟨δ', h1, fun s₀ t₁ hc ht hs _ => h2 s₀ t₁ hc ht hs⟩
  · obtain ⟨δ', h1, h2⟩ := hlate
    exact ⟨δ', h1, fun s₀ t₁ hc ht hs _ => h2 s₀ t₁ hc ht hs⟩
  · intro h hh hi x ωa ωb hx ha hb
    obtain ⟨-, x', ωa', ωb', -, hx', ha', hb', -, h1, h2⟩ := hext h hh
    have key : ∀ p q : ℝ, h p = h q → p = q := fun p q hpq =>
      ofReal_injective (hi (ob_ofReal_mem p) (ob_ofReal_mem q) hpq)
    obtain rfl := key x x' (hx.trans hx'.symm)
    obtain rfl := key ωa ωa' (ha.trans ha'.symm)
    obtain rfl := key ωb ωb' (hb.trans hb'.symm)
    have h3 : 0 < e.sign * (ωb - x) := h2
    refine ⟨h1, ?_⟩
    rw [N27_4.sign_opp]
    linarith

end IGBlueprint.Lib.N34_4
