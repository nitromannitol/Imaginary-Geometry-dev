import IGBlueprint.Lib.N11_3FinMix
import IGBlueprint.Lib.N11_3WidOrd
import IGBlueprint.Lib.N11_1WidSta

/-! # Node 11.3 for wider gates: two comparisons with one local experiment

`strip_change`: two charts of one region differ by a chart of the half-plane. `mix`: if `A` and `D` have the same alternative
chord and the same gates, then the first partitions of `A` and `D` form a valid comparison, after a change of the
core of `D`. -/

set_option autoImplicit false
noncomputable section

open Filter
open Topology
open Set
open Function
open IGBlueprint.Lib.N11_1FinGeo (pt_inj half_ne inv_diff)
open IGBlueprint.Lib.Wid.N11_1FinGeo (withRails_eq rect_eq)
open IGBlueprint.Lib.N11_1FinSta (chart_fib)
open IGBlueprint.Lib.Wid.N11_1FinSta (gate_cont gate_half gate_ne core_inj core_cont core_maps wall_ne common_rel closure_common wall_same offWall capOf cap)

namespace IGBlueprint.Lib.Wid.N11_3Fin

open IGBlueprint.Lib.N11_3Fin

variable [Tall]

open IGBlueprint

section change

variable {f g : SphereMap} {U : Region} {x y y' : Sph}

end change

/-! ### The mixed comparison -/

variable {n N : ℕ} {B δ : ℝ} {A D : Comparison n}

/-- The first partition of `D` with the core moved to the core of `A`. -/
def mvP (A D : Comparison n) : Partition n :=
  ⟨D.before.d, D.before.core ∘ chg D.alt.core A.alt.core, D.before.gate⟩

/-- The comparison of the first partitions of `A` and `D`. -/
def mixC (A D : Comparison n) (S : PrefixStop) (keep : Set Curve) : Comparison n :=
  ⟨fun t => if t then mvP A D else A.before, S, keep⟩

theorem alt_gate (hA : A.valid N B δ) (hD : D.valid N B δ) (hd : A.alt.d = D.alt.d)
    (hpl : ∀ i, EqOn (A.before.place i) (D.before.place i) withRails) (i : Fin n) :
    EqOn (A.alt.gate i) (D.alt.gate i) withRails := by
  have h1 : EqOn (A.alt.gate i) (D.alt.gate i) (withRails ∩ rect) := fun z hz => by
    have e1 : A.alt.place i z = D.alt.place i z :=
      (hA.2.2.2.2.1 i hz.1).symm.trans ((hpl i hz.1).trans (hD.2.2.2.2.1 i hz.1))
    have e2 : A.alt.d.f (A.alt.gate i z) = A.alt.d.f (D.alt.gate i z) := by
      have e3 : D.alt.place i z = A.alt.d.f (D.alt.gate i z) := by rw [hd]; rfl
      rw [← e3]; exact e1
    exact chart_fib (hA.2.2.2.1 true).1 (subset_closure (gate_half (hA.2.2.2.1 true) i hz.2))
      (gate_half (hD.2.2.2.1 true) i hz.2) e2
  refine h1.of_subset_closure (gate_cont (hA.2.2.2.1 true) i) (gate_cont (hD.2.2.2.1 true) i) inter_subset_left ?_
  rw [inter_eq_self_of_subset_right N11_1FinSta.rect_sub, withRails_eq, rect_eq]
  exact N11_1RepNear.tall_closure

theorem alt_common (hA : A.valid N B δ) (hD : D.valid N B δ) (hg : ∀ i, EqOn (A.alt.gate i) (D.alt.gate i) withRails)
    (hn : 0 < n) : A.alt.wall = D.alt.wall ∧ A.alt.common = D.alt.common := by
  have h1 : A.alt.wall = D.alt.wall := iUnion_congr fun i => image_congr fun z hz => hg i hz.1
  refine ⟨h1, ?_⟩
  obtain ⟨z, hz, e⟩ := (hA.2.2.2.1 true).2.2.2.2.2.1
  obtain ⟨z', hz', e'⟩ := (hD.2.2.2.1 true).2.2.2.2.2.1
  have hr : (⟨-1, 1 / 2⟩ : ℂ) ∈ rect :=
    ⟨by norm_num, one_half_pos, one_half_lt_one.trans_le one_le_Hh⟩
  have h2 := ((hA.2.2.2.1 true).2.2.2.2.2.2 ⟨0, hn⟩ ⟨-1, 1 / 2⟩ hr).2 (by norm_num)
  have h3 := ((hD.2.2.2.1 true).2.2.2.2.2.2 ⟨0, hn⟩ ⟨-1, 1 / 2⟩ hr).2 (by norm_num)
  have h4 : A.alt.gate ⟨0, hn⟩ ⟨-1, 1 / 2⟩ = D.alt.gate ⟨0, hn⟩ ⟨-1, 1 / 2⟩ := hg _ (N11_1FinSta.rect_sub hr)
  have h2' : A.alt.gate ⟨0, hn⟩ ⟨-1, 1 / 2⟩ ∈ connectedComponentIn (half \ A.alt.wall) z := e ▸ h2
  have h3' : D.alt.gate ⟨0, hn⟩ ⟨-1, 1 / 2⟩ ∈ connectedComponentIn (half \ D.alt.wall) z' := e' ▸ h3
  refine e.trans ((connectedComponentIn_eq h2').trans (Eq.trans ?_ ((connectedComponentIn_eq h3').symm.trans e'.symm)))
  rw [h1, h4]

end IGBlueprint.Lib.Wid.N11_3Fin
