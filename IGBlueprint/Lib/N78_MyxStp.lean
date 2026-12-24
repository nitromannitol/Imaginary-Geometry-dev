import IGBlueprint.Lib.N78_MyxCht
import IGBlueprint.Lib.N78_MyxArr
import IGBlueprint.Lib.N78_MxuThr
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N72_9FinCovCor
import IGBlueprint.Lib.N77_4StubsSplit

/-!
# Node 78.1, `ChamberStep` of `cx_mass`: the stopped line and the record

`rec_iff`: in the half plane the set of the record is what the lens reads on the observed lines and the stub. `rec_finish`: the record ends where the stopped line ends.
`tip_at`: a stopped line which is alive ends at the tip of the stub, read in the open lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myx
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy

attribute [-instance] IGBlueprint.curveTopology

theorem const_run (z : Sph) (t : ℝ) : (Curve.const z).run t = z := N7_3Base.curve_const_run z t
theorem const_tr (z : Sph) : (Curve.const z).trace = {z} := N7_3Base.curve_trace_const z

/-- A curve up to its first point in a set is a part of the curve. -/
theorem thru_sub (c : Curve) (C : Set Sph) : (c.through C).trace ⊆ c.trace :=
  N72_9FinCov.part_sub c ⟨le_rfl, zero_le_one⟩ (N77_4StubsSplit.firstTime_mem _ _)

variable {zm zh : ℂ} {k : Three} {S : Stop} {X : Curve} {E : Set Sph} {l : Lens} {o : OuterObservation} {B : Curve}

/-- The record of the stopped line. -/
abbrev recOf (zm zh : ℂ) (k : Three) (S : Stop) (X : Curve) : Three × Curve := (k, (S.head X).through (threeTrace zm zh k))

theorem head_some {S : PrefixStop} (h : Stop.alive (some S) E X) (hE : threeTrace zm zh k ⊆ E) :
    (Stop.head (some S) X) = S.cut X ∧ (S.cut X).through (threeTrace zm zh k) = S.cut X := by
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨ite_eq_left h1.1, N78_Mxu.through_off fun ⟨p, hp, hq⟩ => disjoint_left.1 h2 hp (hE hq)⟩

theorem rec_finish (h : S.alive E X) (hE : threeTrace zm zh k ⊆ E) : (recOf zm zh k S X).2.finish = (S.head X).finish := by
  cases S with
  | none =>
    have h1 : ((Curve.const (pt 0)).through (threeTrace zm zh k)).finish ∈ (Curve.const (pt 0)).trace :=
      thru_sub _ _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [const_tr] at h1
    exact Eq.trans h1 (const_run _ 1).symm
  | some S =>
    obtain ⟨h1, h2⟩ := head_some h hE
    show ((Stop.head (some S) X).through _).finish = _
    rw [h1, h2]

/-- **The set of the record, read in the plane.** -/
theorem rec_iff (hv : l.valid) (h : S.alive (edgeOf l o) X) (hE : EdgeOK zm zh k (edgeOf l o)) (hf : TipFits l B S X) {z : ℂ} (hz : z ∈ H) :
    z ∈ recSet zm zh (recOf zm zh k S X) ↔ pt (Complex.exp (l.liftMap z)) ∈ o.paths.1.trace ∪ o.paths.2.trace ∪ B.trace := by
  have hzh : pt z ∈ half := ⟨z, hz, rfl⟩
  rw [← look_half hv hz]
  have e1 : z ∈ lineSet zm zh k ↔ look l (pt z) ∈ o.paths.1.trace ∪ o.paths.2.trace := by
    have a1 : z ∈ lineSet zm zh k ↔ pt z ∈ threeTrace zm zh k := Iff.rfl
    rw [a1]
    constructor
    · intro h1
      exact (hE.1 h1).2.resolve_left (OnePoint.coe_ne_infty z)
    · exact fun h1 => hE.2.1 ⟨⟨subset_closure hzh, Or.inr h1⟩, hzh⟩
  have e2 : pt z ∈ (S.head X).trace ↔ look l (pt z) ∈ B.trace := by
    have a := Set.ext_iff.1 hf.1 (pt z)
    exact ⟨fun h1 => (a.2 ⟨h1, hzh⟩).2, fun h1 => (a.1 ⟨hzh, h1⟩).1⟩
  have e3 : pt z ∈ ((S.head X).through (threeTrace zm zh k)).trace ↔ pt z ∈ (S.head X).trace := by
    refine ⟨fun h1 => thru_sub _ _ h1, fun h1 => ?_⟩
    cases S with
    | none =>
      have h1 : pt z ∈ (Curve.const (pt 0)).trace := h1
      rw [const_tr] at h1
      have h2 : z = 0 := OnePoint.coe_injective h1
      rw [h2] at hz; exact absurd hz (lt_irrefl (0:ℝ))
    | some S =>
      obtain ⟨b1, b2⟩ := head_some h hE.1
      rw [b1] at h1 ⊢; rw [b2]; exact h1
  exact or_congr e1 (e3.trans e2)

/-- The end of a stopped line which is alive, read in the lens. -/
theorem tip_at {S : PrefixStop} (hv : l.valid) (h : Stop.alive (some S) E X) (hf : TipFits l B (some S) X) :
    ∃ z ∈ H, pt z = (Stop.head (some S) X).finish ∧ pt (Complex.exp (l.liftMap z)) = B.finish := by
  have e : Stop.head (some S) X = S.cut X := ite_eq_left h.1.1
  obtain ⟨z, hz, ez⟩ : (S.cut X).finish ∈ half := h.2.2
  refine ⟨z, hz, ez.trans (by rw [e]), ?_⟩
  have h1 := hf.2 (by simp)
  rw [e, ← ez, look_half hv hz] at h1
  exact h1

end IGBlueprint.Lib.N78_Myx
