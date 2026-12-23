import IGBlueprint.Lib.N11_3FinStpB
import IGBlueprint.Lib.N11_3FinMix
import IGBlueprint.Lib.N11_3FinTig
import IGBlueprint.Tubes

/-! # Node 11.3: the arcs of two comparable experiments

`arc_bounded`: the laws of the shielded arcs of the two chords of a comparison are within a fixed factor.
`arc_tight`: if two comparisons have the same alternative chord and agree near the gates, the laws of the arcs of
their first chords are within a factor close to one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1FinFin
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

/-- The law of the path up to the first hit of `Z`, on the arcs of `Φ`. -/
def arcs (k : ℝ) (d : ChordData) (Z : Set Sph) (Φ : Set Curve) : Measure Curve :=
  ((d.law k).map fun c => c.through Z).restrict Φ

variable {n N : ℕ} {k δ B : ℝ} {C A D : Comparison n} {Z : Set Sph} {Φ : Set Curve}

/-- The comparison with the stop at `Z`. -/
def withArcs (C : Comparison n) (Z : Set Sph) (Φ : Set Curve) : Comparison n :=
  ⟨C.A, setStop (Zc C.before Z), Kp C.before Φ⟩

theorem same_phys (h : C.valid N B δ) (t : Bool) :
    EqOn ((C.A t).d.f ∘ (C.A t).core) (C.before.d.f ∘ C.before.core) (closure half) := by
  cases t
  · exact fun _ _ => rfl
  · exact h.2.2.1.1.symm

theorem same_physical (h : C.valid N B δ) (t : Bool) {e : Curve} (he : e.trace ⊆ closure half) :
    (C.A t).physical e = C.before.physical e :=
  N17_2Chart.map_congr he (same_phys h t)

theorem same_Zc (h : C.valid N B δ) (t : Bool) : Zc (C.A t) Z = Zc C.before Z := by
  ext z
  refine and_congr_right fun hz => ?_
  show _ ∈ Z ↔ _ ∈ Z
  rw [same_phys h t hz]

theorem same_Kp (h : C.valid N B δ) (t : Bool) : Kp (C.A t) Φ = Kp C.before Φ := by
  ext e
  refine and_congr_right fun he => ?_
  rw [same_physical h t he]

theorem withArcs_valid (h : C.valid N B δ) (hΦ : Arcs Z Φ) : (withArcs C Z Φ).valid N B δ :=
  ⟨setStop_valid (Zc_closed (h.2.2.2.1 false) hΦ.closed), kp_meas (h.2.2.2.1 false) hΦ.meas, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem mvP_common (hA : A.valid N B δ) (hD : D.valid N B δ) (hd : A.alt.d = D.alt.d)
    (hpl : ∀ i, EqOn (A.before.place i) (D.before.place i) withRails) (hn : 0 < n) :
    (mvP A D).common = D.before.common := by
  have va := hA.2.2.2.1
  have vd := hD.2.2.2.1
  obtain ⟨-, hcm⟩ := alt_common hA hD (alt_gate hA hD hd hpl) hn
  have sa : StripChart A.alt.core A.alt.common (pt 0) (A.alt.core pole) := (va true).2.2.2.2.1
  have sd : StripChart D.alt.core A.alt.common (pt 0) (D.alt.core pole) := by rw [hcm]; exact (vd true).2.2.2.2.1
  have hch : A.alt.common ⊆ half := fun p hp => (N11_1FinSta.common_sub (va true) hp).1
  have sφ := chg_strip hch sa sd
  show (D.before.core ∘ chg D.alt.core A.alt.core) '' half = D.before.core '' half
  rw [image_comp, sφ.1.1.1.2.2.1.image_eq]

end IGBlueprint.Lib.N11_3Fin
