import IGBlueprint.Lib.N11_3FinArc
import IGBlueprint.Lib.N11_3WidStpB
import IGBlueprint.Lib.N11_3WidMixB
import IGBlueprint.Lib.N11_3WidTig
import IGBlueprint.Lib.N11_3WidBase

/-! # Node 11.3 for wider gates: the arcs of two comparable experiments

`arc_bounded`: the laws of the shielded arcs of the two chords of a comparison are within a fixed factor.
`arc_tight`: if two comparisons have the same alternative chord and agree near the gates, the laws of the arcs of
their first chords are within a factor close to one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.Wid.N11_3Fin

open IGBlueprint.Lib.N11_3Fin

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinFin hiding Same Same.symm common_sub core_bij core_closed core_cont
  core_image core_inj core_zero dom_point excl_iff excl_imp fw gate_right left_limit leg near_common
  point_dom rect_rails right_limit same_gate same_record stay_core wall_closed wall_iff wall_imp
  wall_sub
open IGBlueprint.Lib.Wid.N11_1FinFin
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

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

theorem arcs_eq (hk : ordinary k) (hδ : 0 < δ) (h : C.valid N B δ) (hΦ : Arcs Z Φ) (hs : C.shieldsAll (· ∈ Φ)) (t : Bool) :
    arcs k (C.A t).d Z Φ = ((withArcs C Z Φ).law k t).map (mapOnTrace (closure half) (C.before.d.f ∘ C.before.core)) := by
  have h1 := stop_law hk hδ (h.2.2.2.1 t) hΦ (hs t)
  rw [arcs, h1, same_Zc h t, same_Kp h t]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (kp_meas (h.2.2.2.1 false) hΦ.meas)] with e he
  rw [mapOnTrace_apply he.1, same_physical h t he.1]
  rfl

theorem arc_near (hk : ordinary k) (hδ : 0 < δ) (h : C.valid N B δ) (hΦ : Arcs Z Φ) (hs : C.shieldsAll (· ∈ Φ)) {M : ℝ}
    (hM : Near M ((withArcs C Z Φ).law k true) ((withArcs C Z Φ).law k false)) :
    Near M (arcs k C.alt.d Z Φ) (arcs k C.before.d Z Φ) := by
  have h1 := arcs_eq hk hδ h hΦ hs true
  have h2 := arcs_eq hk hδ h hΦ hs false
  show Near M (arcs k (C.A true).d Z Φ) (arcs k (C.A false).d Z Φ)
  rw [h1, h2]
  exact hM.map (measurable_mapOnTrace half_compact (phys_cont (h.2.2.2.1 false)))

/-- **The arcs of the two chords of a comparison.** -/
theorem arc_bounded (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) : ∃ M : ℝ, 0 < M ∧
    ∀ (C : Comparison n) (Z : Set Sph) (Φ : Set Curve), C.valid N B δ → Arcs Z Φ → C.shieldsAll (· ∈ Φ) →
      Near M (arcs k C.alt.d Z Φ) (arcs k C.before.d Z Φ) := by
  obtain ⟨M, hM, h⟩ := bounded k δ B hk hδ hB n N
  exact ⟨M, hM, fun C Z Φ hC hΦ hs => arc_near hk hδ hC hΦ hs (h _ (withArcs_valid hC hΦ))⟩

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

/-- **The arcs of two comparisons with one local experiment.** -/
theorem arc_tight (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (A D : Comparison n) (Z : Set Sph) (Φ : Set Curve), A.valid N B δ → D.valid N B δ →
      A.alt.d = D.alt.d → A.agrees D R → Arcs Z Φ → A.shieldsAll (· ∈ Φ) → D.shieldsAll (· ∈ Φ) →
      Near ε (arcs k A.before.d Z Φ) (arcs k D.before.d Z Φ) := by
  obtain ⟨R, hR, h⟩ := tight k δ B hk hδ hB n N hε
  refine ⟨R, hR, fun A D Z Φ hA hD hd hAD hΦ sA sD => ?_⟩
  have hv : (mixC A D (setStop (Zc A.before Z)) (Kp A.before Φ)).valid N B δ :=
    mix hA hD hd hAD.1 hn (setStop_valid (Zc_closed (hA.2.2.2.1 false) hΦ.closed)) (kp_meas (hA.2.2.2.1 false) hΦ.meas)
  have hs : (mixC A D (setStop (Zc A.before Z)) (Kp A.before Φ)).shieldsAll (· ∈ Φ) := by
    intro t
    cases t
    · exact sA false
    · intro p c h1 h2 h3 h4
      obtain ⟨a, b⟩ := sD false c h1 h2 h3 h4
      refine ⟨?_, b⟩
      show c.trace ⊆ closure (mvP A D).common
      rw [mvP_common hA hD hd hAD.1 hn]; exact a
  exact (arc_near hk hδ hv hΦ hs (h _ (withArcs_valid hv hΦ) (hAD.2 false))).symm

end IGBlueprint.Lib.Wid.N11_3Fin
