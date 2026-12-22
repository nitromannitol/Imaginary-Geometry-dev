import IGBlueprint.Lib.N43_1FinCov
import IGBlueprint.Lib.N43_1FinNew

/-!
# Node 43.1: local forms of the code identities

`code_loc`: the identity of node 24.3 for codes, for any proper field on a larger domain, in the form
used with a physical field `h` whose pull back is the field of the chart. `ae_local`: almost sure
local properties of a field do not depend on the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

section Loc

variable {k : ℝ} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}

theorem gff_std {U : Window} (hU : Greenian U) {m : ℂ → ℝ} (hm : Harmonic (points U) m) :
    IsProbabilityMeasure (gffLaw U m) :=
  N25_2.isProbabilityMeasure_gffLaw hU.2
    ((N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet)

/-- Almost sure properties of the field on a window do not depend on the domain. -/
theorem ae_local {X Y O : Window} (hX : Greenian X) (hYX : Y ≤ X) {m m' : ℂ → ℝ}
    (hm : Harmonic (points X) m) (hm' : Harmonic (points Y) m') (hOc : IsCompact (closure (points O)))
    (hOY : closure (points O) ⊆ points Y) (hne : (points Y).Nonempty) {p : Fld O → Prop}
    (h : ∀ᵐ g ∂gffLaw Y m', p (restrictField O g)) : ∀ᵐ g ∂gffLaw X m, p (restrictField O g) := by
  have hOY' : O ≤ Y := subset_closure.trans hOY
  have hY : Greenian Y := ⟨hne, InteractingSLE.GFF.zbAdmissible_mono hYX hX.2⟩
  have := gff_std hY hm'
  have h1 := N27_3Fin.ae_map_of_ae (N25_2.measurable_restrictField hOY') h
  have e1 := N25_2.proper_equiv_ref (V := O) (W := Y) hX.2 hm hYX hOc hOY hne
  have e2 := N25_2.proper_equiv_ref (V := O) (W := Y) hY.2 hm' le_rfl hOc hOY hne
  exact ae_of_ae_map (N25_2.measurable_restrictField (hOY'.trans hYX)).aemeasurable
    ((e1.1.trans e2.2).ae_le h1)

theorem Conf.gi (C : Conf D V F G A) : InjOn G (points V) := fun v hv w hw h => by
  rw [← C.inv.2 hv, ← C.inv.2 hw, h]

/-- Reading back the physical field from the field in the chart. -/
theorem read_back (C : Conf D V F G A) (σ : ℝ) {O : Window} (hO : points O ⊆ points D) {U : Window}
    (hU : V ≤ U) (h : Fld U) :
    pullAdd (imW F O) G (fun v => σ * A (G v)) (pullAdd O F (fun v => -σ * A v) h) =
      restrictField (imW F O) h := by
  have hp := C.homeo.points_imW hO
  have hs : points (imW F O) ⊆ points V := by
    rw [hp]; rintro _ ⟨u, hu, rfl⟩; exact C.bij.mapsTo (hO hu)
  have h1 := N27_3Fin.pull_back (U := U) (V := O) (W := imW F O) (hs.trans hU) (f := F) (fi := G)
    (g := fun v => -σ * A v) (C.fd.mono hO) (C.bij.injOn.mono hO)
    (fun u hu => hU (C.bij.mapsTo (hO hu))) (continuousOn_const.mul (C.acont.mono hO)) (C.gd.mono hs)
    (fun v hv => by
      rw [hp] at hv; obtain ⟨u, hu, rfl⟩ := hv; rw [C.inv.1 (hO hu)]; exact hu)
    (fun v hv => C.inv.2 (hs hv)) h
  rw [← h1]
  congr 1
  funext v; ring

/-- **The code identity in the form used below.** -/
theorem code_loc (hk : flowing k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) (C : Conf D V F G A)
    {X : Window} (hX : Greenian X) (hDX : D ≤ X) {m : ℂ → ℝ} (hm : Harmonic (points X) m) (c : ℝ)
    {z : ℂ} {w : Window × Window} (hw : Pair (points D) w) (hz : z ∈ points w.1) :
    ∀ᵐ g ∂gffLaw X m, ∀ (U : Window) (h : Fld U), V ≤ U →
      restrictField w.2 g = pullAdd w.2 F (fun v => -chi k * A v) h →
      (codeO (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g)).map (atInfinity F) =
        codeO (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2) (restrictField (imW F w.2) h) := by
  have hO2 : points w.2 ⊆ points D := subset_closure.trans hw.sub
  have hzD : z ∈ points D := hO2 (hw.ins.2 (subset_closure hz))
  have hD : Greenian D := ⟨⟨z, hzD⟩, InteractingSLE.GFF.zbAdmissible_mono hDX hX.2⟩
  have hm0 : Harmonic (points D) (fun _ => (0 : ℝ)) := fun x _ => InnerProductSpace.harmonicAt_const 0
  have h1 := code_cov hk hF C hD hm0 c hw hz
  have h2 : ∀ᵐ g ∂gffLaw D (fun _ => (0 : ℝ)), (fun u : Fld w.2 =>
      (codeO (.flow k 0 0) z c w.1 w.2 u).map (atInfinity F) =
        codeO (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2)
          (pullAdd (imW F w.2) G (fun v => chi k * A (G v)) u)) (restrictField w.2 g) := by
    filter_upwards [h1] with g hg
    show (codeO (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g)).map (atInfinity F) = _
    rw [hg]
    congr 1
    have hp := C.homeo.points_imW hO2
    have hs : points (imW F w.2) ⊆ points V := by
      rw [hp]; rintro _ ⟨u, hu, rfl⟩; exact C.bij.mapsTo (hO2 hu)
    have hAG : ContinuousOn (fun v => chi k * A (G v)) (points V) :=
      continuousOn_const.mul (C.acont.comp C.gd.continuousOn C.gmaps)
    have hm' : MapsTo G (points (imW F w.2)) (points w.2) := fun v hv => by
      rw [hp] at hv; obtain ⟨u, hu, rfl⟩ := hv; rw [C.inv.1 (hO2 hu)]; exact hu
    have q1 := N4_6FieldCompose.pullAdd_comp (U := D) (V := V) (W := imW F w.2) (f := G)
      (g := fun v => v) (a := fun v => chi k * A (G v)) (b := fun _ => 0) C.gd C.gi C.gmaps hAG
      differentiableOn_id (injOn_id _) (fun v hv => hs hv) continuousOn_const g
    have q2 := N4_6FieldCompose.pullAdd_comp (U := D) (V := w.2) (W := imW F w.2) (f := fun v => v)
      (g := G) (a := fun _ => 0) (b := fun v => chi k * A (G v)) differentiableOn_id (injOn_id _)
      (fun v hv => hO2 hv) continuousOn_const (C.gd.mono hs) (C.gi.mono hs) hm' (hAG.mono hs) g
    rw [← N27_3Fin.pullAdd_self hs, ← N27_3Fin.pullAdd_self hO2, q1, q2]
    refine N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => ?_) g
    show chi k * A (G v) + 0 = 0 + chi k * A (G v)
    ring
  have h3 := ae_local hX hDX hm hm0 hw.cpt hw.sub ⟨z, hzD⟩ (p := fun u : Fld w.2 =>
      (codeO (.flow k 0 0) z c w.1 w.2 u).map (atInfinity F) =
        codeO (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2)
          (pullAdd (imW F w.2) G (fun v => chi k * A (G v)) u)) h2
  filter_upwards [h3] with g hg U h hU he
  have hg' : (codeO (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g)).map (atInfinity F) = _ := hg
  rw [hg', he, read_back C (chi k) hO2 hU h]

end Loc

end IGBlueprint.Lib.N43_1Fin
