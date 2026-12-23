import IGBlueprint.Lib.N79_1RulRdgPrt
import IGBlueprint.Lib.N79_1RulLawPts
import IGBlueprint.Lib.N79_1RulCht
import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N79_1PosStaPul
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N24_2FinInit
import IGBlueprint.Lib.N4_1CorrA

/-!
# `ReadStep` (step 1b of node 79.1)

A disk `D` of the line, read in the physical window, is a component `seatW I D` of the window off the line. The map `way I D` from the
half-plane onto it is conformal. The field read in the chart of `D` is the pull back of the field in this component. So `readStep` follows
from `part_law`, `part_indep` and conformal invariance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Rdg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law LQGMetric SupercriticalConformalCovariance
open IGBlueprint.Lib.N79_1PosSta (E)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- The half-plane chart of a disk, in the coordinate of the strip. -/
theorem chart_conf (hD : D ∈ I.disks A second) : IsConformalBijection (localCoord D.chart) H (pt ⁻¹' D.U) := by
  have hc := (chart_strip hD.2.1).1.1.1
  have hs : ∀ x ∈ D.U, x = pt (value x) := fun x hx => by
    obtain ⟨y, -, h2⟩ := hD.1
    rw [h2] at hx
    obtain ⟨u, -, h3⟩ := (connectedComponentIn_subset _ _ hx).1
    rw [← h3]; rfl
  have hU : ∀ z ∈ H, D.chart (pt z) ∈ D.U := fun z hz => hc.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hv : ∀ z ∈ H, pt (localCoord D.chart z) = D.chart (pt z) := fun z hz => (hs _ (hU z hz)).symm
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz y hy h => ?_, fun u hu => ?_⟩
  · exact (hc.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [hs _ (hU z hz)]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  · show pt (localCoord D.chart z) ∈ D.U
    rw [hv z hz]; exact hU z hz
  · exact OnePoint.coe_injective (hc.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨y, hy, rfl⟩ ((hv z hz).symm.trans ((congrArg pt h).trans (hv y hy))))
  · obtain ⟨_, ⟨z, hz, rfl⟩, h1⟩ := hc.2.2.1.surjOn (show pt u ∈ D.U from hu)
    refine ⟨z, hz, ?_⟩
    show value (D.chart (pt z)) = u
    rw [h1]; rfl

theorem disk_strip (hD : D ∈ I.disks A second) : pt ⁻¹' D.U ⊆ I.openStrip := fun u hu => by
  obtain ⟨y, -, h2⟩ := hD.1
  have hu' : pt u ∈ D.U := hu
  rw [h2] at hu'
  obtain ⟨v, hv, h3⟩ := (connectedComponentIn_subset _ _ hu').1
  rwa [← OnePoint.coe_injective h3]

/-- The map from the half-plane into the physical window. -/
def way (I : AnnularCut) (D : Chamber) (z : ℂ) : ℂ := localCoord (I.logPoint ∘ value) (localCoord D.chart z)

/-- The disk in the physical window, as a window. -/
def seatW (I : AnnularCut) (A : Curve) (D : Chamber) (h : IsComp (points (off I A)) (seat I D)) : Window :=
  ⟨seat I D, by obtain ⟨z, -, e⟩ := h; rw [e]; exact (off I A).isOpen.connectedComponentIn⟩

theorem seat_le {h : IsComp (points (off I A)) (seat I D)} : seatW I A D h ≤ off I A := by
  obtain ⟨z, -, e⟩ := h
  show seat I D ⊆ _
  rw [e]; exact connectedComponentIn_subset _ _

theorem seat_split {h : IsComp (points (off I A)) (seat I D)} : IsOpen (points (off I A) \ points (seatW I A D h)) := by
  obtain ⟨z, -, e⟩ := h
  show IsOpen (points (off I A) \ seat I D)
  rw [e]; exact N24_2Fin.isOpen_diff_comp (off I A).isOpen z

theorem way_conf (hI : I.marked) (hD : D ∈ I.disks A second) (hi : InjOn (fun z => value (I.logPoint z)) (pt ⁻¹' D.U))
    (h : IsComp (points (off I A)) (seat I D)) : IsConformalBijection (way I D) hWin (seatW I A D h) := by
  obtain ⟨h1, h2⟩ := chart_conf hD
  have h3 : BijOn (E I) (pt ⁻¹' D.U) (seat I D) := hi.bijOn_image
  exact ⟨((N79_1PosSta.map_facts hI).1.mono (disk_strip hD)).comp h1 h2.mapsTo, h3.comp h2⟩

/-- What is added to the field in the chart. -/
def add (p : PairParameters) (I : AnnularCut) (second : Bool) (D : Chamber) (a : ℂ → ℝ) (z : ℂ) : ℝ :=
  let w := localCoord D.chart z;
  -AnnularCut.γ p*(I.diskLift w).im - chi p.q*I.diskTurn w - chi p.q*a z + (if second then p.d else 0)

theorem isOpen_H : IsOpen H := hWin.isOpen

theorem add_harm (hI : I.marked) (hD : D ∈ I.disks A second) {a : ℂ → ℝ} (ha : Lift H (localCoord D.chart) a) :
    Harmonic H (add p I second D a) := by
  obtain ⟨h1, h2⟩ := chart_conf hD
  obtain ⟨-, t2, t3, -⟩ := N79_1PosSta.turn_facts hI
  intro z hz
  have hm := disk_strip hD (h2.mapsTo hz)
  have hf := h1.analyticAt (isOpen_H.mem_nhds hz)
  have e1 := N4_1.harmonicAt_comp (t2 _ hm) hf
  have e2 := N4_1.harmonicAt_comp (t3 _ hm) hf
  have e3 := N4_1.harmonicOnNhd_lift isOpen_H h1 ha z hz
  have e := (((e1.const_smul (c := -AnnularCut.γ p)).sub (e2.const_smul (c := chi p.q))).sub (e3.const_smul (c := chi p.q))).add
    (InnerProductSpace.harmonicAt_const (if second then p.d else 0))
  exact e

theorem cont_of {u : ℂ → ℝ} {S : Set ℂ} (h : Harmonic S u) : ContinuousOn u S := fun z hz => (h z hz).1.continuousAt.continuousWithinAt

/-- The field read in the chart depends only on the field in the disk. -/
theorem read_eq (hI : I.marked) (hD : D ∈ I.disks A second) (hi : InjOn (fun z => value (I.logPoint z)) (pt ⁻¹' D.U))
    (h : IsComp (points (off I A)) (seat I D)) {a : ℂ → ℝ} (ha : Lift H (localCoord D.chart) a) (T : Fld I.window) :
    readDisk p I second D a T = pullAdd hWin (way I D) (add p I second D a) (restrictField (seatW I A D h) T) := by
  have hc := way_conf hI hD hi h
  have hg : ContinuousOn (add p I second D a) (points hWin) := cont_of (add_harm hI hD ha)
  have hle : seatW I A D h ≤ I.window := seat_le.trans (interior_mono fun _ hz => hz.1)
  obtain ⟨P, h1, h2, -, h4⟩ := N4_6FieldCompose.pullAdd_rule (U := I.window) hc.1 hc.2.injOn (fun z hz => hle (hc.2.mapsTo hz)) hg
  obtain ⟨Q, k1, k2, -, k4⟩ := N4_6FieldCompose.pullAdd_rule (U := seatW I A D h) hc.1 hc.2.injOn hc.2.mapsTo hg
  refine N25_2.fld_ext fun φ => ?_
  show pullAdd hWin (way I D) (add p I second D a) T φ = _
  rw [h2, k2, N37_4Fin.part_apply hle]
  congr 2
  ext y
  rw [InteractingSLE.GFF.coe_testIncl hle]
  by_cases hy : y ∈ way I D '' points hWin
  · obtain ⟨z, hz, rfl⟩ := hy
    exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hc.1 hc.2.injOn hz)))
      ((h4 φ z hz).trans (k4 φ z hz).symm)
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hy (h1 φ h'), image_eq_zero_of_notMem_tsupport fun h' => hy (k1 φ h')]

/-- **From the law off the line to the laws in the disks.** -/
theorem readStep : ReadStep := by
  intro p I second A J M _ hI _ hM hJ hN a ha
  have hWU : off I A ≤ I.window := interior_mono fun _ hz => hz.1
  have hW : ZBAdmissible (off I A) := InteractingSLE.GFF.zbAdmissible_mono hWU (N79_1PosSta.greenian_window hI).2
  refine ⟨fun D z => M (way I D z) + add p I second D (a D) z, fun D hD => ⟨?_, ?_⟩, fun D₀ hD₀ => ?_⟩
  · obtain ⟨hi, hc⟩ := hN.1 D hD
    have hw := way_conf hI hD hi hc
    intro z hz
    have e1 := N4_1.harmonicAt_comp (hM _ (seat_le (h := hc) (hw.2.mapsTo hz))) (hw.1.analyticAt (isOpen_H.mem_nhds hz))
    exact e1.add (add_harm hI hD (ha D hD) z hz)
  · obtain ⟨hi, hc⟩ := hN.1 D hD
    have hw := way_conf hI hD hi hc
    have hg : ContinuousOn (add p I second D (a D)) (points hWin) := cont_of (add_harm hI hD (ha D hD))
    have hle : seatW I A D hc ≤ I.window := seat_le.trans hWU
    have h1 := part_law hWU hW hM hJ (seat_le (h := hc)) seat_split
    have hm := N9_5Fin.meas_pull hw hg
    have hr := N2_3R.measurable_restrictField hle
    have e : readDisk p I second D (a D) = pullAdd hWin (way I D) (add p I second D (a D)) ∘ restrictField (seatW I A D hc) :=
      funext (read_eq hI hD hi hc (ha D hD))
    rw [e]
    refine ⟨(hm.comp hr).aemeasurable, ?_⟩
    rw [← Measure.map_map hm hr, h1.2]
    exact N9_5Fin.pull_law (InteractingSLE.GFF.zbAdmissible_mono seat_le hW) N7_1F.hWin_adm hw
      ((cont_of hM).mono (seat_le (h := hc))) hg
  · have hd : ∀ D : {D // D ∈ complete I A second ∨ D = D₀}, D.1 ∈ I.disks A second := fun D =>
      D.2.elim (fun h => h.1) fun h => by rw [h]; exact hD₀.1
    have h1 := part_indep hWU hW hM hJ (fun D : {D // D ∈ complete I A second ∨ D = D₀} => seatW I A D.1 (hN.1 D.1 (hd D)).2)
      (fun D => seat_le) (fun D => seat_split) fun D C h => hN.2 D₀ hD₀ D.1 C.1 D.2 C.2 fun h' => h (Subtype.ext h')
    have h2 := h1.comp (fun D => pullAdd hWin (way I D.1) (add p I second D.1 (a D.1))) fun D =>
      N9_5Fin.meas_pull (way_conf hI (hd D) (hN.1 D.1 (hd D)).1 (hN.1 D.1 (hd D)).2) (cont_of (add_harm hI (hd D) (ha D.1 (hd D))))
    convert h2 using 2 with D
    exact funext (read_eq hI (hd D) (hN.1 D.1 (hd D)).1 (hN.1 D.1 (hd D)).2 (ha D.1 (hd D)))

end IGBlueprint.Lib.N79_1Rul.Rdg
