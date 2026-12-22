import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4TwoSlitChain
import IGBlueprint.Lib.N27_4_FarBranch
import IGBlueprint.Lib.N27_4_FarSecant
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N29_3
import IGBlueprint.Lib.N2_5Stage

/-!
# Node 27.4: the bearing of a full chord from an interior tip

After a positive time the secant angle of a simple chord from its tip is one continuous angle on the
complement of the filled prefix. Near infinity it is the principal angle of the point plus the
principal angle of the correction by the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

/-- The passage of a simple interior chord of the upper half plane. -/
theorem chord_passage_spec {k θ : ℝ} {S : Stage} (hg : S.generated)
    (hsi : S.path.Simple) (hint : MapsTo S.path.run (Ioo 0 1) half) :
    let v := boundaryPassage k θ S.path
    v.pos 0 = 0 ∧ ContinuousOn v.pos (Ico 0 1) ∧ liftedSecants (Ico 0 1) v.pos v.arg ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, v.arg 0 t = (v.pos t).arg := by
  intro v
  have hr0 : S.path.run 0 = pt 0 := by
    have h1 : S.path.run 0 = realPt 0 := N4_3Start.path_start hg
    rw [h1]
    show pt ((0 : ℝ) : ℂ) = pt 0
    rw [Complex.ofReal_zero]
  have hv0 : v.pos 0 = 0 := congrArg value hr0
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, S.path.run t ≠ pole ∧ 0 ≤ (value (S.path.run t)).im := fun t ht => by
    obtain ⟨z, hz, hze⟩ := hint ht
    rw [← hze]
    exact ⟨OnePoint.coe_ne_infty z, le_of_lt (show 0 < z.im from hz)⟩
  have hfin : ∀ t ∈ Ico (0 : ℝ) 1, S.path.run t ≠ pole := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hr0]
      exact OnePoint.coe_ne_infty 0
    · exact (hin t ⟨h, ht.2⟩).1
  obtain ⟨h1, h2, -⟩ := boundaryPassage_spec (k := k) (θ := θ) hfin (hsi.mono Ico_subset_Icc_self)
    (by rw [hr0]; exact Complex.zero_im) fun t ht => (hin t ht).2
  refine ⟨hv0, continuousOn_boundaryPassage_pos hfin, h1, fun t ht => ?_⟩
  have h3 : v.arg 0 t = (v.pos t - v.pos 0).arg := h2 t ht
  rw [h3, hv0, sub_zero]

/-- The clock value of a finite time lies before the end. -/
theorem cl_lt_one {S : Stage} (hg : S.generated) (hl : S.life = ⊤) (hch : halfChord S.path) (t : ℝ≥0) :
    StrongMarkov.cl S t < 1 := by
  refine lt_of_le_of_ne (StrongMarkov.cl_mem S t).2 fun h => ?_
  have h2 := run_cl_eq_pt_eta hg hl t
  rw [h, show S.path.run 1 = S.path.finish from rfl, hch.2.1] at h2
  exact OnePoint.coe_ne_infty _ h2.symm

/-- The complement of a hull has a continuous bearing from every point off it. -/
theorem hull_bearing {B : Set ℂ} (hB : IsHPHull B) {R : ℝ} {p : ℂ} (hR : 0 < R) (hp : 2 * ‖p‖ < R)
    (hpD : p ∉ H \ B) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) :
    ∃ A : ℂ → ℝ, ContinuousOn A (H \ B) ∧ (∀ z ∈ H \ B, ArgOf (A z) (z - p)) ∧
      ∀ z ∈ H, R < ‖z‖ → A z = farBearing p z := by
  have hm := (ConformalImage.isMapOut_mapOut hB).1
  have hS : IsOpen (QuantumZipper.H \ B) := hB.2.2.1
  let e := QuantumZipper.CA.univalentOPH hS hm.1 hm.2.injOn
  have himg : ConformalImage.mapOut B '' (QuantumZipper.H \ B) = QuantumZipper.H := hm.2.image_eq
  have ht : e.target = QuantumZipper.H := himg
  have hc : ContinuousOn e.symm H := by
    have h1 := e.continuousOn_symm
    rw [ht] at h1
    exact h1
  have hmaps : MapsTo e.symm H (H \ B) := fun w hw => by
    have h1 : w ∈ e.target := by
      rw [ht]
      exact hw
    exact e.map_target h1
  refine slit_bearing (F := e.symm) (G := ConformalImage.mapOut B) hR hp hpD ?_ hc hmaps
    hm.1.continuousOn hm.2.mapsTo fun z hz => ?_
  · rintro z ⟨hz, hzR⟩
    exact ⟨hz, fun h => absurd (hBR z h) (not_le.2 hzR)⟩
  · exact QuantumZipper.CA.univalentOPH_symm_apply_apply hS hm.1 hm.2.injOn hz

theorem full_bearing {k θ : ℝ} {S : Stage} {s : ℝ≥0}
    (hS : S.generated ∧ Continuous S.W ∧ S.W 0 = 0 ∧ S.life = ⊤ ∧
      S.path.Simple ∧ halfChord S.path ∧ MapsTo S.path.run (Ioo 0 1) half) (hs : 0 < s) :
    let D := H \ InteractingSLE.fillH (S.track s)
    let v := boundaryPassage k θ S.path
    ∃ (R : ℝ) (A : ℂ → ℝ), 2 * ‖S.η s‖ < R ∧ ContinuousOn A D ∧
      (∀ z ∈ D, ArgOf (A z) (z - S.η s)) ∧
      (∀ z ∈ H, R < ‖z‖ → A z = farBearing (S.η s) z) ∧
      ∀ t ∈ Ioo (StrongMarkov.cl S s) 1, v.arg (StrongMarkov.cl S s) t = A (v.pos t) := by
  intro D v
  obtain ⟨hg, hW, h0, hl, hsi, hch, hint⟩ := hS
  obtain ⟨hv0, hvc, hvl, hvr⟩ := chord_passage_spec (k := k) (θ := θ) hg hsi hint
  have hcm := cl_strictMono_of_eta_inj hg hW h0 hl
  have hpos : ∀ t : ℝ≥0, v.pos (StrongMarkov.cl S t) = S.η t := fun t =>
    congrArg value (run_cl_eq_pt_eta hg hl t)
  have hη0 : S.η 0 = 0 := hg.1.1
  have hB : IsHPHull (InteractingSLE.fillH (S.track s)) :=
    N29_3.isHPHull (N2_5.continuous_eta_of_generated hg) hη0 s
  have htip : S.η s ∉ D := fun h =>
    h.2 (inter_subset_fillH ⟨eta_mem_H_of_pos hg hW h0 hl hsi hch hint hs, s, ⟨zero_le, le_rfl⟩, rfl⟩)
  obtain ⟨M, hM⟩ := hB.2.1.exists_norm_le
  let R : ℝ := max M (2 * ‖S.η s‖) + 1
  have hRM : M < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hRp : 2 * ‖S.η s‖ < R := (le_max_right _ _).trans_lt (lt_add_one _)
  have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hRp
  obtain ⟨A, hAc, hAl, hAf⟩ := hull_bearing hB hR0 hRp htip fun z hz => (hM z hz).trans hRM.le
  refine ⟨R, A, hRp, hAc, hAl, hAf, fun t ht => ?_⟩
  have hq0 : 0 ≤ StrongMarkov.cl S s := (StrongMarkov.cl_mem S s).1
  have hq : StrongMarkov.cl S s ∈ Ico (0 : ℝ) 1 := ⟨hq0, cl_lt_one hg hl hch s⟩
  have htail : MapsTo v.pos (Ioo (StrongMarkov.cl S s) 1) D := fun r hr => by
    obtain ⟨u, -, hcu, hru⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW h0
      (by rw [hl]; exact ENNReal.zero_lt_top) (t := r) ⟨hq0.trans hr.1.le, hr.2⟩
    have h1 : v.pos r = S.η u := congrArg value hru
    rw [h1]
    refine tail_subset_compl_fillH hg hW h0 hl hsi hch hint u (hcm.lt_iff_lt.1 ?_)
    rw [hcu]
    exact hr.1
  have hcpt : IsCompact (v.pos '' Icc 0 (StrongMarkov.cl S s)) :=
    isCompact_Icc.image_of_continuousOn (hvc.mono fun r hr => ⟨hr.1, hr.2.trans_lt hq.2⟩)
  obtain ⟨M', hM'⟩ := hcpt.isBounded.exists_norm_le
  have hfar : ∃ u : ℝ≥0, s < u ∧ max R (2 * M') < ‖S.η u‖ := by
    by_contra hcon
    push Not at hcon
    refine not_isBounded_eta_Ioi hg hl s (isBounded_iff_forall_norm_le.2 ⟨max R (2 * M'), ?_⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact hcon u hu
  obtain ⟨u, hsu, hu⟩ := hfar
  have h2 : ∀ z ∈ D, ArgOf (A z) (z - v.pos (StrongMarkov.cl S s)) := fun z hz => by
    rw [hpos s]
    exact hAl z hz
  have h3 : ∀ z ∈ H, R < ‖z‖ → A z = farBearing (v.pos (StrongMarkov.cl S s)) z := fun z hz h => by
    rw [hpos s]
    exact hAf z hz h
  refine tail_bearing hq ht hvc hv0 hvl hvr htail hAc h2 h3
    ⟨StrongMarkov.cl S u, ⟨hcm hsu, cl_lt_one hg hl hch u⟩, ?_, ?_, fun r hr => ?_⟩
  · rw [hpos u]
    exact eta_mem_H_of_pos hg hW h0 hl hsi hch hint (hs.trans hsu)
  · rw [hpos u]
    exact (le_max_left _ _).trans_lt hu
  · rw [hpos u]
    have h4 := hM' (v.pos r) ⟨r, hr, rfl⟩
    have h5 := (le_max_right R (2 * M')).trans_lt hu
    linarith

end IGBlueprint.Lib.N27_4
