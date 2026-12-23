import IGBlueprint.RealReadings
import IGBlueprint.Lib.N59_2FinHydro
import IGBlueprint.Lib.N59_2FinTip
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N17_2Window

/-!
# Node 59.2: slits given by curves

`tipArc_of`: an exposed tip gives a `TipArc` of the finite trace. `hydroAt_of`: the hydrodynamic data
of `Curve.halfCut`. `chart_of_curve`: the `Chart` of a curve with a fresh chart. `freshChart_of`: a
curve with an exposed tip that is a limit of the exterior has a fresh chart. `localRead_iff`: the
readings of `RealReadings` are local readings.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE InteractingSLE.HalfPlaneSep

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rfl

theorem continuousAt_value' {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  exact (OnePoint.continuousAt_coe).2 continuousAt_id

theorem preimage_pt {K : Set Sph} (hp : pole ∉ K) : pt ⁻¹' K = value '' K := by
  ext z
  constructor
  · exact fun h => ⟨pt z, h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    show pt (value x) ∈ K
    rwa [pt_value fun h => hp (h ▸ hx)]

theorem isCompact_preimage {K : Set Sph} (hK : IsCompact K) (hp : pole ∉ K) : IsCompact (pt ⁻¹' K) := by
  rw [preimage_pt hp]
  exact hK.image_of_continuousOn fun x hx =>
    (continuousAt_value' fun h => hp (h ▸ hx)).continuousWithinAt

variable {A : Curve}

theorem continuous_run (A : Curve) : Continuous A.run := N17_2Window.continuous_run A

theorem run_mem (A : Curve) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : A.run t ∈ A.trace := ⟨t, ⟨h0, h1⟩, rfl⟩

theorem pole_notMem (h : A.trace ⊆ closure half \ {pole}) : pole ∉ A.trace := fun h1 => (h h1).2 rfl

theorem isCompact_slit (h : A.trace ⊆ closure half \ {pole}) : IsCompact A.finiteTrace :=
  isCompact_preimage (isCompact_Icc.image (continuous_run A)) (pole_notMem h)

theorem closure_half_im {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  have h1 : IsClosed (pt '' {z : ℂ | z.im < 0})ᶜ := by
    refine IsOpen.isClosed_compl ?_
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  have h2 : closure half ⊆ (pt '' {z : ℂ | z.im < 0})ᶜ := by
    refine closure_minimal ?_ h1
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h3⟩
    rw [pt_inj h3] at hw'
    exact absurd (show 0 < w.im from hw) (not_lt.2 (le_of_lt hw'))
  by_contra h3
  exact h2 h ⟨z, not_le.1 h3, rfl⟩

theorem mem_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im :=
  ⟨fun ⟨w, hw, h⟩ => by rw [← pt_inj h]; exact hw, fun h => ⟨z, h, rfl⟩⟩

theorem slit_sub (h : A.trace ⊆ closure half \ {pole}) : A.finiteTrace ⊆ Hc := fun _ hz =>
  closure_half_im (h hz).1

theorem halfCut_eta (A : Curve) (t : ℝ≥0) : A.halfCut.η t = value (A.run t) := rfl

theorem track_eq (h : A.trace ⊆ closure half \ {pole}) : A.halfCut.η '' Icc 0 1 = A.finiteTrace := by
  unfold Curve.finiteTrace
  rw [preimage_pt (pole_notMem h)]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨A.run t, ⟨t, ⟨t.2, by exact_mod_cast ht.2⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨⟨t, ht.1⟩, ⟨zero_le, by exact_mod_cast ht.2⟩, rfl⟩

theorem run_ne_pole (h : A.trace ⊆ closure half \ {pole}) (t : ℝ) : A.run t ≠ pole := by
  rw [N17_2Window.run_eq]
  intro h1
  refine pole_notMem h (h1 ▸ ?_)
  exact ⟨(projIcc 0 1 zero_le_one t : unitInterval), (projIcc 0 1 zero_le_one t).2, by
    rw [N1_2.run_eq_rep]⟩

theorem continuous_eta (h : A.trace ⊆ closure half \ {pole}) : Continuous A.halfCut.η := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  exact ContinuousAt.comp (g := value) (f := fun t : ℝ≥0 => A.run t) (continuousAt_value' (run_ne_pole h _))
    ((continuous_run A).comp NNReal.continuous_coe).continuousAt

theorem run_im (h : A.trace ⊆ closure half \ {pole}) (t : ℝ) : 0 ≤ (value (A.run t)).im := by
  refine closure_half_im ?_
  rw [pt_value (run_ne_pole h t), N17_2Window.run_eq, ← N1_2.run_eq_rep]
  exact (h ⟨_, (projIcc 0 1 zero_le_one t).2, rfl⟩).1

theorem Kf_eq (h : A.trace ⊆ closure half \ {pole}) : N29_4Fin.Kf A.halfCut 1 = fillH A.finiteTrace := by
  unfold N29_4Fin.Kf; rw [track_eq h]

theorem hydroAt_of (h : A.trace ⊆ closure half \ {pole}) (h0 : (value A.start).im = 0) :
    HydroAt A.halfCut 1 := by
  have hc := continuous_eta h
  have hη0 : (A.halfCut.η 0).im = 0 := h0
  obtain ⟨hK, f, hf⟩ := HydroTrack.exists_isHydro_track hc 1 (fun s => run_im h s) hη0
  have hext : A.halfCut.exterior 1 = QuantumZipper.H \ N29_4Fin.Kf A.halfCut 1 := by
    unfold HalfPath.exterior HalfPath.track
    exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image hc 1)
  refine ⟨hK, hext, ?_⟩
  have hex : ∃ p : ℝ≥0 × SphereMap, A.halfCut.hydro 1 p.1 p.2 := ⟨(_, f), hf⟩
  have h1 : A.halfCut.hydro 1 (A.halfCut.cap 1) (A.halfCut.f 1) := Classical.epsilon_spec hex
  have h2 : Hydro.IsHydro (A.halfCut.exterior 1) (A.halfCut.cap 1) (A.halfCut.f 1) := h1
  rwa [hext] at h2

/-- The exterior of the slit. -/
def ext (A : Curve) : Set ℂ := H \ fillH A.finiteTrace

theorem ext_eq (h : A.trace ⊆ closure half \ {pole}) : H \ N29_4Fin.Kf A.halfCut 1 = ext A := by
  unfold ext; rw [Kf_eq h]

/-- The hydrodynamic chart in coordinates. -/
def hf (A : Curve) : ℂ → ℂ := localCoord A.hydroChart

theorem hydroChart_pt (hy : HydroAt A.halfCut 1) {z : ℂ} (hz : 0 ≤ z.im) :
    A.hydroChart (pt z) = pt (hf A z) := f_pt' hy hz

/-- **The chart of a curve with a fresh chart.** -/
theorem chart_of_curve (h : A.trace ⊆ closure half \ {pole}) (h0 : (value A.start).im = 0) {x : ℝ}
    (hx : A.freshChart x) :
    Chart (ext A) (value A.finish) x (hf A) (A.halfCut.g 1) A.hydroArg := by
  have hy := hydroAt_of h h0
  rw [← ext_eq h]
  refine chart_of_hydro hy ?_ fun y hy' => hx.2.2.2 y ?_
  · show value (A.hydroChart (pt x)) = _
    rw [show pt x = realPt x from rfl, hx.2.2.1]
  · show A.hydroChart (pt y) = _
    rw [hydroChart_pt hy (by simp), show hf A y = _ from hy', pt_value]
    exact fun h1 => pole_notMem h (h1 ▸ run_mem A zero_le_one le_rfl)

/-- The clock of `ofFun F`, on the real line. -/
theorem exists_clock {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) :
    ∃ φ : ℝ → ℝ, MonotoneOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      SurjOn φ (Icc 0 1) (Icc 0 1) ∧ φ 1 = 1 ∧ ∀ u ∈ Icc (0:ℝ) 1, (Curve.ofFun F).run (φ u) = F u := by
  obtain ⟨φ, h1, h2, h3⟩ := N5_2Fin.exists_clock hF
  have e : ∀ u (hu : u ∈ Icc (0:ℝ) 1), projIcc 0 1 zero_le_one u = ⟨u, hu⟩ := fun u hu =>
    projIcc_of_mem zero_le_one hu
  have h4 : SurjOn (fun u => (φ (projIcc 0 1 zero_le_one u) : ℝ)) (Icc 0 1) (Icc 0 1) := by
    intro s hs
    obtain ⟨u, hu⟩ := h2 ⟨s, hs⟩
    refine ⟨u, u.2, ?_⟩
    show ((φ (projIcc 0 1 zero_le_one (u:ℝ)) : ℝ)) = s
    rw [e _ u.2, hu]
  have h5 : MonotoneOn (fun u => (φ (projIcc 0 1 zero_le_one u) : ℝ)) (Icc 0 1) := by
    intro u hu v hv huv
    exact h1 (monotone_projIcc _ huv)
  refine ⟨fun u => φ (projIcc 0 1 zero_le_one u), h5, fun u _ => (φ _).2, h4, ?_, fun u hu => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := h4 (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    exact le_antisymm (φ _).2.2 (hu'.ge.trans (h5 hu ⟨zero_le_one, le_rfl⟩ hu.2))
  · show (Curve.ofFun F).run (φ (projIcc 0 1 zero_le_one u)) = F u
    rw [e u hu, h3]

theorem finish_part (A : Curve) (t : ℝ) : (A.part t 1).finish = A.finish := by
  unfold Curve.part
  obtain ⟨φ, -, -, -, h1, h2⟩ := exists_clock (F := fun s => A.run (t + (1 - t) * s))
    ((continuous_run A).comp (by fun_prop)).continuousOn
  have := h2 1 ⟨zero_le_one, le_rfl⟩
  rw [h1] at this
  simpa [Curve.finish] using this

theorem start_part (A : Curve) (t : ℝ) : (A.part t 1).start = A.run t := by
  unfold Curve.part
  rw [N4_3Rep.start_ofFun]
  · simp
  · exact ((continuous_run A).comp (by fun_prop)).continuousOn

/-- **An exposed tip.** -/
theorem tipArc_of (hA : A.exposedTip) : ∃ γ R, TipArc A.finiteTrace (value A.finish) γ R := by
  obtain ⟨h, hfin, htimes, t, ht, hs, htr, hdis⟩ := hA
  have hp := pole_notMem h
  set c := A.part t 1
  have hct : c.trace = A.run '' Icc t 1 := N15_1.trace_part A ht.1.le ht.2.le le_rfl
  have hcs : c.trace ⊆ A.trace := by
    rw [hct]; exact image_mono (Icc_subset_Icc ht.1.le le_rfl)
  have hcp : ∀ r ∈ Icc (0:ℝ) 1, c.run r ≠ pole := fun r hr h1 => hp (hcs (h1 ▸ ⟨r, hr, rfl⟩))
  have hR : A.run '' Icc 0 t ⊆ A.trace := image_mono (Icc_subset_Icc le_rfl ht.2.le)
  refine ⟨fun r => value (c.run r), pt ⁻¹' (A.run '' Icc 0 t),
    isCompact_preimage (isCompact_Icc.image (continuous_run A)) fun h1 => hp (hR h1), ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact ((continuousAt_value' (hcp r hr)).comp (continuous_run c).continuousAt).continuousWithinAt
  · intro r hr r' hr' h1
    refine hs hr hr' ?_
    rw [← pt_value (hcp r hr), ← pt_value (hcp r' hr')]
    exact congrArg pt h1
  · show value c.finish = _
    rw [finish_part A]
  · unfold Curve.finiteTrace
    have h2 : A.trace = A.run '' Icc 0 t ∪ c.trace := by
      rw [hct, ← image_union, Icc_union_Icc_eq_Icc ht.1.le ht.2.le]; rfl
    rw [h2, preimage_union]
    congr 1
    rw [preimage_pt fun h1 => hp (hcs h1)]
    unfold Curve.trace
    rw [image_image]
  · rintro r hr hr'
    have h3 : c.run r ∈ A.run '' Icc 0 t := by
      have : pt (value (c.run r)) ∈ A.run '' Icc 0 t := hr'
      rwa [pt_value (hcp r ⟨hr.1.le, hr.2⟩)] at this
    obtain ⟨x, hx, hx'⟩ : c.run r ∈ A.run '' Icc t 1 := hct ▸ ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩
    rcases hx.1.eq_or_lt with h4 | h4
    · have h5 : c.run r = c.run 0 := by
        rw [← hx', ← h4]; exact (start_part A t).symm
      exact hr.1.ne' (hs ⟨hr.1.le, hr.2⟩ ⟨le_rfl, zero_le_one⟩ h5)
    · exact Set.disjoint_left.1 hdis ⟨x, ⟨h4, hx.2⟩, hx'⟩ h3

theorem tip_mem (hA : A.exposedTip) : 0 < (value A.finish).im := by
  have h1 := hA.2.1
  rw [← pt_value fun h : A.finish = pole => pole_notMem hA.1 (h ▸ run_mem A zero_le_one le_rfl)] at h1
  exact mem_half.1 h1

/-- **Existence of a fresh chart.** -/
theorem freshChart_of (hA : A.exposedTip) (h0 : (value A.start).im = 0)
    (hcl : value A.finish ∈ closure (ext A)) : ∃ x, A.freshChart x := by
  have h := hA.1
  have hy := hydroAt_of h h0
  obtain ⟨γ, R, hT⟩ := tipArc_of hA
  obtain ⟨M, hM⟩ := bdd_at hy
  have hc := cont_at hy
  have hbij := (conf_at hy).2
  rw [show QuantumZipper.H \ N29_4Fin.Kf A.halfCut 1 = ext A from ext_eq h] at hbij
  have hEo : IsOpen (ext A) := by rw [← ext_eq h]; exact hy.hull.isOpen
  set g := Function.invFunOn (hf A) H
  have hgr : ∀ w ∈ ext A, hf A (g w) = w := fun w hw => Function.invFunOn_eq (hbij.surjOn hw)
  have hgm : MapsTo g (ext A) H := fun w hw => Function.invFunOn_mem (hbij.surjOn hw)
  have hgl : ∀ z ∈ H, g (hf A z) = z := fun z hz => hbij.injOn.leftInvOn_invFunOn hz
  have hgc : ContinuousOn g (ext A) := by
    have h1 : ∀ w ∈ ext A, g w = N29_4Fin.Gf A.halfCut 1 w := fun w hw => by
      have := Gf_f hy (hgm hw)
      rw [show localCoord (A.halfCut.f 1) (g w) = w from hgr w hw] at this
      exact this.symm
    refine ContinuousOn.congr ?_ h1
    rw [← ext_eq h]
    exact (mapOut_at hy).1.1.continuousOn
  have hmem : value A.finish ∈ A.finiteTrace := hT.mem
  obtain ⟨x, hx, -⟩ := exists_access (f := hf A) (g := g) (T := univ) hmem hT.isCompact hc hgm hgr
    hbij.mapsTo hM isClosed_univ fun δ hδ => by
      obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 hcl δ hδ
      exact ⟨w, by rw [mem_ball, dist_comm]; exact hwd, hw, mem_univ _⟩
  have hfin : A.finish ≠ pole := fun h1 => pole_notMem h (h1 ▸ run_mem A zero_le_one le_rfl)
  refine ⟨x, hA, ?_, ?_, fun y hy' => ?_⟩
  · unfold HalfPath.hydro
    rw [hy.ext]
    exact hy.hydro
  · show A.hydroChart (pt x) = _
    rw [hydroChart_pt hy (by simp), hx, pt_value hfin]
  · refine single_access hT (tip_mem hA) hc (conf_at hy).1 hgc hgm hgl hgr hbij.mapsTo hM ?_ hx
    show value (A.hydroChart (pt y)) = _
    rw [show pt y = realPt y from rfl, hy']

theorem ext_isOpen (h : A.trace ⊆ closure half \ {pole}) (h0 : (value A.start).im = 0) :
    IsOpen (ext A) := by rw [← ext_eq h]; exact (hydroAt_of h h0).hull.isOpen

end IGBlueprint.Lib.N59_2Fin
