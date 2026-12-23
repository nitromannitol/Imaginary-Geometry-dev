import IGBlueprint.Lib.N79_1RulEdmFit
import IGBlueprint.Lib.N79_1RulLauFld
import IGBlueprint.Lib.N79_1RulLocAsm

/-!
# `EdgeMeanStep`

`edge_same`: two fields with `Fit` which agree off a compact set `K` have the same line of the edge, if the line of the first is off `K`.
`edgeMeanStep : EdgeMeanStep`: each line of the edge is a local set of the field of the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Edm

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut LQGMetric
open IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Loc IGBlueprint.Lib.N79_1Rul.Lau
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec halfDisc_eq mem_half)
open IGBlueprint.Lib.N79_1Edge (rot halfBall)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf Free read_off)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {j : Bool} {c ε y : ℝ} {K : Set ℂ} {g g' : Fld I.window}

/-- The points of the half disc which are not read in `K`. -/
def seen (I : AnnularCut) (c ε : ℝ) (K : Set ℂ) : Set ℂ := {ζ | ζ ∈ points (halfDisc c ε) ∧ -Complex.I * ζ ∈ Free I K}

/-- Fields which agree off `K` agree in the half disc off `K`. -/
theorem agree_of (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (hK : IsClosed K)
    (e : restrictField (N79_1Clo.off I K) g = restrictField (N79_1Clo.off I K) g') :
    Agree (seen I c ε K) (I.edgeField p g c ε) (I.edgeField p g' c ε) := by
  intro V hV hF
  have hm : 2 * ε < I.modulus := hε.trans_le (min_le_right _ _)
  have hball : points (halfDisc c ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [halfDisc_eq] at hz
    have hz := mem_half.1 hz
    exact mem_half.2 ⟨by linarith [hz.1], hz.2⟩
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) I.openStrip := fun w hw =>
    ((I.angle_of_harmonic p (N79_1PosSta.turn_facts hI).2.1 (N79_1PosSta.turn_facts hI).2.2.1) w hw).1.continuousAt.continuousWithinAt
  have hd := (N79_1PosSta.edge_diff (c := c) hI hm).mono hball
  have hi := (N79_1PosSta.edge_inj (c := c) hI hε).mono hball
  have hc : ContinuousOn (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) (points (halfDisc c ε)) :=
    (hang.comp (by fun_prop) fun ζ hζ => N79_1PosSta.in_strip hm (hball hζ)).add continuousOn_const
  have key : ∀ k : Fld I.window, restrictField V (I.edgeField p k c ε) = pullAdd V (fun ζ => N79_1PosSta.E I (-Complex.I*ζ))
      (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) (restrictField (N79_1Clo.off I K) k) := fun k => by
    refine (N21_2.restrictField_pullAdd (f := fun ζ => N79_1PosSta.E I (-Complex.I*ζ)) hV hd hi
      (fun ζ hζ => N79_1PosSta.maps_window hI (N79_1PosSta.in_strip hm (hball hζ))) hc k).trans ?_
    exact (N27_3.pullAdd_restrict_any (fun ζ hζ => N79_1Clo.maps_off hI hK (hF hζ).2) N79_1Clo.off_le (hd.mono hV) (hi.mono hV) (hc.mono hV) k).symm
  rw [key, key, e]

/-- **The deterministic step for a line of the edge.** -/
theorem edge_same (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (hy : |y - c| < ε) (hK : IsCompact K)
    (hx : Fit p I j c ε y (I.edgeField p g c ε)) (hx' : Fit p I j c ε y (I.edgeField p g' c ε))
    (e : restrictField (N79_1Clo.off I K) g = restrictField (N79_1Clo.off I K) g')
    (hw : K ⊆ points (off I (I.edgeLine p j c ε y g))) : I.edgeLine p j c ε y g = I.edgeLine p j c ε y g' := by
  have hm : 2 * ε < I.modulus := hε.trans_le (min_le_right _ _)
  rw [N79_1Clo.edgeLine_rot hx.base] at hw
  rw [N79_1Clo.edgeLine_rot hx.base, N79_1Clo.edgeLine_rot hx'.base]
  refine congrArg (Curve.map · rot) (same_line hy hx hx' (agree_of hI h0 hε hK.isClosed e) fun τ hτ v hv => ?_)
  set L := lineIn p I j c ε y (I.edgeField p g c ε) with hL
  have hτ' : τ ∈ unitInterval := ⟨hτ.1, hτ.2.le⟩
  have hvt : pt (-Complex.I * v) ∈ (L.map rot).trace := by
    rw [N30_2Trace.trace_map _ N79_1Edge.continuous_rot]
    exact ⟨pt v, ⟨τ, hτ', hv⟩, N79_1Edge.rot_pt v⟩
  have hoff : I.logPoint (-Complex.I * v) ∉ pt '' K := by
    rintro ⟨z, hz, e'⟩
    exact (interior_subset (s := pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' (L.map rot).trace)) (hw hz)).2 ⟨_, hvt, e'.symm⟩
  have hv' : 0 ≤ v.im ∧ ‖v + c‖ < ε := by
    obtain ⟨w, hw, e'⟩ := hx.base.live τ hτ
    obtain rfl : w = v := OnePoint.coe_injective (e'.trans hv)
    exact hw
  have hre : (-Complex.I * v).re = v.im := by simp
  have him : v.im ≤ ‖v + c‖ := by
    have := Complex.abs_im_le_norm (v + c)
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at this
    exact (le_abs_self _).trans this
  obtain ⟨N, hN, hNF⟩ := N79_1Clo.free_near hI hK (w := -Complex.I * v) (by rw [hre]; exact ⟨hv'.1, by linarith [hv'.2]⟩) hoff
  have hcont : Continuous fun ζ : ℂ => -Complex.I * ζ := by fun_prop
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds hN)
  refine ⟨r, hr, fun ζ hζ => ⟨hζ.2, hNF ⟨hrN hζ.1, ?_⟩⟩⟩
  refine N79_1PosSta.in_strip (c := c) hm ?_
  have h3 := hζ.2
  rw [halfDisc_eq] at h3
  have h3 := mem_half.1 h3
  exact mem_half.2 ⟨by linarith [h3.1], h3.2⟩

/-- A line of the edge is a random curve. -/
theorem aemeasurable_edge (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (hy : |y - c| < ε)
    (hW : (edgeWord p I j c ε y).ready) : AEMeasurable (I.edgeLine p j c ε y) (I.gaussian p) := by
  have h1 : Measurable fun g => (lineIn p I j c ε y (I.edgeField p g c ε)).map rot :=
    (N79_1PosSta.meas_map N79_1Edge.continuous_rot).comp ((N79_1Clo.lineIn_spec hp hy hW).1.comp (N79_1PosSta.edgeField_meas hI h0 hε))
  refine ⟨_, h1, ?_⟩
  filter_upwards [ae_fit hp hI h0 hε hy hW] with g hg
  exact N79_1Clo.edgeLine_rot hg.base

/-- **The window off a line of the edge has a mean.** -/
theorem edge_mean (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (hy : |y - c| < ε)
    (hW : (edgeWord p I j c ε y).ready) : ∃ N : Fld I.window → Fld I.window,
      LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => off I (I.edgeLine p j c ε y h)) N := by
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  set P := I.gaussian p with hPd
  set A : Fld I.window → Window := fun h => off I (I.edgeLine p j c ε y h) with hA
  have hAm : AEMeasurable A P := (measurable_offWindow hI).comp_aemeasurable (aemeasurable_edge hp hI h0 hε hy hW)
  have hbv := bg_valid (p := p) hI
  have hG := N79_1PosSta.greenian_window hI
  have hne : (bg p I).U ≠ ⊤ := fun e => N25_3Fin.not_adm_top (e ▸ hG.2 : LQGMetric.ZBAdmissible (⊤ : Window))
  have hal : ∀ x, (bg p I).allowed (A x) := fun x => ⟨off_le I _, fun h => absurd h hne⟩
  have hlaw : HasLawOn P (fun h => h) (bg p I).law := by
    refine ⟨aemeasurable_id, Measure.map_id.trans ?_⟩
    exact (ite_eq_right hne).symm
  have hfit : ∀ᵐ h ∂P, Fit p I j c ε y (I.edgeField p h c ε) := ae_fit hp hI h0 hε hy hW
  -- a Borel version
  set D : Fld I.window → Window := hAm.mk A with hD
  have hDm : Measurable D := hAm.measurable_mk
  have hDA : A =ᵐ[P] D := hAm.ae_eq_mk
  have hDal : ∀ᵐ x ∂P, (bg p I).allowed (D x) := hDA.mono fun x hx => hx ▸ hal x
  obtain ⟨C⟩ : Nonempty (N25_3Fin.Core (Background.proper I.window (I.physicalMean p)) P fun h => h) := by
    have hm := N79_1PosSta.harmonic_mean p hI
    have hmi : LocallyIntegrableOn (I.physicalMean p) (points I.window) :=
      hm.continuousOn.locallyIntegrableOn I.window.isOpen.measurableSet
    exact ⟨N25_3Fin.coreOf (N25_1Fin.fdProper hG hm (N25_2.gff_gffLaw hG.2 hmi)) fun φ => ⟨fun _ => ⟨0, by simp⟩, fun _ => trivial⟩⟩
  have hcont : N25_3Fin.Cont (bg p I) P (fun h => h) D := by
    refine fwd (Ω := Fld I.window) (P := P) (b := bg p I) (h := fun h => h) hbv C hDm hDal fun T hT B hB hBT => ?_
    refine far_of_known C hT fun K hK hKT => ?_
    have hnull : NullMeasurableSet {h | A h ∈ B} P := hAm.nullMeasurable hB
    obtain ⟨S, hS, hae⟩ := read_off (N2_3R.measurable_restrictField (N79_1Clo.off_le (I := I) (K := K))) hnull hfit
      fun x y hx hy' e hxB => by
        have hw : K ⊆ points (A x) := fun z hz => by
          by_contra hz'
          exact (hKT hz).2 (hBT _ hxB ⟨(hKT hz).1, hz'⟩)
        show off I _ ∈ B
        rw [← edge_same hI h0 hε hy hK hx hy' e hw]
        exact hxB
    refine ⟨S, hS, ?_⟩
    filter_upwards [hae, hDA] with x h1 h2
    refine h1.trans ?_
    show A x ∈ B ↔ D x ∈ B
    rw [h2]
  have hcD : Containment (bg p I) P (fun h => h) D := (N25_3Fin.containment_iff (Ω := Fld I.window) (P := P) (b := bg p I) (h := fun h => h) measurable_id hDm C.le).2 hcont
  -- the mean on the same space
  obtain ⟨D', hD', hDle', hAD', hcD'⟩ := N25_3.WindowVersion (Ω := Fld I.window) (P := P) (b := bg p I) hbv hlaw hDm.aemeasurable hDal hcD
  have had : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (if D' x = (bg p I).U then (⊥ : Window) else D' x) := by
    refine Eventually.of_forall fun x => InteractingSLE.GFF.zbAdmissible_mono ?_ hG.2
    split_ifs
    exacts [bot_le, hDle' x]
  obtain ⟨M, hM⟩ := N25_3.MaskedGerm (Ω := Fld I.window) (P := P) (b := bg p I) hbv hlaw hD' hDle' hcD' (fun h => absurd h hne) had
  have hR := N25_3.RestoreProper (Ω := Fld I.window) (P := P) (b := bg p I) hbv hlaw hD' hDle' hcD' hG hne (N79_1PosSta.harmonic_mean p hI) rfl hM
  exact ⟨_, N27_4.localMean_congr (b := bg p I) (hDA.trans hAD').symm (ae_eq_refl _) hR⟩

/-- **Each line of the edge is a local set.** -/
theorem edgeMeanStep : EdgeMeanStep := by
  intro p hp hL I hI hs hm second D hD
  exact edge_mean hp hI hD.1 hD.2.1 hD.2.2.1 hD.2.2.2

end IGBlueprint.Lib.N79_1Edm

#print axioms IGBlueprint.Lib.N79_1Edm.edgeMeanStep
