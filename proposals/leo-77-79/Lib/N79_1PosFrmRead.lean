import IGBlueprint.Lib.N79_1PosFrmGeo
import IGBlueprint.Lib.N79_1PosFrmSec
import IGBlueprint.Lib.N79_1PosStaPul
import IGBlueprint.Lib.N79_1PosFldShf

/-!
# `RemainderStep` of 79.1: the reading of the field of the strip

`read_eq`: the field of the strip, read in band `j` with the angle of line `j`, is the pull back of the two parts of the centred field plus
`stripMean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N79_1Pos IGBlueprint.Lib.N79_1Pos.Fld LQGMetric InteractingSLE.GFF
open IGBlueprint.Lib.N4_1 (imgWin bij_imgWin pullAdd_eq_pull pull_rep distPullback_add' restrictField_add restrictField_regular)
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N79_1PosSta (E cover back points_window maps_window harmonic_mean read_mean turn_facts pull_shift)
open IGBlueprint.Lib.N80_3Fin (RibbonFits)
open IGBlueprint.Lib.N25_2 (fld_ext regular_apply)

variable {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {p : PairParameters}

theorem reg_sum {U : Window} {a b c : ℂ → ℝ} (ha : LocallyIntegrableOn a (points U)) (hb : LocallyIntegrableOn b (points U))
    (hc : LocallyIntegrableOn c (points U)) (h : ∀ z ∈ points U, a z + b z = c z) : regular U a + regular U b = regular U c := by
  refine fld_ext fun φ => ?_
  show regular U a φ + regular U b φ = regular U c φ
  rw [regular_apply ha, regular_apply hb, regular_apply hc, ← integral_add (N4_1.integrable_mul_test_locW ha φ)
    (N4_1.integrable_mul_test_locW hb φ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ points U
  · simp only [← h z hz]; ring
  · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
    simp only [h0, mul_zero, add_zero]

theorem win_wide (hη : 0 < η) (hs : 0 < I.modulus) (j : Bool) : bandWin I m η j ≤ wide I m η j := band_le hs (by linarith)

theorem wide_le (j : Bool) : wide I m η j ≤ bands I m η := wide_bands j

/-- The zero boundary part, read in the two bands. -/
def zer (H : Rd I.modulus (N79_1PosSta.E I) (back I) I.window (bands I m η)) (v : Fld I.window) : Fld (bands I m η) :=
  distPullback H.bij (restrictDist H.W v)

theorem loc_mean (hI : I.marked) : LocallyIntegrableOn (I.physicalMean p) (points I.window) :=
  (harm_cont (harmonic_mean p hI)).locallyIntegrableOn I.window.isOpen.measurableSet

theorem read_eq (hI : I.marked) (hη : 0 < η) (H : Rd I.modulus (N79_1PosSta.E I) (back I) I.window (bands I m η)) (j : Bool)
    (T v : Fld I.window) :
    stripRead p I j (bandWin I m η j) T = restrictField (bandWin I m η j) (restrictField (wide I m η j) (zer H v)) +
      restrictField (bandWin I m η j) (distPullback H.bij (restrictDist H.W (T - regular I.window (I.physicalMean p) - v))) +
      regular (bandWin I m η j) (stripMean p I j) := by
  have hs : 0 < I.modulus := hI.2.2.2.1
  set V := bandWin I m η j with hV
  set M := I.physicalMean p with hM
  have hVw : V ≤ wide I m η j := win_wide hη hs j
  have hVO : V ≤ bands I m η := hVw.trans (wide_le j)
  have hVs : points V ⊆ I.openStrip := fun z hz => H.sub (hVO hz)
  obtain ⟨-, t2, t3, -⟩ := turn_facts hI
  have hd := H.cov.diff.mono H.sub
  -- the functions
  set a : ℂ → ℝ := fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w with ha
  have hac : ContinuousOn a (points V) :=
    ((continuousOn_const.mul (harm_cont t2)).sub (continuousOn_const.mul (harm_cont t3))).mono hVs
  have hMc : ContinuousOn (fun z => M (E I z)) (points (bands I m η)) :=
    (harm_cont (harmonic_mean p hI)).comp hd.continuousOn fun z hz => maps_window hI (H.sub hz)
  have l1 : LocallyIntegrableOn (fun z => M (E I z)) (points (bands I m η)) := hMc.locallyIntegrableOn (bands I m η).isOpen.measurableSet
  have l2 : LocallyIntegrableOn (fun z => M (E I z)) (points V) := l1.mono_set hVO
  have l3 : LocallyIntegrableOn (fun z => a z + turn p j) (points V) :=
    (hac.add continuousOn_const).locallyIntegrableOn V.isOpen.measurableSet
  have hsum : ∀ z ∈ points V, M (E I z) + (a z + turn p j) = stripMean p I j z := fun z hz => by
    have h1 := read_mean p hI (hVs hz)
    have h2 : M (E I z) - γ p * (I.diskLift z).im - chi p.q * I.diskTurn z = I.regularMean p z - γ p * z.im := h1
    simp only [ha, stripMean]
    linarith
  have l4 : LocallyIntegrableOn (stripMean p I j) (points V) :=
    ContinuousOn.locallyIntegrableOn (((hMc.mono hVO).add (hac.add continuousOn_const)).congr fun z hz => (hsum z hz).symm)
      V.isOpen.measurableSet
  -- the reading
  have r1 : stripRead p I j V T = pullAdd V (E I) (fun z => a z + turn p j) T :=
    pull_shift (hd.mono hVO) (H.inj.mono hVO) (fun z hz => maps_window hI (hVs hz)) hac _ T
  have r2 := pullAdd_eq_pull (Ob := V) hd H.inj H.le hVO (fun z hz => H.cov.deriv_ne_zero (H.sub hz)) l3 T
  have r3 : restrictDist H.W T = restrictDist H.W v + restrictDist H.W (T - regular I.window M - v) + restrictDist H.W (regular I.window M) := by
    rw [← N25_2.restrictDist_add, ← N25_2.restrictDist_add]; congr 1; abel
  have r4 : distPullback H.bij (restrictDist H.W (regular I.window M)) = regular (bands I m η) fun z => M (E I z) := by
    have hk : ∀ φ : Test H.W, restrictDist H.W (regular I.window M) φ = ∫ y, M y * φ y := fun φ => by
      rw [restrictDist_apply, regular_apply (loc_mean hI), coe_testIncl H.le]
    exact pull_rep hd H.inj hk l1
  rw [r1, r2]
  show restrictField V (distPullback H.bij (restrictDist H.W T)) + _ = _
  have r5 : distPullback H.bij (restrictDist H.W T) = zer H v + distPullback H.bij (restrictDist H.W (T - regular I.window M - v)) +
      regular (bands I m η) fun z => M (E I z) := by
    rw [r3, ← r4]; exact fld_ext fun _ => rfl
  rw [r5, restrictField_add hVO, restrictField_add hVO, restrictField_regular hVO l1, add_assoc, reg_sum l2 l3 l4 hsum,
    N31_1Fin.restr_restr (wide_le j) hVw]

end IGBlueprint.Lib.N79_1Pos.Frm
