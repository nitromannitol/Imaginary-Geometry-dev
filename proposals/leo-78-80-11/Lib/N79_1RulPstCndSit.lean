import IGBlueprint.Lib.N79_1RulPstCndDsk
import IGBlueprint.Lib.N79_1RulPstCndLim
import IGBlueprint.Lib.N79_1RulPstCndMea
import IGBlueprint.Lib.N79_1CmnCut

/-!
# `CondStep`: one held line and one disk

`Sit` collects what is known for almost every held line `A`, a disk `D` and a stop `S` under the conditional law `κ`. `Sit.disk_id`: on an event of
the stop on which the open set `O` is in the exterior, the field in the disk at a test in `O` is replaced by the mean and the variance, given the rest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1RulMov LQGMetric
open IGBlueprint.Lib.N25_1Fin (egau)
open IGBlueprint.Lib.N29_8Fin (bR)
open IGBlueprint.Lib.N44_2Fin (Fm)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open IGBlueprint.Lib.N79_1Rul.Rdg (seatW way_conf seat_le seat_split add_harm)
open SupercriticalConformalCovariance (IsConformalBijection)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- What is known at one stop: the path `X` up to the time `t` is the piece of the stop in the disk. -/
def At (D : Chamber) (C : Curve) (X : HalfPath) (t : ℝ≥0) : Prop :=
  X.valid ∧ Function.Injective X.η ∧ onward D C = (runTo X t).map D.chart

/-- One held line and one disk. -/
structure Sit (p : PairParameters) (I : AnnularCut) (second : Bool) (A : Curve) (D : Chamber) (a : ℂ → ℝ) (w : Word) (Lv : Set Curve)
    (E : ℕ → Set (Curve × Curve)) (M : ℕ → Fld I.window → Fld I.window) (W : Curve → ℝ) (κ : Measure (Fld I.window)) (S : Fld I.window → Curve) : Prop where
  prob : IsProbabilityMeasure κ
  mark : I.marked
  disk : D ∈ I.disks A second
  lift : Lift H (localCoord D.chart) a
  inj : InjOn (fun z => value (I.logPoint z)) (pt ⁻¹' D.U)
  comp : IsComp (points (off I A)) (seat I D)
  whole : E 0 = univ
  mean : AEMeasurable (M 0) κ
  pair : ∀ i j, ∀ T : Fld I.window → Curve, Measurable T → T =ᵐ[κ] S → ∀ G, MeasurableSet G →
    (∀ᵐ h ∂κ, T h ∈ G → tsupport (tfam I.window i : ℂ → ℝ) ⊆ points (offTwo I A (T h)) ∧ ∀ k, (A, T h) ∈ E k → M k h (tfam I.window i) = M 0 h (tfam I.window i)) →
      ∫ h in T ⁻¹' G, cis (h (tfam I.window i + tfam I.window j)) ∂κ = ∫ h in T ⁻¹' G, rhs (offTwo I A (T h)) (M 0 h) h (tfam I.window i) (tfam I.window j) ∂κ
  harm : ∀ᵐ h ∂κ, ∀ k, (A, S h) ∈ E k → HarmonicDist (M k h) (points (offTwo I A (S h)))
  val : ∀ᵐ h ∂κ, S h ∈ Lv → ∀ X t, At D (S h) X t → 0 < t ∧ (∀ z ∈ X.exterior t, place I D z ∈ points (offTwo I A (S h))) ∧
    W (S h) ∈ Icc (X.edge .left t) (X.edge .right t) ∧ (∀ d : ℝ≥0 → ℝ, X.driven d → W (S h) = d t) ∧
    ∀ k, (A, S h) ∈ E k → ∀ z ∈ X.exterior t, hvalue (M k h) (place I D z) + Rdg.add p I second D a z = X.forceMean p.q w (bR p.q w) t (W (S h)) 0 z

namespace Sit

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {A : Curve} {D : Chamber} {a : ℂ → ℝ} {w : Word} {Lv : Set Curve}
  {E : ℕ → Set (Curve × Curve)} {M : ℕ → Fld I.window → Fld I.window} {W : Curve → ℝ} {κ : Measure (Fld I.window)} {S : Fld I.window → Curve}

/-- The window of the disk. -/
abbrev box (T : Sit p I second A D a w Lv E M W κ S) : Window := seatW I A D T.comp

section
variable (T : Sit p I second A D a w Lv E M W κ S)
include T

theorem conf : IsConformalBijection (place I D) (hWin : Set ℂ) (T.box : Set ℂ) := way_conf T.mark T.disk T.inj T.comp

theorem box_le : T.box ≤ I.window := (seat_le (h := T.comp)).trans (off_le I A)

omit T in
theorem off_two (C : Curve) : offTwo I A C ≤ off I A := interior_mono fun _ hz => ⟨hz.1, fun h => hz.2 (image_mono subset_union_left h)⟩

theorem clo (C : Curve) : ∀ y ∈ points (offTwo I A C), y ∈ closure (points T.box) → y ∈ points T.box := fun y hy hy' => by
  by_contra h
  have h1 : IsOpen (points (off I A) \ points T.box) := seat_split (h := T.comp)
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy' _ h1 ⟨off_two C hy, h⟩
  exact hz.2 hz'

theorem hadd : Harmonic H (Rdg.add p I second D a) := add_harm T.mark T.disk T.lift

theorem hadd_cont : ContinuousOn (Rdg.add p I second D a) H := fun z hz => (T.hadd z hz).1.continuousAt.continuousWithinAt

/-- The field in the disk. -/
theorem read (h : Fld I.window) (φ : HTest) :
    readDisk p I second D a h φ = h (up T.conf I.window φ) + ∫ z, Rdg.add p I second D a z * φ z :=
  (up_rule T.conf T.box_le T.hadd_cont).1 h φ

/-- The path is off the preimage of the window off the two lines. -/
theorem off_track {C : Curve} {X : HalfPath} {t : ℝ≥0} (h : At D C X t) : Disjoint (pre (place I D) (offTwo I A C)) (X.track t) := by
  rw [disjoint_left]
  rintro z hz hz'
  have h1 : pt (place I D z) ∈ I.region \ (I.logPoint ∘ value) '' (A.trace ∪ C.trace) := interior_subset (s := pt ⁻¹' _) hz.2
  refine h1.2 ⟨D.chart (pt z), Or.inr ?_, ?_⟩
  · have h2 : D.chart (pt z) ∈ ((runTo X t).map D.chart).trace := by
      rw [(N7_4Fin.map_facts' ((chart_cont T.disk.2.1).mono (runTo_half h.1 t))).2.2, runTo_track h.1]
      exact ⟨_, mem_image_of_mem _ hz', rfl⟩
    rw [← h.2.2] at h2
    have hf : D.first C ∈ Icc (0 : ℝ) 1 := first_mem C {D.enter}
    unfold onward at h2
    rw [N60_4Fin.part_tr C hf.1 hf.2 le_rfl] at h2
    obtain ⟨s, hs, e⟩ := h2
    exact ⟨s, ⟨hf.1.trans hs.1, hs.2⟩, e⟩
  · have h3 : localCoord D.chart z ∈ I.openStrip := Rdg.disk_strip T.disk ((Rdg.chart_conf T.disk).2.mapsTo hz.1)
    show I.logPoint (localCoord D.chart z) = pt (value (I.logPoint (localCoord D.chart z)))
    rw [← (N79_1Cmn.phys_props T.mark).2.1 _ h3]; rfl

/-- **One field, one stop**: the means, the exterior and the variance. -/
theorem one {h : Fld I.window} (hh : ∀ k, (A, S h) ∈ E k → HarmonicDist (M k h) (points (offTwo I A (S h)))) {X : HalfPath} {t : ℝ≥0} (hX : At D (S h) X t)
    (hin : ∀ z ∈ X.exterior t, place I D z ∈ points (offTwo I A (S h)))
    (hv : ∀ k, (A, S h) ∈ E k → ∀ z ∈ X.exterior t,
      hvalue (M k h) (place I D z) + Rdg.add p I second D a z = X.forceMean p.q w (bR p.q w) t (W (S h)) 0 z) :
    X.exterior t ⊆ pre (place I D) (offTwo I A (S h)) ∧
    (∀ k, (A, S h) ∈ E k → ∀ χ : Test I.window, tsupport (χ : ℂ → ℝ) ⊆ place I D '' X.exterior t → M k h χ = M 0 h χ) ∧
    (∀ φ : HTest, X.survives φ t → readDisk p I second D a (M 0 h) φ = Fm X p.q w (bR p.q w) t (W (S h)) φ) ∧
    (∀ φ : HTest, X.survives φ t → greenCov (pre (place I D) (offTwo I A (S h))) φ φ = greenCov (X.exterior t) φ φ) ∧
    HarmonicDist (readDisk p I second D a (M 0 h)) (pre (place I D) (offTwo I A (S h))) := by
  have h0 : (A, S h) ∈ E 0 := by rw [T.whole]; exact mem_univ _
  have hEH := N29_4Fin.ext_sub hX.1 t
  have hsub : X.exterior t ⊆ pre (place I D) (offTwo I A (S h)) := fun z hz => ⟨hEH hz, hin z hz⟩
  obtain ⟨k1, k2⟩ := pull_harm (U := I.window) T.conf T.box_le (offTwo_le A (S h)) T.hadd (hh 0 h0)
  refine ⟨hsub, fun k hk χ hχ => ?_, fun φ hφ => ?_, fun φ hφ => ?_, k1⟩
  · refine mean_same (offTwo_le A (S h)) (hh k hk) (hh 0 h0) (hχ.trans (by rintro _ ⟨z, hz, rfl⟩; exact hin z hz)) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hχ hy
    have := (hv k hk z hz).trans (hv 0 h0 z hz).symm
    linarith
  · have hφ' : tsupport (φ : ℂ → ℝ) ⊆ X.exterior t := hφ
    refine (k2 φ (hφ'.trans hsub)).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    show _ * φ z = _ * φ z
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [hv 0 h0 z (hφ' hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  · exact cov_ext hX.1 (pre_open T.conf _) (pre_sub _ _) hsub (T.off_track hX) hφ

end
end Sit
end IGBlueprint.Lib.N79_1RulPst
