import IGBlueprint.Lib.N79_1RulEgzLaw
import IGBlueprint.Lib.N79_1RulRaiPts
import IGBlueprint.Lib.N79_1RulLawCnd
import IGBlueprint.Lib.N27_3_FlatDiff
import IGBlueprint.Lib.N37_2FinHar

/-!
# Node 79.1, `EdgeZero` and `GrowZero`: the mean off the line, read on the ring

`ring_part`: a free field in a part `V` of the window is a free field in the part `ringOf I V` of the round ring, and the mean of the cut is
taken off. `ring_data`: for almost every field there is one law under which the ring field has in the ring off the line the free law with mean
`rest = g - physicalMean`; this mean grows at most like a logarithm, and the ring field has zero trace at both edges.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Egz

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N79_1Rul.Gro (ringW ringField ring_map ring_cont ring_meas mean_cont ringW_sub)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {p : PairParameters} {I : AnnularCut}

/-- The points of the ring which are read in `V`. -/
def ringOf (I : AnnularCut) (V : Window) : Window := win (points (ringW I) ∩ localCoord I.map ⁻¹' points V)

theorem points_ringOf (hI : I.marked) (V : Window) : points (ringOf I V) = points (ringW I) ∩ localCoord I.map ⁻¹' points V :=
  ((ring_map hI).1.continuousOn.isOpen_inter_preimage (ringW I).isOpen V.isOpen).interior_eq

theorem ringOf_le (I : AnnularCut) (V : Window) : ringOf I V ≤ ringW I := interior_subset.trans inter_subset_left

theorem ringOf_adm (I : AnnularCut) (V : Window) : LQGMetric.ZBAdmissible (ringOf I V) :=
  LQGMetric.zbAdmissible_of_isBounded (isBounded_ball.subset (Subset.trans (show points (ringOf I V) ⊆ points (ringW I) from ringOf_le I V) (ringW_sub I)))

theorem ringOf_map (hI : I.marked) {V : Window} (hV : V ≤ I.window) :
    IsConformalBijection (localCoord I.map) (points (ringOf I V)) (points V) := by
  have hc := ring_map hI
  rw [points_ringOf hI]
  refine ⟨hc.1.mono inter_subset_left, fun z hz => hz.2, hc.2.injOn.mono inter_subset_left, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hc.2.surjOn (hV hy)
  exact ⟨z, ⟨hz, hy⟩, rfl⟩

/-- `g` without the mean of the cut, on the ring. -/
def rest (p : PairParameters) (I : AnnularCut) (g : ℂ → ℝ) (z : ℂ) : ℝ := g (localCoord I.map z) + -I.physicalMean p (localCoord I.map z)

theorem rest_harm (hI : I.marked) {V : Window} (hV : V ≤ I.window) {g : ℂ → ℝ} (hg : Harmonic (points V) g) :
    Harmonic (points (ringOf I V)) (rest p I g) := fun z hz => by
  have hc := ringOf_map hI hV
  have h1 : AnalyticAt ℂ (localCoord I.map) z := hc.1.analyticAt ((ringOf I V).isOpen.mem_nhds hz)
  have h2 := hc.2.mapsTo hz
  exact (N4_1.harmonicAt_comp (hg _ h2) h1).add (N4_1.harmonicAt_comp (N79_1PosSta.harmonic_mean p hI _ (hV h2)) h1).neg

/-- **A free field in a part of the window, read on the ring.** -/
theorem ring_part (hI : I.marked) {V : Window} (hV : V ≤ I.window) {g : ℂ → ℝ} (hg : Harmonic (points V) g) {κ : Measure (Fld I.window)}
    (hκ : κ.map (restrictField V) = gffLaw V g) :
    (κ.map (ringField p I)).map (restrictField (ringOf I V)) = gffLaw (ringOf I V) (rest p I g) := by
  have hc := ringOf_map hI hV
  have hb : ContinuousOn (fun z => -I.physicalMean p (localCoord I.map z)) (points (ringOf I V)) := (ring_cont p hI).mono (ringOf_le I V)
  have hgc : ContinuousOn g (points V) := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
  have hVa : LQGMetric.ZBAdmissible V := InteractingSLE.GFF.zbAdmissible_mono hV (N79_1PosSta.greenian_window hI).2
  have h1 := N9_5Fin.pull_law hVa (ringOf_adm I V) hc hgc hb
  refine Eq.trans ?_ h1
  rw [← hκ, Measure.map_map (N9_5Fin.meas_pull hc hb) (N2_3R.measurable_restrictField hV),
    Measure.map_map (N2_3R.measurable_restrictField (ringOf_le I V)) (ring_meas p hI)]
  congr 1
  funext h
  show restrictField (ringOf I V) (ringField p I h) = pullAdd (ringOf I V) (localCoord I.map) _ (restrictField V h)
  rw [N27_3.pullAdd_restrict_any hc.2.mapsTo hV hc.1 hc.2.injOn hb h, N37_4Fin.restrict_pull (ringOf_le I V)]
  refine (N4_6FieldCompose.pullAdd_comp (ring_map hI).1 (ring_map hI).2.injOn (ring_map hI).2.mapsTo (ring_cont p hI)
    differentiableOn_id (fun _ _ _ _ e => e) (ringOf_le I V) continuousOn_const h).trans ?_
  exact N79_1PosSta.pull_congr (fun _ _ => rfl) (fun _ _ => add_zero _) h

/-- What is known of the mean `g` off the line `A`. -/
def Data (p : PairParameters) (I : AnnularCut) (A : Curve) (g : ℂ → ℝ) : Prop :=
  Harmonic (points (off I A)) g ∧
  N26_2.logBound (rest p I g) (points (ringOf I (off I A))) (points (ringOf I (off I A)))ᶜ ∧
  ∃ κ : Measure (Fld I.window), IsProbabilityMeasure κ ∧
    (κ.map (ringField p I)).map (restrictField (ringOf I (off I A))) = gffLaw (ringOf I (off I A)) (rest p I g) ∧
    ∀ b σ : ℝ, Edg.IsEdge I.modulus b σ → ∀ᵐ h ∂κ, Edg.EdgeTrace p I b σ h

theorem ring_data : InMean fun p I _ A g => Data p I A g := by
  intro p hp hL I hI hs hma second E hE M hM
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hle : ∀ h, seenOff I second E (line p I second h) ≤ I.window := fun h => by
    unfold seenOff
    split_ifs
    · exact off_le I _
    · exact bot_le
  obtain ⟨X, mX, R, K, hK, hlaw⟩ := cond_law (N79_1PosSta.greenian_window hI).2 aemeasurable_id hle hM
  obtain ⟨G, hG, hG1, hG2⟩ := Gro.exists_weight (Gro.ring_green hI) ((ringW_sub I).trans ball_subset_closedBall)
  have hRm := ring_meas p hI
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  have h1 : ∫⁻ h, G (ringField p I h) ∂I.gaussian p < ⊤ := by
    rw [← lintegral_map hG hRm, Gro.ring_law p hI]
    exact hG1
  have tr : ∀ {b σ : ℝ}, Edg.IsEdge I.modulus b σ → ∀ᵐ h ∂I.gaussian p, ∀ᵐ k ∂K (R h), Edg.EdgeTrace p I b σ k := fun he =>
    ae_of_ae_map hK.1 (Edg.given_ae hK (by rw [Measure.map_id]; exact Edg.trace_ae p hI he))
  have e0 : Edg.IsEdge I.modulus 0 1 := Or.inl ⟨rfl, rfl⟩
  have e1 : Edg.IsEdge I.modulus I.modulus (-1) := Or.inr ⟨rfl, rfl⟩
  filter_upwards [hlaw, ae_of_ae_map hK.1 (Gro.given_fin hK (hG.comp hRm) h1), tr e0, tr e1] with h a1 a2 t0 t1 hhE hhl
  obtain ⟨b1, b2, b3⟩ := a1
  have hoff : seenOff I second E (line p I second h) = off I (line p I second h) := ite_eq_left ⟨hhE, hhl⟩
  rw [hoff] at b2 b3
  have hpart := ring_part (p := p) hI (off_le I _) b2 b3
  refine ⟨b2, ?_, K (R h), b1, hpart, ?_⟩
  · exact hG2 _ ((Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 b1) (by rw [lintegral_map hG hRm]; exact a2.2) _ _ (ringOf_le I _)
      (ringOf_adm I _) (rest_harm hI (off_le I _) b2) hpart
  · rintro b σ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact t0
    · exact t1

end IGBlueprint.Lib.N79_1Rul.Egz
