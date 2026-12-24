import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N30_2FinPln
import IGBlueprint.Lib.N30_2FinC1
import IGBlueprint.Lib.N30_2FinC2
import IGBlueprint.Lib.N30_2FinFine
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N26_1FinRead

/-!
# The mean in the plane is read from the record, up to multiples of the period

A field in the whole plane, defined modulo multiples of a period `r`, is split at a random compact set `K (R x)`
which is read from a record `R x`: a mean `M x`, harmonic off the set, plus a field with zero boundary values off
the set. Suppose that for any two samples with the same record the difference of the means tends, at the set, to
one fixed integer multiple of the period, the same integer in every component of the complement. Then the mean,
taken modulo multiples of the period, is a measurable function of the record.

The proof shifts the first mean by the integer multiple of the period. The shifted mean and the second mean are
both conditional means in the plane with the good properties given by the library, and their difference tends to
zero at the set in every component, so the uniqueness theorem in the plane makes them equal. Hence the two means
agree modulo the period, and a map which is determined by the record off a null set factors measurably through it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-- **The plane.** The mean up to multiples of the period is a measurable function of the record. -/
theorem read_of_near_plane {r : ℝ} (hr : 0 < r)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hP : N22_1Fin.StdAe P)
    {h M : Ω → PlaneField} (hh : HasLawOn P h (Background.plane r).law)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : Ω → X} (hR : AEMeasurable R P) {A : Ω → Window}
    (hM : SplitMean (Background.plane r) P (readSigma P fun x => (R x, (Gauge.turns r).pin (M x))) h A M)
    {K : X → Set ℂ}
    (hA : ∀ᵐ x ∂P, IsCompact (K (R x)) ∧ (K (R x)).Nonempty ∧
      dimH (K (R x)) < ENNReal.ofReal (7/4 : ℝ) ∧ points (A x) = (K (R x))ᶜ ∧ LQGMetric.ZBAdmissible (A x))
    {E : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E)
    (hnear : ∀ x ∈ E, ∀ y ∈ E, R x = R y → ∃ n : ℤ, ∀ w ∈ (K (R x))ᶜ, ∀ a > 0,
      ∃ O : Set ℂ, IsOpen O ∧ K (R x) ⊆ O ∧
        ∀ z ∈ connectedComponentIn (K (R x))ᶜ w ∩ O, |hvalue (M x - M y) z - n * r| ≤ a) :
    Recovers P R fun x => (Gauge.turns r).pin (M x) := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have : Nonempty PlaneField := ⟨0⟩
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  -- Test functions equal to one on larger and larger disks.
  have hζ : ∀ k : ℕ, ∃ ζ : PlaneTest, EqOn ζ 1 (Metric.closedBall 0 k) := fun k => by
    obtain ⟨χ, -, h⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := (⊤ : Window))
      (isCompact_closedBall (0:ℂ) k) (subset_univ _)
    exact ⟨χ, h⟩
  choose ζ hζ using hζ
  -- Almost surely the mean is harmonic off the compact set, hence it has the good properties in the plane.
  have hharm : ∀ᵐ x ∂P, IsCompact (K (R x)) ∧ HarmonicDist (M x) (K (R x))ᶜ := by
    filter_upwards [hA, hM.2.2.2.1] with x hx hx'
    refine ⟨hx.1, ?_⟩
    rw [← hx.2.2.2.1]
    exact hx'
  have hgood := N30_2FinC1.plane_mean (readSigma P fun x => (R x, (Gauge.turns r).pin (M x))) P r h M A
    (fun x => K (R x)) hr (MeasurableSpace.generateFrom_le fun _ hs => hs.1) hh
    (hA.mono fun x hx => hx.2.2.2.2) hM hharm ζ
  have hGm : AEMeasurable (fun x => (Gauge.turns r).pin (M x)) P :=
    (N25_2Pin.measurable_pin_turns htop hr).comp_aemeasurable hM.2.1
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor hP (F := R) hR (G := fun x => (Gauge.turns r).pin (M x)) hGm
    (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl)
    (E := E ∩ {x | N30_2Fin.PlaneGood ζ (K (R x)) (M x) ∧ IsCompact (K (R x)) ∧ (K (R x)).Nonempty ∧
      dimH (K (R x)) < ENNReal.ofReal (7/4 : ℝ)})
    (by filter_upwards [hE, hgood, hA] with x h1 h2 h3 using ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1⟩) (by
      rintro x ⟨hxE, gx, cx, nx, dx⟩ y ⟨hyE, gy, -, -, -⟩ hxy
      obtain ⟨n, hn⟩ := hnear x hxE y hyE hxy
      have hK : K (R y) = K (R x) := by rw [hxy]
      rw [hK] at gy
      have hgs := gx.shift cx (-((n : ℝ) * r))
      have hop : IsOpen (K (R x))ᶜ := cx.isClosed.isOpen_compl
      -- The first mean shifted by the integer multiple of the period equals the second mean.
      have heq : IGBlueprint.shift (M x) (-((n : ℝ) * r)) = M y :=
        N30_2FinC2.plane_unique ζ hζ (K (R x)) _ _ cx nx dx hgs gy (by
          intro w hw a ha
          obtain ⟨O, hO, hKO, hz⟩ := hn w hw a ha
          refine ⟨O, hO, hKO, fun z hz' => ?_⟩
          have hzK : z ∈ (K (R x))ᶜ := connectedComponentIn_subset _ _ hz'.1
          have h1 := hz z hz'
          rw [N30_2Fin.HD.value_sub hop (subset_univ _) gx.harm gy.harm hzK] at h1
          rw [N30_2Fin.HD.value_sub hop (subset_univ _) hgs.harm gy.harm hzK,
            N30_2Fin.HD.value_shift hop (subset_univ _) gx.harm _ hzK]
          rwa [show hvalue (M x) z + -((n : ℝ) * r) - hvalue (M y) z =
            hvalue (M x) z - hvalue (M y) z - (n : ℝ) * r by ring])
      show (Gauge.turns r).pin (M x) = (Gauge.turns r).pin (M y)
      rw [← heq, show -((n : ℝ) * r) = ((-n : ℤ) : ℝ) * r by push_cast; ring,
        N25_2Pin.pin_turns_shift htop hr])
  exact ⟨hR, g, hg, hge.mono fun x hx => hx.symm⟩

end IGBlueprint.PrintedP5

