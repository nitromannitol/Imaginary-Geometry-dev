import IGBlueprint.S31InverseData
import IGBlueprint.Lib.N39_2FinReader
import IGBlueprint.Lib.N39_3FinDefs

/-!
# Node 39.4: the separate steps

`U` is a bounded domain, `z` the seed and `θ` the angle of the ray. All statements before the end concern the field only.

* `Seen θ U z h K`: `K` is the trace of the ray up to a rational capacity time, read from the field `h` in a window inside `U`.
* `Low θ U z h`: for some budget the ray leaves every compact set on that budget.
* `ScaleStep`: the readings in `U` and in the domain `(U - x) / r` agree.
* `BlockStep`: a successful test of 39.2 in the ring of radius `r` around `x` keeps the ray out of the disc of radius `r`.
* `SepStep`: independent trials in disjoint rings. The harmonic rest of the field has bounded energy in at least half of the rings,
  except with exponentially small probability.
* `EntryStep`: the probability to come near a boundary point on a budget is at most a power of the distance.
* `MeanStep`: a bounded mean does not matter. `GeoStep`, `PathStep`: passage between the ray and the readings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (cw sd)
open IGBlueprint.Lib.N39_2Fin (tst Reads)
open IGBlueprint.Lib.N39_3Fin (Dual)

/-- The reader of one ray (as a pair of equal rays) up to the capacity time `T`. -/
def obs (θ T : ℝ) : ℂ × Patch → Option Fork := N39_2Fin.rdr (fun _ => θ) T

open N39_2Fin N28_2Fin N28_4Fin in
theorem obs_spec (θ T : ℝ) : Reads (fun _ => θ) T (obs θ T) := by
  set a : Fin 2 → ℝ := fun _ => θ
  refine ⟨measurable_rdr a T, rdr_off a T, ?_, ?_, fun z W h h' he => rdr_mod a T z W h h' he⟩
  · intro U W hWU z hz m hm Ω _ P h γ hS
    obtain ⟨-, -, -, hlaw, hrs⟩ := hS
    rw [show (Background.proper U m).law = gffLaw U m from ite_eq_right hm.2.1] at hlaw
    filter_upwards [ae_all_iff.2 fun i => right_proper hm hlaw T (hrs i) hWU] with x hx
    show rdr a T _ = _
    rw [rdr_eq fun i => (hx i).1]
    have e : (uf U T z (γ x)).union = ⋃ i, (· + z) '' (Ray.atClock (around U z) (γ x i) T).trace T := by
      rw [fork_union]; exact iUnion_congr fun i => (hx i).2
    rw [e]
    exact ite_dec _ _
  · intro F hF z W
    filter_upwards [ae_all_iff.2 fun i => right_plane hF (a i) T z W, ae_all_iff.2 fun i => ae_ray fl2 hF (a i) z] with g hg hn
    show rdr a T _ = _
    rw [rdr_eq hg]
    have e : (pf F a T z g).union = ⋃ i, (· + z) '' (ray F (a i) z g).trace T := by
      rw [fork_union]
      refine iUnion_congr fun i => ?_
      show (((ray F (a i) z g).prefixTo T).map (translate z)).finiteTrace = _
      rw [finiteTrace_tr, N26_1Fin.finiteTrace_prefix ((hn i).full.can.2 T).1]
    rw [e]
    by_cases hs : (⋃ i, (· + z) '' (ray F (a i) z g).trace T) ⊆ points W
    · exact (ite_eq_left ⟨fun _ => trivial, hs⟩).trans (ite_eq_left hs).symm
    · exact (ite_eq_right fun h => hs h.2).trans (ite_eq_right hs).symm

/-- The reading in the window `W`. -/
def rdg (θ T : ℝ) {U : Window} (W : Window) (z : ℂ) (h : Fld U) : Option Fork := obs θ T (z, ⟨W, restrictField W h⟩)

/-- `K` is the trace of the ray up to a rational time, seen in a window inside `U`. -/
def Seen (θ : ℝ) (U : Window) (z : ℂ) (h : Fld U) (K : Set ℂ) : Prop :=
  ∃ (T : ℚ) (s : Finset (ℕ × ℕ)), insideCompactly (cw s) U ∧ ∃ Y : Fork, rdg θ T (cw s) z h = some Y ∧ Y.union = K

/-- The ray leaves every compact set on a finite budget. -/
def Low (θ : ℝ) (U : Window) (z : ℂ) (h : Fld U) : Prop :=
  ∃ M : ℝ, ∀ L ⊆ points U, IsCompact L → ∃ K, Seen θ U z h K ∧ capacity U K ≤ M ∧ ¬ K ⊆ L

/-- The window in the coordinate `w ↦ r w + x`. -/
def zoom (x : ℂ) (r : ℝ) (W : Window) : Window := win {w | (r : ℂ) * w + x ∈ points W}

/-- The field in the coordinate `w ↦ r w + x`, plus `n` periods, on the window `V`. -/
def pull {U : Window} (V : Window) (x : ℂ) (r : ℝ) (n : ℤ) (h : Fld U) : Fld V :=
  pullAdd V (fun w => (r : ℂ) * w + x) (fun _ => n * (sd 2).r) h

/-- **The readings in another scale.** -/
def ScaleStep : Prop :=
  ∀ (θ T : ℝ) (U : Window), properMean U 0 → ∀ z ∈ points U, ∀ (x : ℂ) (r : ℝ), 0 < r → ∀ (n : ℤ) (W : Window), insideCompactly W U →
    ∀ᵐ h ∂gffLaw U 0, ∀ Y, rdg θ T W z h = some Y →
      ∃ Y', rdg θ (T - Real.log r) (zoom x r W) ((z - x) / r) (pull (zoom x r U) x r n h) = some Y' ∧
        Y'.union = (fun v => (v - x) / r) '' Y.union

/-- The obstacle in the ring `A`, in the coordinate of the ring. -/
def hole (A : RingDomain) (x : ℂ) (r : ℝ) (U : Window) : Set ℂ := {w | (r : ℂ) * w + x ∉ points U} ∩ closure (points A.base)

/-- **A successful test keeps the ray out.** -/
def BlockStep : Prop :=
  ∀ (θ : ℝ) (d : AnnularTrial), d.setup θ → ∀ U : Window, properMean U 0 → ∀ z ∈ points U, ∀ (x : ℂ) (r : ℝ), 0 < r →
    r * d.V.hi < ‖z - x‖ → ∀ s ∈ d.seeds, ∀ n : ℤ, ∀ᵐ h ∂gffLaw U 0,
      (s, tst d.observe (win (points d.V.base \ hole d.A x r U)) s (pull (win (points d.A.base \ hole d.A x r U)) x r n h)) ∈ d.geometric →
        ∀ K, Seen θ U z h K → Disjoint K (closedBall x r)

/-- **Independent trials in disjoint rings.** `F j` is the chance of success, given the field in the ring. It reads the field in the
smaller ring only, and does not change if a multiple of `τ` is added. -/
def SepStep : Prop :=
  ∀ V A : RingDomain, V.fits A → ∀ τ : ℝ, 0 < τ → ∃ L : ℝ, 0 ≤ L ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ (U : Window), Bornology.IsBounded (points U) → (points U).Nonempty → ∀ (x : ℂ) (N : ℕ) (r : Fin N → ℝ), (∀ j, 0 < r j) →
      Pairwise (fun i j => Disjoint (points (A.atScale x (r i))) (points (A.atScale x (r j)))) →
      (∀ j, (points (A.atScale x (r j) ⊓ U)).Nonempty) →
      ∀ F : ∀ j, Fld (A.atScale x (r j) ⊓ U) → ℝ≥0∞, (∀ j, Measurable (F j)) → (∀ j h, F j h ≤ 1) →
        (∀ j h h' (n : ℤ), restrictField (V.atScale x (r j) ⊓ U) h' = shift (restrictField (V.atScale x (r j) ⊓ U) h) (n * τ) →
          F j h' = F j h) →
        (∀ j f, Dual (A.atScale x (r j)) f L → ENNReal.ofReal p ≤ ∫⁻ h, F j h ∂gffLaw (A.atScale x (r j) ⊓ U) f) →
        ∫⁻ h, ∏ j, (1 - F j (restrictField (A.atScale x (r j) ⊓ U) h)) ∂gffLaw U 0 ≤ ENNReal.ofReal (C * q ^ N)

/-- **The probability to come near a boundary point on a budget.** -/
def EntryStep : Prop :=
  ∀ (θ : ℝ) (U : Window), Bornology.IsBounded (points U) → properMean U 0 → ∀ z ∈ points U, ∀ M : ℝ,
    ∃ C p ρ₀ : ℝ, 0 < C ∧ 0 < p ∧ 0 < ρ₀ ∧ ∀ x ∈ frontier (points U), ∀ ρ ∈ Ioo 0 ρ₀,
      gffLaw U 0 {h | ∃ K, Seen θ U z h K ∧ capacity U K ≤ M ∧ ¬ Disjoint K (closedBall x ρ)} ≤ ENNReal.ofReal (C * ρ ^ p)

/-- **A bounded mean does not matter.** -/
def MeanStep : Prop :=
  ∀ (θ : ℝ) (U : Window) (m : ℂ → ℝ), Bornology.IsBounded (points U) → properMean U m → (∃ C, ∀ v ∈ points U, |m v| ≤ C) →
    ∀ z ∈ points U, (∀ᵐ h ∂gffLaw U 0, ¬ Low θ U z h) → ∀ᵐ h ∂gffLaw U m, ¬ Low θ U z h

/-- **The readings are traces of paths from `z`.** -/
def FactStep : Prop :=
  ∀ (θ : ℝ) (U : Window) (m : ℂ → ℝ), properMean U m → ∀ z ∈ points U, ∀ᵐ h ∂gffLaw U m, ∀ K, Seen θ U z h K →
    IsCompact K ∧ IsConnected K ∧ z ∈ K ∧ K ⊆ points U

/-- **A ray of bounded capacity is low.** -/
def GeoStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U), Bornology.IsBounded (points U) →
    properMean U m → ∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, ¬ Low θ U z (h x) → Tendsto (fun i => capacity U (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop

/-- **The path of a low ray.** -/
def PathStep : Prop :=
  ∀ (θ : ℝ) (U : Window), Bornology.IsBounded (points U) → properMean U 0 → ∀ z ∈ points U, ∀ᵐ h ∂gffLaw U 0, Low θ U z h →
    ∃ b : ℝ≥0 → ℂ, Continuous b ∧ b 0 = z ∧ range b ⊆ points U ∧ (∃ w ∈ frontier (points U), MapClusterPt w atTop b) ∧
      ∃ M : ℕ, ∀ s, capacity U (b '' Icc 0 s) ≤ M ∧ ∃ K, Seen θ U z h K ∧ capacity U K ≤ M ∧ b '' Icc 0 s ⊆ K

end IGBlueprint.Lib.N39_4Fin
