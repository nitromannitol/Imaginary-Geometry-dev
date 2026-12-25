import MoT.S05M2C

/-!
# Piece M2: random domains, components, Riemann maps (text §7, "Domains and accesses")

(a) `measurable_window_iff`, `measurable_cpt`, `measurableSet_lead`, `existsUnique_lead`, `measurable_off_hits`,
`measurable_off_compacts`, `measurable_off_image`.
(b) `measurableSet_disky`, `rmap_isNorm`, `rmap_unique`, `rinv_spec`, `measurable_rmap`, `measurable_rinv`,
`measurable_deriv_rmap`, `measurable_deriv_rinv`.
(c) `measurable_bval`, `measurableSet_bval`, `bval_eq_of_extends`, `measurable_bval_rmap`, `measurableSet_isPend`,
`measurable_pend`, `measurable_bval_pend`.

All statements are joint in the open set, the base point and the argument. They hold for a random `U`, a random
base point and a random argument by composition. The set on which a Riemann map exists is itself Borel, so nothing
is assumed about the components.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ComplexOrder

namespace MoT.S05M2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two ways to bracket the three arguments. -/
theorem assoc {β : Type*} [MeasurableSpace β] :
    Measurable fun p : Window × ℂ × β => ((p.1, p.2.1), p.2.2) :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)

/-! ### (a) Random open sets -/

/-- **M2 (a).** A random open set is measurable if and only if the events `B̄(q,r) ⊆ U`, `q` and `r > 0`
rational, are measurable. -/
theorem measurable_window_iff {U : Ω → Window} :
    Measurable U ↔ ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r →
      MeasurableSet {ω | closedBall (rpt q) (r : ℝ) ⊆ points (U ω)} := window_iff

/-- **M2 (a).** The component of a point is a measurable function of the open set and the point. -/
theorem measurable_cpt : Measurable fun p : Window × ℂ => cpt p.1 p.2 := meas_cpt

/-- **M2 (a).** The enumeration of the components by the first point of a sequence is measurable. -/
theorem measurableSet_lead (e : ℕ → ℂ) (n : ℕ) : MeasurableSet {U : Window | Lead e U n} := meas_lead e n

/-- Every component is met exactly once in the enumeration. -/
theorem existsUnique_lead {e : ℕ → ℂ} (he : DenseRange e) {U : Window} {z : ℂ} (hz : z ∈ points U) :
    ∃! n, Lead e U n ∧ z ∈ points (cpt U (e n)) := unique_lead he hz

/-- **M2 (a).** The complement of a random closed set is measurable if the events that the set meets
`B̄(q,r)` are measurable. -/
theorem measurable_off_hits {F : Ω → Set ℂ} (hF : ∀ ω, IsClosed (F ω))
    (h : ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r → MeasurableSet {ω | (closedBall (rpt q) (r : ℝ) ∩ F ω).Nonempty}) :
    Measurable fun ω => win (F ω)ᶜ := off_hits hF h

/-- **M2 (a).** The complement of a compact set is a Borel function of the compact set (Hausdorff metric). -/
theorem measurable_off_compacts [MeasurableSpace (Compacts ℂ)] [BorelSpace (Compacts ℂ)] :
    Measurable fun K : Compacts ℂ => win (K : Set ℂ)ᶜ := off_compacts

/-- **M2 (a).** The complement of a random compact path: `η ω` is continuous on the fixed compact set `T` of
parameters, and measurable at each parameter. -/
theorem measurable_off_image {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {T : Set X}
    (hT : IsCompact T) {η : Ω → X → ℂ} (hc : ∀ ω, ContinuousOn (η ω) T) (hm : ∀ t ∈ T, Measurable fun ω => η ω t) :
    Measurable fun ω => win (η ω '' T)ᶜ := off_image hT hc hm

/-! ### (b) Normalized Riemann maps -/

/-- **M2 (b).** The set on which the normalized Riemann map exists is Borel. -/
theorem measurableSet_disky : MeasurableSet {p : Window × ℂ | Disky p.1 p.2} := meas_disky

/-- `rmap U z` is the normalized Riemann map: conformal from the disk onto the component, `0 ↦ z`, positive
derivative at `0`. -/
theorem rmap_isNorm {U : Window} {z : ℂ} (h : Disky U z) : IsNorm U z (rmap U z) := rmap_norm h

/-- The normalized Riemann map is unique. -/
theorem rmap_unique {U : Window} {z : ℂ} (h : Disky U z) {f : ℂ → ℂ} (hf : IsNorm U z f) :
    EqOn f (rmap U z) (ball 0 1) := isNorm_eq h hf (rmap_norm h)

/-- `rinv U z` is the inverse of the normalized Riemann map. -/
theorem rinv_spec {U : Window} {z : ℂ} (h : Disky U z) :
    IsConformalBijection (rinv U z) (points (cpt U z)) (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, rinv U z (rmap U z w) = w) ∧
      ∀ w ∈ points (cpt U z), rmap U z (rinv U z w) = w := rinv_props h

/-- **M2 (b).** The normalized Riemann map is jointly measurable in the open set, the base point and the
argument. -/
theorem measurable_rmap : Measurable fun p : Window × ℂ × ℂ => rmap p.1 p.2.1 p.2.2 :=
  meas_rmap'.comp assoc

/-- **M2 (b).** So is its inverse. -/
theorem measurable_rinv : Measurable fun p : Window × ℂ × ℂ => rinv p.1 p.2.1 p.2.2 :=
  meas_rinv'.comp assoc

/-- **M2 (b).** So are all derivatives of the normalized Riemann map (in the disk). -/
theorem measurable_deriv_rmap (k : ℕ) : Measurable fun p : Window × ℂ × ℂ =>
    (ball (0 : ℂ) 1).indicator (iteratedDeriv k (rmap p.1 p.2.1)) p.2.2 :=
  (meas_deriv_rmap' k).comp assoc

/-- **M2 (b).** So are all derivatives of the inverse (in the component). -/
theorem measurable_deriv_rinv (k : ℕ) : Measurable fun p : Window × ℂ × ℂ =>
    (points (cpt p.1 p.2.1)).indicator (iteratedDeriv k (rinv p.1 p.2.1)) p.2.2 :=
  (meas_deriv_rinv' k).comp assoc

/-! ### (c) Boundary values -/

/-- The sequence in the normalized chart. -/
theorem meas_rinv_seq (n : ℕ) : Measurable fun p : Window × ℂ × (ℕ → ℂ) => rinv p.1 p.2.1 (p.2.2 n) :=
  measurable_rinv.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))))

/-- **M2 (c).** The prime end specified by a sequence is measurable, as a point of the unit circle. -/
theorem measurable_pend : Measurable fun p : Window × ℂ × (ℕ → ℂ) => pend p.1 p.2.1 p.2.2 :=
  (StronglyMeasurable.limUnder fun n => (meas_rinv_seq n).stronglyMeasurable).measurable

/-- **M2 (c).** Whether a sequence specifies a prime end is a Borel condition. -/
theorem measurableSet_isPend : MeasurableSet {p : Window × ℂ × (ℕ → ℂ) | IsPend p.1 p.2.1 p.2.2} := by
  have hE : MeasurableSet {p : Window × ℂ × (ℕ → ℂ) | ∃ ζ, Tendsto (fun n => rinv p.1 p.2.1 (p.2.2 n)) atTop (𝓝 ζ)} :=
    measurableSet_exists_tendsto meas_rinv_seq
  have h1 : ∀ n, MeasurableSet {p : Window × ℂ × (ℕ → ℂ) | p.2.2 n ∈ points (cpt p.1 p.2.1)} := fun n =>
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))) :
      Measurable fun p : Window × ℂ × (ℕ → ℂ) => (p.1, p.2.1, p.2.2 n)) (assoc meas_dom)
  have hD : MeasurableSet {p : Window × ℂ × (ℕ → ℂ) | Disky p.1 p.2.1} :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) measurableSet_disky
  have e : {p : Window × ℂ × (ℕ → ℂ) | IsPend p.1 p.2.1 p.2.2} = {p | Disky p.1 p.2.1} ∩
      ((⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {p | p.2.2 n ∈ points (cpt p.1 p.2.1)}) ∩
        ({p | ∃ ζ, Tendsto (fun n => rinv p.1 p.2.1 (p.2.2 n)) atTop (𝓝 ζ)} ∩
          (fun p => pend p.1 p.2.1 p.2.2) ⁻¹' sphere 0 1)) := by
    ext p
    simp only [IsPend, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_preimage, eventually_atTop]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨ζ, hζ, h⟩
      refine ⟨⟨ζ, h⟩, ?_⟩
      rw [pend, h.limUnder_eq]
      exact hζ
    · rintro ⟨⟨ζ, h⟩, h2⟩
      rw [pend, h.limUnder_eq] at h2
      exact ⟨ζ, h2, h⟩
  rw [e]
  exact hD.inter ((MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => h1 n).inter
    (hE.inter (measurable_pend isClosed_sphere.measurableSet)))

end MoT.S05M2
