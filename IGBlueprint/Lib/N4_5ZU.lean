import IGBlueprint.Lib.N4_5ZS

/-! The conditional mean at the end on a finite union of eligible pockets. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ZU

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5ZS IGBlueprint.Lib.N4_5ZR

local notation "BallCode" => ℚ × ℚ × ℚ

private theorem integrable_pair {V : Set ℂ} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m V)
    (Φ : HTest) (hΦ : tsupport Φ ⊆ V) : Integrable fun z => m z * Φ z := by
  have hmK := hm.integrableOn_compact_subset hΦ Φ.hasCompactSupport
  have hΦK := Φ.continuous.memLp_top_of_hasCompactSupport Φ.hasCompactSupport
    (volume.restrict (tsupport Φ))
  have hK : IntegrableOn (fun z => m z * Φ z) (tsupport Φ) := by
    change Integrable (m * (Φ : ℂ → ℝ)) (volume.restrict (tsupport Φ))
    simpa only [mul_comm] using hmK.mul_of_top_right hΦK
  apply (integrableOn_iff_integrable_of_support_subset ?_).1 hK
  intro z hz
  by_contra hn
  exact hz (by show m z * Φ z = 0; rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])

/-- For a fixed test, the almost-sure mean identities on its countably many cuts imply the mean
identity on any finite ball cover inside the eligible union. -/
theorem mean_of_cuts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Word} {C : Ω → Curve} {h : Ω → HField} {m : Ω → ℂ → ℝ}
    (A : MeasurableSpace Ω) (Φ : HTest) {s : Finset BallCode} (hs : tsupport Φ ⊆ ob s)
    (hint : ∀ ψ : HTest, Integrable (fun ω => h ω ψ) P)
    (hcut : ∀ t : Finset BallCode, ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (C ω) →
      tsupport (cut Φ t) ⊆ points p.dom →
      P[fun ω => h ω (cut Φ t) | A] ω = ∫ z, m ω z * cut Φ t z) :
    ∀ᵐ ω ∂P, ob s ⊆ Vs w (C ω) → LocallyIntegrableOn (m ω) (Vs w (C ω)) →
      P[fun ω => h ω Φ | A] ω = ∫ z, m ω z * Φ z := by
  classical
  have hadd : ∀ d : Finset (Finset BallCode), ∀ᵐ ω ∂P,
      P[fun ω => h ω (∑ t ∈ d, cut Φ t) | A] ω =
        ∑ t ∈ d, P[fun ω => h ω (cut Φ t) | A] ω := fun d => by
    have e : (fun ω => h ω (∑ t ∈ d, cut Φ t)) =
        ∑ t ∈ d, (fun ω => h ω (cut Φ t)) := by
      funext ω
      simp only [map_sum, Finset.sum_apply]
    rw [e]
    filter_upwards [condExp_finsetSum (μ := P) (s := d) (f := fun t ω => h ω (cut Φ t))
      (fun t _ => hint _) A] with ω hω
    simpa only [Finset.sum_apply] using hω
  filter_upwards [ae_all_iff.2 hcut, ae_all_iff.2 hadd] with ω hc ha hcover hm
  obtain ⟨d, hd, he⟩ := exists_sum_cut Φ hs hcover
  calc
    P[fun ω => h ω Φ | A] ω = ∑ t ∈ d, P[fun ω => h ω (cut Φ t) | A] ω := by
      conv_lhs => rw [he]
      exact ha d
    _ = ∑ t ∈ d, ∫ z, m ω z * cut Φ t z := by
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨p, hp, hsub⟩ := hd t ht
      exact hc t p hp hsub
    _ = ∫ z, m ω z * Φ z := by
      rw [← integral_finsetSum d (fun t ht => ?_)]
      · congr 1
        funext z
        rw [← Finset.mul_sum]
        congr 1
        have hev (e : Finset (Finset BallCode)) :
            (∑ t ∈ e, cut Φ t z) = (∑ t ∈ e, cut Φ t) z := by
          refine Finset.induction_on e (by simp) ?_
          intro t f ht ih
          rw [Finset.sum_insert ht, Finset.sum_insert ht]
          change cut Φ t z + ∑ u ∈ f, cut Φ u z = cut Φ t z + (∑ u ∈ f, cut Φ u) z
          rw [ih]
        calc
          (∑ t ∈ d, cut Φ t z) = (∑ t ∈ d, cut Φ t) z := hev d
          _ = Φ z := congrArg (fun ψ : HTest => ψ z) he.symm
      · obtain ⟨p, hp, hsub⟩ := hd t ht
        exact integrable_pair hm _ (hsub.trans (mem_Vs hp))

open IGBlueprint.Lib.N4_5ZQ

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The conditional mean of every fixed test supported in a finite ball union inside the eligible
pockets is the pairing with any common locally integrable pocket mean. -/
theorem mean_end_in_union {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    {m : Ω → ℂ → ℝ}
    (hm : ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → PointMean k w p (m ω))
    (Φ : HTest) {s : Finset BallCode} (hs : tsupport Φ ⊆ ob s) :
    ∀ᵐ ω ∂P, ob s ⊆ Vs w (X ω).path → LocallyIntegrableOn (m ω) (Vs w (X ω).path) →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, m ω z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  have hcent := IGBlueprint.Lib.N2_2Integrand.gff_centred (q := k) (w := w) hC
  have hint (ψ : HTest) : Integrable (fun ω => h ω ψ) P := by
    have h1 : Integrable (fun ω => (h ω - IGBlueprint.Lib.N2_2Integrand.meanD w k) ψ) P :=
      (hcent.process.gaussian.hasGaussianLaw_eval ψ).memLp_two.integrable one_le_two
    refine (h1.add (integrable_const (IGBlueprint.Lib.N2_2Integrand.meanD w k ψ))).congr
      (Eventually.of_forall fun ω => ?_)
    simp
  refine mean_of_cuts _ Φ hs hint fun t => ?_
  filter_upwards [hm, mean_end_in_pocket hk hw hC hXm hfg r hS hmono hSl hSt (cut Φ t)]
    with ω hM hmean p hp hsub
  exact hmean p hp hsub (m ω) (hM p hp)

end IGBlueprint.Lib.N4_5ZU
