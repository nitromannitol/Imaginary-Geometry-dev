import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N4_6FieldRandom
import LQGMetric.Field.StandardBorelRange

/-! Recover actual random local fields from countably many Borel candidate
pairings. The measurable distribution code requires no Borel admissibility
event for the random geometric parameters. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N4_6FieldCode

open IGBlueprint IGBlueprint.Lib.N4_6TestCode IGBlueprint.Lib.N4_6FieldCompose
open IGBlueprint.Lib.N4_6FieldRandom

/-- A countable family of Borel candidate pairings recovers the actual
distribution whenever all of its generating pairings are correct. -/
theorem exists_distribution_code {Ω : Type*} [MeasurableSpace Ω] {U : Window}
    {a : Ω → (ℕ × ℕ) → ℝ} (hm : ∀ j, Measurable fun ω => a ω j) :
    ∃ d : Ω → Fld U, Measurable d ∧
      ∀ ω (h : Fld U), (∀ j, a ω j = h (LQGMetric.distGen U j)) → d ω = h := by
  let E (h : Fld U) (j : ℕ × ℕ) := h (LQGMetric.distGen U j)
  have hE : Measurable E := measurable_pi_iff.2 fun j => LQGMetric.measurable_distOn_apply _
  let e := hE.measurableEmbedding (LQGMetric.injective_distOn_pairings U)
  let d (ω : Ω) := e.invFun (a ω)
  refine ⟨d,e.measurable_invFun.comp (measurable_pi_iff.2 hm),?_⟩
  intro ω h he
  have hh : a ω = E h := funext he
  rw [show d ω = e.invFun (a ω) by rfl,hh,e.leftInverse_invFun h]

/-- A Borel family of pullbacks agrees with the actual conformal field
transport wherever a candidate embedding, its inverse and continuous
correction satisfy the geometric conditions. -/
theorem exists_pullAdd_version {Ω : Type*} [MeasurableSpace Ω] {U V : Window}
    {F G : Ω → ℂ → ℂ} {D : Ω → Set ℂ} {b : Ω → ℂ → ℝ}
    (hD : ∀ z, MeasurableSet {ω | z ∈ D ω})
    (hGm : ∀ z, Measurable fun ω => G ω z)
    (hbm : Measurable fun p : Ω × ℂ => b p.1 p.2) :
    ∃ E : Ω × Fld U → Fld V, Measurable E ∧
      ∀ ω, DifferentiableOn ℂ (F ω) (points V) → InjOn (F ω) (points V) →
        MapsTo (F ω) (points V) (points U) → ContinuousOn (b ω) (points V) →
        (∀ z ∈ points V, G ω (F ω z) = z) → D ω = F ω '' points V →
        ∀ h, E (ω,h) = pullAdd V (F ω) (b ω) h := by
  choose d hdm hd using fun z => exists_measurable_deriv_at hGm z
  let T (φ : Test V) (ω : Ω) (z : ℂ) : ℝ :=
    if z ∈ D ω then ‖d z ω‖^2 * φ (G ω z) else 0
  have hTm (φ : Test V) (z : ℂ) : Measurable fun ω => T φ ω z :=
    Measurable.ite (hD z) (((hdm z).norm.pow_const 2).mul (φ.continuous.measurable.comp (hGm z))) measurable_const
  choose L hLm hL using fun j : ℕ × ℕ => exists_test_pairing_version (U := U)
    (F := T (LQGMetric.distGen V j)) (hTm (LQGMetric.distGen V j))
  let a (p : Ω × Fld U) (j : ℕ × ℕ) :=
    L j p + ∫ z, b p.1 z * LQGMetric.distGen V j z
  have ha (j : ℕ × ℕ) : Measurable fun p => a p j := by
    have hInt : Measurable fun ω => ∫ z, b ω z * LQGMetric.distGen V j z :=
      (hbm.mul ((LQGMetric.distGen V j).continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
    exact (hLm j).add (hInt.comp measurable_fst)
  obtain ⟨E,hEm,hE⟩ := exists_distribution_code (U := V) ha
  refine ⟨E,hEm,?_⟩
  intro ω hf hi hm hb hg he h
  obtain ⟨P,hPs,hPe,-,hPj⟩ := pullAdd_rule hf hi hm hb
  apply hE
  intro j
  let φ := LQGMetric.distGen V j
  have htest (z : ℂ) : T φ ω z = P φ z := by
    by_cases hz : z ∈ F ω '' points V
    · have hzD : z ∈ D ω := he ▸ hz
      unfold T
      rw [if_pos hzD]
      obtain ⟨w,hw,rfl⟩ := hz
      have hGd := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hf hi hg (show F ω w ∈ F ω '' points V from ⟨w,hw,rfl⟩)
      have hval := hd _ ω hGd.differentiableAt
      rw [hval,hGd.deriv,hg _ hw,norm_inv]
      have hn : ‖deriv (F ω) w‖ ≠ 0 := norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hf hi hw)
      have hJ := hPj φ w hw
      field_simp [hn]
      linarith
    · have hzD : z ∉ D ω := he ▸ hz
      unfold T
      rw [if_neg hzD]
      exact (image_eq_zero_of_notMem_tsupport fun ht => hz (hPs φ ht)).symm
  change L j (ω,h) + (∫ z, b ω z * φ z) = pullAdd V (F ω) (b ω) h φ
  rw [hL j ω h (P φ) htest,hPe h φ]

end IGBlueprint.Lib.N4_6FieldCode
