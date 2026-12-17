import IGBlueprint.Lib.N4_5PointMean
import IGBlueprint.Lib.N4_5ZR
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The single-pocket mean identities determine a common continuous mean on the eligible
component union along the coupling. A countable family of positive rational-ball probes
ensures agreement for different charts of the same domain. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_5MeanAgreement

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_5ZR

local notation "BallCode" => ℚ × ℚ × ℚ

private def bump (q : BallCode) (hr : 0 < (q.2.2 : ℝ)) : ContDiffBump (ctr q) :=
  ⟨(q.2.2 : ℝ) / 2, q.2.2, by positivity, by linarith⟩

private theorem bump_support (q : BallCode) (hr : 0 < (q.2.2 : ℝ)) :
    tsupport ((bump q hr).normed volume) = cb q :=
  (bump q hr).tsupport_normed_eq

private def probe (q : BallCode) : HTest :=
  if h : 0 < (q.2.2 : ℝ) ∧ cb q ⊆ H then
    ⟨(bump q h.1).normed volume, (bump q h.1).contDiff_normed,
      (bump q h.1).hasCompactSupport_normed, (bump_support q h.1).subset.trans h.2⟩
  else 0

private theorem pair_integrable {U : Set ℂ} {m : ℂ → ℝ} (hm : ContinuousOn m U)
    (φ : HTest) (hφ : tsupport φ ⊆ U) : Integrable fun z => m z * φ z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have h : IntegrableOn (fun z => m z * φ z) (tsupport φ) :=
    ((hm.mono hφ).mul φ.continuous.continuousOn).integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h
  intro z hz
  by_contra hn
  exact hz (by show m z * φ z = 0; rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])

/-- If two continuous means have the same pairings on the rational-ball probes in an open set,
they agree on that set. -/
private theorem eqOn_of_probes {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ H)
    {m₁ m₂ : ℂ → ℝ} (h₁ : ContinuousOn m₁ U) (h₂ : ContinuousOn m₂ U)
    (h : ∀ q : BallCode, cb q ⊆ U → ∫ z, m₁ z * probe q z = ∫ z, m₂ z * probe q z) :
    EqOn m₁ m₂ U := by
  have not_lt_of_probes {a b : ℂ → ℝ} (ha : ContinuousOn a U) (hb : ContinuousOn b U)
      (he : ∀ q : BallCode, cb q ⊆ U → ∫ z, a z * probe q z = ∫ z, b z * probe q z)
      {x : ℂ} (hx : x ∈ U) : ¬ a x < b x := by
    intro hlt
    let δ := (b x - a x) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hgap : a x + δ < b x := by dsimp [δ]; linarith
    have hcontA := (ha x hx).continuousAt (hU.mem_nhds hx)
    have hcontB := (hb x hx).continuousAt (hU.mem_nhds hx)
    have hn : {z | a z + δ < b z} ∩ U ∈ 𝓝 x :=
      inter_mem ((hcontA.add continuousAt_const).eventually_lt hcontB hgap) (hU.mem_nhds hx)
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 hn
    obtain ⟨q, hq, hqV⟩ := exists_ball_cb hVo hxV
    have hr := dist_nonneg.trans_lt (Metric.mem_ball.1 hq)
    have hqU : cb q ⊆ U := fun z hz => (hV (hqV hz)).2
    have hprobe : (probe q : ℂ → ℝ) = (bump q hr).normed volume := by
      rw [probe, dite_eq_left (show 0 < (q.2.2 : ℝ) ∧ cb q ⊆ H from ⟨hr, hqU.trans hUH⟩)]
      rfl
    have hφ : tsupport (probe q) = cb q := by rw [hprobe, bump_support]
    have hmass : ∫ z, probe q z = 1 := by
      change ∫ z, (probe q : ℂ → ℝ) z = 1
      rw [hprobe]
      exact (bump q hr).integral_normed
    have hsub : tsupport (probe q) ⊆ U := by rwa [hφ]
    have hia := pair_integrable ha (probe q) hsub
    have hib := pair_integrable hb (probe q) hsub
    have hiφ : Integrable (probe q : ℂ → ℝ) volume :=
      (probe q).continuous.integrable_of_hasCompactSupport (probe q).hasCompactSupport
    have hmono : ∫ z, (a z + δ) * probe q z ≤ ∫ z, b z * probe q z := by
      have hi : Integrable (fun z => (a z + δ) * probe q z) := by
        have e : (fun z => (a z + δ) * probe q z) =
            (fun z => a z * probe q z) + (fun z => δ * probe q z) := by
          funext z
          simp only [Pi.add_apply, add_mul]
        rw [e]
        exact hia.add (hiφ.const_mul δ)
      refine integral_mono hi hib fun z => ?_
      by_cases hz : z ∈ cb q
      · have hnon : 0 ≤ probe q z := by
          change 0 ≤ (probe q : ℂ → ℝ) z
          rw [hprobe]
          exact (bump q hr).nonneg_normed z
        exact mul_le_mul_of_nonneg_right ((hV (hqV hz)).1.le) hnon
      · have hz' : z ∉ tsupport (probe q) := by rwa [hφ]
        rw [image_eq_zero_of_notMem_tsupport hz', mul_zero, mul_zero]
    simp only [add_mul] at hmono
    rw [integral_add hia (hiφ.const_mul δ), integral_const_mul, hmass, mul_one, he q hqU] at hmono
    linarith
  intro x hx
  exact le_antisymm (not_lt.1 (not_lt_of_probes h₂ h₁ (fun q hq => (h q hq).symm) hx))
    (not_lt.1 (not_lt_of_probes h₁ h₂ h hx))

/-- All pocket charts of the same sampled chord admit a common continuous point mean on their
eligible union. This assertion on the coupling does not require measurable chart selection. -/
theorem ae_exists_common_mean {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    {k : ℝ} (hk : ordinary k) (hw : w.ready) (hC : SignedCoupling k w P F X B h)
    (hXm : Measurable X) (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (r : RecordedDrive w X) {S : ℕ → Ω → ℝ≥0∞}
    (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) :
    ∀ᵐ ω ∂P, ∃ m : ℂ → ℝ, ContinuousOn m (Vs w (X ω).path) ∧
      ∀ p : Pocket, p.eligible w (X ω).path → PointMean k w p m := by
  filter_upwards [ae_all_iff.2 fun q =>
      mean_end_in_pocket hk hw hC hXm hfg r hS hmono hSl hSt (probe q)] with ω hmean
  let E := {p : Pocket // p.eligible w (X ω).path}
  have hex : ∀ p : E, ∃ m : ℂ → ℝ, PointMean k w p.1 m :=
    fun p => N4_5PointMean.exists_pointMean p.2.1 k w
  choose m hm using hex
  have hc (p : E) : ContinuousOn (m p) (points p.1.dom) :=
    N4_5PointMean.continuousOn_pointMean p.2.1 (hm p)
  have hagree (p q : E) : EqOn (m p) (m q) (points p.1.dom ∩ points q.1.dom) := by
    refine eqOn_of_probes (p.1.dom.isOpen.inter q.1.dom.isOpen) ?_
      ((hc p).mono inter_subset_left) ((hc q).mono inter_subset_right) ?_
    · exact inter_subset_left.trans ((pocket_sub_offTr p.2.1).trans sdiff_subset)
    · intro code hcode
      by_cases hr : 0 < (code.2.2 : ℝ)
      · have hH := hcode.trans (inter_subset_left.trans
          ((pocket_sub_offTr p.2.1).trans sdiff_subset))
        have hs : tsupport (probe code) = cb code := by
          rw [probe, dite_eq_left (show 0 < (code.2.2 : ℝ) ∧ cb code ⊆ H from ⟨hr, hH⟩)]
          exact bump_support code hr
        rw [← hs] at hcode
        exact (hmean code p.1 p.2 (hcode.trans inter_subset_left) (m p) (hm p)).symm.trans
          (hmean code q.1 q.2 (hcode.trans inter_subset_right) (m q) (hm q))
      · rw [probe, dite_eq_right fun h => hr h.1]
        simp
  let M := fun z => if hz : ∃ p : E, z ∈ points p.1.dom then m hz.choose z else 0
  have hMp (p : E) : EqOn M (m p) (points p.1.dom) := by
    intro z hz
    have he : ∃ q : E, z ∈ points q.1.dom := ⟨p, hz⟩
    change (if h : ∃ q : E, z ∈ points q.1.dom then m h.choose z else 0) = _
    rw [dite_eq_left he]
    exact hagree he.choose p ⟨he.choose_spec, hz⟩
  refine ⟨M, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
    exact (((hc ⟨p, hp⟩ z hzp).continuousAt (p.dom.isOpen.mem_nhds hzp)).congr_of_eventuallyEq
      (Filter.mem_of_superset (p.dom.isOpen.mem_nhds hzp) (hMp ⟨p, hp⟩))).continuousWithinAt
  · intro p hp
    obtain ⟨u, hu, he⟩ := hm ⟨p, hp⟩
    refine ⟨u, hu, fun z hz => ?_⟩
    have hzp : localCoord p.chart z ∈ points p.dom := by
      rw [← (pocket_facts hp.1).2.2.2.1]
      exact mem_image_of_mem _ hz
    exact (hMp ⟨p, hp⟩ hzp).trans (he z hz)

end IGBlueprint.Lib.N4_5MeanAgreement
