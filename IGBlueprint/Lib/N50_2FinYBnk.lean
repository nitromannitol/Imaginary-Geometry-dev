import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N50_2FinYChr
import IGBlueprint.Lib.N24_4Represent

/-!
# Node 50.2, step `LowStep`: the mean and the banks of a turned ray

`banks_rot`: the mean of the field given the turned ray is the turned mean plus a constant. `represents_rot`: the same for the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint IGBlueprint.Lib N21_3 N24_4 N24_5
open SupercriticalConformalCovariance.ZBConformal

variable {α : ℝ} {e : PlaneRay} {p : Seed} {s : ℝ}

/-- The constant which a turn adds to the regular field. -/
def tc (p : Seed) (α : ℝ) : ℝ := α / (2 * π) * p.r

theorem lifted_rot (p : Seed) (e : PlaneRay) (α : ℝ) : ∃ n : ℤ, ∀ s z, ((rot α e).lifted p.ρ s).harmonic p.q p.C z =
    (e.lifted p.ρ s).harmonic p.q p.C (cis α * z) + tc p α + n * p.r := by
  obtain ⟨n, hn⟩ := rot_U α e
  refine ⟨n, fun s z => ?_⟩
  have hv : (rot α e).V s = e.V s + α + 2 * π * n := by unfold PlaneRay.V; rw [hn]; show _ + e.X s = _; ring
  have hc : ∀ x : ℝ, z * cis (x + α + 2 * π * n) = cis α * z * cis x := fun x => by
    rw [N21_2.cis_add, N21_2.cis_int, mul_one, N21_2.cis_add]; ring
  unfold PlaneRay.lifted
  rw [turn_harmonic, turn_harmonic, hn, hv, hc, hc]
  unfold tc Seed.r lam InteractingSLE.sleLambda
  field_simp
  ring

variable (he : e.generated)
include he

theorem ext_rot (s : ℝ) (z : ℂ) : cis α * z ∈ (rot α e).exterior s ↔ z ∈ e.exterior s := by
  rw [← N21_3.exterior_eq (tip_rot he s), ← N21_3.exterior_eq (N24_5Ray.atTip_of_generated he s).1]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [chart_rot he] at h
    exact ⟨_, turn_punc hw, mul_left_cancel₀ (cis_ne α) h⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨cis (-α) * w, turn_punc hw, ?_⟩
    rw [chart_rot he, ← mul_assoc, cis_mul_neg, one_mul]

theorem extMean_rot (p : Seed) (α : ℝ) : ∃ n : ℤ, ∀ s, ∀ z ∈ e.exterior s,
    (rot α e).extMean p s (cis α * z) = e.extMean p s z + tc p α + n * p.r := by
  obtain ⟨n, hn⟩ := lifted_rot p e α
  refine ⟨n, fun s z hz => ?_⟩
  have h2 := (N24_5Ray.atTip_of_generated he s).1
  rw [← N21_3.exterior_eq h2] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : cis (-α) * w ∈ (puncDisc : Set ℂ) := turn_punc hw
  have e1 : cis α * (cis (-α) * w) = w := by rw [← mul_assoc, cis_mul_neg, one_mul]
  have e2 : cis α * chart (e.inv s) w = chart ((rot α e).inv s) (cis (-α) * w) := by rw [chart_rot he, e1]
  unfold PlaneRay.extMean
  rw [e2, jCoord_chart (tip_rot he s) hw', jCoord_chart h2 hw, chartTerm_rot he p s hw', hn, e1]
  ring

theorem loss_rot (z : ℂ) : (rot α e).loss (cis α * z) = e.loss z := by
  unfold PlaneRay.loss
  congr 1
  ext t
  exact ext_rot he t z

omit he in
theorem out_rot (e : PlaneRay) (α s : ℝ) (z : ℂ) : cis α * z ∈ (rot α e).outside s ↔ z ∈ e.outside s := by
  unfold PlaneRay.outside
  rw [trace_rot, mem_compl_iff, mem_compl_iff]
  refine not_congr ⟨fun ⟨x, hx, h⟩ => mul_left_cancel₀ (cis_ne α) h ▸ hx, fun h => ⟨_, h, rfl⟩⟩

theorem mean_rot (hb : e.hasBanks p s) : ∃ n : ℤ, ∀ z ∈ e.outside s,
    (rot α e).mean p s (cis α * z) = e.mean p s z + tc p α + n * p.r ∧
      (z ∉ e.exterior s → Tendsto (fun t => (rot α e).extMean p t (cis α * z)) (𝓝[<] (e.loss z)) (𝓝 ((rot α e).mean p s (cis α * z)))) := by
  obtain ⟨n, h⟩ := extMean_rot he p α
  refine ⟨n, fun z hz => ?_⟩
  by_cases hx : z ∈ e.exterior s
  · refine ⟨?_, fun H => (H hx).elim⟩
    simp only [PlaneRay.mean, ite_eq_left hx, ite_eq_left ((ext_rot (α := α) he s z).2 hx)]
    exact h s z hx
  have hz0 : z ≠ 0 := fun h0 => hz (h0.symm ▸ N21_3.zero_mem_trace _ _)
  have ht := hb.2 _ ⟨hz, hx⟩
  have hlim : Tendsto (fun t => (rot α e).extMean p t (cis α * z)) (𝓝[<] (e.loss z)) (𝓝 (e.mean p s z + tc p α + n * p.r)) := by
    refine ((ht.add tendsto_const_nhds).add tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hlt
    exact (h t z (exterior_before he hlt hz0)).symm
  have heq : (rot α e).mean p s (cis α * z) = e.mean p s z + tc p α + n * p.r := by
    rw [PlaneRay.mean, ite_eq_right (mt (ext_rot he s z).1 hx), loss_rot he]
    exact hlim.limUnder_eq
  exact ⟨heq, fun _ => by rw [heq]; exact hlim⟩

omit he in
theorem back (α : ℝ) (z : ℂ) : cis α * (cis (-α) * z) = z := by rw [← mul_assoc, cis_mul_neg, one_mul]

theorem banks_rot (hb : e.hasBanks p s) : (rot α e).hasBanks p s ∧ ∃ n : ℤ, ∀ z ∈ (rot α e).outside s,
    (rot α e).mean p s z = e.mean p s (cis (-α) * z) + tc p α + n * p.r := by
  obtain ⟨n, h⟩ := mean_rot (α := α) he hb
  have hm : ∀ z ∈ (rot α e).outside s, (rot α e).mean p s z = e.mean p s (cis (-α) * z) + tc p α + n * p.r := fun z hz => by
    have h1 := (h (cis (-α) * z) ((out_rot e α s _).1 (by rwa [back]))).1
    rwa [back] at h1
  refine ⟨⟨?_, fun z hz => ?_⟩, n, hm⟩
  · intro z hz
    have hz' : cis (-α) * z ∈ e.outside s := (out_rot e α s _).1 (by rwa [back])
    have ho : IsOpen ((rot α e).outside s) := by
      have h1 : (rot α e).outside s = (fun z => cis (-α) * z) ⁻¹' e.outside s := by
        ext w; rw [mem_preimage, ← out_rot e α s, back]
      rw [h1]
      exact ((N21_3.isClosed_trace _ s (he s).1 (he s).2.2.1).isOpen_compl).preimage (continuous_const.mul continuous_id)
    have hloc : (fun x => e.mean p s (cis (-α) * x) + tc p α + n * p.r) =ᶠ[𝓝 z] (rot α e).mean p s :=
      (ho.eventually_mem hz).mono fun w hw => (hm w hw).symm
    apply (harmonicAt_congr_nhds hloc).mp
    have hc := N4_1.harmonicAt_comp (f := fun w => cis (-α) * w) (hb.1 _ hz') (analyticAt_const.mul analyticAt_id)
    exact (hc.add (harmonicAt_const _ _)).add (harmonicAt_const _ _)
  · have h1 : cis (-α) * z ∈ e.outside s := (out_rot e α s _).1 (by rw [back]; exact hz.1)
    have h2 : cis (-α) * z ∉ e.exterior s := fun h => hz.2 (by have := (ext_rot (α := α) he s _).2 h; rwa [back] at this)
    have h3 := (h _ h1).2 h2
    rw [← loss_rot (α := α) he, back] at h3
    exact h3

theorem represents_rot {M : PlaneField} (hb : e.hasBanks p s) {m : ℤ} (hm : Represents M (e.outside s) (fun z => e.mean p s z + m * p.r)) :
    (rot α e).hasBanks p s ∧ ∃ k : ℤ, Represents (pullAdd ⊤ (fun z => cis (-α) * z) (fun _ => tc p α) M) ((rot α e).outside s)
      (fun z => (rot α e).mean p s z + k * p.r) := by
  obtain ⟨h', n, hn⟩ := banks_rot (α := α) he hb
  refine ⟨h', m - n, fun φ hφ => ?_⟩
  have ha : cis (-α) ≠ 0 := cis_ne _
  have hO : ∀ z ∈ (rot α e).outside s, cis (-α) * z ∈ e.outside s := fun z hz => (out_rot e α s _).1 (by rwa [back])
  have ht : tsupport (push ha φ : ℂ → ℝ) ⊆ e.outside s := by
    intro z hz
    have hi := hO _ (hφ (support_scale ha φ hz))
    simpa only [mul_div_cancel₀ _ ha] using hi
  let g := fun z => e.mean p s (cis (-α) * z) + m * p.r
  have hg : ContinuousOn g (tsupport φ) := by
    intro z hz
    have h₁ := (hb.1 _ (hO z (hφ hz))).1.continuousAt
    exact ((h₁.comp (continuousAt_const.mul continuousAt_id)).add continuousAt_const).continuousWithinAt
  rw [pullAdd_scale_apply ha, hm _ ht]
  have hc := integral_mul_confPushTest (bij_scale ha) φ (fun z => e.mean p s z + m * p.r)
  refine (congrArg (· + tc p α * mass φ) hc).trans ?_
  refine (integral_add_constant φ hg (tc p α)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · dsimp only [g]
    rw [hn z (hφ hz), Int.cast_sub]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hz]

end IGBlueprint.Lib.N50_2Fin.LowY
