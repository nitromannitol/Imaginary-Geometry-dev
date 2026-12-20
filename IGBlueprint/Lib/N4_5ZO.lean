import IGBlueprint.Lib.N4_5ZN
import InteractingSLE.GFF.LocalSets.SubdomainCov
import InteractingSLE.Spec.Sec7.LocalExtA3Var

/-!
# Node 4.5: no jump at a closing stop

* `kill a t₀` is the stage `a` killed at `t₀`. For `t₀ ≤ life` it is generated
  (`generated_kill`), and the domain off its whole trace is the domain off the trace of `a` up to
  `t₀` (`offTr_kill`). `TraceCov` at the killed stage gives the left continuity of
  `t ↦ greenCov (offAt a t) Φ Φ` before the lifetime (**`greenCov_left`**).
* At a stop of the driving filtration the conditional variance of a test is the variance off the
  trace (`condExp_sq_stop`), and the squared increment of the conditional means between two
  ordered stops has mean the drop of the variance (`integral_sq_sub_stop`).
* Hence the conditional means have no jump at a limit stop (**`condExp_iSup_stop`**), the
  conditional mean at a stop equal to the closing time of a pocket is the frozen value
  (**`mean_at_close`**), and the mean at the end in a pocket closed before the lifetime follows
  from a closing stop and freezing events (**`mean_end_early_of`**).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZO

open IGBlueprint IGBlueprint.Lib.N4_5L

/-- The stage killed at `t₀`. -/
def kill (a : Stage) (t₀ : ℝ≥0) : Stage :=
  ⟨⟨a.W, a.V, (t₀ : ℝ≥0∞)⟩, fun t => a.η (min t t₀)⟩

theorem kill_eta (a : Stage) (t₀ : ℝ≥0) {t : ℝ≥0} (ht : t ≤ t₀) : (kill a t₀).η t = a.η t := by
  show a.η (min t t₀) = a.η t
  rw [min_eq_left ht]

theorem kill_track (a : Stage) (t₀ : ℝ≥0) {s : ℝ≥0} (hs : s ≤ t₀) :
    (kill a t₀).track s = a.track s := by
  unfold Stage.track
  refine image_congr fun t ht => kill_eta a t₀ (ht.2.trans hs)

/-- **The killed stage is generated.** -/
theorem generated_kill {a : Stage} (ha : a.generated) {t₀ : ℝ≥0} (ht : (t₀ : ℝ≥0∞) ≤ a.life) :
    (kill a t₀).generated := by
  obtain ⟨hη, him, -, -⟩ := ha
  have h1 := hη.mono_horizon ht
  refine ⟨⟨?_, ?_, fun t htt => ?_⟩, fun t htt => ?_, fun t htt => ?_, fun h => ?_⟩
  · show a.η (min 0 t₀) = 0
    rw [min_eq_left (zero_le (a := t₀))]
    exact h1.1
  · refine h1.2.1.congr fun t htt => ?_
    exact kill_eta a t₀ (ENNReal.coe_le_coe.1 htt)
  · have e : (kill a t₀).η '' Icc 0 t = a.η '' Icc 0 t :=
      image_congr fun s hs => kill_eta a t₀ (hs.2.trans (ENNReal.coe_le_coe.1 htt.le))
    show InteractingSLE.IsFilling _ ((kill a t₀).η '' Icc 0 t)
    rw [e]
    exact h1.2.2 t htt
  · have htt' : t ≤ t₀ := ENNReal.coe_le_coe.1 htt
    rw [kill_eta a t₀ htt']
    exact him t ((ENNReal.coe_le_coe.2 htt').trans ht)
  · have htt' : t₀ ≤ t := ENNReal.coe_le_coe.1 htt
    show a.η (min t t₀) = a.η (min ((t₀ : ℝ≥0∞).toNNReal) t₀)
    rw [ENNReal.toNNReal_coe, min_eq_right htt', min_self]
  · exact absurd h ENNReal.coe_ne_top

theorem offAt_kill (a : Stage) (t₀ : ℝ≥0) {u : ℝ≥0∞} (hu : u ≤ t₀) :
    offAt (kill a t₀) u = offAt a u := by
  have h : u.toNNReal ≤ t₀ := by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hu
  unfold offAt
  rw [kill_track a t₀ h]

/-- The domain off the whole trace of the killed stage is the domain off the trace up to `t₀`. -/
theorem offTr_kill {a : Stage} (ha : a.generated) {t₀ : ℝ≥0} (ht : (t₀ : ℝ≥0∞) ≤ a.life) :
    (IGBlueprint.Lib.N4_5K.offTr (kill a t₀).path : Set ℂ) = offAt a t₀ := by
  have hg := generated_kill ha ht
  rw [IGBlueprint.Lib.N4_5K.coe_offTr]
  unfold offAt
  rw [ENNReal.toNNReal_coe]
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, fun h => hn ?_⟩
    obtain ⟨s, hs, rfl⟩ := h.2
    rw [← kill_eta a t₀ hs.2]
    exact IGBlueprint.Lib.N4_5Q.mem_finiteTrace hg s
  · rintro ⟨hz, hn⟩
    refine ⟨hz, fun h => hn ⟨hz, ?_⟩⟩
    obtain ⟨⟨s, hs, hsz⟩, -⟩ := IGBlueprint.Lib.N4_7Dim.finiteTrace_subset hg ⟨hz, h⟩
    have hs' : s ≤ t₀ := ENNReal.coe_le_coe.1 hs
    rw [kill_eta a t₀ hs'] at hsz
    exact ⟨s, ⟨bot_le, hs'⟩, hsz⟩

/-- **The variance off the trace is left continuous in time** before the lifetime. -/
theorem greenCov_left {a : Stage} (ha : a.generated) {t₀ : ℝ≥0} (ht : (t₀ : ℝ≥0∞) < a.life)
    {t : ℕ → ℝ≥0∞} (hmono : Monotone t) (hlt : ∀ n, t n < t₀)
    (hlim : Tendsto t atTop (𝓝 (t₀ : ℝ≥0∞))) (Φ : HTest) :
    Tendsto (fun n => greenCov (offAt a (t n)) Φ Φ) atTop (𝓝 (greenCov (offAt a t₀) Φ Φ)) := by
  have h := IGBlueprint.Lib.N4_5Q.traceCov (kill a t₀) (generated_kill ha ht.le) t hmono hlt hlim Φ
  have e1 : ∀ n, offAt (kill a t₀) (t n) = offAt a (t n) := fun n => offAt_kill a t₀ (hlt n).le
  have e2 : QuantumZipper.zeroGFFTestCov (IGBlueprint.Lib.N4_5K.offTr (kill a t₀).path) Φ Φ =
      greenCov (offAt a t₀) Φ Φ := by
    show QuantumZipper.zeroGFFTestCov _ Φ Φ = QuantumZipper.zeroGFFTestCov _ Φ Φ
    rw [offTr_kill ha ht.le]
  simp only [e1] at h
  rw [e2] at h
  exact h

section Moment

open IGBlueprint.Lib.N2_2Integrand ProbabilityTheory Complex

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The variance off the trace at a random time. -/
noncomputable def varAt (X : Ω → Stage) (τ : Ω → ℝ≥0∞) (Φ : HTest) (ω : Ω) : ℝ :=
  greenCov (offAt (X ω) (τ ω)) Φ Φ

theorem memLp_eval (hC : SignedCoupling q w P F X B h) (Φ : HTest) :
    MemLp (fun ω => h ω Φ) 2 P := by
  have : IsProbabilityMeasure P := hC.1
  have hcent := gff_centred (q := q) (w := w) hC
  have h1 : MemLp (fun ω => (h ω - meanD w q) Φ) 2 P :=
    (hcent.process.gaussian.hasGaussianLaw_eval Φ).memLp_two
  refine (h1.add (memLp_const (meanD w q Φ))).ae_eq (Eventually.of_forall fun ω => ?_)
  simp

/-- **The conditional second moment at a stop**: the conditional variance is the variance off the
trace. -/
theorem condExp_sq_stop (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) (Φ : HTest) :
    P[fun ω => h ω Φ ^ 2 | hτ.measurableSpace] =ᵐ[P]
      fun ω => varAt X τ Φ ω + (P[fun ω => h ω Φ | hτ.measurableSpace] ω) ^ 2 := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨M, hM, hc⟩ := IGBlueprint.Lib.N4_5T.master_green hC hq hw r hτ hτζ
  have hce := IGBlueprint.Lib.N4_5T.condExp_master hC hτ hτζ hM hc Φ
  have hm : hτ.measurableSpace ≤ mΩ := hτ.measurableSpace_le
  have hL := memLp_eval hC Φ
  set Y := hL.1.mk _ with hYdef
  have hY : Measurable Y := hL.1.stronglyMeasurable_mk.measurable
  have hYe : (fun ω => h ω Φ) =ᵐ[P] Y := hL.1.ae_eq_mk
  have hgood := IGBlueprint.Lib.N4_5T.offAt_good hC hτζ
  have hcY : ∀ c : ℝ, P[fun ω => cexp (I * ((c * Y ω : ℝ) : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => InteractingSLE.LocalExt.cfVal (c * M ω Φ) (c ^ 2 * varAt X τ Φ ω) := by
    intro c
    have e1 : P[fun ω => cexp (I * ((c * Y ω : ℝ) : ℂ)) | hτ.measurableSpace] =ᵐ[P]
        P[fun ω => cexp (I * (h ω (c • Φ) : ℂ)) | hτ.measurableSpace] := by
      refine condExp_congr_ae ?_
      filter_upwards [hYe] with ω hω
      rw [map_smul, smul_eq_mul, hω]
    filter_upwards [e1, hc (c • Φ), hgood] with ω h1 h2 h3
    rw [h1, h2, charGaussian, InteractingSLE.LocalExt.cfVal, map_smul, smul_eq_mul, varAt]
    show cexp (I * ((c * M ω Φ : ℝ) : ℂ) - ((QuantumZipper.zeroGFFTestCov (offAt (X ω) (τ ω))
      ⇑(c • Φ) ⇑(c • Φ) : ℝ) : ℂ) / 2) = _
    rw [InteractingSLE.LocalSets.zeroGFFTestCov_smul_self h3.1 h3.2]
    congr 1
    push_cast
    ring
  have hint : Integrable (fun ω => (Y ω - 0) ^ 2) P := by
    simpa using (hL.ae_eq hYe).integrable_sq
  have h2 := InteractingSLE.LocalExt.ae_condExp_sq_sub_of_condGauss hm hY hcY 0 hint
  have e2 : P[fun ω => h ω Φ ^ 2 | hτ.measurableSpace] =ᵐ[P]
      P[fun ω => (Y ω - 0) ^ 2 | hτ.measurableSpace] := by
    refine condExp_congr_ae ?_
    filter_upwards [hYe] with ω hω
    rw [hω, sub_zero]
  filter_upwards [e2, h2, hce] with ω a b c
  rw [a, b, c, sub_zero]

/-- **The second moment at a stop**: the variance off the trace is integrable and the second
moment of the test splits into its mean and the squared conditional mean. -/
theorem integral_sq_stop (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) (Φ : HTest) :
    Integrable (varAt X τ Φ) P ∧ ∫ ω, h ω Φ ^ 2 ∂P =
      ∫ ω, varAt X τ Φ ω ∂P + ∫ ω, (P[fun ω => h ω Φ | hτ.measurableSpace] ω) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hC.1
  have hm : hτ.measurableSpace ≤ mΩ := hτ.measurableSpace_le
  have hmom := condExp_sq_stop hC hq hw r hτ hτζ Φ
  have hL := memLp_eval hC Φ
  have hμ2 := (hL.condExp (m := hτ.measurableSpace) one_le_two).integrable_sq
  have hv : Integrable (varAt X τ Φ) P := by
    refine ((integrable_condExp (m := hτ.measurableSpace)
      (f := fun ω => h ω Φ ^ 2)).sub hμ2).congr ?_
    filter_upwards [hmom] with ω hω
    simp only [Pi.sub_apply]
    rw [hω]
    ring
  refine ⟨hv, ?_⟩
  rw [← integral_condExp hm, integral_congr_ae hmom, integral_add hv hμ2]

/-- **Orthogonality of the increments at two ordered stops.** -/
theorem integral_sq_sub_stop (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (r : RecordedDrive w X) {τ τ' : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ)
    (hτ' : IsStoppingTime (driveInfo P w X r) τ') (hle : τ ≤ τ')
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) (hτζ' : ∀ᵐ ω ∂P, τ' ω < (X ω).life) (Φ : HTest) :
    ∫ ω, (P[fun ω => h ω Φ | hτ'.measurableSpace] ω -
        P[fun ω => h ω Φ | hτ.measurableSpace] ω) ^ 2 ∂P =
      ∫ ω, varAt X τ Φ ω ∂P - ∫ ω, varAt X τ' Φ ω ∂P := by
  have : IsProbabilityMeasure P := hC.1
  have hm : hτ.measurableSpace ≤ mΩ := hτ.measurableSpace_le
  have hm' : hτ'.measurableSpace ≤ mΩ := hτ'.measurableSpace_le
  have h12 : hτ.measurableSpace ≤ hτ'.measurableSpace := hτ.measurableSpace_mono hτ' hle
  have hL := memLp_eval hC Φ
  set μ := P[fun ω => h ω Φ | hτ.measurableSpace] with hμdef
  set μ' := P[fun ω => h ω Φ | hτ'.measurableSpace] with hμ'def
  have hμL : MemLp μ 2 P := hL.condExp one_le_two
  have hμL' : MemLp μ' 2 P := hL.condExp one_le_two
  obtain ⟨-, e1⟩ := integral_sq_stop hC hq hw r hτ hτζ Φ
  obtain ⟨-, e2⟩ := integral_sq_stop hC hq hw r hτ' hτζ' Φ
  have hprod : Integrable (μ' * μ) P := by
    have h1 := (hμL'.add hμL).integrable_sq
    refine ((h1.sub hμL'.integrable_sq).sub hμL.integrable_sq).div_const 2 |>.congr
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  have hcross : ∫ ω, (μ' * μ) ω ∂P = ∫ ω, μ ω ^ 2 ∂P := by
    rw [← integral_condExp hm]
    have hpull := condExp_mul_of_aestronglyMeasurable_right (m := hτ.measurableSpace)
      stronglyMeasurable_condExp.aestronglyMeasurable hprod (hμL'.integrable one_le_two)
    have htow : P[μ' | hτ.measurableSpace] =ᵐ[P] μ := condExp_condExp_of_le h12 hm'
    refine integral_congr_ae ?_
    filter_upwards [hpull, htow] with ω a b
    rw [a, Pi.mul_apply, b, sq]
  have e3 : ∫ ω, (μ' ω - μ ω) ^ 2 ∂P =
      ∫ ω, μ' ω ^ 2 ∂P - 2 * ∫ ω, (μ' * μ) ω ∂P + ∫ ω, μ ω ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_sub hμL'.integrable_sq (hprod.const_mul 2)]
    have hi : Integrable (fun ω => μ' ω ^ 2 - 2 * (μ' * μ) ω) P :=
      hμL'.integrable_sq.sub (hprod.const_mul 2)
    rw [← integral_add hi hμL.integrable_sq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  rw [e3, hcross]
  linarith

/-- The variance off the trace is nonnegative and antitone in time before the lifetime. -/
theorem greenCov_anti {a : Stage} (ha : InteractingSLE.IsGeneratingTrace a.W a.life a.η)
    {u u' : ℝ≥0∞} (hu : u ≤ u') (hu' : u' < a.life) (Φ : HTest) :
    0 ≤ greenCov (offAt a u') Φ Φ ∧ greenCov (offAt a u') Φ Φ ≤ greenCov (offAt a u) Φ Φ := by
  have h1 := IGBlueprint.Lib.N4_5M.offAt_open ha hu'
  have h0 := IGBlueprint.Lib.N4_5M.offAt_open ha (hu.trans_lt hu')
  refine ⟨?_, InteractingSLE.LocalSets.zeroGFFTestCov_mono h1.1 h0.1 ?_ h0.2 Φ⟩
  · show 0 ≤ QuantumZipper.zeroGFFTestCov _ Φ Φ
    rw [IGBlueprint.Lib.N4_5O.cov_eq_norm_proj h1.1 h1.2]
    positivity
  · intro z hz
    refine ⟨hz.1, fun h => hz.2 ⟨h.1, ?_⟩⟩
    obtain ⟨s, hs, hsz⟩ := h.2
    exact ⟨s, ⟨hs.1, hs.2.trans (ENNReal.toNNReal_mono (ne_top_of_lt hu') hu)⟩, hsz⟩

/-- Pointwise left continuity of the variance along a nondecreasing sequence of times. -/
theorem tendsto_greenCov {a : Stage} (ha : a.generated) {t : ℕ → ℝ≥0∞} {t₀ : ℝ≥0∞}
    (hmono : Monotone t) (hle : ∀ n, t n ≤ t₀) (ht₀ : t₀ < a.life)
    (hlim : Tendsto t atTop (𝓝 t₀)) (Φ : HTest) :
    Tendsto (fun n => greenCov (offAt a (t n)) Φ Φ) atTop (𝓝 (greenCov (offAt a t₀) Φ Φ)) := by
  by_cases hex : ∃ n, t n = t₀
  · obtain ⟨n, hn⟩ := hex
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
    show _ = greenCov (offAt a (t m)) Φ Φ
    rw [le_antisymm (hle m) (hn ▸ hmono hm)]
  · push Not at hex
    have hne : t₀ ≠ ⊤ := ne_top_of_lt ht₀
    have hlt : ∀ n, t n < ((t₀.toNNReal : ℝ≥0) : ℝ≥0∞) := fun n => by
      rw [ENNReal.coe_toNNReal hne]; exact lt_of_le_of_ne (hle n) (hex n)
    have h := greenCov_left ha (by rw [ENNReal.coe_toNNReal hne]; exact ht₀) hmono hlt
      (by rw [ENNReal.coe_toNNReal hne]; exact hlim) Φ
    rwa [ENNReal.coe_toNNReal hne] at h

/-- **No jump at a limit stop.** Along nondecreasing stops increasing to a stop before the
lifetime, the conditional mean given all of them is the conditional mean at the limit stop. -/
theorem condExp_iSup_stop (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (hgen : ∀ᵐ ω ∂P, (X ω).generated) (r : RecordedDrive w X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n)) (hmono : ∀ n, τ n ≤ τ (n + 1))
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P w X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hσζ : ∀ᵐ ω ∂P, σ ω < (X ω).life)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (Φ : HTest) :
    P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace] =ᵐ[P]
      P[fun ω => h ω Φ | hσ.measurableSpace] := by
  have : IsProbabilityMeasure P := hC.1
  have hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life := fun n => by
    filter_upwards [hσζ] with ω hω using (hle n ω).trans_lt hω
  have hmono' : ∀ ω, Monotone fun n => τ n ω := fun ω =>
    monotone_nat_of_le_succ fun n => hmono n ω
  set μ := fun n => P[fun ω => h ω Φ | (hτ n).measurableSpace] with hμdef
  set μσ := P[fun ω => h ω Φ | hσ.measurableSpace] with hμσdef
  -- the squared distances tend to zero
  have hd : ∀ n, ∫ ω, (μσ ω - μ n ω) ^ 2 ∂P =
      ∫ ω, varAt X (τ n) Φ ω ∂P - ∫ ω, varAt X σ Φ ω ∂P := fun n =>
    integral_sq_sub_stop hC hq hw r (hτ n) hσ (hle n) (hτζ n) hσζ Φ
  have hvint : ∀ n, Integrable (varAt X (τ n) Φ) P := fun n =>
    (integral_sq_stop hC hq hw r (hτ n) (hτζ n) Φ).1
  have hconv : Tendsto (fun n => ∫ ω, varAt X (τ n) Φ ω ∂P) atTop
      (𝓝 (∫ ω, varAt X σ Φ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (varAt X (τ 0) Φ)
      (fun n => (hvint n).aestronglyMeasurable) (hvint 0) (fun n => ?_) ?_
    · filter_upwards [hC.2.2, hτζ n] with ω hg hlt
      have e := greenCov_anti hg (hmono' ω (Nat.zero_le n)) hlt Φ
      exact (Real.norm_of_nonneg e.1).trans_le e.2
    · filter_upwards [hgen, hσζ, hlim] with ω hg hlt hl
      exact tendsto_greenCov hg (hmono' ω) (fun n => hle n ω) hlt hl Φ
  have hd0 : Tendsto (fun n => ∫ ω, (μσ ω - μ n ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have := hconv.sub_const (∫ ω, varAt X σ Φ ω ∂P)
    rw [sub_self] at this
    exact this.congr fun n => (hd n).symm
  -- Lévy's upward theorem and Fatou
  have hL := tendsto_ae_condExp (μ := P) (ℱ := IGBlueprint.Lib.N4_5L.stopFilt hτ hmono)
    (fun ω => h ω Φ)
  set Z := P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace] with hZ
  have hmeas : ∀ n, Measurable fun ω => μσ ω - μ n ω := fun n =>
    (stronglyMeasurable_condExp.mono hσ.measurableSpace_le).measurable.sub
      (stronglyMeasurable_condExp.mono (hτ n).measurableSpace_le).measurable
  have hLp := memLp_eval hC Φ
  have hsqint : ∀ n, Integrable (fun ω => (μσ ω - μ n ω) ^ 2) P := fun n =>
    ((hLp.condExp one_le_two).sub (hLp.condExp one_le_two)).integrable_sq
  have hfat := lintegral_liminf_le' (μ := P) (u := atTop)
    (f := fun n ω => ENNReal.ofReal ((μσ ω - μ n ω) ^ 2))
    (fun n => (ENNReal.measurable_ofReal.comp ((hmeas n).pow_const 2)).aemeasurable)
  have hlhs : (fun ω => liminf (fun n => ENNReal.ofReal ((μσ ω - μ n ω) ^ 2)) atTop) =ᵐ[P]
      fun ω => ENNReal.ofReal ((μσ ω - Z ω) ^ 2) := by
    filter_upwards [hL] with ω hω
    refine Tendsto.liminf_eq ?_
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_const_nhds.sub hω).pow 2))
  have hrhs : liminf (fun n => ∫⁻ ω, ENNReal.ofReal ((μσ ω - μ n ω) ^ 2) ∂P) atTop = 0 := by
    refine Tendsto.liminf_eq ?_
    have e : (fun n => ∫⁻ ω, ENNReal.ofReal ((μσ ω - μ n ω) ^ 2) ∂P) =
        fun n => ENNReal.ofReal (∫ ω, (μσ ω - μ n ω) ^ 2 ∂P) := funext fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hsqint n)
        (Eventually.of_forall fun ω => sq_nonneg _)).symm
    rw [e, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hd0
  rw [lintegral_congr_ae hlhs, hrhs, nonpos_iff_eq_zero, lintegral_eq_zero_iff'] at hfat
  · filter_upwards [hfat] with ω hω
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω
    have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 (le_antisymm hω (sq_nonneg _))
    linarith
  · refine (ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ 2)).aemeasurable
    exact (stronglyMeasurable_condExp.mono hσ.measurableSpace_le).measurable.sub
      (stronglyMeasurable_condExp.mono (iSup_le fun n =>
        (hτ n).measurableSpace_le)).measurable

end Moment

/-- A pocket of the path of a generated stage lies in the domain off the trace at every time. -/
theorem pocket_sub_offAt {a : Stage} (ha : a.generated) {p : Pocket} (hp : p.ofChord a.path)
    (u : ℝ≥0∞) : points p.dom ⊆ offAt a u := by
  obtain ⟨z₀, -, hz₀⟩ := hp.2.2.2.1
  intro z hz
  have hz' : z ∈ IGBlueprint.H \ a.path.finiteTrace := by
    rw [hz₀] at hz
    exact connectedComponentIn_subset _ _ hz
  refine ⟨hz'.1, fun h => hz'.2 ?_⟩
  obtain ⟨s, -, rfl⟩ := h.2
  exact IGBlueprint.Lib.N4_5Q.mem_finiteTrace ha s

section Close

open IGBlueprint.Lib.N2_2Integrand IGBlueprint.Lib.N2_8

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **The conditional mean along stops increasing strictly to the closing time of a pocket** is
the pairing with any mean that has the point mean of the pocket. -/
theorem condExp_iSup_close {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life) (Φ : HTest) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → tsupport Φ ⊆ points p.dom →
      (∀ n, S n ω < IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p) →
      Tendsto (fun n => S n ω) atTop (𝓝 (IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p)) →
      ∀ m : ℂ → ℝ, IGBlueprint.Lib.N4_5J.PointMean k w p m →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, m z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  have hlaw := IGBlueprint.Lib.N4_5ZN.map_stageLaw hk.1 hw.1 hC hXm hfg
  have hfr : ∀ᵐ ω ∂P, (X ω).generated → (X ω).toDrive.frozen w → SimpleStage (X ω) →
      (X ω).W 0 = 0 → (X ω).toDrive.transports w → ∀ p : Pocket, p.eligible w (X ω).path →
      IGBlueprint.Lib.N4_5ZL.Frozen k w (X ω) p := by
    have h1 := IGBlueprint.Lib.N4_5ZL.ae_frozen k w hk.1
    rw [← hlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  have hsimple : ∀ᵐ ω ∂P, SimpleStage (X ω) := by
    have h1 := IGBlueprint.Lib.N2_8Four.n2_8_of_transfer k w hk hw
      (IGBlueprint.Lib.N2_8Transfer.simpleTransfer hk hw)
    rw [← hlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  have hW0 : ∀ᵐ ω ∂P, (X ω).W 0 = 0 := by
    filter_upwards [hC.2.1.1.2.2.2.2] with ω hω using hω.1
  have htr := IGBlueprint.Lib.N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X)
    (F := F) (B := B) ⟨hC.1, hC.2.1.1⟩
  have hL := tendsto_ae_condExp (μ := P) (ℱ := IGBlueprint.Lib.N4_5L.stopFilt hS hmono)
    (fun ω => h ω Φ)
  have hst := fun n => IGBlueprint.Lib.N4_5ZN.condExp_stop hC hk.1 hw.1 r (hS n) (hSl n) Φ
  filter_upwards [hfr, hsimple, hW0, htr, hfg, hL, ae_all_iff.2 hst]
    with ω hF hs hW0 htr hfg hL hst
  intro p hp hΦ hlt hSt m hm
  have hFr := hF hfg.2 hfg.1 hs hW0 htr.2 p hp
  have hcW := IGBlueprint.Lib.N4_5W.continuous_W_of_frozen hfg.1
  have hT := IGBlueprint.Lib.N4_5ZM.tendsto_pair_frozen k w hcW hW0 hp.1 hFr hm Φ hΦ
  have hne : ∀ n, S n ω ≠ ⊤ := fun n => ne_top_of_lt (hlt n)
  have hseq : Tendsto (fun n => (S n ω).toNNReal) atTop
      (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞))
        (𝓝[<] IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p)) := by
    rw [tendsto_comap_iff]
    have e : ((fun s : ℝ≥0 => (s : ℝ≥0∞)) ∘ fun n => (S n ω).toNNReal) = fun n => S n ω :=
      funext fun n => ENNReal.coe_toNNReal (hne n)
    rw [e]
    exact tendsto_nhdsWithin_iff.2 ⟨hSt, Eventually.of_forall hlt⟩
  have e1 : Tendsto (fun n => P[fun ω => h ω Φ | (hS n).measurableSpace] ω) atTop
      (𝓝 (∫ z, m z * Φ z)) := by
    refine (hT.comp hseq).congr fun n => ?_
    have hd := (IGBlueprint.Lib.N4_5ZM.disjoint_hull hp.1 hFr
      (show (((S n ω).toNNReal : ℝ≥0) : ℝ≥0∞) < _ by
        rw [ENNReal.coe_toNNReal (hne n)]; exact hlt n)).mono_left hΦ
    exact (hst n hd).symm
  exact tendsto_nhds_unique hL e1

/-- **The mean at a stop equal to the closing time of a pocket**: if stops increase strictly to a
stop before the lifetime, then at every pocket closed at that stop the conditional mean at the
stop is the pairing with any mean that has the point mean of the pocket. -/
theorem mean_at_close {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hmono : ∀ n, τ n ≤ τ (n + 1)) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hσζ : ∀ᵐ ω ∂P, σ ω < (X ω).life)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (Φ : HTest) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → tsupport Φ ⊆ points p.dom →
      IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p = σ ω → (∀ n, τ n ω < σ ω) →
      ∀ m : ℂ → ℝ, IGBlueprint.Lib.N4_5J.PointMean k w p m →
      P[fun ω => h ω Φ | hσ.measurableSpace] ω = ∫ z, m z * Φ z := by
  have hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life := fun n => by
    filter_upwards [hσζ] with ω hω using (hle n ω).trans_lt hω
  have h1 := condExp_iSup_close hk hw hC hXm hfg r hτ hmono hτζ Φ
  have h2 := condExp_iSup_stop hC hk.1 hw.1 (hfg.mono fun ω h => h.2) r hτ hmono hσ hle hσζ
    hlim Φ
  filter_upwards [h1, h2, hlim] with ω h1 h2 hl p hp hΦ hcl hlt m hm
  rw [← h2]
  exact h1 p hp hΦ (fun n => hcl ▸ hlt n) (hcl ▸ hl) m hm

/-- The domain off the trace up to a time shrinks as the time grows. -/
theorem offAt_anti {a : Stage} {u u' : ℝ≥0∞} (hu : u ≤ u') (hu' : u' ≠ ⊤) :
    offAt a u' ⊆ offAt a u := by
  intro z hz
  refine ⟨hz.1, fun h => hz.2 ⟨h.1, ?_⟩⟩
  obtain ⟨s, hs, hsz⟩ := h.2
  exact ⟨s, ⟨hs.1, hs.2.trans (ENNReal.toNNReal_mono hu' hu)⟩, hsz⟩

/-- **The mean at the end in a pocket closed before the lifetime, from a closing stop and freezing
events.** Let `σ` be a stop announced by stops `τ j`, and let `E m` be events known at
`min σ (S m)` on which the test lies in an open part `C` of the domain off the trace at every later
`S n` that is relatively closed in the domain off the trace at `min σ (S m)`. If almost surely
every eligible pocket closed before the lifetime that contains the support of the test closes at
`σ`, strictly after every `τ j`, and some `E m` holds with `σ < S m` (for the pockets with a given
property `Q`), then the conditional mean
of the test given the end is the pairing with any mean that has the point mean of the pocket. -/
theorem mean_end_early_of {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life) (Φ : HTest)
    {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ j, IsStoppingTime (driveInfo P w X r) (τ j))
    (hτm : ∀ j, τ j ≤ τ (j + 1)) {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P w X r) σ)
    (hle : ∀ j, τ j ≤ σ) (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => τ j ω) atTop (𝓝 (σ ω)))
    {E : ℕ → Set Ω} (hE : ∀ m, MeasurableSet[(hσ.min (hS m)).measurableSpace] (E m))
    (hgeo : ∀ m n, m ≤ n → ∀ᵐ ω ∂P, ω ∈ E m → ∃ C : Set ℂ, IsOpen C ∧
      C ⊆ offAt (X ω) (S n ω) ∧ closure C ∩ offAt (X ω) (min (σ ω) (S m ω)) ⊆ C ∧
      tsupport Φ ⊆ C)
    (Q : Ω → Pocket → Prop)
    (hcov : ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → tsupport Φ ⊆ points p.dom →
      Q ω p → IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p < (X ω).life →
      IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p = σ ω ∧ (∀ j, τ j ω < σ ω) ∧
        ∃ m, ω ∈ E m ∧ σ ω < S m ω) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → tsupport Φ ⊆ points p.dom → Q ω p →
      IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p < (X ω).life → ∀ m : ℂ → ℝ,
      IGBlueprint.Lib.N4_5J.PointMean k w p m →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, m z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  have hSm : ∀ m n, m ≤ n → S m ≤ S n := fun m n hmn => monotone_nat_of_le_succ hmono hmn
  -- the stops at `min σ (S m)`
  have hσm := fun m => hσ.min (hS m)
  have hσml : ∀ m, ∀ᵐ ω ∂P, min (σ ω) (S m ω) < (X ω).life := fun m => by
    filter_upwards [hSl m] with ω hω using (min_le_right _ _).trans_lt hω
  have hσS : ∀ m, (fun ω => min (σ ω) (S m ω)) ≤ S m := fun m ω => min_le_right _ _
  -- the end freezes on `E m`
  have hend : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω =
      P[fun ω => h ω Φ | (hS m).measurableSpace] ω := fun m =>
    IGBlueprint.Lib.N4_5T.condExp_end_frozen hC hk.1 hw.1 r hS hmono hSl Φ m
      ((hσm m).measurableSpace_mono (hS m) (hσS m) _ (hE m)) fun n hn => by
        filter_upwards [hgeo m n hn, hSl m] with ω hg hl hω
        obtain ⟨C, hCo, hCs, hCc, hΦ⟩ := hg hω
        refine ⟨C, hCo, hCs, fun z hz => hCc ⟨hz.1, offAt_anti (min_le_right _ _)
          (ne_top_of_lt hl) hz.2⟩, hΦ⟩
  -- the mean freezes from `min σ (S m)` to `S m` on `E m`
  have hfr : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → P[fun ω => h ω Φ | (hS m).measurableSpace] ω =
      P[fun ω => h ω Φ | (hσm m).measurableSpace] ω := fun m => by
    obtain ⟨M, hM, hc⟩ := IGBlueprint.Lib.N4_5T.master_green hC hk.1 hw.1 r (hσm m) (hσml m)
    obtain ⟨M', hM', hc'⟩ := IGBlueprint.Lib.N4_5T.master_green hC hk.1 hw.1 r (hS m) (hSl m)
    have h1 := IGBlueprint.Lib.N4_5T.freeze_stop hC r (hσm m) (hS m) (hσS m) (hσml m) (hSl m)
      hM hM' hc hc' Φ (hE m) (hgeo m m le_rfl)
    filter_upwards [h1, IGBlueprint.Lib.N4_5T.condExp_master hC (hσm m) (hσml m) hM hc Φ,
      IGBlueprint.Lib.N4_5T.condExp_master hC (hS m) (hSl m) hM' hc' Φ] with ω a b c hω
    rw [b, c, a hω]
  -- the value at the closing stop
  have hcl : ∀ m, ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path →
      tsupport Φ ⊆ points p.dom →
      IGBlueprint.Lib.N4_5ZE.closeTime (X ω) p = min (σ ω) (S m ω) →
      (∀ j, min (τ j ω) (S m ω) < min (σ ω) (S m ω)) →
      ∀ m' : ℂ → ℝ, IGBlueprint.Lib.N4_5J.PointMean k w p m' →
      P[fun ω => h ω Φ | (hσm m).measurableSpace] ω = ∫ z, m' z * Φ z := fun m => by
    refine mean_at_close hk hw hC hXm hfg r (fun j => (hτ j).min (hS m))
      (fun j ω => min_le_min_right _ (hτm j ω)) (hσm m) (fun j ω => min_le_min_right _ (hle j ω))
      (hσml m) ?_ Φ
    filter_upwards [hlim] with ω hω
    exact hω.min tendsto_const_nhds
  filter_upwards [ae_all_iff.2 hend, ae_all_iff.2 hfr, ae_all_iff.2 hcl, hcov]
    with ω hend hfr hcl hcov p hp hΦ hQ hlt m' hm'
  obtain ⟨e1, e2, m, hm, hσlt⟩ := hcov p hp hΦ hQ hlt
  have emin : min (σ ω) (S m ω) = σ ω := min_eq_left hσlt.le
  rw [hend m hm, hfr m hm]
  refine hcl m p hp hΦ (by rw [emin]; exact e1) (fun j => ?_) m' hm'
  rw [emin, min_eq_left ((e2 j).le.trans hσlt.le)]
  exact e2 j

end Close

end IGBlueprint.Lib.N4_5ZO
