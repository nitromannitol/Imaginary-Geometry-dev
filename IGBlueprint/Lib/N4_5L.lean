import IGBlueprint.Lib.N4_5K
import Mathlib.Probability.Martingale.Convergence

/-!
# Node 4.5, (CF): the characteristic identity given the chord as a limit

Piece 1 of the printed route (IG.tex 1755-1804): cuts approach the end, and the conditional
characteristic functions given the past converge. Here this is done for a filtration `ℱ` on a space
carrying the joint law of the chord and the field:

* `tendsto_condExp_complex`: Lévy's upward theorem for a bounded complex function, from Mathlib's real
  `tendsto_ae_condExp` applied to the real and imaginary parts.
* `condExp_limit`: if `E[cis h(Φ) | ℱ n] = charGaussian (m n) (v n)` and `m n → m∞`, `v n → v∞`
  almost surely, then `E[cis h(Φ) | ⨆ ℱ n] = charGaussian m∞ v∞`.
* **`charGiven_of_limit`**: hence `CharGiven k w M`, when the chord is measurable for `⨆ ℱ n` and the
  limits are `∫ M(chord) Φ` and the covariance of the zero-boundary GFF off the trace.
* `runMax`, `stopFilt`: an announcing sequence made increasing everywhere, and its filtration.
* **`charGiven_of_limitData`**: node 2.2 (`n2_2`, the conditional character `GreenGiven` off the trace
  up to a stopping time) at the announcing sequence of the IG I coupling of `coupled k w` supplies
  the conditional characters; `LimitData` asks for the limits.
* **`C2_of_limit`**: (C2) from `LimitData`, the measurability of the Gaussian value and the pocket
  means.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K

namespace IGBlueprint.Lib.N4_5L

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Lévy's upward theorem for a complex integrable function.** -/
theorem tendsto_condExp_complex [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {f : Ω → ℂ}
    (hf : Integrable f P) :
    ∀ᵐ x ∂P, Tendsto (fun n => (P[f | ℱ n]) x) atTop (𝓝 ((P[f | ⨆ n, ℱ n]) x)) := by
  have hle : ⨆ n, ℱ n ≤ mΩ := iSup_le fun n => ℱ.le n
  have hre := tendsto_ae_condExp (μ := P) (ℱ := ℱ) (fun x => (f x).re)
  have him := tendsto_ae_condExp (μ := P) (ℱ := ℱ) (fun x => (f x).im)
  have cre : ∀ m : MeasurableSpace Ω, m ≤ mΩ →
      (fun x => ((P[f | m]) x).re) =ᵐ[P] P[fun x => (f x).re | m] := fun m _ =>
    ContinuousLinearMap.comp_condExp_comm (m := m) hf Complex.reCLM
  have cim : ∀ m : MeasurableSpace Ω, m ≤ mΩ →
      (fun x => ((P[f | m]) x).im) =ᵐ[P] P[fun x => (f x).im | m] := fun m _ =>
    ContinuousLinearMap.comp_condExp_comm (m := m) hf Complex.imCLM
  have hre_n := ae_all_iff.2 fun n => cre (ℱ n) (ℱ.le n)
  have him_n := ae_all_iff.2 fun n => cim (ℱ n) (ℱ.le n)
  filter_upwards [hre, him, hre_n, him_n, cre _ hle, cim _ hle] with x h1 h2 h3 h4 h5 h6
  have t1 : Tendsto (fun n => ((P[f | ℱ n]) x).re) atTop (𝓝 ((P[f | ⨆ n, ℱ n]) x).re) := by
    rw [h5]
    exact h1.congr fun n => (h3 n).symm
  have t2 : Tendsto (fun n => ((P[f | ℱ n]) x).im) atTop (𝓝 ((P[f | ⨆ n, ℱ n]) x).im) := by
    rw [h6]
    exact h2.congr fun n => (h4 n).symm
  have t := ((Complex.continuous_ofReal.tendsto _).comp t1).add
    (((Complex.continuous_ofReal.tendsto _).comp t2).mul_const Complex.I)
  simp only [Function.comp_def, Complex.re_add_im] at t
  exact t

theorem continuous_charGaussian : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
  unfold charGaussian
  fun_prop

theorem norm_cis_le (u : ℝ) : ‖cis u‖ ≤ 1 := by
  unfold cis
  rw [Complex.norm_exp]
  simp

/-- **The limit of Gaussian conditional characters is the conditional character given the
limit σ-algebra.** -/
theorem condExp_limit [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {X : Ω → ℝ}
    (hX : Measurable X) {m v : ℕ → Ω → ℝ} {m' v' : Ω → ℝ}
    (hcond : ∀ n, P[fun ω => cis (X ω) | ℱ n] =ᵐ[P] fun ω => charGaussian (m n ω) (v n ω))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => m n ω) atTop (𝓝 (m' ω)) ∧
      Tendsto (fun n => v n ω) atTop (𝓝 (v' ω))) :
    P[fun ω => cis (X ω) | ⨆ n, ℱ n] =ᵐ[P] fun ω => charGaussian (m' ω) (v' ω) := by
  have hfm : Measurable fun ω => cis (X ω) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hX).mul_const _)
  have hint : Integrable (fun ω => cis (X ω)) P :=
    Integrable.of_bound hfm.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_cis_le _)
  have hL := tendsto_condExp_complex ℱ hint
  filter_upwards [hL, ae_all_iff.2 hcond, hlim] with ω h1 h2 h3
  have t2 : Tendsto (fun n => charGaussian (m n ω) (v n ω)) atTop
      (𝓝 (charGaussian (m' ω) (v' ω))) := by
    have hc : Tendsto (fun p : ℝ × ℝ => charGaussian p.1 p.2) (𝓝 (m' ω, v' ω))
        (𝓝 (charGaussian (m' ω) (v' ω))) := continuous_charGaussian.continuousAt
    have h4 : Tendsto (fun n => (m n ω, v n ω)) atTop (𝓝 (m' ω, v' ω)) :=
      h3.1.prodMk_nhds h3.2
    exact Tendsto.comp (f := fun n => (m n ω, v n ω)) hc h4
  exact tendsto_nhds_unique (h1.congr fun n => h2 n) t2

theorem gCF_eq (U : TopologicalSpace.Opens ℂ) (m : ℂ → ℝ) (Φ : HTest) :
    gCF U m Φ = charGaussian (∫ z, m z * Φ z) (QuantumZipper.zeroGFFTestCov U Φ Φ) := by
  unfold gCF charGaussian
  congr 1
  push_cast
  ring

/-- **The characteristic identity given the chord, as a limit along a filtration.** -/
theorem charGiven_of_limit {k : ℝ} {w : Word} {M : Curve → ℂ → ℝ}
    (hmeas : ∀ Φ : HTest, AEStronglyMeasurable (fun c => gCF (offTr c) (M c) Φ)
      ((paired k w).map Prod.fst))
    [IsProbabilityMeasure P] {Z : Ω → Curve} {h : Ω → HField} (hZ : Measurable Z)
    (hh : Measurable h) (hlaw : P.map (fun ω => (Z ω, h ω)) = paired k w)
    (ℱ : Filtration ℕ mΩ) (hZℱ : Measurable[⨆ n, ℱ n] Z)
    (m v : ℕ → HTest → Ω → ℝ)
    (hcond : ∀ n (Φ : HTest), P[fun ω => cis (h ω Φ) | ℱ n] =ᵐ[P]
      fun ω => charGaussian (m n Φ ω) (v n Φ ω))
    (hlim : ∀ Φ : HTest, ∀ᵐ ω ∂P,
      Tendsto (fun n => m n Φ ω) atTop (𝓝 (∫ z, M (Z ω) z * Φ z)) ∧
      Tendsto (fun n => v n Φ ω) atTop
        (𝓝 (QuantumZipper.zeroGFFTestCov (offTr (Z ω)) Φ Φ))) :
    CharGiven k w M := by
  refine ⟨hmeas, fun Φ A hA => ?_⟩
  have hle : ⨆ n, ℱ n ≤ mΩ := iSup_le fun n => ℱ.le n
  have hZh : Measurable fun ω => (Z ω, h ω) := hZ.prodMk hh
  have hXm : Measurable fun ω => h ω Φ := (LQGMetric.measurable_distOn_apply Φ).comp hh
  have hc := condExp_limit ℱ hXm (hcond · Φ) (hlim Φ)
  have hfm : Measurable fun p : Curve × HField => Complex.exp (Complex.I * (p.2 Φ : ℂ)) :=
    (measurable_cexp Φ).comp measurable_snd
  have hgm : AEStronglyMeasurable (fun p : Curve × HField => gCF (offTr p.1) (M p.1) Φ)
      (P.map fun ω => (Z ω, h ω)) := by
    rw [hlaw]
    refine (hmeas Φ).comp_aemeasurable measurable_fst.aemeasurable
  have hS : MeasurableSet (Prod.fst ⁻¹' A : Set (Curve × HField)) := measurable_fst hA
  have hZA : MeasurableSet[⨆ n, ℱ n] (Z ⁻¹' A) := hZℱ hA
  have hint : Integrable (fun ω => cis (h ω Φ)) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => norm_cis_le _)
    exact (Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp hXm).mul_const _)).aestronglyMeasurable
  rw [← hlaw, setIntegral_map hS hfm.aestronglyMeasurable hZh.aemeasurable,
    setIntegral_map hS hgm hZh.aemeasurable]
  have e1 : ∀ ω, Complex.exp (Complex.I * ((h ω Φ : ℝ) : ℂ)) = cis (h ω Φ) := fun ω => by
    unfold cis
    rw [mul_comm]
  simp only [Set.preimage_preimage, e1]
  rw [← setIntegral_condExp hle hint hZA]
  refine setIntegral_congr_ae (hle _ hZA) ?_
  filter_upwards [hc] with ω hω _
  rw [hω, gCF_eq]

/-! ### The limit along an announcing sequence of the IG I coupling (node 2.2) -/

open scoped ENNReal NNReal

/-- The running maximum of a sequence of times. -/
def runMax (R : ℕ → Ω → ℝ≥0∞) : ℕ → Ω → ℝ≥0∞
  | 0 => R 0
  | n + 1 => fun ω => max (runMax R n ω) (R (n + 1) ω)

theorem runMax_stop {F : Filtration ℝ≥0 mΩ} {R : ℕ → Ω → ℝ≥0∞}
    (hR : ∀ n, IsStoppingTime F (R n)) : ∀ n, IsStoppingTime F (runMax R n)
  | 0 => hR 0
  | n + 1 => (runMax_stop hR n).max (hR (n + 1))

omit mΩ in
theorem runMax_le_succ (R : ℕ → Ω → ℝ≥0∞) (n : ℕ) : runMax R n ≤ runMax R (n + 1) :=
  fun _ => le_max_left _ _

omit mΩ in
theorem runMax_eq {R : ℕ → Ω → ℝ≥0∞} {ω : Ω} (hm : Monotone fun n => R n ω) :
    ∀ n, runMax R n ω = R n ω
  | 0 => rfl
  | n + 1 => by
      show max (runMax R n ω) (R (n + 1) ω) = R (n + 1) ω
      rw [runMax_eq hm n]
      exact max_eq_right (hm (Nat.le_succ n))

omit mΩ in
theorem runMax_lt {R : ℕ → Ω → ℝ≥0∞} {ω : Ω} {T : ℝ≥0∞} (h : ∀ n, R n ω < T) :
    ∀ n, runMax R n ω < T
  | 0 => h 0
  | n + 1 => max_lt (runMax_lt h n) (h (n + 1))

/-- The filtration of the σ-algebras at an increasing sequence of stopping times. -/
def stopFilt {F : Filtration ℝ≥0 mΩ} {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime F (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) : Filtration ℕ mΩ where
  seq n := (hS n).measurableSpace
  mono' := monotone_nat_of_le_succ fun n => (hS n).measurableSpace_mono (hS (n + 1)) (hmono n)
  le' n := (hS n).measurableSpace_le

/-- The domain off the trace up to a time. -/
def offAt (a : Stage) (t : ℝ≥0∞) : Set ℂ := H \ (H ∩ a.track t.toNNReal)

/-- **The limit data along an announcing sequence.** For every signed coupling and every increasing
sequence of stopping times of the driving filtration that ends before and tends to the lifetime,
with the conditional means `Mn n` of node 2.2 at these times: the chord is measurable for the limit
σ-algebra up to a null set, and almost surely the conditional means converge to `∫ M(chord) Φ`
and the Green covariances off the trace up to the times converge to the covariance off the whole
trace. -/
def LimitData (k : ℝ) (w : Word) (M : Curve → ℂ → ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
    (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField), SignedCoupling k w P F X B h → Measurable X →
    (∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) →
    ∀ (r : RecordedDrive w X) (S : ℕ → Ω → ℝ≥0∞)
    (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n)), (∀ n, S n ≤ S (n + 1)) →
    (∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life) →
    (∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) →
    ∀ Mn : ℕ → Ω → HField,
    (∀ n, GreenGiven P (hS n).measurableSpace h (Mn n) fun ω => offAt (X ω) (S n ω)) →
    (∃ Z : Ω → Curve, Measurable[⨆ n, (hS n).measurableSpace] Z ∧ ∀ᵐ ω ∂P, Z ω = (X ω).path) ∧
    ∀ Φ : HTest, ∀ᵐ ω ∂P,
      Tendsto (fun n => Mn n ω Φ) atTop (𝓝 (∫ z, M (X ω).path z * Φ z)) ∧
      Tendsto (fun n => greenCov (offAt (X ω) (S n ω)) Φ Φ) atTop
        (𝓝 (QuantumZipper.zeroGFFTestCov (offTr (X ω).path) Φ Φ))

/-- **`CharGiven` from the limit data, through node 2.2 at an announcing sequence.** -/
theorem charGiven_of_limitData {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    {M : Curve → ℂ → ℝ}
    (hmeas : ∀ Φ : HTest, AEStronglyMeasurable (fun c => gCF (offTr c) (M c) Φ)
      ((paired k w).map Prod.fst))
    (hL : LimitData k w M) : CharGiven k w M := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hSC.1
  have hhm : Measurable h := hSC.2.1.2.1
  obtain ⟨-, r, hann, hstop⟩ := n2_2 k w hk.1 hw.1 e.law F X B h hSC
  obtain ⟨R, hR, hRae⟩ := hann hw
  have hS := runMax_stop hR
  have hSl : ∀ n, ∀ᵐ ω ∂e.law, runMax R n ω < (X ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂e.law, Tendsto (fun n => runMax R n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω hω
    have e1 : (fun n => runMax R n ω) = fun n => R n ω := funext (runMax_eq hω.1)
    rw [e1]
    exact hω.2.2
  have hA : ∀ n, ∃ Mn : e.space → HField, GreenGiven e.law (hS n).measurableSpace h Mn
      fun ω => offAt (X ω) (runMax R n ω) := fun n => by
    obtain ⟨-, -, -, Mn, hG, -⟩ := hstop (runMax R n) (hS n) (hSl n)
    exact ⟨Mn, hG⟩
  choose Mn hG using hA
  obtain ⟨⟨Z, hZℱ, hZe⟩, hlim⟩ :=
    hL e.law F X B h hSC hXm hfg r (runMax R) hS (runMax_le_succ R) hSl hSt Mn hG
  have hle : (⨆ n, (hS n).measurableSpace) ≤ e.sigma :=
    iSup_le fun n => (hS n).measurableSpace_le
  have hZ : Measurable Z := hZℱ.mono hle le_rfl
  have hlaw' : e.law.map (fun ω => (Z ω, h ω)) = paired k w := by
    have ha := aem_pair hk.1 hw.1
    rw [← hlaw] at ha
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable ha (hXm.prodMk hhm).aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [hZe] with ω hω
    simp only [Function.comp_apply, hω]
  refine charGiven_of_limit hmeas hZ hhm hlaw' (stopFilt hS (runMax_le_succ R)) hZℱ
    (fun n Φ ω => Mn n ω Φ) (fun n Φ ω => greenCov (offAt (X ω) (runMax R n ω)) Φ Φ)
    (fun n Φ => (hG n).2.2 Φ) fun Φ => ?_
  filter_upwards [hlim Φ, hZe] with ω h1 h2
  rw [h2]
  exact h1

/-- **(C2) from the limit data, the measurability of the Gaussian value and the pocket means.** -/
theorem C2_of_limit {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    (h : ∃ M : Curve → ℂ → ℝ,
      (∀ Φ : HTest, AEStronglyMeasurable (fun c => gCF (offTr c) (M c) Φ)
        ((paired k w).map Prod.fst)) ∧ LimitData k w M ∧
      ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
        ∀ p : Pocket, p.eligible w c → PointMean k w p (M c)) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  obtain ⟨M, hmeas, hL, hM⟩ := h
  exact C2_at (C2K_of hk hw (charGiven_of_limitData hk hw hmeas hL) hM)

end IGBlueprint.Lib.N4_5L
