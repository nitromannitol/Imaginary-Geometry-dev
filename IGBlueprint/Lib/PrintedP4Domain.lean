import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines
import IGBlueprint.S24Coordinate
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N10_7Later
import IGBlueprint.Lib.N11_4FitChart
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N26_3FinStop
import InteractingSLE.Spec.Sec7.ContinuityProb2Join
import InteractingSLE.Spec.Supplement.FlowDilateFlow
import SupercriticalConformalCovariance.Reversal.Inverse

/-!
# IG IV (arXiv 1302.4738): flow lines in a simply connected domain other than the half-plane

A domain `D` is given by a conformal map `f` from the half-plane onto it and a continuous argument `a` of `f'`.
The field on `D` has as mean the bounded harmonic extension of piecewise constant boundary data read in the
half-plane, plus `chi` times `a`. A flow line of the field on `D` which starts on the boundary is the image
under `f` of the flow line of the pulled back field. The point of the boundary which goes with infinity is the
target of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.Domain

/-- A chart of a domain `D` by the half-plane: `f` maps `H` onto `D` and `a` is an argument of `f'`. -/
structure Chart where
  D : Window
  f : ℂ → ℂ
  a : ℂ → ℝ

namespace Chart

def good (c : Chart) : Prop :=
  Greenian c.D ∧ IsConformalBijection c.f (points hWin) (points c.D) ∧ Lift IGBlueprint.H c.f c.a

/-- The inverse of the chart. -/
def inv (c : Chart) : ℂ → ℂ := Function.invFunOn c.f (points hWin)

/-- The mean of the field on `D` with boundary data `b` in the chart. -/
def mean (c : Chart) (k : ℝ) (b : Steps) : ℂ → ℝ := fun w => b.mean (c.inv w) + chi k * c.a (c.inv w)

/-- The field on the half-plane: `h ∘ f - chi a`. -/
def pull (c : Chart) (k : ℝ) (h : Fld c.D) : HField := coordField hWin c.f c.a (chi k) h

/-- `F` extends the chart to a homeomorphism of the closures on the sphere (a Jordan domain). -/
def Jordan (c : Chart) (F : SphereMap) : Prop :=
  Extended F half (onSphere c.D) ∧ InjOn F (closure half) ∧ ∀ z ∈ IGBlueprint.H, F (pt z) = pt (c.f z)

end Chart

/-- A zero boundary free field process under the law of `T` is one after composing with `T`. -/
private theorem zbProcess_comp {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {T : Ω → Ω'} (hT : Measurable T) {U : TopologicalSpace.Opens ℂ} {X : LQGMetric.TestOn U → Ω' → ℝ}
    (hX : LQGMetric.IsZBGFFProcess U X (P.map T)) :
    LQGMetric.IsZBGFFProcess U (fun φ ω => X φ (T ω)) P := by
  refine ⟨fun φ => (hX.measurable φ).comp hT, ⟨fun I => ?_⟩, fun φ => ?_, fun φ ψ => ?_⟩
  · have hI : Measurable (fun a => I.restrict (fun φ => X φ a)) :=
      measurable_pi_iff.2 fun i => hX.measurable i.1
    have heq : P.map (fun ω => I.restrict (fun φ => X φ (T ω))) =
        (P.map T).map (fun a => I.restrict (fun φ => X φ a)) := (Measure.map_map hI hT).symm
    exact ⟨(hI.comp hT).aemeasurable, heq ▸ (hX.gaussian.hasGaussianLaw I).isGaussian_map⟩
  · rw [← integral_map hT.aemeasurable (hX.measurable φ).aestronglyMeasurable]
    exact hX.centered φ
  · rw [← hX.covariance_eq φ ψ]
    exact (covariance_map (hX.measurable φ).aestronglyMeasurable
      (hX.measurable ψ).aestronglyMeasurable hT.aemeasurable).symm

/-- **The transfer.** The pulled back field is the field of the half-plane with data `b`. Every statement
about flow lines of such a field therefore holds for the lines of the field on `D`, read in the chart. -/
theorem chart_field (c : Chart) (hc : c.good) (k : ℝ) (b : Steps) (hb : b.valid)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld c.D)
    (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b))) :
    HasLawOn P (fun ω => c.pull k (h ω)) b.law ∧
      InteractingSLE.IsGFFWithBoundaryData P (fun ω => c.pull k (h ω)) b.value b.changes := by
  obtain ⟨hg, hf, hl⟩ := hc
  have hmean : ContinuousOn b.mean (points hWin) := fun z hz =>
    ((Lib.N25_6Fin.mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt
  have hinv : ContinuousOn c.inv (points c.D) :=
    (SupercriticalConformalCovariance.Reversal.inverse_conformal hf).1.continuousOn
  have hmaps : MapsTo c.inv (points c.D) (points hWin) := hf.2.surjOn.mapsTo_invFunOn
  have ha : ContinuousOn c.a (points hWin) := hl.1
  have hm' : ContinuousOn (c.mean k b) (points c.D) :=
    (hmean.comp hinv hmaps).add (continuousOn_const.mul (ha.comp hinv hmaps))
  have hgc : ContinuousOn (fun z => -chi k * c.a z) (points hWin) := continuousOn_const.mul ha
  have he : gffLaw hWin (fun x => c.mean k b (c.f x) + -chi k * c.a x) = b.law :=
    Lib.N15_6.gffLaw_congr fun x hx => by
      have hx' : c.inv (c.f x) = x := hf.2.injOn.leftInvOn_invFunOn hx
      simp only [Chart.mean, hx']
      ring
  have hT : Measurable (pullAdd hWin c.f (fun z => -chi k * c.a z) : Fld c.D → HField) :=
    Lib.N9_5Fin.meas_pull hf hgc
  have hpm : Measurable (fun ω => c.pull k (h ω)) := hT.comp hm
  have hmap : P.map (fun ω => c.pull k (h ω)) = b.law := by
    have h1 : P.map (fun ω => c.pull k (h ω)) =
        (P.map h).map (pullAdd hWin c.f fun z => -chi k * c.a z) := (Measure.map_map hT hm).symm
    rw [h1, hlaw.2, Lib.N9_5Fin.pull_law hg.2 Lib.N37_3.hWin_adm hf hm' hgc, he]
  refine ⟨⟨hpm.aemeasurable, hmap⟩, hpm, fun u₀ hu₀ => ?_⟩
  have hX := (Lib.N47_2Fin.gff_of_law hb).2.2 u₀ hu₀
  rw [← hmap] at hX
  exact zbProcess_comp hpm hX

/-- Where a flow line starts: inside the half-plane, or at a point of the real line. -/
inductive Start
  | inner (z : ℂ)
  | bdry (x : ℝ)

/-- The start is inside the half-plane. -/
def Start.isInner : Start → Prop
  | .inner _ => True
  | .bdry _ => False

/-- `A` is the passage of the flow line of angle `θ` of the field `h` from `s`. -/
def IsLine {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (b : Steps) (P : Measure Ω) (h : Ω → HField)
    (s : Start) (θ : ℝ) (A : Ω → Passage) : Prop :=
  match s with
  | .inner z => ∃ γ : Ω → Ray, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ ∧
      A = fun ω => Passage.ray hWin z (γ ω) k θ
  | .bdry x => (b.word k x θ).ready ∧ ∃ X : Ω → Curve, BoundaryLine k b x θ P h X ∧
      A = fun ω => boundaryPassage k θ (X ω)

/-- At the times `s` of `a` and `t` of `c`: if `c` has come along `a`, the two arrive and leave together;
if not, the rule of Theorem 1.7 holds (range of the height difference, and crossing, merging or bouncing
according to its sign). -/
def Meets (k : ℝ) (a c : Passage) (s t : ℝ) : Prop :=
  (a.sameIn c s t → a.matchedIn c k s t ∧ a.matchedOut c k s t) ∧
  (¬ a.sameIn c s t → a.rule c k s t)

/-- Theorem 1.7, interaction, in the half-plane. -/
def InteractionHalfPlane : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ), flowing k →
    ∀ (b : Steps), b.valid → ∀ (h : Ω → HField),
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
    ∀ (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage),
    IsLine k b P h s₁ θ₁ A → IsLine k b P h s₂ θ₂ B →
    ∀ᵐ ω ∂P,
      -- first contacts
      (∀ T s t, (A ω).firstAt (B ω) T s t → (A ω).pos s ∈ H → (A ω).rule (B ω) k s t) ∧
      -- fresh visits
      (∀ s t, (A ω).freshAt (B ω) s t → (A ω).pos s ∈ H → Meets k (A ω) (B ω) s t) ∧
      -- every common point, two lines from inside
      (s₁.isInner → s₂.isInner → ∀ s t, (A ω).pairedAt (B ω) s t → Meets k (A ω) (B ω) s t) ∧
      -- at most one crossing
      (s₁.isInner ∨ s₂.isInner → ((A ω).crossPairs (B ω)).encard ≤ 1) ∧
      -- one angle: a shared stretch is not left
      (θ₁ = θ₂ → s₁.isInner ∨ s₂.isInner →
        ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ (A ω).I → u₁ ∈ (A ω).I → v₀ ∈ (B ω).I →
          v₁ ∈ (B ω).I → (A ω).piece u₀ u₁ = (B ω).piece v₀ v₁ →
          ∀ U ∈ (A ω).I, u₁ < U → (∀ q ∈ Icc u₁ U, (A ω).pos q ∈ H) →
            ∃ V ∈ (B ω).I, v₁ < V ∧ (A ω).piece u₀ U = (B ω).piece v₀ V)

/-- **Theorem 1.7, interaction, in a simply connected domain.** Starting points, times and common points are
those of the chart; the chart is injective, so common points inside `D` are those inside the half-plane.
It follows from the statement in the half-plane, taken as a hypothesis. -/
theorem flow_line_interaction_domain (half : InteractionHalfPlane) (c : Chart) (hc : c.good) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → Fld c.D)
    (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b)))
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P (fun ω => c.pull k (h ω)) s₁ θ₁ A) (hB : IsLine k b P (fun ω => c.pull k (h ω)) s₂ θ₂ B) :
    ∀ᵐ ω ∂P,
      -- first contacts
      (∀ T s t, (A ω).firstAt (B ω) T s t → (A ω).pos s ∈ H → (A ω).rule (B ω) k s t) ∧
      -- fresh visits
      (∀ s t, (A ω).freshAt (B ω) s t → (A ω).pos s ∈ H → Meets k (A ω) (B ω) s t) ∧
      -- every common point, two lines from inside
      (s₁.isInner → s₂.isInner → ∀ s t, (A ω).pairedAt (B ω) s t → Meets k (A ω) (B ω) s t) ∧
      -- at most one crossing
      (s₁.isInner ∨ s₂.isInner → ((A ω).crossPairs (B ω)).encard ≤ 1) ∧
      -- one angle: a shared stretch is not left
      (θ₁ = θ₂ → s₁.isInner ∨ s₂.isInner →
        ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ (A ω).I → u₁ ∈ (A ω).I → v₀ ∈ (B ω).I →
          v₁ ∈ (B ω).I → (A ω).piece u₀ u₁ = (B ω).piece v₀ v₁ →
          ∀ U ∈ (A ω).I, u₁ < U → (∀ q ∈ Icc u₁ U, (A ω).pos q ∈ H) →
            ∃ V ∈ (B ω).I, v₁ < V ∧ (A ω).piece u₀ U = (B ω).piece v₀ V) := by
  obtain ⟨hlaw', hh⟩ := chart_field c hc k b hb P h hm hlaw
  exact half P k hk b hb _ hh hlaw' s₁ s₂ θ₁ θ₂ A B hA hB

/-! ### The lines as curves -/

/-- A boundary line stays in the closed half-plane. -/
theorem boundaryLine_closed {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (_hb : b.valid) (x θ : ℝ) (h : Ω → HField) (X : Ω → Curve)
    (hX : BoundaryLine k b x θ P h X) : ∀ᵐ ω ∂P, (X ω).trace ⊆ closure half := by
  obtain ⟨-, η, ζ, hF, hX⟩ := hX
  have him : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 ≤ (η ω t).im := by
    obtain ⟨h', 𝓕, W, VL, VR, B, -, hC, hgen⟩ := hF
    filter_upwards [hgen, hC.1.2.2.2.2] with ω hg hp t ht
    have h0 := InteractingSLE.Sec7.IsGeneratingTrace.mem_Hbar hg hp.2.2.2.1 hp.1 ht
    have h1 : (0 : ℝ) ≤ (η ω t - (x : ℂ)).im := h0
    simpa using h1
  filter_upwards [hX, him, Lib.N5_2.ae_continuousOn hF,
    Lib.N5_2.ae_transient hk.1 (Lib.N5_2.word_ordered b k x θ) hF] with ω e hi h1 h2
  have hr : Lib.N5_2.Regular (η ω) (ζ ω) := ⟨h1, h2⟩
  rw [e]
  show (Curve.ofFun (Lib.N5_2.ctFun (η ω) (ζ ω))).trace ⊆ _
  rw [Lib.N5_2.trace_ofFun (Lib.N5_2.continuousOn_ctFun hr)]
  rintro _ ⟨u, -, rfl⟩
  unfold Lib.N5_2.ctFun
  split_ifs with hu hz
  · refine Lib.N10_7.mem_closure_half_pt (hi _ ?_)
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  · exact Lib.N11_4.pole_mem_closure_half
  · refine Lib.N10_7.mem_closure_half_pt (hi _ ?_)
    rw [ENNReal.coe_toNNReal hz]

/-- In a Jordan domain the lines are curves of the closed domain and meet where their charts meet. -/
theorem jordan_traces (c : Chart) (F : SphereMap) (hF : c.Jordan F) (X Y : Curve)
    (hX : X.trace ⊆ closure half) (hY : Y.trace ⊆ closure half) :
    (X.map F).trace = F '' X.trace ∧
      (X.map F).trace ∩ (Y.map F).trace = F '' (X.trace ∩ Y.trace) := by
  have h1 := QGrow.trace_map' X F (hF.1.2.mono hX)
  have h2 := QGrow.trace_map' Y F (hF.1.2.mono hY)
  exact ⟨h1, by rw [h1, h2, hF.2.1.image_inter hX hY]⟩

/-! ### The change of chart by an affine map -/

/-- The boundary data after the change of variable `z ↦ r z + t`. -/
def affineSteps (b : Steps) (r t : ℝ) : Steps :=
  ⟨fun x => b.value (r * x + t), b.changes.image fun y => (y - t) / r⟩

/-- Pulling a field back through `z ↦ r z + t` is the affine change of the field. -/
private theorem pullAdd_aff {r t : ℝ} (hr : 0 < r) (h : HField) :
    pullAdd hWin (fun z => (r : ℂ) * z + (t : ℂ)) (fun _ => 0) h =
      InteractingSLE.FlowDilate.affField (-t / r) (inv_pos.2 hr) h := by
  set f : ℂ → ℂ := fun z => (r : ℂ) * z + (t : ℂ) with hf
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hA : ∀ z, InteractingSLE.FlowDilate.aff r⁻¹ (-t / r) (f z) = z := fun z => by
    simp only [InteractingSLE.FlowDilate.aff, hf, Complex.real_smul]; push_cast; field_simp; ring
  have hB : ∀ w, f (InteractingSLE.FlowDilate.aff r⁻¹ (-t / r) w) = w := fun w => by
    simp only [InteractingSLE.FlowDilate.aff, hf, Complex.real_smul]; push_cast; field_simp; ring
  have hd : ∀ z, ‖deriv f z‖ = r := fun z => by
    have e : HasDerivAt f ((r : ℂ) * 1) z := ((hasDerivAt_id z).const_mul (r : ℂ)).add_const (t : ℂ)
    rw [e.deriv, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hH : ∀ z ∈ points hWin, f z ∈ points hWin := fun z (hz : 0 < z.im) => by
    show 0 < (f z).im
    simpa [hf] using mul_pos hr hz
  have hsupp : ∀ φ : HTest, tsupport (InteractingSLE.FlowDilate.affTest (-t / r) (inv_pos.2 hr) φ)
      ⊆ f '' points hWin := fun φ => by
    rw [InteractingSLE.FlowDilate.tsupport_affTest]
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w, φ.tsupport_subset hw, ?_⟩
    simp only [InteractingSLE.FlowDilate.affInv, InteractingSLE.FlowDilate.aff, hf, Complex.real_smul]
    push_cast; field_simp
  have ex : PullAdd f (fun _ => 0) h (InteractingSLE.FlowDilate.affField (-t / r) (inv_pos.2 hr) h) := by
    intro φ
    refine ⟨InteractingSLE.FlowDilate.affTest (-t / r) (inv_pos.2 hr) φ, hsupp φ, fun z _ => ?_, ?_⟩
    · rw [InteractingSLE.FlowDilate.affTest_apply, hA, hd]; field_simp
    · simp
  have uni : ∀ q : HField, PullAdd f (fun _ => 0) h q →
      q = InteractingSLE.FlowDilate.affField (-t / r) (inv_pos.2 hr) h := by
    intro q hq
    ext φ
    obtain ⟨ψ, hs, he, hv⟩ := hq φ
    have e : ψ = InteractingSLE.FlowDilate.affTest (-t / r) (inv_pos.2 hr) φ := by
      ext w
      by_cases hw : w ∈ points hWin
      · have hz : InteractingSLE.FlowDilate.aff r⁻¹ (-t / r) w ∈ points hWin := by
          show 0 < (InteractingSLE.FlowDilate.aff r⁻¹ (-t / r) w).im
          rw [InteractingSLE.FlowDilate.aff_im]
          exact mul_pos (inv_pos.2 hr) hw
        have h3 := he _ hz
        rw [hB, hd] at h3
        rw [InteractingSLE.FlowDilate.affTest_apply, ← h3]; field_simp
      · have h1 : w ∉ tsupport ψ := fun hc => by
          obtain ⟨z, hz, rfl⟩ := hs hc
          exact hw (hH z hz)
        have h2 : w ∉ tsupport (InteractingSLE.FlowDilate.affTest (-t / r) (inv_pos.2 hr) φ) := fun hc => by
          obtain ⟨z, hz, rfl⟩ := hsupp φ hc
          exact hw (hH z hz)
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
    rw [hv, e]; simp
  exact uni _ (Classical.epsilon_spec (p := PullAdd f (fun _ => 0) h) ⟨_, ex⟩)

/-- **The line does not depend on the chart** among the charts with the same target: these differ by
`z ↦ r z + t` with `r > 0`, and the boundary line is covariant under such maps. -/
theorem boundaryLine_affine {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x θ r t : ℝ) (hr : 0 < r)
    (h : Ω → HField) (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X) :
    BoundaryLine k (affineSteps b r t) ((x - t) / r) θ P
      (fun ω => pullAdd hWin (fun z => (r : ℂ) * z + (t : ℂ)) (fun _ => 0) (h ω))
      (fun ω => (X ω).map (atInfinity fun z => (z - (t : ℂ)) / (r : ℂ))) := by
  obtain ⟨hXm, η, ζ, hF, hX⟩ := hX
  have ha : 0 < r⁻¹ := inv_pos.2 hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set g : SphereMap := atInfinity fun z => (z - (t : ℂ)) / (r : ℂ) with hgdef
  have hg : Continuous g := by
    let e : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-(t : ℂ))).trans (Homeomorph.mulRight₀ (r : ℂ)⁻¹ (inv_ne_zero hr0))
    have he : (fun z => (z - (t : ℂ)) / (r : ℂ)) = e := funext fun z => by
      simp [e, div_eq_mul_inv, sub_eq_add_neg]
    have h1 : g = e.onePointCongr := by rw [hgdef, he]; rfl
    rw [h1]
    exact e.onePointCongr.continuous
  have hF' := InteractingSLE.IsFlowLine.affine (m := -t / r) ha hb hF
  have e1 : InteractingSLE.FlowDilate.affData r⁻¹ (-t / r) b.value = (affineSteps b r t).value := by
    funext y
    show b.value ((y - -t / r) / r⁻¹) = b.value (r * y + t)
    congr 1; field_simp; ring
  have e2 : InteractingSLE.FlowDilate.affJumps r⁻¹ (-t / r) b.changes = (affineSteps b r t).changes := by
    refine Finset.image_congr fun y _ => ?_
    simp only [InteractingSLE.FlowDilate.raff]; field_simp; ring
  have e3 : InteractingSLE.FlowDilate.raff r⁻¹ (-t / r) x = (x - t) / r := by
    simp only [InteractingSLE.FlowDilate.raff]; field_simp; ring
  have e4 : (fun ω => InteractingSLE.FlowDilate.affField (-t / r) ha (h ω)) =
      fun ω => pullAdd hWin (fun z => (r : ℂ) * z + (t : ℂ)) (fun _ => 0) (h ω) :=
    funext fun ω => (pullAdd_aff hr (h ω)).symm
  rw [e1, e2, e3, e4] at hF'
  refine ⟨(Lib.N26_3Fin.measurable_mapCurve hg).comp_aemeasurable hXm, _, _, hF', ?_⟩
  filter_upwards [hX, Lib.N5_2.ae_continuousOn hF,
    Lib.N5_2.ae_transient hk.1 (Lib.N5_2.word_ordered b k x θ) hF] with ω e h1 h2
  have hc := Lib.N5_2.continuousOn_ctFun (show Lib.N5_2.Regular (η ω) (ζ ω) from ⟨h1, h2⟩)
  set c : ℝ≥0 := InteractingSLE.FlowDilate.cDil r⁻¹ with hcdef
  have hc0 : c ≠ 0 := InteractingSLE.FlowDilate.cDil_ne_zero ha
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hc0
  have hc0' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc0
  set φ : ℝ → ℝ := fun u => c * u / (1 - u + c * u) with hφ
  have hden : ∀ u ∈ unitInterval, 0 < 1 - u + (c : ℝ) * u := fun u hu => by
    rcases lt_or_eq_of_le hu.2 with h | h
    · have := mul_nonneg hcpos.le hu.1; linarith
    · rw [h]; linarith
  have hmap : ∀ u ∈ unitInterval, φ u ∈ unitInterval := fun u hu =>
    ⟨div_nonneg (mul_nonneg hcpos.le hu.1) (hden u hu).le, by
      rw [hφ, div_le_one (hden u hu)]; linarith [hu.2]⟩
  have hφc : ContinuousOn φ unitInterval :=
    (continuousOn_const.mul continuousOn_id).div
      ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul continuousOn_id))
      fun u hu => (hden u hu).ne'
  have hm : MonotoneOn φ unitInterval := fun u hu v hv huv => by
    rw [hφ, div_le_div_iff₀ (hden u hu) (hden v hv)]
    nlinarith [mul_le_mul_of_nonneg_left huv hcpos.le]
  have h0 : φ 0 = 0 := by simp [hφ]
  have h1' : φ 1 = 1 := by simp [hφ, hcpos.ne']
  have key := Lib.StrongMarkov.ofFun_comp' (hg.comp_continuousOn hc) hmap hφc hm h0 h1'
  rw [e]
  show (Curve.ofFun (Lib.N5_2.ctFun (η ω) (ζ ω))).map g = Curve.ofFun (Lib.N5_2.ctFun
    (fun s => InteractingSLE.FlowDilate.aff r⁻¹ (-t / r) (η ω (c * s))) (ζ ω / c))
  rw [Lib.N5_2.map_ofFun hc hg, ← key]
  refine Lib.N17_2Chart.ofFun_congr fun u => ?_
  have hgA : ∀ w, g (pt w) = pt (InteractingSLE.FlowDilate.aff r⁻¹ (-t / r) w) := fun w => by
    show pt ((w - (t : ℂ)) / (r : ℂ)) = _
    congr 1
    simp only [InteractingSLE.FlowDilate.aff, Complex.real_smul]; push_cast; field_simp; ring
  have htop : ζ ω / (c : ℝ≥0∞) = ⊤ ↔ ζ ω = ⊤ := by simp [ENNReal.div_eq_top, hc0']
  show g (Lib.N5_2.ctFun (η ω) (ζ ω) (φ u)) = _
  unfold Lib.N5_2.ctFun
  rcases lt_or_eq_of_le u.2.2 with hu | hu
  · have hφu : φ u < 1 := by
      rw [hφ, div_lt_one (hden u u.2)]; linarith
    have hs : φ u / (1 - φ u) = c * ((u : ℝ) / (1 - u)) := by
      have h3 : (1 : ℝ) - u ≠ 0 := (sub_pos.2 hu).ne'
      have h4 := (hden u u.2).ne'
      have h5 : 1 - φ u = (1 - u) / (1 - u + c * u) := by
        simp only [hφ]; rw [eq_div_iff h4, sub_mul, div_mul_cancel₀ _ h4]; ring
      rw [h5, hφ]; beta_reduce; rw [div_div_div_cancel_right₀ h4, mul_div_assoc]
    rw [if_pos hφu, if_pos hu, hgA, hs, Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]
    have ht : c * (min (ζ ω / c) (((u : ℝ) / (1 - u)).toNNReal : ℝ≥0∞)).toNNReal =
        (min (ζ ω) ((c * ((u : ℝ) / (1 - u)).toNNReal : ℝ≥0) : ℝ≥0∞)).toNNReal := by
      have h3 : (c : ℝ≥0∞) * min (ζ ω / c) (((u : ℝ) / (1 - u)).toNNReal : ℝ≥0∞) =
          min (ζ ω) ((c * ((u : ℝ) / (1 - u)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
        rw [mul_min, ENNReal.mul_div_cancel hc0' ENNReal.coe_ne_top, ENNReal.coe_mul]
      rw [← h3, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
    beta_reduce
    rw [ht]
  · have hu1 : ¬ (u : ℝ) < 1 := by rw [hu]; exact lt_irrefl 1
    have hφ1 : φ u = 1 := by rw [hu]; exact h1'
    rw [hφ1, if_neg (lt_irrefl 1), if_neg hu1]
    by_cases hz : ζ ω = ⊤
    · rw [if_pos hz, if_pos (htop.2 hz)]; rfl
    · rw [if_neg hz, if_neg (mt htop.1 hz), hgA]
      have ht : c * (ζ ω / c).toNNReal = (ζ ω).toNNReal := by
        have h3 : (c : ℝ≥0∞) * (ζ ω / c) = ζ ω := ENNReal.mul_div_cancel hc0' ENNReal.coe_ne_top
        conv_rhs => rw [← h3, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
      beta_reduce
      rw [ht]

end IGBlueprint.PrintedIV.Domain
