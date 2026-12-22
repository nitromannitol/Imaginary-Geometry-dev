import IGBlueprint.Lib.N30_4FinOwHDefs
import IGBlueprint.Lib.N30_4FinOwR
import IGBlueprint.Lib.N30_4FinCurTop
import IGBlueprint.Lib.N30_4FinBanPl

/-!
# Node 30.4, `OwnMean`: general steps

`MeanAt`: the statement of `OwnMean` for one ray stopped at the time `s`. `stop_factor`: a time whose levels are known from the
past of a ray is a stop of the ray. `meanAt_of`: the observation may be replaced by its good values. `ground_bank'`: a grounded
field at the banks, read in a conformal map with limits on the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinOwM
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_4Fin LQGMetric

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The field given one ray `e` around `z` stopped at `s`. -/
def MeanAt (P : Measure Ω) (p : Seed) (U : Window) (z : ℂ) (c : ℝ) (h : Ω → Fld U) (e : Ω → PlaneRay) (s : Ω → ℝ) : Prop :=
  let A := fun x => offPast U z (e x) (s x)
  ∃ (X : Type) (_ : MeasurableSpace X) (F : Ω → X) (rd : X → ℝ × PlaneRay) (M : Ω → Fld U),
    AEMeasurable F P ∧ Measurable rd ∧ AEMeasurable M P ∧
    (∀ᵐ y ∂P.map F, (rd y).2 ∈ Good ∧ (rd y).2.geometricTo (rd y).1) ∧
    (∀ᵐ x ∂P, ∃ N : ℤ, rd (F x) = (s x, ((e x).absolute (s x)).addIndex N)) ∧
    (∀ᵐ x ∂P, ZBAdmissible (A x) ∧ (points (A x)).Nonempty ∧ (e x).geometricTo (s x) ∧ e x ∈ Good) ∧
    GreenGiven P (readSigma P F) (fun x => h x - M x) (fun _ => 0) (points ∘ A) ∧
    ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x)) ∧ (e x).hasBanks p (s x) ∧
      ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (halfDisk R) → InjOn f (halfDisk R) →
        MapsTo f (halfDisk R) (points (A x)) →
        (∀ y ∈ Ioo (-R) R, ∃ v, v - z ∈ (e x).trace (s x) ∧ Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 v)) →
        ∀ y ∈ Ioo (-R) R, Tendsto (fun w => hvalue (M x) (f w) - ((e x).mean p (s x) (f w - z) - c))
          (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)

/-- **The good values of an observation** are an observation with the same events. -/
theorem subtype_obs {Y : Type} [MeasurableSpace Y] [NeZero P] {F₀ : Ω → Y} (hF : AEMeasurable F₀ P) {S : Set Y}
    (hS : ∀ᵐ x ∂P, F₀ x ∈ S) :
    ∃ F : Ω → S, AEMeasurable F P ∧ (∀ᵐ x ∂P, (F x : Y) = F₀ x) ∧ readSigma P F = readSigma P F₀ := by
  obtain ⟨x₀, hx₀⟩ := hS.exists
  let N : Set Ω := toMeasurable P {x | hF.mk F₀ x ∉ S}
  have hN : P N = 0 := by
    rw [measure_toMeasurable]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hS, hF.ae_eq_mk] with x h1 h2 h3
    exact h3 (h2 ▸ h1)
  let g : Ω → Y := fun x => if x ∈ N then F₀ x₀ else hF.mk F₀ x
  have hg : Measurable g := Measurable.ite (measurableSet_toMeasurable _ _) measurable_const hF.measurable_mk
  have hgS : ∀ x, g x ∈ S := fun x => by
    by_cases hx : x ∈ N
    · rw [show g x = F₀ x₀ from ite_eq_left hx]; exact hx₀
    · rw [show g x = hF.mk F₀ x from ite_eq_right hx]
      by_contra h
      exact hx (subset_toMeasurable _ _ h)
  have hgF : ∀ᵐ x ∂P, g x = F₀ x := by
    filter_upwards [hF.ae_eq_mk, measure_eq_zero_iff_ae_notMem.1 hN] with x h1 h2
    rw [show g x = hF.mk F₀ x from ite_eq_right h2, h1]
  refine ⟨fun x => ⟨g x, hgS x⟩, (hg.subtype_mk (h := hgS)).aemeasurable, hgF, ?_⟩
  refine MeasurableSpace.ext fun B => ?_
  rw [mem_readSigma, mem_readSigma]
  refine and_congr_right fun _ => ⟨fun ⟨C, hC, h⟩ => ?_, fun ⟨C, hC, h⟩ => ⟨Subtype.val ⁻¹' C, measurable_subtype_coe hC, ?_⟩⟩
  · obtain ⟨C', hC', rfl⟩ := hC
    refine ⟨C', hC', ?_⟩
    filter_upwards [h, hgF] with x h1 h2
    rw [h1, ← h2]; rfl
  · filter_upwards [h, hgF] with x h1 h2
    rw [h1, ← h2]; rfl

/-- **`MeanAt` from an observation with almost surely good values.** -/
theorem meanAt_of [NeZero P] {p : Seed} {U : Window} {z : ℂ} {c : ℝ} {h : Ω → Fld U} {e : Ω → PlaneRay} {s : Ω → ℝ}
    {Y : Type} [MeasurableSpace Y] {F₀ : Ω → Y} {rd₀ : Y → ℝ × PlaneRay} {M : Ω → Fld U} (hF : AEMeasurable F₀ P)
    (hrd : Measurable rd₀) (hM : AEMeasurable M P)
    (hread : ∀ᵐ x ∂P, ∃ N : ℤ, rd₀ (F₀ x) = (s x, ((e x).absolute (s x)).addIndex N))
    (hadm : ∀ᵐ x ∂P, ZBAdmissible (offPast U z (e x) (s x)) ∧ (points (offPast U z (e x) (s x))).Nonempty ∧
      (e x).geometricTo (s x) ∧ e x ∈ Good)
    (hG : GreenGiven P (readSigma P F₀) (fun x => h x - M x) (fun _ => 0) (points ∘ fun x => offPast U z (e x) (s x)))
    (hH : ∀ᵐ x ∂P, HarmonicDist (M x) (points (offPast U z (e x) (s x))) ∧ (e x).hasBanks p (s x) ∧
      ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (halfDisk R) → InjOn f (halfDisk R) →
        MapsTo f (halfDisk R) (points (offPast U z (e x) (s x))) →
        (∀ y ∈ Ioo (-R) R, ∃ v, v - z ∈ (e x).trace (s x) ∧ Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 v)) →
        ∀ y ∈ Ioo (-R) R, Tendsto (fun w => hvalue (M x) (f w) - ((e x).mean p (s x) (f w - z) - c))
          (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)) : MeanAt P p U z c h e s := by
  have hS : ∀ᵐ x ∂P, F₀ x ∈ {y | (rd₀ y).2 ∈ Good ∧ (rd₀ y).2.geometricTo (rd₀ y).1} := by
    filter_upwards [hread, hadm] with x ⟨N, h1⟩ h2
    show (rd₀ (F₀ x)).2 ∈ Good ∧ _
    rw [h1]
    exact ⟨N26_1Fin.good_addIndex (good_absolute h2.2.2.2 _) _,
      N26_1Fin.geometricTo_addIndex _ _ ((SamePast.absolute (e x) (s x)).geometricTo h2.2.2.1)⟩
  obtain ⟨F, h1, h2, h3⟩ := subtype_obs hF hS
  refine ⟨_, _, F, fun y => rd₀ y.1, M, h1, hrd.comp measurable_subtype_coe, hM, ae_of_all _ fun y => y.2, ?_, hadm, ?_, hH⟩
  · filter_upwards [hread, h2] with x h4 h5
    show ∃ N : ℤ, rd₀ (F x).1 = _
    rw [h5]; exact h4
  · rw [h3]; exact hG

/-- **A time whose levels are known from the past of a ray is a stop of the ray.** -/
theorem stop_factor {E Y : Type} [MeasurableSpace E] [MeasurableSpace Y] {e : Ω → E} (he : AEMeasurable e P) {past : ℝ → E → Y}
    (hpast : ∀ t, Measurable (past t)) {S : Ω → ℝ} (hS : ∀ t, Known P (observed fun x => past t (e x)) {x | S x ≤ t}) :
    ∃ f : E → ℝ, Measurable f ∧ (∀ᵐ x ∂P, S x = f (e x)) ∧ ∀ t, Known (P.map e) (observed (past t)) {a | f a ≤ t} := by
  choose C hC h1 using fun t => N21_2FinK.known_iff.1 (hS t)
  obtain ⟨f, hf, hfe⟩ := N30_4FinCur.exists_val (P := P) (Z := e) (f := S) fun t => ⟨past t ⁻¹' C t, hpast t (hC t), h1 t⟩
  refine ⟨f, hf, hfe, fun t => N21_2FinK.known_iff.2 ⟨C t, hC t, ?_⟩⟩
  refine (ae_map_iff he ((hf measurableSet_Iic).iff (hpast t (hC t)))).2 ?_
  filter_upwards [hfe, h1 t] with x h2 h3
  rw [← h2]; exact h3

theorem points_off {U : Window} {z : ℂ} {e : PlaneRay} {s : ℝ} (hg : e.geometricTo s) :
    points (offPast U z e s) = points U \ (· + z) '' e.trace s := by
  have h1 : IsClosed ((· + z) '' e.trace s) :=
    (Homeomorph.addRight z).isClosedMap _ (N24_3Fin.hull_trace hg le_rfl).comp.isClosed
  exact N30_4FinCur.points_win (U.isOpen.sdiff h1)

/-- **A grounded field at the banks of its past**, in a conformal map with limits on the past. -/
theorem ground_bank' {V : Window} (hV : ZBAdmissible V) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {e : PlaneRay}
    {s : ℝ} (hK : IsCompact (e.trace s)) (hKV : e.trace s ⊆ points V) {p : Seed} {N : Fld V}
    (hN : e.grounded p m s N) :
    ∃ g : ℂ → ℝ, Harmonic (points V \ e.trace s) g ∧ Represents N (points V \ e.trace s) g ∧
      ∀ (f : ℂ → ℂ) (R : ℝ), DifferentiableOn ℂ f (halfDisk R) → InjOn f (halfDisk R) →
        MapsTo f (halfDisk R) (points V \ e.trace s) →
        (∀ y ∈ Ioo (-R) R, ∃ v ∈ e.trace s, Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 v)) → ∀ y ∈ Ioo (-R) R,
          Tendsto (fun w => g (f w) - e.mean p s (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  have hKc := hK.isClosed
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau hK hKV
  obtain ⟨g, S, h1, h2, h3⟩ := N27_1Fin.exists_mean hKc hm hV hψ hN
  refine ⟨g, h1, h2, fun f R hfd hfi hT hr y hy => ?_⟩
  obtain ⟨O, hO, hKO, hO1⟩ := hψ.2.2.2
  let A : Window := ⟨points V \ e.trace s, V.isOpen.sdiff hKc⟩
  obtain ⟨v, hv, hlim⟩ := hr y hy
  have hev : ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), w ∈ halfDisk R ∧ f w ∈ O :=
    Filter.Eventually.and (N30_2Fin.halfDisk_mem_nhdsWithin hy) (hlim.eventually (hO.mem_nhds (hKO hv)))
  obtain ⟨η₀, hη₀, hη₀b⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨η₁, hη₁, hη₁b⟩ := Metric.mem_nhds_iff.1 ((isOpen_Ioo (a := -R) (b := R)).mem_nhds hy)
  have hη0 : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  have hsub : ∀ w ∈ IGBlueprint.H ∩ ball (y : ℂ) (min η₀ η₁), w ∈ halfDisk R ∧ f w ∈ O := fun w hw =>
    hη₀b ((mem_ball.1 hw.2).trans_le (min_le_left _ _)) hw.1
  refine N27_1Fin.bank_point (A := A) hV (fun z hz => hz.1) S (W := (points V \ e.trace s) ∩ O)
    (d := fun z => g z - e.mean p s z) inter_subset_left
    (fun z hz => (h1 z hz.1).sub (hN.1.1 z hz.1.2)) (fun φ hφ => ?_) hη0
    (hfd.mono fun w hw => (hsub w hw).1) (hfi.mono fun w hw => (hsub w hw).1)
    (fun w hw => ⟨hT (hsub w hw).1, (hsub w hw).2⟩) fun t ht L hL hLc => ?_
  · refine Eq.trans ?_ (h3 φ (hφ.trans inter_subset_left))
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (g z - e.mean p s z) * φ z = (g z - (m z + ψ z * (e.mean p s z - m z))) * φ z
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [hO1 (hφ hz).2]; ring
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  · have ht' : t ∈ Ioo (-R) R := hη₁b (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := min_le_right η₀ η₁
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    obtain ⟨u, hu, hulim⟩ := hr t ht'
    exact hulim.eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 hu)

end IGBlueprint.Lib.N30_4FinOwM
