import MoT.S03A12B
import MoT.S03A12A

/-!
# A12, part C: the rooted formula for a random measure with the Weyl rule and the mean, with a continuous addition

One statement for area and length: `T` is open in `X` (`ℂ` or `ℝ`), `e : X → ℂ` the inclusion, `S = U` or `U ∪ J`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A12

open MoT.Anc MoT.S03F1 MoT.S03A5 MoT.S03F4

variable {U : Window} {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [T2Space X]

/-- What is used of `(U, h, M_h)`: `lam = γ, γ/2`. -/
structure Weylian (μ : Measure (Fld U)) (v : Measure X) (M : Fld U → Measure X) (T : Set X) (e : X → ℂ) (S : Set ℂ) (lam : ℝ)
    (K g : ℂ → ℂ → ℝ) : Prop where
  gauss : IsGaussField U K μ
  ker : ∃ K', Ker U K' ∧ ∀ z ∈ points U, ∀ w ∈ points U, K z w = K' z w
  opT : IsOpen T
  cont : Continuous e
  maps : MapsTo e T S
  sub : points U ⊆ S
  cg : Cont2 g S
  pot : ∀ φ : Test U, ContinuousOn (potL K φ) S
  loc : ∀ z ∈ S, LocallyIntegrableOn (fun w => K w z) (points U)
  meas : Measurable M
  off : ∀ᵐ h ∂μ, M h Tᶜ = 0
  weyl : ∀ᵐ h ∂μ, ∀ u : ℂ → ℝ, ContinuousOn u S →
    M (h + regular U u) = (M h).withDensity fun x => ENNReal.ofReal (Real.exp (lam * u (e x)))
  mean : ∀ B ⊆ T, MeasurableSet B → ∫⁻ h, M h B ∂μ = ∫⁻ x in B, ENNReal.ofReal (Real.exp (lam ^ 2 * g (e x) (e x) / 2)) ∂v

/-- A function on `T`, zero elsewhere. -/
def on (T : Set X) (f : X → ℝ) : X → ℝ := T.piecewise f fun _ => 0

omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] in
theorem measurable_on {T : Set X} (hT : IsOpen T) {f : X → ℝ} (hf : ContinuousOn f T) : Measurable (on T f) :=
  hf.measurable_piecewise continuousOn_const hT.measurableSet

omit [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] in
theorem on_mem {T : Set X} (f : X → ℝ) {x : X} (hx : x ∈ T) : on T f x = f x := piecewise_eq_of_mem _ _ _ hx

/-- The insertion at `x`. -/
def ins (U : Window) (T : Set X) (e : X → ℂ) (K : ℂ → ℂ → ℝ) (x : X) : Fld U :=
  if x ∈ T then regular U (fun w => K w (e x)) else 0

omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] in
theorem congr_on {μ : Measure X} {T : Set X} (h : μ Tᶜ = 0) (f : X → ℝ) (lam : ℝ) :
    μ.withDensity (fun x => ex (lam * f x)) = μ.withDensity fun x => ex (lam * on T f x) := by
  have h' : ∀ᵐ x ∂μ, x ∈ T := by rw [ae_iff]; exact h
  exact withDensity_congr_ae (h'.mono fun x hx => by simp only [on_mem f hx])

namespace Weylian

variable {μ : Measure (Fld U)} {v : Measure X} [IsFiniteMeasureOnCompacts v] {M : Fld U → Measure X} {T : Set X} {e : X → ℂ}
  {S : Set ℂ} {lam : ℝ} {K g : ℂ → ℂ → ℝ}

theorem ins_eval (H : Weylian μ v M T e S lam K g) (φ : Test U) (x : X) :
    ins U T e K x φ = on T (fun x => potL K φ (e x)) x := by
  by_cases hx : x ∈ T
  · rw [on_mem _ hx, ins, ite_eq_left hx, regular_eval (H.loc _ (H.maps hx))]; rfl
  · rw [ins, ite_eq_right hx, on, piecewise_eq_of_notMem _ _ _ hx]; rfl

theorem cont_diag (H : Weylian μ v M T e S lam K g) : ContinuousOn (fun x => lam ^ 2 * g (e x) (e x) / 2) T :=
  ((H.cg.comp (f := fun x => (e x, e x)) (H.cont.prodMk H.cont).continuousOn fun _ hx => ⟨H.maps hx, H.maps hx⟩).const_smul
    (lam ^ 2)).div_const 2

theorem rooted (H : Weylian μ v M T e S lam K g) :
    Rooted μ v M T (fun x => ex (on T (fun x => lam ^ 2 * g (e x) (e x) / 2) x)) lam (ins U T e K)
      fun φ => regular U (potL K φ) := by
  have hTm := H.opT.measurableSet
  have hpe : ∀ φ : Test U, ContinuousOn (fun x => potL K φ (e x)) T := fun φ => (H.pot φ).comp H.cont.continuousOn H.maps
  refine ⟨H.meas, hTm, measurable_ex.comp (measurable_on H.opT H.cont_diag), ?_, H.off, fun B hB hBm => ?_, ?_, fun φ => ?_, fun φ => ?_⟩
  · refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [H.ins_eval]
    exact measurable_on H.opT (hpe φ)
  · rw [H.mean B hB hBm]
    exact setLIntegral_congr_fun hBm fun x hx => by simp only [on_mem _ (hB hx), ex]
  · have : LocallyCompactSpace T := H.opT.locallyCompactSpace
    obtain ⟨B, hB, hBT⟩ := isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstance : SigmaCompactSpace T)
    have hs : ∀ n, B n ⊆ T := fun n => hBT ▸ subset_iUnion B n
    refine ⟨B, fun n => (hB n).measurableSet, hBT, fun n => ?_, fun n φ => ?_⟩
    · obtain ⟨C, hC⟩ := (hB n).exists_bound_of_continuousOn (H.cont_diag.mono (hs n))
      refine (setLIntegral_mono' (hB n).measurableSet fun x hx => ?_ : _ ≤ ∫⁻ x in B n, ex C ∂v).trans_lt ?_
      · rw [on_mem _ (hs n hx)]
        exact ex_mono ((le_abs_self _).trans (hC x hx))
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ex_ne_top _).lt_top (hB n).measure_lt_top
    · obtain ⟨C, hC⟩ := (hB n).exists_bound_of_continuousOn ((hpe φ).mono (hs n))
      exact ⟨C, fun x hx => by rw [H.ins_eval, on_mem _ (hs n hx)]; exact hC x hx⟩
  · obtain ⟨K', hK', he⟩ := H.ker
    exact tilt_shift hK' he H.gauss φ (((H.pot φ).mono H.sub).locallyIntegrableOn (measurableSet_points U))
  · filter_upwards [H.weyl, H.off] with h h1 h2
    rw [h1 _ (H.pot φ)]
    simp only [H.ins_eval]
    exact congr_on h2 _ _

/-- **The rooted formula** with a continuous addition `m`. -/
theorem camp [SFinite v] (H : Weylian μ v M T e S lam K g) {m : ℂ → ℝ} (hm : ContinuousOn m S) {F : Fld U × X → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ h, ∫⁻ x, F (h + regular U m, x) ∂M (h + regular U m) ∂μ =
      ∫⁻ x in T, ENNReal.ofReal (Real.exp (lam * m (e x) + lam ^ 2 * g (e x) (e x) / 2)) *
        ∫⁻ h, F (h + regular U fun w => m w + lam * K w (e x), x) ∂μ ∂v := by
  have := H.gauss.1
  have hme : Measurable (on T fun x => m (e x)) := measurable_on H.opT (hm.comp H.cont.continuousOn H.maps)
  have hw : Measurable fun x => ex (lam * on T (fun x => m (e x)) x) := measurable_ex.comp (hme.const_mul lam)
  have hR : Measurable fun p : Fld U × X => (p.1 + regular U m, p.2) :=
    ((Lib.N25_2.measurable_add_fld _).comp measurable_fst).prodMk measurable_snd
  have hF' : Measurable fun p : Fld U × X => ex (lam * on T (fun x => m (e x)) p.2) * F (p.1 + regular U m, p.2) :=
    (hw.comp measurable_snd).mul (hF.comp hR)
  have h1 := H.rooted.formula hF'
  have h2 : ∫⁻ h, ∫⁻ x, F (h + regular U m, x) ∂M (h + regular U m) ∂μ =
      ∫⁻ h, ∫⁻ x, ex (lam * on T (fun x => m (e x)) x) * F (h + regular U m, x) ∂M h ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [H.weyl, H.off] with h a b
    rw [a m hm]
    have := congr_on b (fun x => m (e x)) lam
    simp only [ex] at this
    rw [this]
    exact lintegral_withDensity_eq_lintegral_mul _ hw (hF.comp (measurable_const.prodMk measurable_id))
  rw [h2, h1]
  refine setLIntegral_congr_fun H.opT.measurableSet fun x hx => ?_
  have hms : LocallyIntegrableOn m (points U) := (hm.mono H.sub).locallyIntegrableOn (measurableSet_points U)
  have hl := H.loc _ (H.maps hx)
  have hsum : LocallyIntegrableOn (fun w => m w + lam * K w (e x)) (points U) := hms.add (hl.smul lam)
  have e1 : ∀ h : Fld U, h + lam • ins U T e K x + regular U m = h + regular U fun w => m w + lam * K w (e x) := fun h => by
    refine DFunLike.ext _ _ fun φ => ?_
    show h φ + lam * ins U T e K x φ + regular U m φ = h φ + regular U (fun w => m w + lam * K w (e x)) φ
    rw [ins, ite_eq_left hx, regular_eval hl, regular_eval hms, regular_eval hsum, add_assoc]
    congr 1
    rw [← integral_const_mul, ← integral_add ((integrable_mul_test hl φ).const_mul lam) (integrable_mul_test hms φ)]
    exact integral_congr_ae (ae_of_all _ fun w => by simp only; ring)
  simp only [e1, on_mem _ hx]
  have hFx : Measurable fun h : Fld U => F (h + regular U fun w => m w + lam * K w (e x), x) :=
    hF.comp ((Lib.N25_2.measurable_add_fld _).prodMk measurable_const)
  rw [lintegral_const_mul _ hFx, ← mul_assoc, mul_comm (ex _) (ex _),
    ← ex_add]
  rfl

end Weylian

end MoT.S03A12
