import IGBlueprint.Lib.N57_2FinTwr
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N30_4FinMix
import IGBlueprint.Lib.RMkGiven

/-!
# Node 50.2, `InnStep`: from a finer record to the record

`icn_law`: let `κ` be the conditional law of `T` given `r`, and let `C` be an event on which the finer record `r` determines `W`, `e` and the way in which the
field `f` is read from `T`. If the law of the read field is `lam e` on `C`, then the conditional law of `f` given `(W, e)` is `lam e` at almost every point of
`C`. The event `C` is read from `W`; it need not be measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (cond_ae cond_fibre cond_tower)

variable {Ω S X D Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

omit [StandardBorelSpace S] [Nonempty S] in
/-- The conditional law of a function is the image of the conditional law. -/
theorem icn_map {r : Ω → S} (hr : Measurable r) {T : Ω → Y} (hT : Measurable T) :
    ∀ᵐ ω ∂P, condDistrib T r P (r ω) = (condDistrib (id : Ω → Ω) r P (r ω)).map T := by
  have h2 := ae_of_ae_map hr.aemeasurable (condDistrib_comp (μ := P) hr.aemeasurable aemeasurable_id hT)
  filter_upwards [h2] with ω a2
  have a2' : condDistrib T r P (r ω) = ((condDistrib (id : Ω → Ω) r P).map T) (r ω) := a2
  rwa [Kernel.map_apply _ hT] at a2'

/-- **The law given the record**, for measurable data. -/
theorem icn_meas {r : Ω → S} (hr : Measurable r) {W : Ω → X} (hW : Measurable W) {e : Ω → D} (he : Measurable e) {T f : Ω → Y} (hT : Measurable T)
    (hf : Measurable f) {κ : S → Measure Y} (hG : Given P r T κ) {C G : Set Ω} (hGa : ∀ᵐ ω ∂P, ω ∈ G)
    (h1 : ∀ x ∈ G, ∀ y ∈ G, r x = r y → W x = W y) (h2 : ∀ x ∈ G, ∀ y ∈ G, W x = W y → x ∈ C → y ∈ C)
    {φ : Ω → Y → Y} (hφ : ∀ x, Measurable (φ x)) (h3 : ∀ x ∈ G, ∀ y ∈ G, r x = r y → x ∈ C → e y = e x ∧ f y = φ x (T y))
    {E : Set (D × Y)} (hE : MeasurableSet E) (h4 : ∀ x ∈ G, x ∈ C → (e x, f x) ∈ E) (lam : D → Measure Y)
    (h5 : ∀ x ∈ G, x ∈ C → (∀ᵐ t ∂κ (r x), (e x, φ x t) ∈ E) → (κ (r x)).map (φ x) = lam (e x)) :
    ∀ᵐ x ∂P, x ∈ C → condDistrib f (fun ω => (W ω, e ω)) P (W x, e x) = lam (e x) := by
  let η := condDistrib (id : Ω → Ω) r P
  let V : Ω → S × D := fun ω => (r ω, e ω)
  let Z : Ω → X × D := fun ω => (W ω, e ω)
  have hV : Measurable V := hr.prodMk he
  have hZ : Measurable Z := hW.prodMk he
  let η₂ := condDistrib (id : Ω → Ω) V P
  let ξ := condDistrib (id : Ω → Ω) Z P
  -- the law of `f` given `r`
  have u1 : ∀ᵐ x ∂P, κ (r x) = condDistrib T r P (r x) :=
    N27_1Fin.given_unique hG (N30_4Fin.given_cond hr.aemeasurable hT.aemeasurable) (N26_1Fin.stdAe_std _)
  have sA : ∀ᵐ x ∂P, x ∈ C → (η (r x)).map f = lam (e x) := by
    filter_upwards [hGa, u1, icn_map (P := P) hr hT, cond_fibre (P := P) hr, cond_ae (P := P) hr hGa] with x gx a1 a2 a3 a4 hx
    have a5 : κ (r x) = (η (r x)).map T := a1.trans a2
    have a6 : ∀ᵐ y ∂η (r x), e y = e x ∧ f y = φ x (T y) := by
      filter_upwards [a3, a4] with y b1 b2 using h3 x gx y b2 b1.symm hx
    have a7 : ∀ᵐ y ∂η (r x), y ∈ C := by
      filter_upwards [a3, a4] with y b1 b2 using h2 x gx y b2 (h1 x gx y b2 b1.symm) hx
    rw [← h5 x gx hx, a5, Measure.map_map (hφ x) hT]
    · exact Measure.map_congr (a6.mono fun y h => h.2)
    · rw [a5, ae_map_iff hT.aemeasurable (((measurable_const.prodMk (hφ x)) : Measurable fun t => (e x, φ x t)) hE)]
      filter_upwards [a6, a7, a4] with y b1 b2 b3
      show (e x, φ x (T y)) ∈ E
      rw [← b1.1, ← b1.2]; exact h4 y b3 b2
  -- the finer record
  have sB : ∀ᵐ x ∂P, x ∈ C → η₂ (V x) = η (r x) := by
    filter_upwards [hGa, cond_fibre (P := P) hr, cond_ae (P := P) hr hGa, cond_tower (P := P) hV hr (ψ := Prod.fst) (ae_of_all _ fun _ => rfl)]
      with x gx a3 a4 a5 hx
    refine Measure.ext fun A hA => ?_
    rw [← a5 A hA]
    have : ∀ᵐ y ∂η (r x), η₂ (V y) A = η₂ (V x) A := by
      filter_upwards [a3, a4] with y b1 b2
      show η₂ (r y, e y) A = η₂ (r x, e x) A
      rw [b1, (h3 x gx y b2 b1.symm hx).1]
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  -- the record is a function of the finer record
  have hψ : ∃ ψ : S × D → X × D, ∀ᵐ x ∂P, Z x = ψ (V x) := by
    classical
    refine ⟨fun s => if h : ∃ y ∈ G, r y = s.1 then (W h.choose, s.2) else (Classical.arbitrary X, s.2), hGa.mono fun x gx => ?_⟩
    have h : ∃ y ∈ G, r y = (V x).1 := ⟨x, gx, rfl⟩
    show (W x, e x) = dite _ _ _
    rw [dite_eq_left h]
    exact Prod.ext (h1 x gx _ h.choose_spec.1 h.choose_spec.2.symm) rfl
  obtain ⟨ψ, hψ⟩ := hψ
  filter_upwards [hGa, cond_fibre (P := P) hZ, cond_ae (P := P) hZ (hGa.and (sA.and sB)), cond_tower (P := P) hV hZ hψ, icn_map (P := P) hZ hf]
    with x gx a1 a2 a3 a4 hx
  have a4' : condDistrib f (fun ω => (W ω, e ω)) P (W x, e x) = (ξ (Z x)).map f := a4
  rw [a4']
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hf hB]
  refine (a3 _ (hf hB)).symm.trans ?_
  have : ∀ᵐ y ∂ξ (Z x), η₂ (V y) (f ⁻¹' B) = lam (e x) B := by
    filter_upwards [a1, a2] with y b1 ⟨b2, b3, b4⟩
    obtain ⟨c1, c2⟩ := Prod.mk.inj b1
    have hy := h2 x gx y b2 c1.symm hx
    rw [b4 hy, ← c2, ← b3 hy, Measure.map_apply hf hB]
  rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]

/-- **The law given the record.** -/
theorem icn_law {r : Ω → S} {W : Ω → X} (hW : AEMeasurable W P) {e : Ω → D} (he : AEMeasurable e P) {T f : Ω → Y}
    (hf : AEMeasurable f P) {κ : S → Measure Y} (hG : Given P r T κ) {C G : Set Ω} (hGa : ∀ᵐ ω ∂P, ω ∈ G)
    (h1 : ∀ x ∈ G, ∀ y ∈ G, r x = r y → W x = W y) (h2 : ∀ x ∈ G, ∀ y ∈ G, W x = W y → x ∈ C → y ∈ C)
    {φ : Ω → Y → Y} (hφ : ∀ x, Measurable (φ x)) (h3 : ∀ x ∈ G, ∀ y ∈ G, r x = r y → x ∈ C → e y = e x ∧ f y = φ x (T y))
    {E : Set (D × Y)} (hE : MeasurableSet E) (h4 : ∀ x ∈ G, x ∈ C → (e x, f x) ∈ E) (lam : D → Measure Y)
    (h5 : ∀ x ∈ G, x ∈ C → (∀ᵐ t ∂κ (r x), (e x, φ x t) ∈ E) → (κ (r x)).map (φ x) = lam (e x)) :
    ∃ κ₀ : Kernel (X × D) Y, IsMarkovKernel κ₀ ∧ Given P (fun ω => (W ω, e ω)) f κ₀ ∧ ∀ᵐ x ∂P, x ∈ C → κ₀ (W x, e x) = lam (e x) := by
  have hr := hG.1
  have hT := hG.2.1
  have eW := hW.ae_eq_mk
  have ee := he.ae_eq_mk
  have ef := hf.ae_eq_mk
  have er := hr.ae_eq_mk
  have eT := hT.ae_eq_mk
  have key := icn_meas hr.measurable_mk hW.measurable_mk he.measurable_mk hT.measurable_mk hf.measurable_mk (RMk.given_congr hG er eT) (C := C)
    (G := G ∩ {x | r x = hr.mk r x ∧ W x = hW.mk W x ∧ e x = he.mk e x ∧ f x = hf.mk f x ∧ T x = hT.mk T x})
    (by filter_upwards [hGa, er, eW, ee, ef, eT] with x a1 a2 a3 a4 a5 a6 using ⟨a1, a2, a3, a4, a5, a6⟩)
    (fun x ⟨gx, x1, x2, _⟩ y ⟨gy, y1, y2, _⟩ e => by rw [← x2, ← y2]; exact h1 x gx y gy (by rw [x1, y1, e]))
    (fun x ⟨gx, x1, x2, _⟩ y ⟨gy, y1, y2, _⟩ e => h2 x gx y gy (by rw [x2, y2, e])) hφ
    (fun x ⟨gx, x1, x2, x3, x4, x5⟩ y ⟨gy, y1, y2, y3, y4, y5⟩ e hx => by
      rw [← x3, ← y3, ← y4, ← y5]; exact h3 x gx y gy (by rw [x1, y1, e]) hx) hE
    (fun x ⟨gx, x1, x2, x3, x4, x5⟩ hx => by rw [← x3, ← x4]; exact h4 x gx hx) lam
    (fun x ⟨gx, x1, x2, x3, x4, x5⟩ hx => by rw [← x3, ← x1]; exact h5 x gx hx)
  refine ⟨condDistrib (hf.mk f) (fun ω => (hW.mk W ω, he.mk e ω)) P, inferInstance, RMk.given_congr (N30_4Fin.given_cond
    (hW.measurable_mk.prodMk he.measurable_mk).aemeasurable hf.measurable_mk.aemeasurable) ?_ ef.symm, ?_⟩
  · filter_upwards [eW, ee] with x a b
    show (hW.mk W x, he.mk e x) = (W x, e x)
    rw [← a, ← b]
  · filter_upwards [key, eW, ee] with x a b c hx
    rw [b, c]; exact a hx

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure P] [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] in
/-- **A code of the record.** -/
theorem icn_code {Z : Type} [MeasurableSpace Z] {F : Ω → Z} (hF : AEMeasurable F P) {a : Z → X} {b : X → Z} (ha : Measurable a) (hb : Measurable b)
    (hba : ∀ᵐ ω ∂P, b (a (F ω)) = F ω) {f : Ω → Y} {κ₀ : Kernel X Y} [IsMarkovKernel κ₀] (h : Given P (fun ω => a (F ω)) f κ₀) :
    Given P F f fun z => κ₀ (a z) := by
  refine ⟨hF, h.2.1, (κ₀.measurable.comp ha).aemeasurable, ae_of_all _ fun z => inferInstance, fun A B hA hB => ?_⟩
  have h1 := h.2.2.2.2 (b ⁻¹' A) B (hb hA) hB
  have e1 : ({ω | F ω ∈ A} : Set Ω) =ᵐ[P] {ω | b (a (F ω)) ∈ A} := by
    filter_upwards [hba] with ω hω
    exact propext (show F ω ∈ A ↔ b (a (F ω)) ∈ A by rw [hω])
  have e2 : ({ω | F ω ∈ A ∧ f ω ∈ B} : Set Ω) =ᵐ[P] {ω | a (F ω) ∈ b ⁻¹' A ∧ f ω ∈ B} := by
    filter_upwards [hba] with ω hω
    exact propext (show F ω ∈ A ∧ f ω ∈ B ↔ b (a (F ω)) ∈ A ∧ f ω ∈ B by rw [hω])
  rw [measure_congr e2, h1]
  show ∫⁻ ω in {ω | b (a (F ω)) ∈ A}, _ ∂P = ∫⁻ ω in {ω | F ω ∈ A}, _ ∂P
  rw [Measure.restrict_congr_set e1]

end IGBlueprint.Lib.N50_2Fin
