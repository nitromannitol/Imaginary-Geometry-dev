import IGBlueprint.Lib.N26_1FinPast
import IGBlueprint.Lib.N26_1FinShift
import IGBlueprint.Lib.AeFactor

/-!
# Node 26.1: the stopped trace and one label generate the stopped record

`inj_factor`: a map which is a function of `F` outside a null set is a measurable function of `F`.
With `past_unique` this gives, for a stop `τ` of an exit law with passive separator and a label `L`
which moves by one with every turn, that `(e.prefixTo τ, L e)` and `(τ, e.absolute τ)` generate the
same σ-algebra (`readSigma_label`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_1PrefixParts

/-- **A map determined by `F` outside a null set is a measurable function of `F`.** -/
theorem inj_factor {Ω C X S : Type} [MeasurableSpace Ω] [MeasurableSpace C] [StandardBorelSpace C]
    [MeasurableSpace X] [Nonempty X] [MeasurableSpace S] [StandardBorelSpace S] {P : Measure Ω}
    [IsFiniteMeasure P] (hP : StdAe P) {F : Ω → C} (hF : AEMeasurable F P) {G : Ω → X}
    (hG : AEMeasurable G P) {c : X → S} {d : S → X} (hc : Measurable c) (hd : Measurable d)
    (hdc : ∀ᵐ x ∂P, d (c (G x)) = G x) {E : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E)
    (hinj : ∀ x ∈ E, ∀ y ∈ E, F x = F y → G x = G y) :
    ∃ g : C → X, Measurable g ∧ ∀ᵐ x ∂P, G x = g (F x) := by
  have hSn : Nonempty S := ⟨c (Classical.arbitrary X)⟩
  obtain ⟨S', _, _, c', d', hc', hd', hdc'⟩ := hP
  have hP' : StdAe (P.map c') := ⟨S', inferInstance, inferInstance, id, id, measurable_id,
    measurable_id, ae_of_all _ fun _ => rfl⟩
  have back : ∀ {q : Ω → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ s ∂P.map c', q (d' s) := fun {q} h =>
    ae_map_of_ae' hc' ⟨S', inferInstance, inferInstance, c', d', hc', hd', hdc'⟩ hP'
      (by filter_upwards [h, hdc'] with x h1 h2; rwa [h2])
  set ψ : C → S := fun z => if h : ∃ x ∈ E, F x = z then c (G h.choose) else hSn.some with hψ
  have key : ∀ᵐ s ∂P.map c', (c ∘ hG.mk G ∘ d') s = ψ ((hF.mk F ∘ d') s) := by
    filter_upwards [back hE, back hF.ae_eq_mk, back hG.ae_eq_mk] with s h1 h2 h3
    have h4 : ∃ x ∈ E, F x = (hF.mk F ∘ d') s := ⟨d' s, h1, h2⟩
    show c (hG.mk G (d' s)) = _
    rw [hψ]
    dsimp only
    rw [dite_eq_left h4, ← h3]
    exact congrArg c (hinj _ h1 _ h4.choose_spec.1 (h2.trans h4.choose_spec.2.symm))
  obtain ⟨g, hg, -, hfac⟩ := AeFactor.ae_factor (P := P.map c') (hF.measurable_mk.comp hd')
    (hc.comp (hG.measurable_mk.comp hd')) key
  refine ⟨d ∘ g, hd.comp hg, ?_⟩
  filter_upwards [ae_of_ae_map hc'.aemeasurable hfac, hdc', hF.ae_eq_mk, hG.ae_eq_mk, hdc]
    with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply, h2] at h1
  rw [← h3, ← h4] at h1
  rw [← h5, h1]
  rfl

/-! ## The stopped trace at a measurable time -/

/-- the stopped trace on continuous rays which start at zero -/
def prefCurve (T : PlaneRay → ℝ) (e : PlaneRay) : Curve :=
  if h : e ∈ Starts then
    Curve.ofRaw (prefixRaw e.η 0 (T e) h.1.2.1.continuousOn (Starts.tendsto h))
  else default

theorem prefCurve_eq (T : PlaneRay → ℝ) {e : PlaneRay} (h : e ∈ Starts) :
    prefCurve T e = e.prefixTo (T e) := by
  unfold prefCurve
  rw [dite_eq_left h]
  symm
  apply N17_2Chart.ofFun_eq
  intro u
  change pt (prefixParam e.η 0 (T e) u) = _
  unfold prefixParam
  by_cases h : (u : ℝ) ≤ 0
  · simp [h]
  · simp [h]

theorem measurable_prefCurve {T : PlaneRay → ℝ} (hT : Measurable T) :
    Measurable (prefCurve T) := by
  refine Measurable.dite (s := Starts) (f := fun e : Starts =>
    Curve.ofRaw (prefixRaw e.1.η 0 (T e.1) e.2.1.2.1.continuousOn (Starts.tendsto e.2)))
    (g := fun _ => default) ?_ measurable_const measurableSet_starts
  borelize RawCurve
  refine (CurveBorel.continuous_ofRaw.measurable).comp ?_
  have key : Measurable fun e : Starts =>
      (prefixRaw e.1.η 0 (T e.1) e.2.1.2.1.continuousOn (Starts.tendsto e.2) : RawCurve) := by
    borelize Sph
    have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    show Measurable fun e : Starts => pt (prefixParam e.1.η 0 (T e.1) u)
    unfold prefixParam
    by_cases hu : (u : ℝ) ≤ 0
    · simp only [hu, ite_true]; exact measurable_const
    · simp only [hu, ite_false]
      refine (OnePoint.continuous_coe.measurable).comp ?_
      have h1 := measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη
        (τ := fun e : Good => T e.1 + Real.log u)
        ((hT.comp measurable_subtype_coe).add_const (Real.log u))
      exact h1.comp (measurable_subtype_coe.subtype_mk (h := fun e : Starts => e.2.1))
  exact key

/-- the past determines the stopped trace -/
theorem prefix_congr {e e' : PlaneRay} {T : ℝ} (h : e.geometricTo T)
    (hη : EqOn e.η e'.η (Iic T)) : e'.prefixTo T = e.prefixTo T := by
  rw [prefix_eq_raw h]
  apply N17_2Chart.ofFun_eq
  intro u
  change pt (prefixParam e.η 0 T u) = _
  unfold prefixParam
  by_cases hu : (u : ℝ) ≤ 0
  · simp [hu]
  · have h1 : T + Real.log u ≤ T := by linarith [Real.log_nonpos u.2.1 u.2.2]
    simp only [hu, ite_false]
    rw [hη h1]

/-! ## Labels -/

variable {U V : Window} {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

/-- A stop of the exit law and an integer label of its past which moves by one with each turn. -/
structure Label (V : Window) (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) (L : PlaneRay → ℤ) :
    Prop where
  stop : exitStop V J τ
  tau_turn : ∀ n : ℤ, ∀ᵐ x ∂J, τ (x.1.addIndex n) = τ x.1
  lab_meas : AEMeasurable L (J.map Prod.fst)
  lab_turn : ∀ n : ℤ, ∀ᵐ x ∂J, L (x.1.addIndex n) = L x.1 + n
  lab_past : ∃ E : Set PlaneRay, (∀ᵐ x ∂J, x.1 ∈ E) ∧ ∀ e ∈ E, ∀ e' ∈ E, ∀ n : ℤ, τ e = τ e' →
    SamePast (e.addIndex n) e' (τ e) → L e' = L e + n

theorem passiveTo_mono {e : PlaneRay} {S T : ℝ} (h : e.passiveTo T) (hS : S ≤ T) :
    e.passiveTo S :=
  ⟨fun s t hst ht => h.1 s t hst (ht.trans hS), fun s t hst ht => h.2 s t hst (ht.trans hS)⟩

theorem samePast_of_absolute {e e' : PlaneRay} {T : ℝ} (h : e.absolute T = e'.absolute T) :
    SamePast e e' T := by
  have h1 := SamePast.absolute e T
  have h2 := SamePast.absolute e' T
  rw [h] at h1
  exact ⟨h1.U.trans h2.U.symm, h1.X.trans h2.X.symm, h1.η.trans h2.η.symm⟩

theorem addIndex_zero (e : PlaneRay) : e.addIndex 0 = e := by
  unfold PlaneRay.addIndex; simp

section Sigma

variable (hJ : ExitPrescription p m V J) (hP : ∀ᵐ x ∂J, x.1.passiveTo (x.1.exitTime V))
  {τ : PlaneRay → ℝ} {L : PlaneRay → ℤ} (hL : Label V J τ L)
include hJ hP hL

omit hP in
theorem aemeasurable_prefix : AEMeasurable (fun x : ExitPair U => x.1.prefixTo (τ x.1)) J := by
  have hτ := hL.stop.1.1
  refine ⟨fun x => prefCurve (hτ.mk τ) x.1,
    (measurable_prefCurve hτ.measurable_mk).comp measurable_fst, ?_⟩
  filter_upwards [ae_adm hJ, ae_good hJ, ae_of_ae_map measurable_fst.aemeasurable hτ.ae_eq_mk]
    with x h1 h2 h3
  rw [prefCurve_eq _ (starts_of h2 h1.tendsto), ← h3]

omit hJ hP in
theorem aemeasurable_label : AEMeasurable (fun x : ExitPair U => L x.1) J :=
  hL.lab_meas.comp_aemeasurable measurable_fst.aemeasurable

omit hP in
theorem aemeasurable_pair :
    AEMeasurable (fun x : ExitPair U => (x.1.prefixTo (τ x.1), L x.1)) J :=
  (aemeasurable_prefix hJ hL).prodMk (aemeasurable_label hL)

/-- **The stopped trace and the label generate the stopped record.** -/
theorem readSigma_label :
    readSigma J (fun x : ExitPair U => (x.1.prefixTo (τ x.1), L x.1)) =
      readSigma J (fun x : ExitPair U => (τ x.1, x.1.absolute (τ x.1))) := by
  have hprob := hJ.1.1
  have hgood := ae_good hJ
  obtain ⟨E₀, hE₀, hE₁⟩ := hL.lab_past
  have hH := aemeasurable_record hgood hL.stop.1.1
  have hF := aemeasurable_pair hJ hL
  set E : Set (ExitPair U) := {x | x.1 ∈ Good ∧ x.1.geometricTo (τ x.1) ∧
    x.1.passiveTo (τ x.1) ∧ x.1 ∈ E₀}
  have hE : ∀ᵐ x ∂J, x ∈ E := by
    filter_upwards [hgood, ae_adm hJ, hP, hL.stop.2, hE₀] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2.geometricTo_le h4, passiveTo_mono h3 h4, h5⟩
  have hstd := stdAe_pair hgood
  let c : ℝ × PlaneRay → ℝ × RayPath := fun z => (z.1, rayCode z.2)
  let d : ℝ × RayPath → ℝ × PlaneRay := fun z => (z.1, rayDecode z.2)
  have hc : Measurable c := measurable_fst.prodMk (measurable_rayCode.comp measurable_snd)
  have hd : Measurable d := measurable_fst.prodMk (measurable_rayDecode.comp measurable_snd)
  have hdc : ∀ᵐ x ∂J, d (c (τ x.1, x.1.absolute (τ x.1))) = (τ x.1, x.1.absolute (τ x.1)) := by
    filter_upwards [hgood] with x hx
    exact Prod.ext rfl (rayDecode_rayCode (good_absolute hx _))
  have : Nonempty (ℝ × PlaneRay) := ⟨(0, rayDecode default)⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg, hgF⟩ := inj_factor (P := J) hstd (F := fun x => c (τ x.1, x.1.absolute (τ x.1)))
      (hc.comp_aemeasurable hH) hF (c := id) (d := id) measurable_id measurable_id
      (ae_of_all _ fun _ => rfl) hE (fun x hx y hy hxy => by
        have h1 := congrArg d hxy
        have h2 : (τ x.1, x.1.absolute (τ x.1)) = (τ y.1, y.1.absolute (τ y.1)) := by
          have hr : ∀ z ∈ E, d (c (τ z.1, z.1.absolute (τ z.1))) = (τ z.1, z.1.absolute (τ z.1)) :=
            fun z hz => Prod.ext rfl (rayDecode_rayCode (good_absolute hz.1 _))
          rw [hr x hx, hr y hy] at h1
          exact h1
        have h3 : τ x.1 = τ y.1 := congrArg Prod.fst h2
        have h4 : x.1.absolute (τ x.1) = y.1.absolute (τ x.1) := by
          have := congrArg Prod.snd h2
          simpa only [← h3] using this
        have h5 := samePast_of_absolute h4
        have h6 := hE₁ _ hx.2.2.2 _ hy.2.2.2 0 h3 (by rw [addIndex_zero]; exact h5)
        refine Prod.ext ?_ ?_
        · show x.1.prefixTo (τ x.1) = y.1.prefixTo (τ y.1)
          rw [← h3]; exact (prefix_congr hx.2.1 h5.η).symm
        · show L x.1 = L y.1
          rw [h6, add_zero])
    exact readSigma_mono (f := g ∘ c) (hg.comp hc) (hgF.mono fun _ h => h.symm)
  · obtain ⟨g, hg, hgF⟩ := inj_factor (P := J) hstd hF hH hc hd hdc hE (fun x hx y hy hxy => by
        obtain ⟨h1, n, h2⟩ := past_unique hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1
          (congrArg Prod.fst hxy)
        have h3 := hE₁ _ hx.2.2.2 _ hy.2.2.2 n h1 h2
        have h4 : L x.1 = L y.1 := congrArg Prod.snd hxy
        have h5 : n = 0 := by omega
        rw [h5, addIndex_zero] at h2
        refine Prod.ext h1 ?_
        show x.1.absolute (τ x.1) = y.1.absolute (τ y.1)
        rw [← h1]; exact h2.absolute_eq le_rfl)
    exact readSigma_mono hg (hgF.mono fun _ h => h.symm)

end Sigma

end IGBlueprint.Lib.N26_1Fin
