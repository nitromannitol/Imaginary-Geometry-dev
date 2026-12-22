import IGBlueprint.Lib.N25_1FinCond
import IGBlueprint.Lib.N25_1FinFd
import IGBlueprint.Lib.N30_2ContainmentEvent

/-!
# Node 25.3: containment as locality of events

`Cont b P h A` says that the conditional probabilities of the events `Ev b A O B` given the whole
field are read from the field on `O`. For measurable observations this is `Containment`
(`containment_iff`). It depends only on the joint law of the observations (`cont_comp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open N25_1Fin

/-- the wall lies in `O` and the open part in `B` -/
def Ev {Ω : Type} (b : Background) (A : Ω → Window) (O : Window) (B : Set Window) : Set Ω :=
  {x | b.wall (A x) ⊆ points O ∧ A x ∈ B}

/-- Events contained in `O` are read from the field on `O`. -/
def Cont {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (A : Ω → Window) : Prop :=
  ∀ O ≤ b.U, ∀ B : Set Window, MeasurableSet B →
    AEStronglyMeasurable[sees b h O] (cp (observed h) P (Ev b A O B)) P

theorem measurableSet_ev {Ω : Type} [MeasurableSpace Ω] {b : Background} {A : Ω → Window}
    (hA : Measurable A) (O : Window) {B : Set Window} (hB : MeasurableSet B) :
    MeasurableSet (Ev b A O B) :=
  (hA (N30_2ContainmentEvent.measurableSet_wall_subset_open b.U O.isOpen)).inter (hA hB)

/-! ### Completions -/

section Cmp

variable {Ω : Type} {m O H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem condExp_cmp (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f P) :
    P[f | cmp m P] =ᵐ[P] P[f | m] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq cmp_le hf
    (fun _ _ _ => integrable_condExp.integrableOn) (fun B hB _ => ?_)
    (stronglyMeasurable_condExp.mono (le_cmp hm)).aestronglyMeasurable).symm
  obtain ⟨-, C, hC, hBC⟩ := hB
  have e : B =ᵐ[P] C := hBC.mono fun x hx => propext hx
  rw [setIntegral_congr_set e, setIntegral_congr_set e]
  exact setIntegral_condExp hm hf hC

/-- Two σ-algebras give the same conditional probability if the finer one is local. -/
theorem cp_eq_iff (hO : O ≤ H) (hH : H ≤ mΩ) {E : Set Ω} :
    cp H P E =ᵐ[P] cp O P E ↔ AEStronglyMeasurable[O] (cp H P E) P := by
  constructor
  · intro h1
    have h2 : AEStronglyMeasurable[O] (cp O P E) P :=
      (stronglyMeasurable_condExp (m := O)).aestronglyMeasurable
    exact h2.congr h1.symm
  · intro h1
    have h2 : P[cp H P E | O] =ᵐ[P] cp O P E := condExp_condExp_of_le hO hH
    have h3 : P[cp H P E | O] =ᵐ[P] cp H P E :=
      condExp_of_aestronglyMeasurable' (hO.trans hH) h1 integrable_condExp
    exact h3.symm.trans h2

end Cmp

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {A : Ω → Window}

theorem containment_iff (hh : Measurable h) (hA : Measurable A)
    (hle : ∀ O ≤ b.U, sees b h O ≤ observed h) : Containment b P h A ↔ Cont b P h A := by
  refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun B =>
    forall_congr' fun hB => ?_
  have hE := measurableSet_ev (b := b) hA O hB
  have hi := ind_int (P := P) hE
  have e1 : readSigma P h = cmp (observed h) P := readSigma_eq h
  have e2 : readSigma P (b.gauge.localize O ∘ h) = cmp (sees b h O) P := readSigma_eq _
  have hH : observed h ≤ mΩ := hh.comap_le
  rw [← cp_eq_iff (hle O hO) hH]
  show condExp (readSigma P h) P _ =ᵐ[P] condExp (readSigma P (b.gauge.localize O ∘ h)) P _ ↔ _
  rw [e1, e2]
  have h1 := condExp_cmp hH hi
  have h2 := condExp_cmp ((hle O hO).trans hH) hi
  exact ⟨fun h3 => h1.symm.trans (h3.trans h2), fun h3 => h1.trans (h3.trans h2.symm)⟩

omit mΩ in
theorem ind_congr {s t : Set Ω} {x : Ω} (h : x ∈ s ↔ x ∈ t) :
    s.indicator (fun _ => (1 : ℝ)) x = t.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (h.1 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt h.2 hx)]

/-- Containment does not depend on the versions. -/
theorem containment_congr {h' : Ω → Fld b.U} {A' : Ω → Window} (hh : h =ᵐ[P] h') (hA : A =ᵐ[P] A')
    (hc : Containment b P h A) : Containment b P h' A' := by
  intro O hO B hB
  have e1 : readSigma P h' = readSigma P h := N22_1Fin.readSigma_congr (hh.mono fun x hx => hx.symm)
  have e2 : readSigma P (b.gauge.localize O ∘ h') = readSigma P (b.gauge.localize O ∘ h) :=
    N22_1Fin.readSigma_congr (hh.mono fun x hx => congrArg (b.gauge.localize O) hx.symm)
  have e3 : ({x | b.wall (A' x) ⊆ points O ∧ A' x ∈ B}.indicator fun _ => (1 : ℝ)) =ᵐ[P]
      {x | b.wall (A x) ⊆ points O ∧ A x ∈ B}.indicator fun _ => (1 : ℝ) := by
    filter_upwards [hA] with x hx
    refine ind_congr ?_
    show (b.wall (A' x) ⊆ points O ∧ A' x ∈ B) ↔ (b.wall (A x) ⊆ points O ∧ A x ∈ B)
    rw [hx]
  show condExp (readSigma P h') P _ =ᵐ[P] condExp (readSigma P (b.gauge.localize O ∘ h')) P _
  rw [e1, e2]
  exact (condExp_congr_ae e3).trans ((hc O hO B hB).trans (condExp_congr_ae e3.symm))

/-! ### Dependence on the law only -/

section Comp

variable {Ω Ω' : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : Ω' → Ω} {b : Background} {h : Ω → Fld b.U} {A : Ω → Window}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
theorem aesm_comap (hm : m ≤ mΩ) (hX : Measurable X) (hl : P'.map X = P) {g : Ω → ℝ}
    (hg : AEMeasurable g P) :
    AEStronglyMeasurable[m.comap X] (fun y => g (X y)) P' ↔ AEStronglyMeasurable[m] g P := by
  constructor
  · rintro ⟨k, hk, hgk⟩
    obtain ⟨u, hu, rfl⟩ := StronglyMeasurable.exists_eq_measurable_comp (mY := m) hk
    refine ⟨u, hu, ?_⟩
    subst hl
    have h1 := hg.ae_eq_mk
    refine h1.trans ((ae_map_iff hX.aemeasurable
      (measurableSet_eq_fun hg.measurable_mk (hu.mono hm).measurable)).2 ?_)
    filter_upwards [ae_of_ae_map hX.aemeasurable h1, hgk] with y h2 h3
    exact h2.symm.trans h3
  · rintro ⟨u, hu, hgu⟩
    refine ⟨fun y => u (X y), hu.comp_measurable (comap_measurable X), ?_⟩
    exact ae_of_ae_map hX.aemeasurable (by rw [hl]; exact hgu)

theorem cp_comap (hm : m ≤ mΩ) (hX : Measurable X) (hl : P'.map X = P)
    {E : Set Ω} (hE : MeasurableSet E) :
    cp (m.comap X) P' (X ⁻¹' E) =ᵐ[P'] fun y => cp m P E (X y) := by
  have hle : m.comap X ≤ mΩ' := (MeasurableSpace.comap_mono hm).trans hX.comap_le
  have hint : Integrable (fun y => cp m P E (X y)) P' := by
    subst hl
    exact (cp_int (m := m) (P := P'.map X) E).comp_measurable hX
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle (ind_int (hX hE))
    (fun _ _ _ => hint.integrableOn) (fun B hB _ => ?_)
    ((aesm_comap hm hX hl (cp_int E).aemeasurable).2 stronglyMeasurable_condExp.aestronglyMeasurable)).symm
  obtain ⟨D, hD, rfl⟩ := hB
  have hDm := hm D hD
  rw [setInt_ind (hX hDm) (indicator _ _), ← real_inter (hX hDm) (hX hE), ← preimage_inter]
  have h1 := setIntegral_map (μ := P') (g := X) (f := cp m P E) hDm (by
    rw [hl]; exact (cp_int (m := m) (P := P) E).aestronglyMeasurable) hX.aemeasurable
  rw [← h1, hl, cp, setIntegral_condExp hm (ind_int hE) hD, setInt_ind hDm, ← real_inter hDm hE,
    ← hl, map_measureReal_apply hX (hDm.inter hE)]

theorem cont_comp (hX : Measurable X) (hl : P'.map X = P) (hh : Measurable h) (hA : Measurable A)
    (hle : ∀ O ≤ b.U, sees b h O ≤ observed h) :
    Cont b P' (fun y => h (X y)) (fun y => A (X y)) ↔ Cont b P h A := by
  refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun B =>
    forall_congr' fun hB => ?_
  have e1 : observed (fun y => h (X y)) = (observed h).comap X := MeasurableSpace.comap_comp.symm
  have e2 : sees b (fun y => h (X y)) O = (sees b h O).comap X :=
    (MeasurableSpace.comap_comp (g := X) (f := fun x => b.gauge.localize O (h x))).symm
  have h1 := cp_comap (m := observed h) hh.comap_le hX hl (measurableSet_ev (b := b) hA O hB)
  rw [e1, e2, ← aesm_comap ((hle O hO).trans hh.comap_le) hX hl (cp_int _).aemeasurable]
  exact ⟨fun h2 => h2.congr h1, fun h2 => h2.congr h1.symm⟩

end Comp

end IGBlueprint.Lib.N25_3Fin
