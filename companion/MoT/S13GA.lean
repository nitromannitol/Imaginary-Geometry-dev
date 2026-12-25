import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import MoT.S03A11

/-!
# 13.G, part A: transfer between two probability spaces with the same law of the data

`Keyed μ`: almost every point of `C` can be read from a Borel map into a standard Borel space. (Chains of beads carry only a quotient
σ-algebra, so this is not automatic.) Then
* `pull`: if `S` and `S'` have the law `μ`, and `G` has full measure (no measurability), almost every value of `S'` is a value of `S` on `G`;
* `determine`: if on a set of full measure `S` determines `Y`, then `Y` is a Borel function of `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint

namespace MoT.S13G

/-- Almost every value of a random variable is taken on a given set of full measure. -/
theorem image_full {Ω E : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E] [StandardBorelSpace E] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → E} (hf : AEMeasurable f P) {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G) : ∀ᵐ e ∂P.map f, ∃ ω ∈ G, f ω = e := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (hG.and hf.ae_eq_mk)
  have hsub : ∀ ω ∈ Nᶜ, ω ∈ G ∧ f ω = hf.mk f ω := fun ω hω => by by_contra h; exact hω (hN h)
  have hu := LQGMetric.UMeasurableSet.image hf.measurable_mk hNm.compl
  have h1 : ∀ᵐ e ∂P.map f, e ∈ hf.mk f '' Nᶜ := by
    rw [ae_iff]
    have h2 := (hu.nullMeasurableSet (P.map f)).compl
    show P.map f (hf.mk f '' Nᶜ)ᶜ = 0
    rw [Measure.map_apply₀ hf h2]
    refine measure_mono_null (fun ω hω => ?_) h0
    by_contra h
    exact hω ⟨ω, h, (hsub ω h).2.symm⟩
  filter_upwards [h1] with e he
  obtain ⟨ω, hω, rfl⟩ := he
  exact ⟨ω, (hsub ω hω).1, (hsub ω hω).2⟩

/-- Almost every point can be read from a Borel map into a standard Borel space. -/
def Keyed {C : Type} [MeasurableSpace C] (μ : Measure C) : Prop :=
  ∃ (E : Type) (_ : MeasurableSpace E) (_ : StandardBorelSpace E) (N : C → E) (K : Set C),
    Measurable N ∧ MeasurableSet K ∧ (∀ᵐ c ∂μ, c ∈ K) ∧ InjOn N K

section
variable {C D : Type} [MeasurableSpace C] [MeasurableSpace D] {μ : Measure C} {ν : Measure D}

theorem Keyed.prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : Keyed μ) (h' : Keyed ν) : Keyed (μ.prod ν) := by
  obtain ⟨E, _, _, N, K, h1, h2, h3, h4⟩ := h
  obtain ⟨E', _, _, N', K', h1', h2', h3', h4'⟩ := h'
  refine ⟨E × E', inferInstance, inferInstance, Prod.map N N', K ×ˢ K', h1.prodMap h1', h2.prod h2', ?_, h4.prodMap h4'⟩
  have e1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν) |>.ae h3
  have e2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν) |>.ae h3'
  filter_upwards [e1, e2] with c h5 h6 using ⟨h5, h6⟩

variable {Ω Ω' : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'}

/-- **Transfer.** -/
theorem pull (hK : Keyed μ) {S : Ω → C} {S' : Ω' → C} (hS : HasLawOn P S μ) (hS' : HasLawOn P' S' μ) {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G) :
    ∀ᵐ ω' ∂P', ∃ ω ∈ G, S ω = S' ω' := by
  obtain ⟨E, _, _, N, K, h1, h2, h3, h4⟩ := hK
  have a1 : ∀ᵐ ω ∂P, S ω ∈ K := ae_of_ae_map hS.1 (by rw [hS.2]; exact h3)
  have a2 : ∀ᵐ ω ∂P', S' ω ∈ K := ae_of_ae_map hS'.1 (by rw [hS'.2]; exact h3)
  have b1 := image_full (h1.comp_aemeasurable hS.1) (hG.and a1)
  have e : P.map (N ∘ S) = P'.map (N ∘ S') := by
    have e1 := AEMeasurable.map_map_of_aemeasurable (g := N) h1.aemeasurable hS.1
    have e2 := AEMeasurable.map_map_of_aemeasurable (g := N) h1.aemeasurable hS'.1
    rw [hS.2] at e1; rw [hS'.2] at e2
    exact e1.symm.trans e2
  rw [e] at b1
  filter_upwards [ae_of_ae_map (h1.comp_aemeasurable hS'.1) b1, a2] with ω' ⟨ω, hω, h5⟩ h6
  exact ⟨ω, hω.1, h4 hω.2 h6 h5⟩

/-- **Determination.** -/
theorem determine (hK : Keyed μ) {S : Ω → C} (hS : HasLawOn P S μ) {F : Type} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    {Y : Ω → F} (hY : AEMeasurable Y P) {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G) (hd : ∀ ω ∈ G, ∀ ω' ∈ G, S ω = S ω' → Y ω = Y ω') :
    ∃ f : C → F, Measurable f ∧ ∀ᵐ ω ∂P, f (S ω) = Y ω := by
  obtain ⟨E, _, _, N, K, h1, h2, h3, h4⟩ := hK
  have a1 : ∀ᵐ ω ∂P, S ω ∈ K := ae_of_ae_map hS.1 (by rw [hS.2]; exact h3)
  have hX : AEMeasurable (fun ω => N (S ω)) P := h1.comp_aemeasurable hS.1
  have b1 := image_full (hX.prodMk hY) (hG.and a1)
  rw [← compProd_map_condDistrib hX hY] at b1
  have b2 := Measure.ae_ae_of_ae_compProd b1
  obtain ⟨f, hf, hfe, -⟩ := S03A11.determination P hX hY (by
    have hm : MeasurableSet {p : E × F × F | p.2.1 = p.2.2} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    refine (Measure.ae_compProd_iff hm).2 ?_
    filter_upwards [b2] with x hx
    rw [Kernel.prod_apply]
    have c1 := Measure.quasiMeasurePreserving_fst (μ := condDistrib Y (fun ω => N (S ω)) P x) (ν := condDistrib Y (fun ω => N (S ω)) P x) |>.ae hx
    have c2 := Measure.quasiMeasurePreserving_snd (μ := condDistrib Y (fun ω => N (S ω)) P x) (ν := condDistrib Y (fun ω => N (S ω)) P x) |>.ae hx
    filter_upwards [c1, c2] with y ⟨ω, hω, e⟩ ⟨ω', hω', e'⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e1', e2'⟩ := Prod.mk.inj e'
    show y.1 = y.2
    rw [← e2, ← e2']
    exact hd ω hω.1 ω' hω'.1 (h4 hω.2 hω'.2 (e1.trans e1'.symm)))
  exact ⟨fun c => f (N c), hf.comp h1, hfe.mono fun ω h => h.symm⟩

end

end MoT.S13G
