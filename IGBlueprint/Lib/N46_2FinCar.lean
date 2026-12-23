import IGBlueprint.Lib.N46_2FinMea
import IGBlueprint.Lib.N46_2FinAsm

/-!
# Node 46.2: back to the sample (`CarryStep`)

`Carry`: a map `h` from a sample to the canonical space with `P.map h = Q`. `cond_carry`: conditional means are carried back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

section Abs
variable {Ω X Y : Type} {J : MeasurableSpace X} {J' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {Q : Measure X} {h : Ω → X}

/-- What is read on the sample is read on the canonical space. -/
theorem read_carry (hh : AEMeasurable h P) (hQ : P.map h = Q) {F : X → Y} {F' : Ω → Y} (hF : ∀ᵐ x ∂P, F' x = F (h x)) {D : Set Ω}
    (hF1 : AEMeasurable F Q) (hD : MeasurableSet[readSigma P F'] D) : ∃ C, MeasurableSet[readSigma Q F] C ∧ ∀ᵐ x ∂P, x ∈ D ↔ h x ∈ C := by
  subst hQ
  obtain ⟨-, B, hB, h1⟩ := N22_1Fin.mem_readSigma.1 hD
  refine ⟨hF1.mk F ⁻¹' B, N22_1Fin.mem_readSigma.2 ⟨hF1.measurable_mk hB, B, hB,
    hF1.ae_eq_mk.mono fun x hx => iff_of_eq (congrArg (· ∈ B) hx.symm)⟩, ?_⟩
  filter_upwards [h1, hF, ae_of_ae_map hh hF1.ae_eq_mk] with x a b c
  rw [a, b]; exact iff_of_eq (congrArg (· ∈ B) c)

/-- **Conditional means are carried back.** -/
theorem cond_carry [IsFiniteMeasure P] [IsFiniteMeasure Q] (hh : AEMeasurable h P) (hQ : P.map h = Q) (hJ : J ≤ mX)
    (hJ' : J' ≤ mΩ) (hs : ∀ D, MeasurableSet[J'] D → ∃ C, MeasurableSet[J] C ∧ ∀ᵐ x ∂P, x ∈ D ↔ h x ∈ C)
    (hs' : ∀ C, MeasurableSet[J] C → Known P J' (h ⁻¹' C)) {f : X → ℂ} {f' : Ω → ℂ} (hf : Integrable f Q) (hf' : ∀ᵐ x ∂P, f' x = f (h x)) :
    ∀ᵐ x ∂P, (P[f' | J']) x = (Q[f | J]) (h x) := by
  subst hQ
  have hfi : Integrable (f ∘ h) P := hf.comp_aemeasurable hh
  have hci : Integrable ((P.map h)[f | J] ∘ h) P := integrable_condExp.comp_aemeasurable hh
  have hm : AEStronglyMeasurable[J'] ((P.map h)[f | J] ∘ h) P := by
    have h1 : Measurable[J] ((P.map h)[f | J]) := stronglyMeasurable_condExp.measurable
    have h2 : ∀ q : ℂ → ℝ, Measurable q → ∃ g : Ω → ℝ, Measurable[J'] g ∧ g =ᵐ[P] q ∘ (P.map h)[f | J] ∘ h := fun q hq => by
      obtain ⟨g, a, b⟩ := N30_2KnownMean.exists_measurable_of_known_cuts (P := P) (G := J')
        (M := q ∘ (P.map h)[f | J] ∘ h) fun r => hs' _ ((hq.comp h1) (measurableSet_Iio (a := (r : ℝ))))
      exact ⟨g, a, b.symm⟩
    obtain ⟨a, ha, ha'⟩ := h2 _ Complex.measurable_re
    obtain ⟨b, hb, hb'⟩ := h2 _ Complex.measurable_im
    refine ⟨fun x => (a x : ℂ) + (b x : ℂ) * Complex.I, ?_, ?_⟩
    · exact ((Complex.measurable_ofReal.comp ha).add ((Complex.measurable_ofReal.comp hb).mul_const _)).stronglyMeasurable
    · filter_upwards [ha', hb'] with x u v
      rw [u, v]; exact (Complex.re_add_im _).symm
  refine (condExp_congr_ae (m := J') hf').trans ?_ |>.mono fun x hx => hx
  refine (ae_eq_condExp_of_forall_setIntegral_eq hJ' hfi (fun _ _ _ => hci.integrableOn) (fun D hD _ => ?_) hm).symm
  obtain ⟨C, hC, h1⟩ := hs D hD
  have h2 : D =ᵐ[P] h ⁻¹' C := h1.mono fun _ h => propext h
  rw [setIntegral_congr_set h2, setIntegral_congr_set h2]
  have h3 : ∀ u : X → ℂ, Integrable u (P.map h) → ∫ x in h ⁻¹' C, (u ∘ h) x ∂P = ∫ y in C, u y ∂P.map h := fun u hu => by
    have e : P.restrict (h ⁻¹' C) = P.restrict (hh.mk h ⁻¹' C) := Measure.restrict_congr_set
      (hh.ae_eq_mk.mono fun x hx => propext (iff_of_eq (congrArg (· ∈ C) hx)))
    have e2 : (P.map h).restrict C = (P.restrict (h ⁻¹' C)).map h := by
      rw [Measure.map_congr hh.ae_eq_mk, Measure.restrict_map hh.measurable_mk (hJ _ hC), e]
      exact (Measure.map_congr (ae_restrict_of_ae hh.ae_eq_mk)).symm
    rw [e2, integral_map hh.restrict (e2 ▸ hu.aestronglyMeasurable.restrict)]; rfl
  rw [h3 _ integrable_condExp, h3 _ hf, setIntegral_condExp hJ hf hC]

theorem known_carry (hh : AEMeasurable h P) (hQ : P.map h = Q) {F : X → Y} {F' : Ω → Y} (hF : ∀ᵐ x ∂P, F' x = F (h x)) (hF1 : AEMeasurable F Q)
    {C : Set X} (hC : MeasurableSet[readSigma Q F] C) : Known P (readSigma P F') (h ⁻¹' C) := by
  subst hQ
  obtain ⟨-, B, hB, h1⟩ := N22_1Fin.mem_readSigma.1 hC
  have hF' : AEMeasurable F' P := (hF1.comp_aemeasurable hh).congr (hF.mono fun x hx => hx.symm)
  refine N34_5FinPrj.known_congr (mem_read hF' hB) ?_
  filter_upwards [ae_of_ae_map hh h1, hF] with x a b
  show h x ∈ C ↔ F' x ∈ B
  rw [a, b]

/-- Both hypotheses of `cond_carry`, as inclusions of σ-algebras. -/
theorem read_le (hh : AEMeasurable h P) (hQ : P.map h = Q) {F : X → Y} {F' : Ω → Y} (hF : ∀ᵐ x ∂P, F' x = F (h x)) (hF1 : AEMeasurable F Q) :
    readSigma P F' ≤ knownAlg ((readSigma Q F).comap h) P ∧ readSigma Q F ≤ (knownAlg (readSigma P F') P).map h := by
  refine ⟨fun D hD => ?_, fun C hC => known_carry hh hQ hF hF1 hC⟩
  obtain ⟨C, hC, h1⟩ := read_carry hh hQ hF hF1 hD
  exact ⟨h ⁻¹' C, ⟨C, hC, rfl⟩, h1⟩

theorem law_carry (hh : AEMeasurable h P) {E : Set X} (hE : NullMeasurableSet E (P.map h)) {V : Set Ω} (hV : ∀ᵐ x ∂P, x ∈ V ↔ h x ∈ E) :
    (P.restrict V).map h = (P.map h).restrict E := by
  obtain ⟨E', hE', he⟩ := hE
  have h1 : P.restrict V = P.restrict (hh.mk h ⁻¹' E') := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [hV, hh.ae_eq_mk, ae_of_ae_map hh he] with x a b c
    refine propext (a.trans ((iff_of_eq c).trans (iff_of_eq (congrArg (· ∈ E') b))))
  rw [Measure.restrict_congr_set he, Measure.map_congr hh.ae_eq_mk, Measure.restrict_map hh.measurable_mk hE', ← h1]
  exact Measure.map_congr (ae_restrict_of_ae hh.ae_eq_mk)

end Abs

theorem knownAlg_mono {Ω : Type} {K K' : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} (h : K ≤ K') : knownAlg K P ≤ knownAlg K' P :=
  fun _ ⟨C, hC, h1⟩ => ⟨C, h _ hC, h1⟩

/-- **`CarryStep`.** -/
theorem carryStep : CarryStep := by
  intro Ω _ p P d hp hl S hS hR i M hf ht hM hg
  have hr := N21_2.seed_r_pos hp
  have hWp := (N22_1Fin.isWPField_wpField hr).1
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hl.1).1 (hl.2 ▸ hWp)
  have hE := hS.event i
  have hfinQ : IsFiniteMeasure (S.law i) := by unfold Sight.law; infer_instance
  have hfinP : IsFiniteMeasure (d.event P i) := by unfold ConeVisits.event; infer_instance
  have hQ : (d.event P i).map d.h = S.law i := by
    unfold ConeVisits.event Sight.law
    rw [law_carry hl.1 (E := S.E i) (by rw [hl.2]; exact hE) (hR.mono fun x hx => (hx i).1), hl.2]
  have hv : NullMeasurableSet (d.visited i) P := by
    refine (null_pre hl.1 (E := S.E i) (by rw [hl.2]; exact hE)).congr ?_
    filter_upwards [hR] with x hx
    exact propext (hx i).1.symm
  have hh : AEMeasurable d.h (d.event P i) := hl.1.restrict
  have hx : ∀ᵐ x ∂d.event P i, d.target x i = S.U i (d.h x) ∧ record' d i x = S.Z i (d.h x) :=
    (ae_restrict_iff'₀ hv).2 (hR.mono fun x h1 h2 => (h1 i).2 h2)
  have hF : ∀ᵐ x ∂d.event P i, d.realField i x = S.f i (d.h x) := hx.mono fun x h1 => by
    unfold ConeVisits.realField ConeVisits.liftField ConeVisits.pin ConeVisits.outside Sight.f pinned out
    rw [h1.1]
  have hZ : ∀ᵐ x ∂d.event P i, record' d i x = S.Z i (d.h x) := hx.mono fun x h1 => h1.2
  have hZm := (hS.dom i).1
  have ha : AEMeasurable (d.realField i) (d.event P i) := by
    rw [← hQ] at hf
    exact (hf.comp_aemeasurable hh).congr (hF.mono fun x h1 => h1.symm)
  refine ⟨ha, fun n v hv' u => ?_, M ∘ d.h, ⟨?_, fun B hB => ?_, fun φ => ?_⟩, ?_⟩
  · dsimp only
    have hrF : ∀ᵐ x ∂d.event P i, (remainder v 0 ∘ d.realField i) x = (remainder v 0 ∘ S.f i) (d.h x) :=
      hF.mono fun x h1 => congrArg (remainder v 0) h1
    obtain ⟨a1, a2⟩ := read_le hh hQ hZ hZm
    obtain ⟨b1, b2⟩ := read_le hh hQ hrF ((measurable_rem v).comp_aemeasurable hf)
    have h1 := cond_carry hh hQ (J := readSigma (S.law i) (S.Z i) ⊔ readSigma (S.law i) (remainder v 0 ∘ S.f i))
      (J' := readSigma (d.event P i) (record' d i) ⊔ readSigma (d.event P i) (remainder v 0 ∘ d.realField i))
      (sup_le (N32_3FinSp.sig_le _) (N32_3FinSp.sig_le _)) (sup_le (N32_3FinSp.sig_le _) (N32_3FinSp.sig_le _))
      (fun D hD => by
        obtain ⟨_, ⟨C, hC, rfl⟩, h2⟩ := (sup_le (a1.trans (knownAlg_mono (MeasurableSpace.comap_mono le_sup_left)))
          (b1.trans (knownAlg_mono (MeasurableSpace.comap_mono le_sup_right))) :
          _ ≤ knownAlg ((readSigma (S.law i) (S.Z i) ⊔ readSigma (S.law i) (remainder v 0 ∘ S.f i)).comap d.h) (d.event P i)) D hD
        exact ⟨C, hC, h2⟩)
      (fun C hC => (sup_le (a2.trans (MeasurableSpace.map_mono (knownAlg_mono le_sup_left)))
          (b2.trans (MeasurableSpace.map_mono (knownAlg_mono le_sup_right))) :
          _ ≤ (knownAlg (readSigma (d.event P i) (record' d i) ⊔ readSigma (d.event P i) (remainder v 0 ∘ d.realField i)) (d.event P i)).map d.h) C hC)
      (test_int hf v u) (f' := fun x => cis (∑ j, u j * coefficients v 0 (d.realField i x) j)) (hF.mono fun x h1 => by
        show cis (∑ j, u j * coefficients v 0 (d.realField i x) j) = _; rw [h1])
    have h2 := ht n v hv' u
    rw [← hQ] at h2
    filter_upwards [h1, ae_of_ae_map hh h2, hx] with x c1 c2 c3 c4
    rw [c1, hQ] at *
    refine c2 fun j => (c4 j).trans ?_
    show points (d.target x i) ⊆ points (S.U i (d.h x))
    rw [c3.1]
  · exact (hQ ▸ hM.1.1).comp_aemeasurable hh
  · have h1 := hM.1.1
    rw [← hQ] at h1
    exact mem_read (F := fun x => (record' d i x, (M ∘ d.h) x)) (((hQ ▸ hZm).comp_aemeasurable hh).congr (hZ.mono fun x h => h.symm)
      |>.prodMk (h1.comp_aemeasurable hh)) (measurable_snd hB)
  · obtain ⟨a1, a2⟩ := read_le hh hQ (F := fun g => (S.Z i g, M g)) (F' := fun x => (record' d i x, (M ∘ d.h) x))
      (hZ.mono fun x h => Prod.ext h rfl) (hZm.prodMk hM.1.1)
    have hci : Integrable (fun g => cis (S.f i g φ)) (S.law i) := Integrable.of_bound
      ((N25_1Fin.measurable_cis.comp (N25_2.measurable_eval φ)).comp_aemeasurable hf).aestronglyMeasurable 1
        (ae_of_all _ fun g => (norm_cis _).le)
    have h1 := cond_carry hh hQ (N32_3FinSp.sig_le _) (N32_3FinSp.sig_le _) (fun D hD => by
        obtain ⟨_, ⟨C, hC, rfl⟩, h2⟩ := a1 D hD
        exact ⟨C, hC, h2⟩) (fun C hC => a2 C hC) hci (f' := fun x => cis (d.realField i x φ))
      (hF.mono fun x h1 => by show cis (d.realField i x φ) = _; rw [h1])
    have h2 := hM.1.2.2 φ
    rw [← hQ] at h2
    filter_upwards [h1, ae_of_ae_map hh h2, hx] with x c1 c2 c3
    rw [c1]
    rw [hQ] at c2
    refine c2.trans ?_
    show charGaussian _ (greenCov (points (S.U i (d.h x))) φ φ) = charGaussian _ (greenCov (points (d.target x i)) φ φ)
    rw [c3.1]; rfl
  · rw [← hQ] at hg
    filter_upwards [ae_of_ae_map hh hg, hx] with x c1 c2
    rw [c2.1]; exact c1

end IGBlueprint.Lib.N46_2Fin
