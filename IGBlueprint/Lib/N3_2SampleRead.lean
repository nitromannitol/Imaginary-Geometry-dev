import IGBlueprint.Lib.N3_2Sample
import Mathlib.Probability.Independence.InfinitePi

/-! Each chart observation factors through a single coordinate of the
product. Passing to the law of the pasted path preserves independence. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical
namespace IGBlueprint.Lib.N3_2

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Curve}

theorem law_factor {f : Curve → Curve} {g : Ω → Curve} {μ : Measure Curve}
    (hF : Measurable F) (hg : HasLawOn P g μ) (he : g =ᵐ[P] f ∘ F) :
    HasLawOn (P.map F) f μ := by
  have h := AeFactor.aemeasurable_of_factor (ψ := f) hF hg.1.measurable_mk
    (hg.1.ae_eq_mk.symm.trans he)
  refine ⟨h,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h hF.aemeasurable,Measure.map_congr he.symm,hg.2]

theorem across_factor {n : ℕ} {f : Fin n → Curve → Curve} {g : Fin n → Ω → Curve}
    (hF : Measurable F) (hf : ∀ i, AEMeasurable (f i) (P.map F))
    (hi : iIndepFun g P) (he : ∀ i, g i =ᵐ[P] f i ∘ F) :
    iIndepFun f (P.map F) := by
  haveI : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hg (i : Fin n) : AEMeasurable (g i) P :=
    ((hf i).comp_aemeasurable hF.aemeasurable).congr (he i).symm
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hf,
    AEMeasurable.map_map_of_aemeasurable (aemeasurable_pi_iff.mpr hf) hF.aemeasurable]
  have e : (fun ω i => g i ω) =ᵐ[P] (fun z i => f i z) ∘ F :=
    (ae_all_iff.mpr he).mono fun _ h => funext h
  rw [Measure.map_congr e.symm,hi.map_fun_eq_infinitePi_map₀' hg]
  congr 1
  funext i
  rw [AEMeasurable.map_map_of_aemeasurable (hf i) hF.aemeasurable,Measure.map_congr (he i)]

variable {k a b : ℝ} {c : Curve} (hc : Free c) (hk : ordinary k) (ha : -2 < a) (hb : -2 < b)

include hc hk ha hb in
theorem read_law {p : Pocket} (hp : p.ofChord c) (hs : p.side = .left) :
    HasLawOn (diskProduct k a b c) (fun Y => pullArc p (Y (diskOf hp hs))) (adjLaw k a b) := by
  letI : ∀ i : Disks c, IsProbabilityMeasure (diskLaw k a b i) := prob_disk hk.1
  have h := pullArc_law hc hk ha hb hp hs
  have hm := (measurable_pi_apply (diskOf hp hs) :
    Measurable (fun Y : Disks c → Curve => Y (diskOf hp hs)))
  rw [← Measure.infinitePi_map_eval (diskLaw (c := c) k a b) (diskOf hp hs)] at h
  exact ⟨h.1.comp_aemeasurable hm.aemeasurable,
    (AEMeasurable.map_map_of_aemeasurable h.1 hm.aemeasurable).symm.trans h.2⟩

include hc hk ha hb in
theorem read_indep {n : ℕ} (p : Fin n → Pocket)
    (hp : ∀ i, (p i).ofChord c ∧ (p i).side = .left)
    (hi : Function.Injective (Pocket.dom ∘ p)) :
    iIndepFun (fun i Y => pullArc (p i) (Y (diskOf (hp i).1 (hp i).2)))
      (diskProduct k a b c) := by
  letI : ∀ i : Disks c, IsProbabilityMeasure (diskLaw k a b i) := prob_disk hk.1
  let j := fun i => diskOf (hp i).1 (hp i).2
  have hj : Function.Injective j := fun _ _ he => hi (congrArg Subtype.val he)
  have h : iIndepFun (fun i (Y : Disks c → Curve) => Y i) (diskProduct k a b c) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  refine (h.precomp hj).comp₀ (fun i => pullArc (p i))
    (fun i => (measurable_pi_apply (j i)).aemeasurable) ?_
  intro i
  rw [diskProduct,Measure.infinitePi_map_eval]
  exact (pullArc_law hc hk ha hb (hp i).1 (hp i).2).1

end IGBlueprint.Lib.N3_2
