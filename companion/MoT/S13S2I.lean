import MoT.S13S2D
import MoT.S13S2F
import MoT.S15O1C
import MoT.SRO4

/-!
# 13.S2, part I: the law of all first rays and of all pieces of the other rays
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13S2

open MoT.Anc MoT.Sk13 MoT.S13F
open MoT.S15O1 (measurable_attach)

section Abstract

variable {B E X Y H : Type} [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H]

/-- Independent beads: the first rays, and the pieces of all beads as one sequence. -/
theorem all_beads {β : Measure B} {ξ : Measure E} {l : Measure X} {ν : Measure Y} [IsProbabilityMeasure β] [IsProbabilityMeasure ξ]
    [IsProbabilityMeasure l] [IsProbabilityMeasure ν] {g : B × E → X × (ℕ → Y)} (hg : Measurable g)
    (h : (β.prod ξ).map g = l.prod (Measure.infinitePi fun _ : ℕ => ν)) :
    ((Measure.infinitePi fun _ : ℕ => β).prod (Measure.infinitePi fun _ : ℕ => ξ)).map
        (fun p => (fun i => (g (p.1 i, p.2 i)).1, fun m => (g (p.1 (Nat.unpair m).1, p.2 (Nat.unpair m).1)).2 (Nat.unpair m).2)) =
      (Measure.infinitePi fun _ : ℕ => l).prod (Measure.infinitePi fun _ : ℕ => ν) := by
  have hz : ∀ i, Measurable fun p : (ℕ → B) × (ℕ → E) => g (p.1 i, p.2 i) := fun i =>
    hg.comp (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hK : Measurable fun p : (ℕ → B) × (ℕ → E) =>
      ((fun i => (g (p.1 i, p.2 i)).1, fun m => (g (p.1 (Nat.unpair m).1, p.2 (Nat.unpair m).1)).2 (Nat.unpair m).2) : (ℕ → X) × (ℕ → Y)) :=
    (measurable_pi_iff.2 fun i => (hz i).fst).prodMk (measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp (hz _).snd)
  have hR : Measurable fun b : ℕ → X × (ℕ → Y) =>
      ((fun i => (b i).1, fun m => (b (Nat.unpair m).1).2 (Nat.unpair m).2) : (ℕ → X) × (ℕ → Y)) :=
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst).prodMk
      (measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp (measurable_pi_apply (Nat.unpair m).1).snd)
  have h1 := Measure.infinitePi_map_pi (fun _ : ℕ => β.prod ξ) (fun _ => hg)
  rw [h] at h1
  have hT : Measurable fun (x : ℕ → B × E) i => g (x i) := measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)
  rw [← regroup (μ := l) (ν := ν), ← h1, Measure.map_map hR hT,
    ← unzip_law (μ := β) (ν := ξ),
    Measure.map_map hK (by fun_prop)]
  rfl

theorem with_fields {ρ : Measure H} {β : Measure B} {ξ : Measure E} {ν : Measure Y} [IsProbabilityMeasure ρ] [IsProbabilityMeasure β]
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν] {K : B × E → Y} (hK : Measurable K) (h : (β.prod ξ).map K = ν) :
    ((ρ.prod β).prod ξ).map (fun p => (p.1.1, K (p.1.2, p.2))) = ρ.prod ν := by
  have hm : Measurable fun p : H × B × E => (p.1, K p.2) := measurable_fst.prodMk (hK.comp measurable_snd)
  rw [← h, ← prod_map_snd hK, ← Measure.prodAssoc_prod, Measure.map_map hm (MeasurableEquiv.measurable _)]
  rfl

end Abstract

variable {γ : ℝ} {s : Side}

theorem prob_oneCurve (l : Measure Curve) [IsProbabilityMeasure l] : IsProbabilityMeasure (oneCurve l) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable).2 inferInstance

/-- The chain with the first rays, and all pieces, from fields, first rays, and one sequence. -/
theorem attach_law (ρ : Measure (RawChain HField)) (l ν : Measure Curve) [IsProbabilityMeasure ρ] [IsProbabilityMeasure l] [IsProbabilityMeasure ν] :
    (ρ.prod ((Measure.infinitePi fun _ : ℕ => l).prod (Measure.infinitePi fun _ : ℕ => ν))).map
        (fun p => (attach (p.1, fun i (_ : Fin 1) => p.2.1 i), fun m (_ : Fin 1) => p.2.2 m)) =
      (decorate ρ (oneCurve l)).prod (Measure.infinitePi fun _ : ℕ => oneCurve ν) := by
  have := prob_oneCurve l
  have := prob_oneCurve ν
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have hc' : Measurable fun (c : ℕ → Curve) i (_ : Fin 1) => c i := measurable_pi_iff.2 fun i => hc.comp (measurable_pi_apply i)
  have e : ∀ l : Measure Curve, IsProbabilityMeasure l → (Measure.infinitePi fun _ : ℕ => oneCurve l) =
      (Measure.infinitePi fun _ : ℕ => l).map fun c i (_ : Fin 1) => c i := fun l _ =>
    (Measure.infinitePi_map_pi (fun _ : ℕ => l) (fun _ => hc)).symm
  have ha : Measurable fun p : RawChain HField × (ℕ → Curve) => attach (p.1, fun i (_ : Fin 1) => p.2 i) :=
    measurable_attach.comp (measurable_fst.prodMk (hc'.comp measurable_snd))
  have h1 : decorate ρ (oneCurve l) = (ρ.prod (Measure.infinitePi fun _ : ℕ => l)).map fun p => attach (p.1, fun i (_ : Fin 1) => p.2 i) := by
    have hm : Measurable fun p : RawChain HField × (ℕ → Curve) => (p.1, fun i (_ : Fin 1) => p.2 i) := measurable_fst.prodMk (hc'.comp measurable_snd)
    unfold decorate
    rw [asProb_eq, e l inferInstance, ← prod_map_snd hc', Measure.map_map measurable_attach hm]
    rfl
  rw [h1, e ν inferInstance, Measure.map_prod_map _ _ ha hc', ← Measure.prodAssoc_prod, Measure.map_map ?_ (MeasurableEquiv.measurable _)]
  · rfl
  · exact (ha.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk (hc'.comp measurable_snd.snd)

/-! ## The fan -/

section Fan

variable {n : ℕ} {w : Fin (n + 1) → ℝ} {j j' : Fin n}

/-- In almost every fan every component on the side `s` of the ray `j` is listed. -/
theorem fan_listed (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (s : Side) (j : Fin n) :
    ∃ q : ℕ → Curve → Pocket, (∀ k, Measurable (q k)) ∧ (∀ᵐ c ∂adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2), Listed s q c) ∧
      ∀ᵐ c ∂fanLaw γ w, Listed s q (c j) := by
  have hx := pos_mem hw j
  have := prob_adj hγ hx
  obtain ⟨q, hq, hl⟩ := exists_list s (flowing_sq hγ) (l := pos w j - 2) (r := ∑ i, w i - pos w j - 2) (by linarith [hx.1]) (by linarith [hx.2])
  have h : ∀ᵐ c ∂adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2), Listed s q c := by
    filter_upwards [hl, (S12G.chord_geometry (flowing_sq hγ) (l := pos w j - 2) (r := ∑ i, w i - pos w j - 2)
      (by linarith [hx.1]) (by linarith [hx.2])).1] with c h1 h2
    refine ⟨⟨h2.simple, h2.chord⟩, fun p p' hp hp' hs hs' hne h => ?_, h1⟩
    rcases h2.apart p p' hp hp' (hs.trans hs'.symm) hne with h3 | h3
    · exact absurd (hp.2.1.trans_le h3) (h ▸ lt_irrefl _)
    · exact absurd (hp'.2.1.trans_le h3) (h ▸ lt_irrefl _)
  refine ⟨q, hq, h, ae_of_ae_map (f := fun c : Fin n → Curve => c j) (measurable_pi_apply j).aemeasurable ?_⟩
  rwa [show (fanLaw γ w).map (fun c => c j) = adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2) from SRO4.fanLaw_marginal hγ w hw j]

/-- In almost every fan the ray `j'` follows the components of the ray `j` on its side. -/
theorem fan_follows (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (hs : Beyond s (pos w j) (pos w j')) :
    ∀ᵐ c ∂fanLaw γ w, ∀ p : Pocket, p.ofChord (c j) → p.side = s → p.follows (c j') := by
  have := prob_fan hγ (∑ i, w i)
  have hx := pos_mem hw
  have hF : Measurable fun (h : HField) (j : Fin n) => ray γ (∑ i, w i) (pos w j) h := measurable_pi_iff.2 fun j => measurable_ray hγ (hx j)
  have hm := (((measurable_pi_apply j).prodMk (measurable_pi_apply j')) (N5_3.measurable_ordinary_pasted s) :
    MeasurableSet {c : Fin n → Curve | (c j, c j') ∈ _})
  rw [fanLaw_eq, raysLaw]
  have h := (ae_map_iff hF.aemeasurable hm).2 (ae_ordinary hγ (hx j) hx s j' hs)
  exact h.mono fun c hc => hc.2.2.2.2.2.1

/-- **One bead of a fan.** -/
theorem fan_bead (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (hs : Beyond s (pos w j) (pos w j')) {a b : ℝ}
    (ha : subPos s (pos w j) (pos w j') = a) (hb : width s (∑ i, w i) (pos w j) = a + b) {q : ℕ → Curve → Pocket} (hq : ∀ k, Measurable (q k)) :
    ∃ G : Curve → Curve → (ℕ → Curve) → ℕ → Curve, Measurable (fun p : Curve × Curve × (ℕ → Curve) => G p.1 p.2.1 p.2.2) ∧
      (∀ c u, (∀ p : Pocket, p.ofChord c → p.side = s → p.follows u) → ∀ η k, c ∈ slot s q k → G c u η k = (q k c).branch u) ∧
      ((fanLaw γ w).prod (Measure.infinitePi fun _ : ℕ => adjLaw (γ ^ 2) (a - 2) (b - 2))).map (fun p => (p.1 j, G (p.1 j) (p.1 j') p.2)) =
        (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2)).prod (Measure.infinitePi fun _ : ℕ => adjLaw (γ ^ 2) (a - 2) (b - 2)) := by
  have := prob_fan hγ (∑ i, w i)
  have hx := pos_mem hw
  have hF : Measurable fun (h : HField) (j : Fin n) => ray γ (∑ i, w i) (pos w j) h := measurable_pi_iff.2 fun j => measurable_ray hγ (hx j)
  obtain ⟨G, hG, h1, h2⟩ := bead_law hγ (hx j) (hx j') hs hq
  have hpr : IsProbabilityMeasure (subLaw γ (∑ i, w i) (pos w j) (pos w j') s) := prob_adj hγ (sub_mem (hx j') hs)
  have e : subLaw γ (∑ i, w i) (pos w j) (pos w j') s = adjLaw (γ ^ 2) (a - 2) (b - 2) := by
    unfold subLaw; rw [ha, hb, add_sub_cancel_left]
  rw [e] at hpr h2
  refine ⟨G, hG, h1, ?_⟩
  have h3 := Measure.map_prod_map (fanData γ (∑ i, w i)).law (Measure.infinitePi fun _ : ℕ => adjLaw (γ ^ 2) (a - 2) (b - 2)) hF measurable_id
  rw [Measure.map_id] at h3
  have hm : Measurable fun p : (Fin n → Curve) × (ℕ → Curve) => (p.1 j, G (p.1 j) (p.1 j') p.2) := by
    have h4 : ∀ j, Measurable fun p : (Fin n → Curve) × (ℕ → Curve) => p.1 j := fun j => (measurable_pi_apply j).comp measurable_fst
    exact (h4 j).prodMk (hG.comp ((h4 j).prodMk ((h4 j').prodMk measurable_snd)))
  rw [fanLaw_eq, raysLaw, h3, Measure.map_map hm (hF.prodMap measurable_id), ← h2]
  rfl

/-- **All beads.** -/
theorem theta_law {ρ : Measure (RawChain HField)} {β : Measure (Fin n → Curve)} {l ν : Measure Curve} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure β] [IsProbabilityMeasure l] [IsProbabilityMeasure ν] {G : Curve → Curve → (ℕ → Curve) → ℕ → Curve}
    (hG : Measurable fun p : Curve × Curve × (ℕ → Curve) => G p.1 p.2.1 p.2.2)
    (h : (β.prod (Measure.infinitePi fun _ : ℕ => ν)).map (fun p => (p.1 j, G (p.1 j) (p.1 j') p.2)) = l.prod (Measure.infinitePi fun _ : ℕ => ν)) :
    Measurable (fun p : (RawChain HField × (ℕ → Fin n → Curve)) × (ℕ → ℕ → Curve) => (attach (p.1.1, fun i (_ : Fin 1) => p.1.2 i j),
        fun m (_ : Fin 1) => G (p.1.2 (Nat.unpair m).1 j) (p.1.2 (Nat.unpair m).1 j') (p.2 (Nat.unpair m).1) (Nat.unpair m).2)) ∧
    ((ρ.prod (Measure.infinitePi fun _ : ℕ => β)).prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν)).map
      (fun p => (attach (p.1.1, fun i (_ : Fin 1) => p.1.2 i j),
        fun m (_ : Fin 1) => G (p.1.2 (Nat.unpair m).1 j) (p.1.2 (Nat.unpair m).1 j') (p.2 (Nat.unpair m).1) (Nat.unpair m).2)) =
      (decorate ρ (oneCurve l)).prod (Measure.infinitePi fun _ : ℕ => oneCurve ν) := by
  have hg : Measurable fun p : (Fin n → Curve) × (ℕ → Curve) => (p.1 j, G (p.1 j) (p.1 j') p.2) := by
    have h4 : ∀ j, Measurable fun p : (Fin n → Curve) × (ℕ → Curve) => p.1 j := fun j => (measurable_pi_apply j).comp measurable_fst
    exact (h4 j).prodMk (hG.comp ((h4 j).prodMk ((h4 j').prodMk measurable_snd)))
  have hz : ∀ i, Measurable fun p : (ℕ → Fin n → Curve) × (ℕ → ℕ → Curve) => (p.1 i j, G (p.1 i j) (p.1 i j') (p.2 i)) := fun i => by
    have h5 : Measurable fun p : (ℕ → Fin n → Curve) × (ℕ → ℕ → Curve) => (p.1 i, p.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hg.comp h5
  have hK : Measurable fun p : (ℕ → Fin n → Curve) × (ℕ → ℕ → Curve) =>
      ((fun i => p.1 i j, fun m => G (p.1 (Nat.unpair m).1 j) (p.1 (Nat.unpair m).1 j') (p.2 (Nat.unpair m).1) (Nat.unpair m).2) :
        (ℕ → Curve) × (ℕ → Curve)) :=
    (measurable_pi_iff.2 fun i => (hz i).fst).prodMk (measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp (hz _).snd)
  have h1 := with_fields (ρ := ρ) hK (all_beads hg h)
  have hc' : Measurable fun (c : ℕ → Curve) i (_ : Fin 1) => c i := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun _ => measurable_pi_apply i
  have h2 : Measurable fun p : RawChain HField × (ℕ → Curve) × (ℕ → Curve) =>
      (attach (p.1, fun i (_ : Fin 1) => p.2.1 i), fun m (_ : Fin 1) => p.2.2 m) :=
    (measurable_attach.comp (measurable_fst.prodMk (hc'.comp measurable_snd.fst))).prodMk (hc'.comp measurable_snd.snd)
  have h4 : Measurable fun p : (RawChain HField × (ℕ → Fin n → Curve)) × (ℕ → ℕ → Curve) =>
      ((p.1.1, (fun i => p.1.2 i j), fun m => G (p.1.2 (Nat.unpair m).1 j) (p.1.2 (Nat.unpair m).1 j') (p.2 (Nat.unpair m).1) (Nat.unpair m).2) :
        RawChain HField × (ℕ → Curve) × (ℕ → Curve)) := measurable_fst.fst.prodMk (hK.comp (measurable_fst.snd.prodMk measurable_snd))
  refine ⟨h2.comp h4, ?_⟩
  rw [← attach_law, ← h1, Measure.map_map h2 h4]
  rfl

end Fan

end MoT.S13S2
