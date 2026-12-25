import MoT.S08II
import MoT.S08JA

/-!
# Piece 8i, part J: what is known of the reverse block at the time `U`

`knownAlg 𝒟 P`: the events which are almost surely events of `𝒟` (this puts the bad null set into the information).
The lemmas `*_aux` are for one σ-algebra on `Ω`, for which the path through the time `U` and the events `{T ≤ t}`, `t ≤ U`, are measurable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Real NNReal ENNReal Classical

namespace MoT.S08I
open Anc6 Anc8 Sk08

section KnownAlg

variable {Ω : Type}

/-- The measurable events which are almost surely events of `𝒟`. -/
@[instance_reducible] def knownAlg (𝒟 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[mΩ] A ∧ Known P 𝒟 A
  measurableSet_empty := ⟨@MeasurableSet.empty _ mΩ, ∅, @MeasurableSet.empty _ 𝒟, ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl A := fun ⟨h, B, hB, e⟩ => ⟨h.compl, Bᶜ, hB.compl, e.mono fun _ h1 => not_congr h1⟩
  measurableSet_iUnion A h := by
    choose h1 B hB e using h
    refine ⟨MeasurableSet.iUnion h1, ⋃ n, B n, @MeasurableSet.iUnion _ _ 𝒟 _ _ hB, ?_⟩
    filter_upwards [ae_all_iff.2 e] with ω h2
    simp only [mem_iUnion]
    exact exists_congr h2

variable {𝒟 𝒟' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem knownAlg_le : knownAlg 𝒟 P ≤ mΩ := fun _ h => h.1

theorem knownAlg_mono (h : 𝒟 ≤ 𝒟') : knownAlg 𝒟 P ≤ knownAlg 𝒟' P := fun _ ⟨h1, B, hB, e⟩ => ⟨h1, B, h _ hB, e⟩

theorem le_knownAlg (h : 𝒟 ≤ mΩ) : 𝒟 ≤ knownAlg 𝒟 P := fun A hA => ⟨h _ hA, A, hA, ae_of_all _ fun _ => Iff.rfl⟩

/-- A function which is almost surely a function known to `𝒟`. -/
theorem meas_known {β : Type*} [MeasurableSpace β] {f f' : Ω → β} (hf : Measurable f) (hf' : Measurable[𝒟] f') (e : f =ᵐ[P] f') :
    Measurable[knownAlg 𝒟 P] f := fun B hB =>
  ⟨hf hB, f' ⁻¹' B, hf' hB, e.mono fun ω h => by show f ω ∈ B ↔ f' ω ∈ B; rw [h]⟩

end KnownAlg

theorem continuous_sepP (q : C(ℝ≥0, ℝ × ℝ)) : Continuous (sepP q) := (continuous_snd.comp q.continuous).sub (continuous_fst.comp q.continuous)

section Aux

attribute [local irreducible] gG gJ tr

variable {Ω : Type} [MeasurableSpace Ω] {U : ℝ≥0} {q : Ω → C(ℝ≥0, ℝ × ℝ)} {T : Ω → ℝ≥0} (hq : ∀ r ≤ U, Measurable fun ω => q ω r)
  (hT : ∀ t ≤ U, MeasurableSet {ω | T ω ≤ t}) {X : Type*} [MeasurableSpace X]

include hq in
/-- The path at a random time before `U`. -/
theorem at_aux {s : X → ℝ≥0} (hs : Measurable s) (hsU : ∀ x, s x ≤ U) {k : X → Ω} (hk : Measurable k) : Measurable fun x => q (k x) (s x) := by
  let m : C(ℝ≥0, ℝ≥0) := ⟨fun r => min r U, continuous_id.min continuous_const⟩
  have h1 : Measurable fun x => ((q (k x)).comp m) (s x) :=
    S08F.measurable_at (p := fun x => (q (k x)).comp m) (fun r => (hq (min r U) (min_le_right _ _)).comp hk) hs
  have e : (fun x => q (k x) (s x)) = fun x => ((q (k x)).comp m) (s x) := by
    funext x
    show _ = q (k x) (min (s x) U)
    rw [min_eq_left (hsU x)]
  rw [e]; exact h1

include hq in
theorem lk_aux {s : X → ℝ≥0} (hs : Measurable s) (hsU : ∀ x, s x ≤ U) {k : X → Ω} (hk : Measurable k) : Measurable fun x => lk (q (k x)) (s x) :=
  measurable_lk (q := fun x => q (k x)) (t := s) fun r => at_aux hq (hs.sub_const r) (fun x => tsub_le_self.trans (hsU x)) hk

include hq in
theorem sep_aux {t : ℝ≥0} (ht : t ≤ U) : Measurable fun ω => sepP (q ω) t := (measurable_snd.comp (hq t ht)).sub (measurable_fst.comp (hq t ht))

include hq in
theorem pos_aux {s t : X → ℝ≥0} (hs : Measurable s) (ht : Measurable t) (hst : ∀ x, s x ≤ t x) (htU : ∀ x, t x ≤ U) {k : X → Ω} (hk : Measurable k) :
    MeasurableSet {x | ∀ r ∈ Icc (s x) (t x), 0 < sepP (q (k x)) r} :=
  S08J.measurable_pos (f := fun x => sepP (q (k x))) (fun _ => continuous_sepP _) (fun _ h => (sep_aux hq h).comp hk) hs ht hst htU

include hT in
theorem end_aux {s : X → ℝ≥0} (hs : Measurable s) (hsU : ∀ x, s x ≤ U) {k : X → Ω} (hk : Measurable k) : Measurable fun x => min (s x) (T (k x)) := by
  have e : (fun x => min (s x) (T (k x))) = fun x => min (s x) (min (T (k x)) U) := by
    funext x; rw [min_comm (T (k x)) U, ← min_assoc, min_eq_left (hsU x)]
  rw [e]; exact hs.min ((S08J.measurable_min_of_le hT).comp hk)

include hq hT in
theorem map_aux {z : ℂ} (hz : z ∈ H) : Measurable fun p : (Iic U × Iic U) × Ω =>
    if (p.1.1 : ℝ≥0) ≤ p.1.2 then tr (q p.2) (min (p.1.1 : ℝ≥0) (T p.2)) (min (p.1.2 : ℝ≥0) (T p.2)) z else 0 := by
  have hs : Measurable fun p : (Iic U × Iic U) × Ω => (p.1.1 : ℝ≥0) := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have ht : Measurable fun p : (Iic U × Iic U) × Ω => (p.1.2 : ℝ≥0) := measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have h1 := end_aux hT hs (fun p => p.1.1.2) (k := fun p => p.2) measurable_snd
  have h2 := end_aux hT ht (fun p => p.1.2.2) (k := fun p => p.2) measurable_snd
  refine Measurable.ite (measurableSet_le hs ht) ?_ measurable_const
  exact measurable_tr (X := (Iic U × Iic U) × Ω) (q := fun p => q p.2) (s := fun p => min (p.1.1 : ℝ≥0) (T p.2)) (t := fun p => min (p.1.2 : ℝ≥0) (T p.2))
    h1 h2 (fun r => at_aux hq (s := fun p : (Iic U × Iic U) × Ω => min (p.1.2 : ℝ≥0) (T p.2) - r) (h2.sub_const r)
      (fun p => tsub_le_self.trans ((min_le_left _ _).trans p.1.2.2)) (k := fun p => p.2) measurable_snd) hz

include hq in
theorem chart_aux (z : ℂ) : Measurable fun p : Iic U × Ω => if 0 < sepP (q p.2) p.1 then gG (lk (q p.2) p.1, z) else 0 := by
  have hs : Measurable fun p : Iic U × Ω => (p.1 : ℝ≥0) := measurable_subtype_coe.comp measurable_fst
  have h1 := at_aux hq hs (fun p => p.1.2) (k := fun p => p.2) measurable_snd
  have h2 := lk_aux hq hs (fun p => p.1.2) (k := fun p => p.2) measurable_snd
  exact Measurable.ite (measurableSet_lt measurable_const ((measurable_snd.comp h1).sub (measurable_fst.comp h1)))
    (measurable_gG.comp (h2.prodMk measurable_const)) measurable_const

include hq in
theorem shift_aux : Measurable fun p : (Iic U × Iic U) × Ω =>
    if ∀ r ∈ uIcc (p.1.1 : ℝ≥0) p.1.2, 0 < sepP (q p.2) r then
      some (if (p.1.1 : ℝ≥0) ≤ p.1.2 then gJ (lk (q p.2) p.1.2, p.1.2 - p.1.1) else -gJ (lk (q p.2) p.1.1, p.1.1 - p.1.2)) else none := by
  have hs : Measurable fun p : (Iic U × Iic U) × Ω => (p.1.1 : ℝ≥0) := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have ht : Measurable fun p : (Iic U × Iic U) × Ω => (p.1.2 : ℝ≥0) := measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have h1 := pos_aux hq (hs.min ht) (hs.max ht) (fun _ => min_le_max) (fun p => max_le p.1.1.2 p.1.2.2) (k := fun p => p.2) measurable_snd
  have hp1 := lk_aux hq hs (fun p => p.1.1.2) (k := fun p => p.2) measurable_snd
  have hp2 := lk_aux hq ht (fun p => p.1.2.2) (k := fun p => p.2) measurable_snd
  have h2 : Measurable fun p : (Iic U × Iic U) × Ω => (if (p.1.1 : ℝ≥0) ≤ p.1.2 then gJ (lk (q p.2) p.1.2, p.1.2 - p.1.1)
      else -gJ (lk (q p.2) p.1.1, p.1.1 - p.1.2) : ℝ) :=
    Measurable.ite (measurableSet_le hs ht) (measurable_gJ.comp (hp2.prodMk (ht.sub hs))) (measurable_gJ.comp (hp1.prodMk (hs.sub ht))).neg
  exact Measurable.ite h1 (MoT.measurable_some.comp h2) measurable_const

end Aux

end MoT.S08I
