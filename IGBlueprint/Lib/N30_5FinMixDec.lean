import IGBlueprint.Lib.N30_5FinMixChr
import IGBlueprint.Lib.N30_5FinMixSep
import Mathlib.Probability.Kernel.Representation

/-!
# Node 30.5, `RelMixed`: the resampling of the tails of the complete rays (`Dec`)

`dec_std`: on an almost standard space the complete rays are resampled given their stages up to the exits number `K`; on the event
`Out` the comparison `resample` and the reading of the near stages from the near field apply. `dec_of`: every space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_5Fin
  IGBlueprint.Lib.N30_5FinFam

variable {n : ℕ} {d : Survey n} {L : Finset (Fin n)} {k K : ℕ}

theorem measurable_ac : Measurable (ac (n := n) K) :=
  measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun a => measurable_cod l (min a K)

theorem measurable_nc : Measurable (nc (n := n) k) :=
  measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun a =>
    measurable_rayCode.comp ((measurable_pi_apply (min a k)).comp (measurable_pi_apply l))

theorem measurableSet_okc (l : Fin n) (a : ℕ) (q : ℝ) : MeasurableSet {c : Cod n | okc d l (c l) a q} := by
  have e : {c : Cod n | okc d l (c l) a q} = ⋂ (s : ℚ) (_ : (s : ℝ) < q),
      {c | (c l a).2.2 (s : ℝ) ∈ points (exhauster (around d.b.U (d.z l)) a)} := by
    ext c; simp [okc]
  rw [e]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
  have h1 : Measurable fun v : RayPath => v.2.2 (s : ℝ) := by
    have : Continuous fun v : RayPath => v.2.2 (s : ℝ) := by fun_prop
    exact this.measurable
  exact (h1.comp (measurable_cod l a)) (exhauster (around d.b.U (d.z l)) a).isOpen.measurableSet

theorem measurableSet_tail (l : Fin n) (N a : ℕ) : MeasurableSet {c : Cod n | tailOut d l (c l) N a} := by
  have e : {c : Cod n | tailOut d l (c l) N a} = ⋂ (b : ℕ) (q : ℚ), {c | okc d l (c l) a q} ∪ ({c | okc d l (c l) b q}ᶜ ∪
      {c | (c l b).2.2 (q : ℝ) + d.z l ∈ points (nearW d N)}ᶜ) := by
    ext c
    simp only [tailOut, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    exact forall_congr' fun b => forall_congr' fun q => by tauto
  rw [e]
  refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun q => (measurableSet_okc l a q).union
    ((measurableSet_okc l b q).compl.union (MeasurableSet.compl ?_))
  have h1 : Measurable fun v : RayPath => v.2.2 (q : ℝ) + d.z l := by
    have : Continuous fun v : RayPath => v.2.2 (q : ℝ) + d.z l := by fun_prop
    exact this.measurable
  exact (h1.comp (measurable_cod l b)) (nearW d N).isOpen.measurableSet

theorem measurableSet_out : MeasurableSet {c : Cod n | Out d L k K c} := by
  have e : {c : Cod n | Out d L k K c} = (⋂ l ∈ L, {c | tailOut d l (c l) (k + 2) K}) ∩
      ⋂ l ∈ L, ⋂ N, ⋃ a, {c | tailOut d l (c l) N a} := by
    ext c; simp [Out]
  rw [e]
  exact (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => measurableSet_tail l _ _).inter
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun N => MeasurableSet.iUnion fun a =>
      measurableSet_tail l N a)

/-- **On an almost standard space.** -/
theorem dec_std (hN : NearRead d) (hM : ∀ m, MarkedOn d m) (ho : d.ordinary) (hL : L.Nonempty) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) (hstd : StdAe P) :
    ∃ g : Cod n → unitInterval → Cod n, Measurable (Function.uncurry g) ∧
      ∀ T : Set (Cod n × Cod n × Cod n), MeasurableSet T →
        (∀ᵐ u : unitInterval, ∀ᵐ x ∂P, (ac K (cc d L (γ x)), nc k (γ x), g (ac K (cc d L (γ x))) u) ∉ T) →
        ∀ᵐ x ∂P, Out d L k K (cc d L (γ x)) → (ac K (cc d L (γ x)), nc k (γ x), cc d L (γ x)) ∉ T := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have : NeZero n := ⟨fun h0 => by subst h0; exact hL.choose.elim0⟩
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  obtain ⟨hA, hH, M₁, W₁, hc1, hW1, hw1⟩ := chr_a (K := K) hL hs
  obtain ⟨hC, M₂, W₂, hW2, hc2⟩ := chr_c hM hL hs
  set A := oA d L h γ K with hAd
  set Y := oC d L h γ with hYd
  set H := (rC (d := d) L h γ).field with hHd
  have ha : AEMeasurable (fun x => ac K (cc d L (γ x))) P := measurable_fst.comp_aemeasurable hA
  have hJ : AEMeasurable (fun x => (A x).2) P := measurable_snd.comp_aemeasurable hA
  have hv : AEMeasurable (fun x => nc k (γ x)) P := measurable_nc.comp_aemeasurable hγ
  obtain ⟨g₀, hg₀, hg₀e⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib Y (fun x => ac K (cc d L (γ x))) P)
  refine ⟨fun a u => (g₀ a u).1, hg₀.fst, fun T hT hu => ?_⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := hN ho k P h H γ hs hH fun x => ⟨-(rC (d := d) L h γ).origin x, by
    rw [hHd]; unfold SurveyRun.field; push_cast; rfl, fun hU => by
    rw [show (rC (d := d) L h γ).origin x = 0 from ite_eq_right hU, neg_zero]⟩
  -- the independent copy
  have h1 : ∀ᵐ x ∂P, ∀ᵐ y ∂condDistrib Y A P (A x), ((A x).1, nc k (γ x), y.1) ∉ T := by
    let q : Ω → Cod n × Cod n := fun x => (ac K (cc d L (γ x)), nc k (γ x))
    have hq : AEMeasurable q P := ha.prodMk hv
    have hPq : IsProbabilityMeasure (P.map q) := (Measure.isProbabilityMeasure_map_iff hq).2 inferInstance
    let F : Set (unitInterval × (Cod n × Cod n)) := {z | (z.2.1, z.2.2, (g₀ z.2.1 z.1).1) ∉ T}
    have hF : MeasurableSet F := by
      have h2 : Measurable fun z : unitInterval × (Cod n × Cod n) => (z.2.1, z.2.2, (g₀ z.2.1 z.1).1) :=
        measurable_snd.fst.prodMk (measurable_snd.snd.prodMk
          (hg₀.comp (measurable_snd.fst.prodMk measurable_fst)).fst)
      exact (h2 hT).compl
    have h2 : ∀ᵐ u : unitInterval, ∀ᵐ b ∂P.map q, (u, b) ∈ F := by
      filter_upwards [hu] with u hx
      exact (ae_map_iff hq (measurable_prodMk_left hF)).2 hx
    have h3 : ∀ᵐ b ∂P.map q, ∀ᵐ u : unitInterval, (u, b) ∈ F := (Measure.ae_ae_comm hF).1 h2
    have h4 := kernel_ac (P := P) (R := A) (Y := Y) (a := fun x => ac K (cc d L (γ x))) (J := fun x => (A x).2) hA hC ha hJ
      (α := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl) (β := fun b j => (b, j))
      (fun j => measurable_id.prodMk measurable_const) (ae_of_all _ fun _ => rfl)
    filter_upwards [ae_of_ae_map hq h3, h4] with x a1 a2
    refine a2.ae_le ?_
    rw [← hg₀e]
    refine (ae_map_iff (hg₀.comp (measurable_const.prodMk measurable_id)).aemeasurable ?_).2 a1
    exact ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)) hT).compl
  -- the exceptional set
  let Ci : (Fin n → ℤ) → Set (Ob n L × Fld (nearW d (k + 1))) := fun i =>
    {q | ∀ᵐ y ∂condDistrib Y A P q.1, (q.1.1, Φ q.2 i, y.1) ∉ T}
  have hCi : ∀ i, MeasurableSet (Ci i) := fun i => by
    have h2 : MeasurableSet {z : (Ob n L × Fld (nearW d (k + 1))) × Ob n L | (z.1.1.1, Φ z.1.2 i, z.2.1) ∈ T} :=
      (measurable_fst.fst.fst.prodMk (((hΦ i).comp measurable_fst.snd).prodMk measurable_snd.fst)) hT
    have h3 := Kernel.measurable_kernel_prodMk_left (κ := (condDistrib Y A P).comap Prod.fst measurable_fst) h2
    convert h3 (measurableSet_singleton 0) using 1
    ext q
    simp only [Ci, mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff, not_not]
    rfl
  let D : Set (Ob n L × Ob n L × Fld (nearW d (k + 1))) :=
    ⋃ i, {q | (q.1, q.2.2) ∈ Ci i ∧ (q.1.1, Φ q.2.2 i, q.2.1.1) ∈ T}
  have hD : MeasurableSet D := MeasurableSet.iUnion fun i =>
    ((measurable_fst.prodMk measurable_snd.snd) (hCi i)).inter
      ((measurable_fst.fst.prodMk (((hΦ i).comp measurable_snd.snd).prodMk measurable_snd.fst.fst)) hT)
  have h2 : ∀ᵐ x ∂P, ∀ᵐ y ∂condDistrib Y A P (A x), (A x, y, restrictField (nearW d (k + 1)) (H x)) ∉ D := by
    refine ae_of_all _ fun x => ?_
    have h3 : ∀ i, ∀ᵐ y ∂condDistrib Y A P (A x),
        ¬ ((A x, restrictField (nearW d (k + 1)) (H x)) ∈ Ci i ∧ ((A x).1, Φ (restrictField (nearW d (k + 1)) (H x)) i, y.1) ∈ T) :=
      fun i => by
        by_cases hc : (A x, restrictField (nearW d (k + 1)) (H x)) ∈ Ci i
        · exact Filter.Eventually.mono hc fun y hy hh => hy hh.2
        · exact ae_of_all _ fun y hh => hc hh.1
    filter_upwards [ae_all_iff.2 h3] with y hy hyD
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyD
    exact hy i hi
  obtain ⟨x₀, hx₀⟩ := hrg.exists
  obtain ⟨B, hB⟩ := sep_near hx₀ (k + 1)
  have h3 := resample hB hstd hA hC (ϖ := fun y => (ac K y.1, y.2)) ((measurable_ac.comp measurable_fst).prodMk measurable_snd)
    (ae_of_all _ fun x => rfl) hH (W₁ := W₁) (M₁ := M₁) (W₂ := W₂) (M₂ := M₂) (E := {y | Out d L k K y.1})
    (measurable_fst measurableSet_out) hc1 ?_ hw1 ?_ hD h2
  · filter_upwards [h3, h1, hΦe] with x a1 a2 a3 hx hxT
    refine a1 hx (mem_iUnion.2 ⟨ixf d (γ x), ?_, ?_⟩)
    · show ∀ᵐ y ∂condDistrib Y A P (A x), ((A x).1, Φ _ (ixf d (γ x)), y.1) ∉ T
      rw [a3]; exact a2
    · show ((A x).1, Φ _ (ixf d (γ x)), (Y x).1) ∈ T
      rw [a3]; exact hxT
  · filter_upwards [hc2, hrg] with x a1 a2 hx φ
    exact (a1 (out_geo (h := h) a2 hz hx).1).2 _ rfl φ
  · filter_upwards [hc2, hrg, hW1, hW2] with x a1 a2 a3 a4 hx
    obtain ⟨b1, b2, b3⟩ := out_geo (h := h) a2 hz hx
    refine ⟨?_, a4.2, ?_, (a1 b1).1⟩
    · rw [a3, a4.1]; exact b2
    · rw [a3, a4.1]; exact b3

/-- Null events pass through a map. -/
theorem ae_move {Ω Ω' Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Z] {P : Measure Ω} {Ψ : Ω → Ω'}
    (hΨ : AEMeasurable Ψ P) {F : Ω → Z} {F' : Ω' → Z} (hF' : AEMeasurable F' (P.map Ψ)) (he : ∀ᵐ x ∂P, F' (Ψ x) = F x)
    {T : Set Z} (hT : MeasurableSet T) : (∀ᵐ x ∂P, F x ∉ T) ↔ ∀ᵐ y ∂P.map Ψ, F' y ∉ T := by
  have hF : AEMeasurable F P := (hF'.comp_aemeasurable hΨ).congr he
  have h1 : (P.map Ψ).map F' = P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hF' hΨ]; exact Measure.map_congr he
  rw [← ae_map_iff hF hT.compl, ← ae_map_iff hF' hT.compl, h1]

/-- **The resampling of the tails of the complete rays.** -/
theorem dec_of (hN : NearRead d) : Dec d := by
  intro hM ho L k K Ω _ P h γ hs
  rcases L.eq_empty_or_nonempty with rfl | hL
  · have e : ∀ g : Fin n → Ray, cc d ∅ g = fun _ _ => default := fun g => by funext l a; simp [cc]
    refine ⟨fun _ _ _ _ => default, measurable_const, fun T _ hu => ?_⟩
    obtain ⟨u, hu⟩ := hu.exists
    filter_upwards [hu] with x hx _
    rw [e] at hx ⊢; exact hx
  let r : SurveyRun d 0 Ω := ⟨h, γ, fun _ i => i.elim0⟩
  have hr : Geo P r := ⟨hs, ⟨aemeasurable_pi_iff.2 fun j => j.elim0, fun j => j.elim0⟩, ae_of_all _ fun _ j => j.elim0⟩
  obtain ⟨Ω', _, P', r', Ψ, hstd, hΨ, rfl, hs', -, -, he⟩ := N30_2FinA1.canonical d 0 P r hs hr.fit.2.1 hr.2.2
  have hP' : IsProbabilityMeasure (P.map Ψ) := hs'.2.2.2.2.1
  have : NeZero n := ⟨fun h0 => by subst h0; exact hL.choose.elim0⟩
  obtain ⟨g, hg, hgT⟩ := dec_std (k := k) (K := K) hN hM ho hL hs' hstd
  have hγ' := (N30_2FinG.ae_rays hs').1
  have hc : AEMeasurable (fun y => cc d L (r'.γ y)) (P.map Ψ) := measurable_fst.comp_aemeasurable (chr_c hM hL hs').1
  have ha := (measurable_ac (n := n) (K := K)).comp_aemeasurable hc
  have hv := (measurable_nc (n := n) (k := k)).comp_aemeasurable hγ'
  have he' : ∀ᵐ x ∂P, r'.γ (Ψ x) = γ x := he.mono fun x hx => hx.2.1
  refine ⟨g, hg, fun T hT hu => ?_⟩
  have h1 : ∀ᵐ u : unitInterval, ∀ᵐ y ∂P.map Ψ, (ac K (cc d L (r'.γ y)), nc k (r'.γ y), g (ac K (cc d L (r'.γ y))) u) ∉ T := by
    filter_upwards [hu] with u hx
    refine (ae_move hΨ (F := fun x => (ac K (cc d L (γ x)), nc k (γ x), g (ac K (cc d L (γ x))) u)) ?_ ?_ hT).1 hx
    · exact ha.prodMk (hv.prodMk ((hg.comp (measurable_id.prodMk measurable_const)).comp_aemeasurable ha))
    · exact he'.mono fun x hx => by rw [hx]
  have h2 := hgT T hT h1
  have hT' : MeasurableSet (T ∩ {q | Out d L k K q.2.2}) := hT.inter (measurable_snd.snd measurableSet_out)
  have h3 := (ae_move hΨ (F := fun x => (ac K (cc d L (γ x)), nc k (γ x), cc d L (γ x)))
    (F' := fun y => (ac K (cc d L (r'.γ y)), nc k (r'.γ y), cc d L (r'.γ y))) (ha.prodMk (hv.prodMk hc))
    (he'.mono fun x hx => by rw [hx]) hT').2 (h2.mono fun y hy hh => hy hh.2 hh.1)
  exact h3.mono fun x hx ho hxT => hx ⟨hxT, ho⟩

end IGBlueprint.Lib.N30_5FinMix
