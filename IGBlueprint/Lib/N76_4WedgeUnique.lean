import IGBlueprint.S76WeldingData

/-! Node 76.4: the two laws in a disk height law are unique, so two quantum wedges with the same
parameters have the same disk height law. The 76.3 sample gives some wedge; this identifies it with
the given one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

/-- A lateral law is determined by its characteristic functional. -/
theorem lateral_unique {U : Window} {height : ℝ} {periodic : Bool} {P P' : Measure (Fld U)}
    (h : LateralLaw U height periodic P) (h' : LateralLaw U height periodic P') : P = P' := by
  haveI := h.1
  haveI := h'.1
  set f : Fld U → (ℕ × ℕ → ℝ) := fun g j => g (LQGMetric.distGen U j) with hf
  have hfm : Measurable f := measurable_pi_iff.2 fun j => LQGMetric.measurable_distOn_apply _
  have key : P.map f = P'.map f := by
    haveI : IsFiniteMeasure (P.map f) := by infer_instance
    have hlim : ∀ I : Finset (ℕ × ℕ),
        (P'.map f).map I.restrict = (P.map f).map I.restrict := by
      intro I
      have hr : Measurable (I.restrict : (ℕ × ℕ → ℝ) → (I → ℝ)) := Finset.measurable_restrict I
      rw [Measure.map_map hr hfm, Measure.map_map hr hfm]
      have hc : Measurable ((I.restrict : (ℕ × ℕ → ℝ) → (I → ℝ)) ∘ f) := hr.comp hfm
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      rw [charFunDual_apply, charFunDual_apply,
        integral_map hc.aemeasurable (by fun_prop), integral_map hc.aemeasurable (by fun_prop)]
      set φ : Test U := ∑ i : I, L (Pi.single i 1) • LQGMetric.distGen U i with hφ
      have e : ∀ g : Fld U,
          cexp ((L (((I.restrict : (ℕ × ℕ → ℝ) → (I → ℝ)) ∘ f) g) : ℂ) * Complex.I) = cis (g φ) := by
        intro g
        have e1 : L (((I.restrict : (ℕ × ℕ → ℝ) → (I → ℝ)) ∘ f) g) = g φ := by
          conv_lhs => rw [pi_eq_sum_univ' (((I.restrict : (ℕ × ℕ → ℝ) → (I → ℝ)) ∘ f) g)]
          rw [hφ, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
          rfl
        rw [e1]
        rfl
      simp only [e]
      rw [h'.2 φ, h.2 φ]
    exact IsProjectiveLimit.unique (P := fun I => (P.map f).map I.restrict)
      (fun I => rfl) hlim
  refine Measure.ext fun s hs => ?_
  have hs' : MeasurableSet[MeasurableSpace.comap f MeasurableSpace.pi] s := by
    rw [hf, ← LQGMetric.distOn_measurableSpace_eq_comap U]
    exact hs
  obtain ⟨B, hB, rfl⟩ := hs'
  rw [← Measure.map_apply hfm hB, ← Measure.map_apply hfm hB, key]

/-- A positive drift law is determined by its transition densities. -/
theorem drift_unique {v m : ℝ} {P P' : Measure C(ℝ≥0, ℝ)} (h : PositiveDrift v m P)
    (h' : PositiveDrift v m P') : P = P' := by
  haveI := h.1
  haveI := h'.1
  have hev : ∀ (S : Finset ℝ≥0), Measurable fun (X : C(ℝ≥0, ℝ)) (t : S) => X t := fun S =>
    measurable_pi_iff.2 fun t => (continuous_eval_const (t : ℝ≥0)).measurable
  have hfd : ∀ T : Finset ℝ≥0, (∀ t ∈ T, 0 < t) →
      P.map (fun X (t : ↥(insert 0 T)) => X t) =
        P'.map (fun X (t : ↥(insert 0 T)) => X t) := by
    intro T
    induction T using Finset.induction_on_max with
    | empty =>
      intro _
      have e : ∀ Q : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure Q →
          (∀ᵐ X ∂Q, X 0 = 0) →
          Q.map (fun X (t : ↥(insert 0 (∅ : Finset ℝ≥0))) => X t) = Measure.dirac fun _ => 0 := by
        intro Q _ h0
        have : (fun X (t : ↥(insert 0 (∅ : Finset ℝ≥0))) => X t) =ᵐ[Q] fun _ _ => (0 : ℝ) := by
          filter_upwards [h0] with X hX
          funext ⟨t, ht⟩
          have : t = 0 := by simpa using ht
          subst this
          exact hX
        rw [Measure.map_congr this, Measure.map_const, measure_univ, one_smul]
      rw [e P h.1 (h.2.1.mono fun X hX => hX.2.1), e P' h'.1 (h'.2.1.mono fun X hX => hX.2.1)]
    | insert a T hlt ih =>
      intro hpos
      have hT : ∀ t ∈ T, 0 < t := fun t ht => hpos t (Finset.mem_insert_of_mem ht)
      set S : Finset ℝ≥0 := insert 0 T with hS
      have h0S : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
      set s := S.max' ⟨0, h0S⟩ with hs
      have hsS : s ∈ S := Finset.max'_mem _ _
      have hle : ∀ u ∈ S, u ≤ s := fun u hu => Finset.le_max' _ _ hu
      have hsa : s < a := by
        rcases Finset.mem_insert.1 hsS with h1 | h1
        · rw [h1]
          exact hpos a (Finset.mem_insert_self _ _)
        · exact hlt _ h1
      set t := a - s with htd
      have ht : 0 < t := tsub_pos_of_lt hsa
      have hst : s + t = a := add_tsub_cancel_of_le hsa.le
      set res : C(ℝ≥0, ℝ) → (S → ℝ) := fun X u => X u with hres
      have hrm : Measurable res := hev S
      set κ : ℝ → Measure ℝ := fun x =>
        weight (volume.restrict (Ioi 0)) (positiveDriftDensity v m t x) with hκ
      have hκm : ∀ B : Set ℝ, MeasurableSet B → Measurable fun x => κ x B := by
        intro B hB
        set c : ℝ → ℝ := fun y => limUnder (𝓝[>] (0 : ℝ)) (fun a' =>
          killedDriftDensity v m t a' y * (1 - Real.exp (-2 * m * y / v)) /
            (1 - Real.exp (-2 * m * a' / v))) with hc
        have hF : Measurable fun p : ℝ × ℝ =>
            ENNReal.ofReal (killedDriftDensity v m t p.1 p.2 *
              (1 - Real.exp (-2 * m * p.2 / v)) / (1 - Real.exp (-2 * m * p.1 / v))) := by
          unfold killedDriftDensity
          fun_prop
        have e : (fun x => κ x B) = fun x => if 0 < x then
            ∫⁻ y in B, ENNReal.ofReal (killedDriftDensity v m t x y *
              (1 - Real.exp (-2 * m * y / v)) / (1 - Real.exp (-2 * m * x / v)))
              ∂(volume.restrict (Ioi 0))
            else ∫⁻ y in B, ENNReal.ofReal (c y) ∂(volume.restrict (Ioi 0)) := by
          funext x
          simp only [hκ, weight, withDensity_apply _ hB]
          split_ifs with hx
          · refine lintegral_congr fun y => ?_
            simp only [positiveDriftDensity, if_pos hx]
          · refine lintegral_congr fun y => ?_
            simp only [positiveDriftDensity, if_neg hx, hc]
        rw [e]
        exact Measurable.ite measurableSet_Ioi hF.lintegral_prod_right' measurable_const
      have key : ∀ Q : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure Q → PositiveDrift v m Q →
          ∀ (A : Set (S → ℝ)) (B : Set ℝ), MeasurableSet A → MeasurableSet B →
          (Q.map fun X => (res X, X a)) (A ×ˢ B) =
            ∫⁻ x in A, κ (x ⟨s, hsS⟩) B ∂(Q.map res) := by
        intro Q _ hQ A B hA hB
        have hG := (hQ.2.2 s t ht).2.2.2.2
        set F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun X => ⟨fun u => X (min s u), by fun_prop⟩ with hFd
        have hrF : ∀ X, res (F X) = res X := fun X => by
          funext u
          exact congrArg X (min_eq_right (hle u u.2))
        have hFs : ∀ X, F X s = X s := fun X => congrArg X (min_self s)
        have h1 := hG (res ⁻¹' A) B (hrm hA) hB
        have e1 : {ω : C(ℝ≥0, ℝ) | F ω ∈ res ⁻¹' A ∧ ω (s + t) ∈ B} =
            (fun X => (res X, X a)) ⁻¹' (A ×ˢ B) := by
          ext X
          simp only [mem_setOf_eq, mem_preimage, mem_prod, hrF, hst]
        have e2 : F ⁻¹' (res ⁻¹' A) = res ⁻¹' A := by
          ext X
          simp only [mem_preimage, hrF]
        have hm2 : Measurable fun X : C(ℝ≥0, ℝ) => (res X, X a) :=
          hrm.prodMk (continuous_eval_const a).measurable
        rw [Measure.map_apply hm2 (hA.prod hB), ← e1]
        refine h1.trans ?_
        have hfm : Measurable fun x : S → ℝ => κ (x ⟨s, hsS⟩) B :=
          (hκm B hB).comp (measurable_pi_apply (⟨s, hsS⟩ : S))
        rw [e2, setLIntegral_map hA hfm hrm]
        refine lintegral_congr fun X => ?_
        change weight (volume.restrict (Ioi 0)) (positiveDriftDensity v m t (F X s)) B =
          κ (X s) B
        rw [hFs]
      have hjoint : (P.map fun X => (res X, X a)) = P'.map fun X => (res X, X a) := by
        have hm2 : Measurable fun X : C(ℝ≥0, ℝ) => (res X, X a) :=
          hrm.prodMk (continuous_eval_const a).measurable
        haveI : IsProbabilityMeasure (P.map fun X => (res X, X a)) :=
          (Measure.isProbabilityMeasure_map_iff hm2.aemeasurable).2 inferInstance
        haveI : IsProbabilityMeasure (P'.map fun X => (res X, X a)) :=
          (Measure.isProbabilityMeasure_map_iff hm2.aemeasurable).2 inferInstance
        refine Measure.ext_prod fun {A B} hA hB => ?_
        rw [key P h.1 h A B hA hB, key P' h'.1 h' A B hA hB, ih hT]
      set U : Finset ℝ≥0 := insert 0 (insert a T) with hU
      have hmem : ∀ u : U, (u : ℝ≥0) ≠ a → (u : ℝ≥0) ∈ S := by
        intro u hu
        have := u.2
        simp only [hU, Finset.mem_insert] at this
        rcases this with h1 | h1 | h1
        exacts [h1 ▸ h0S, absurd h1 hu, Finset.mem_insert_of_mem h1]
      set g : (S → ℝ) × ℝ → (U → ℝ) := fun p u =>
        if hu : (u : ℝ≥0) = a then p.2 else p.1 ⟨u, hmem u hu⟩ with hg
      have hgm : Measurable g := by
        refine measurable_pi_iff.2 fun u => ?_
        by_cases hu : (u : ℝ≥0) = a
        · simp only [hg, dif_pos hu]
          exact measurable_snd
        · simp only [hg, dif_neg hu]
          exact (measurable_pi_apply _).comp measurable_fst
      have hcomp : (fun X (u : U) => X u) = g ∘ fun X : C(ℝ≥0, ℝ) => (res X, X a) := by
        funext X u
        by_cases hu : (u : ℝ≥0) = a
        · simp only [Function.comp_apply, hg, dif_pos hu]
          exact congrArg X hu
        · simp only [Function.comp_apply, hg, dif_neg hu, hres]
      have hm2 : Measurable fun X : C(ℝ≥0, ℝ) => (res X, X a) :=
        hrm.prodMk (continuous_eval_const a).measurable
      rw [hcomp, ← Measure.map_map hgm hm2, ← Measure.map_map hgm hm2, hjoint]
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  set e : C(ℝ≥0, ℝ) → (ℕ → ℝ) := fun X n => X (d n) with he
  have hem : Measurable e := measurable_pi_iff.2 fun n => (continuous_eval_const (d n)).measurable
  have hei : Function.Injective e := by
    intro X Y hXY
    have := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer X.continuous Y.continuous
      (funext fun n => congrFun hXY n)
    exact ContinuousMap.coe_injective this
  have key : P.map e = P'.map e := by
    have hlim : ∀ I : Finset ℕ, (P'.map e).map I.restrict = (P.map e).map I.restrict := by
      intro I
      have hr : Measurable (I.restrict : (ℕ → ℝ) → (I → ℝ)) := Finset.measurable_restrict I
      set T : Finset ℝ≥0 := (I.image d).erase 0 with hT
      have hmem : ∀ n : I, d n ∈ insert 0 T := fun n => by
        by_cases h0 : d n = 0
        · rw [h0]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h0, Finset.mem_image_of_mem d n.2⟩)
      set g : (↥(insert 0 T) → ℝ) → (I → ℝ) := fun x n => x ⟨d n, hmem n⟩ with hg
      have hgm : Measurable g := measurable_pi_iff.2 fun n => measurable_pi_apply _
      have hcomp : (I.restrict : (ℕ → ℝ) → (I → ℝ)) ∘ e = g ∘ fun X (t : ↥(insert 0 T)) => X t :=
        rfl
      rw [Measure.map_map hr hem, Measure.map_map hr hem, hcomp,
        ← Measure.map_map hgm (hev _), ← Measure.map_map hgm (hev _),
        hfd T fun t ht => pos_iff_ne_zero.2 (Finset.mem_erase.1 ht).1]
    exact IsProjectiveLimit.unique (P := fun I => (P.map e).map I.restrict)
      (fun I => rfl) hlim
  have hee : MeasurableEmbedding e := hem.measurableEmbedding hei
  refine Measure.ext fun s hs => ?_
  have := congrArg (fun μ : Measure (ℕ → ℝ) => μ (e '' s)) key
  simpa only [hee.map_apply, hei.preimage_image] using this

/-- Two disk height laws with the same parameters are equal. -/
theorem diskHeightLaw_unique {γ W : ℝ} {N N' : Measure (Fld quantumStrip)}
    (h : diskHeightLaw γ W N) (h' : diskHeightLaw γ W N') : N = N' := by
  obtain ⟨X, G, hX, hG, rfl⟩ := h
  obtain ⟨X', G', hX', hG', rfl⟩ := h'
  rw [drift_unique hX hX', lateral_unique hG hG']

end IGBlueprint.Lib.N76_4
