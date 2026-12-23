import IGBlueprint.Lib.N62_6FinAsm
import IGBlueprint.Lib.N62_6FinDefsC
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N13_2FinOv

/-!
# Node 62.6: the assembly, final form

`rule_rightX`: `WestStepX`, `EastStepX` and 62.4 give the rule of 62.6 for the right side. `assemblyX`: with `MirrorStep` and `CopiesStep` they give 62.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Goes)

attribute [-instance] curveTopology

variable {k : ℝ}

/-- Held stages on an extension of the probability space. -/
theorem held_pull {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {T : Ω → Ω'} (hT : AEMeasurable T P) (e : P.map T = P')
    {D : Ω' → HeldStage} (h : heldLaw k P' D) : heldLaw k P fun x => D (T x) := by
  subst e
  obtain ⟨J, h1, h2⟩ := h
  refine ⟨J, N73_1Fin.given_pull hT h1, ?_⟩
  rwa [AEMeasurable.map_map_of_aemeasurable h1.1 hT] at h2

/-- The extension over a random field. -/
theorem comap_law {Ω S T : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → S} (hh : Measurable h) {μ : Measure S}
    (e : P.map h = μ) (K : Kernel S T) [IsMarkovKernel K] : (P ⊗ₘ K.comap h hh).map (fun q => (h q.1, q.2)) = μ ⊗ₘ K := by
  subst e
  have : IsProbabilityMeasure (P.map h) := N13_2Fin.prob_map hh.aemeasurable
  have hm : Measurable fun q : Ω × T => (h q.1, q.2) := (hh.comp measurable_fst).prodMk measurable_snd
  ext A hA
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hh]
  rfl

/-- **The rule for the right side.** -/
theorem rule_rightX (hk : flowing k) (h4 : Open62_4) (hW : WestStepX k) (hE : EastStepX k) :
    RuleOn N43_3Fin.flip k {Side.right} := by
  intro Ω _ P d z θ b h A B Q s hs a hP hd hz hh hA hB hQ
  obtain rfl : s = .right := hs
  by_cases hb : 0 < b
  swap
  · exact Eventually.of_forall fun x r F' G' hf => absurd hf.2.2.1 hb
  obtain ⟨-, f, hf, hfQ⟩ := hQ
  obtain ⟨I, hI, K, D, hK, hD, hwest⟩ := hW d z θ b f hd hz hb hf
  set h' : Ω → HField := hh.1.mk h with hh'
  have hhm : Measurable h' := hh.1.measurable_mk
  have hhe : h =ᵐ[P] h' := hh.1.ae_eq_mk
  have hhl : P.map h' = d.law := by rw [← hh.2]; exact (Measure.map_congr hhe).symm
  let κ : I → Kernel Ω HField := fun i => (K i).comap h' hhm
  have hκ : ∀ i, IsMarkovKernel (κ i) := fun i => inferInstance
  have hPi : ∀ i, IsProbabilityMeasure (P ⊗ₘ κ i) := fun i => inferInstance
  have hDi : ∀ i (v : ℚ), heldLaw k (P ⊗ₘ κ i) fun q : Ω × HField => D i v (h' q.1, q.2) := fun i v =>
    held_pull (T := fun q : Ω × HField => (h' q.1, q.2)) ((hhm.comp measurable_fst).prodMk measurable_snd).aemeasurable (comap_law hhm hhl (K i)) (hD i v)
  have hAi : ∀ i, heldLaw k (P ⊗ₘ κ i) fun q : Ω × HField => A q.1 := fun i =>
    held_pull (T := Prod.fst) measurable_fst.aemeasurable (Measure.fst_compProd P (κ i)) hA
  have h62 := ae_all_iff.2 fun i : I => Measure.ae_ae_of_ae_compProd (ae_all_iff.2 fun v : ℚ => h4 (P ⊗ₘ κ i) k _ _ hk (hPi i) (hAi i) (hDi i v))
  have hDs := ae_all_iff.2 fun i : I => Measure.ae_ae_of_ae_compProd (ae_all_iff.2 fun v : ℚ => held_goes hk (hDi i v))
  filter_upwards [ae_of_ae_map hhm.aemeasurable (hhl ▸ hwest), hE P d z θ b h B hP hd hz hh hb hB, h62, hDs, held_goes hk hA, held_goes hk hB, hhe, hfQ]
    with x hw he h62 hDs hAs hBs hhx hqx r F' G' hf
  obtain ⟨f1, f2, -, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := hf
  have hsg : (Side.right).sign = 1 := rfl
  simp only [hsg, one_mul] at f11 f12
  have eA : (⟨k,θ,d,z,h' x⟩ : Arrival) = a x := by show _ = (⟨k,θ,d,z,h x⟩ : Arrival); rw [hhx]
  have hqx' : f (a x).record = Q x := hqx
  rw [eA] at hw
  obtain ⟨i, hw⟩ := hw f1 f2 f4
  have : IsProbabilityMeasure (K i (h' x)) := (hK i).isProbabilityMeasure _
  obtain ⟨g, hw, h62, hDs⟩ := (hw.and ((h62 i).and (hDs i))).exists
  rw [hqx'] at hw
  have hav : ∀ v : ℚ, ∀ {E ρ t₀ t₁ τ}, West (a x) b (Q x) v (D i v (h' x, g)) E ρ t₀ t₁ τ → commonTerminal (min r ρ) (A x) (D i v (h' x, g)) F' E := by
    intro v E ρ t₀ t₁ τ hV
    have hρ : 0 < ρ := hV.sector.1
    have h0 : 0 < min r ρ := lt_min f9.1 hρ
    have hbl : 0 < b/lam k := div_pos hb (N9_5Fin.lam_pos hk.1)
    refine h62 v .right (low (a x) b) (b/lam k-2) ⟨f4, low_lt (a := a x) hk f2 hb⟩ (by linarith) f5 hV.weights f6 hV.life (min r ρ) F' E
      ⟨sector_mono f9 h0 (min_le_left _ _), sector_mono hV.sector h0 (min_le_right _ _), ?_, ?_⟩
    · have e1 := pull_mono f9 (min_le_left r ρ) k (A x).h
      have e2 := pull_mono hV.sector (min_le_right r ρ) k (D i v (h' x, g)).h
      have e3 : F'.pull k r (A x).h = moveField (hCap r) ((-(a x).width : ℝ) : ℂ) 0 (slitF (a x) b) := f11
      have e4 : E.pull k ρ (D i v (h' x, g)).h = moveField (hCap ρ) ((-(a x).width : ℝ) : ℂ) 0 (slitF (a x) b) := by
        rw [Complex.ofReal_neg]; exact hV.field
      rw [e1, e2, e3, e4, ← move_mono (min_le_left r ρ), ← move_mono (min_le_right r ρ)]
    · intro y hy
      have h1 := f13 ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
      refine closure_mono ?_ (isOpen_Ioo.inter_closure ⟨hy, h1⟩)
      rintro y' ⟨h2, h3, h4⟩
      refine ⟨⟨h2, h3.2⟩, h2, ?_⟩
      exact (hV.probes y' ⟨h2.1, h2.2.trans_le (min_le_right _ _)⟩ h4).2
  obtain ⟨v₀, -, E₀, ρ₀, t₀₀, t₁₀, τ₀, hV₀, hp₀⟩ := hw 1 one_pos
  obtain ⟨u, hu, a1, a2, a3, a4, -⟩ := west_match hV₀ f9 (hDs v₀).simple (hav v₀ hV₀)
  have hBE := he f1 f2 f4 f7 f8 r G' f10 f12
  obtain ⟨τ₁, -, u', hu', b1, b2, b3, b4⟩ := hBE v₀ _ hp₀
  have eA : ((A x).X.path.part u 1).trace = (A x).X.path.run '' Icc u 1 := N15_1.trace_part _ hu.1.le hu.2.le le_rfl
  have eB : ((B x).X.path.part 0 u').trace = (B x).X.path.run '' Icc 0 u' := N15_1.trace_part _ le_rfl hu'.1.le hu'.2.le
  have sA : ((A x).X.path.part u 1).Simple := N62_4Cor.part_simple hu.1.le hu.2 le_rfl (hAs.simple.mono (Icc_subset_Icc_left hu.1.le))
  have sB : ((B x).X.path.part 0 u').Simple := N62_4Cor.part_simple le_rfl hu'.1 hu'.2.le (hBs.simple.mono (Icc_subset_Icc_right hu'.2.le))
  refine ⟨u, hu, u', hu', ⟨a1, u, ⟨hu.1.le, hu.2.le⟩, 1, ⟨hu.2.le, le_rfl⟩, rfl⟩, ⟨b1, 0, ⟨le_rfl, zero_le_one⟩, u', ⟨hu'.1.le, hu'.2.le⟩, rfl⟩, fun ε hε => ?_⟩
  obtain ⟨v, hv, E, ρ, t₀, t₁, τ, hV, hp⟩ := hw ε hε
  obtain ⟨w, hw', c1, c2, c3, c4, m, hm, c5⟩ := west_match hV f9 (hDs v).simple (hav v hV)
  obtain ⟨τ', hτ', w', hw'', d1, d2, d3, d4⟩ := hBE v _ hp
  refine ⟨v, ⟨by rw [hsg]; linarith [hV.lt], by rw [hsg]; linarith⟩, hV.off, ?_⟩
  have eB' : ((B x).X.path.part 0 w').trace = (B x).X.path.run '' Icc 0 w' := N15_1.trace_part _ le_rfl hw''.1.le hw''.2.le
  refine joint_glue (t := t₁) (τ := τ) (t' := τ') hV.simple (N7_4Fin.simple_map' sA (eA ▸ a2) (eA ▸ a3)) (N7_4Fin.simple_map' sB b2 b3) hV.h₁.le hτ'.2.le hV.h₂ hτ'.1 ?_ ?_ ?_ ?_
  · rw [finish_map' (eA ▸ a2), N1_1J.part_finish]; exact c4
  · have h := congrArg Curve.start d4
    rw [start_map' d2, N1_1J.part_start, N1_1J.part_start] at h
    rw [start_map' b2, N1_1J.part_start]; exact h
  · obtain ⟨s, hs, h1⟩ := late_image hAs.simple hu.1.le a2 a3 (m := max m u) ⟨le_max_right _ _, max_lt hm.2 hu.2⟩
    refine ⟨s, hs, fun t ht => ?_⟩
    obtain ⟨_, ⟨t', ht', rfl⟩, h2⟩ := h1 t ht
    exact h2 ▸ c5 t' ⟨(le_max_left _ _).trans ht'.1, ht'.2⟩
  · obtain ⟨s, hs, h1⟩ := early_image hBs.simple hu'.2.le (eB ▸ b2) (eB ▸ b3) (m := min w' u') ⟨lt_min hw''.1 hu'.1, min_le_right _ _⟩
    refine ⟨s, hs, fun t ht => ?_⟩
    obtain ⟨_, ⟨t', ht', rfl⟩, h2⟩ := h1 t ht
    have h3 : ((a x).place .right ∘ G'.inv r) '' ((B x).X.path.part 0 w').trace = (probe (a x) .right b v).run '' Icc τ τ' := by
      rw [← trace_map' d2, d4, N15_1.trace_part _ (hV.h₁.trans hV.h₂).le hτ'.1.le hτ'.2.le]
    rw [← h3, eB']
    exact h2 ▸ ⟨_, ⟨t', ⟨ht'.1, ht'.2.trans (min_le_left _ _)⟩, rfl⟩, rfl⟩

/-- **The assembly of 62.6, final form.** -/
theorem assemblyX (h4 : Open62_4) (hW : ∀ k ∈ Ioo (2 : ℝ) 4, WestStepX k) (hE : ∀ k ∈ Ioo (2 : ℝ) 4, EastStepX k) (hM : MirrorStep)
    (hC : CopiesStep) : Goal62_6 := by
  intro K hK
  have hk : dual K ∈ Ioo (2 : ℝ) 4 := by
    have h0 : 0 < K := by linarith [hK.1]
    refine ⟨?_, ?_⟩ <;> unfold dual
    · rw [lt_div_iff₀ h0]; linarith [hK.2]
    · rw [div_lt_iff₀ h0]; linarith [hK.1]
  have h1 : RuleOn N43_3Fin.flip (dual K) {Side.right} := rule_rightX ⟨by linarith [hk.1], hk.2⟩ h4 (hW _ hk) (hE _ hk)
  have h2 : RuleOn N43_3Fin.flip (dual K) {Side.left} := hM _ hk @h1
  have h3 : continuationRule N43_3Fin.flip (dual K) := by
    refine @rule_of_sides N43_3Fin.flip (dual K) ?_
    intro Ω _ P d z θ b h A B Q s _
    cases s with
    | left => exact h2 P d z θ b h A B Q _ rfl
    | right => exact h1 P d z θ b h A B Q _ rfl
  exact ⟨@h3, hC K hK @h3⟩

end IGBlueprint.Lib.N62_6Fin
