import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N62_8FinSt
import IGBlueprint.Lib.N62_8FinRigEnd
import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N43_3FinWord

/-!
# Node 62.6: the assembly

`rule_right`: `WestStep`, `EastStep` and 62.4 give the rule of 62.6 for the right side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Goes CoreSet Carrier)

attribute [-instance] curveTopology

variable {k : ℝ}

/-- The path of a held stage is simple, starts at `0`, and stays in the closed half-plane. -/
theorem held_goes (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → HeldStage}
    (hy : heldLaw k P Y) : ∀ᵐ x ∂P, Goes (Y x).w (Y x).X.path := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨S, hS, hG⟩ := N62_8Fin.exists_path_carrier (k := k) ⟨hk.1, hk.2.le⟩
  have hpm : Measurable fun p : Word × (Stage × HField) => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  set E : Set (Word × (Stage × HField)) :=
    {p | (p.1, p.2.1) ∈ CoreSet ∧ (p.1, (Curve.ofRaw (PathMeasurable.raw p.2.1), p.2.2)) ∈ S}
  have hE : MeasurableSet E := (hpm N62_8Fin.measurableSet_coreSet).inter
    ((measurable_fst.prodMk ((PathMeasurable.measurable_path'.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))) hS.1)
  have h1 : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E := fun w hw => by
    have h2 : ∀ᵐ p ∂coupled k w, (w, p.1) ∈ CoreSet :=
      ae_of_ae_map (f := Prod.fst) (p := fun a => (w, a) ∈ CoreSet) measurable_fst.aemeasurable
        ((N15_6.coupled_fst hk.1 hw.1).symm ▸ N62_8Fin.ae_coreSet hk hw)
    filter_upwards [h2, ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hw.1) (hS.2.2 w hw)] with p h2 h3
    refine ⟨h2, ?_⟩
    rwa [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N62_8Fin.core_facts h2).2.1.gen)] at h3
  have : Nonempty (Stage × HField) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h' : IsEmpty Ω := ⟨fun x => h.false ((Y x).X, (Y x).h)⟩
    have := measure_univ (μ := P)
    rw [Set.eq_empty_of_isEmpty (univ : Set Ω), measure_empty] at this
    exact zero_ne_one this
  have h3 : MeasurableSet {p : (Word × (ℕ → ℝ)) × (Stage × HField) | (p.1.1, p.2) ∈ E} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hE
  filter_upwards [N1_1.ae_of_conditional hy h3 fun b J hJ => hJ.2.ae_le (h1 b.1 hJ.1)] with x hx
  have h4 : (Y x).X.path = Curve.ofRaw (PathMeasurable.raw (Y x).X) :=
    PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N62_8Fin.core_facts hx.1).2.1.gen)
  rw [h4]
  exact hG _ hx.2

/-- The common end of an incoming stage and of the stage of one probe, seen in the half-plane. -/
theorem west_match {a : Arrival} {b r ρ v t₀ t₁ τ : ℝ} {q : ℕ → ℝ} {A D : HeldStage} {F E : EndChart} (hW : West a b q v D E ρ t₀ t₁ τ)
    (hF : F.sector r .left pole) (hD : D.X.path.Simple)
    (hc : commonTerminal (min r ρ) A D F E) :
    ∃ u ∈ Ioo (0 : ℝ) 1, (A.X.path.part u 1).trace ⊆ F.f '' EndChart.base r ∧
      ContinuousOn (a.place .right ∘ translate (-a.width) ∘ F.inv r) (A.X.path.run '' Icc u 1) ∧
      InjOn (a.place .right ∘ translate (-a.width) ∘ F.inv r) (A.X.path.run '' Icc u 1) ∧
      (a.place .right ∘ translate (-a.width) ∘ F.inv r) (A.X.path.run 1) = (probe a .right b v).run τ ∧
      ∃ m ∈ Ico u 1, ∀ s ∈ Icc m 1, (a.place .right ∘ translate (-a.width) ∘ F.inv r) (A.X.path.run s) ∈
        (probe a .right b v).run '' Icc t₁ τ := by
  obtain ⟨u, hu, w, hw, h1, h2, h3⟩ := hc
  obtain ⟨-, -, hFc, hFi, -⟩ := hF
  obtain ⟨-, -, hEc, hEi, -⟩ := hW.sector
  have hr := min_le_left r ρ
  have hρ := min_le_right r ρ
  have e1 : (A.X.path.part u 1).trace = A.X.path.run '' Icc u 1 := N15_1.trace_part _ hu.1.le hu.2.le le_rfl
  have e2 : (D.X.path.part w 1).trace = D.X.path.run '' Icc w 1 := N15_1.trace_part _ hw.1.le hw.2.le le_rfl
  have hinv : ∀ {F : EndChart} {r r' : ℝ}, InjOn F.f (EndChart.base r) → r' ≤ r →
      EqOn (F.inv r') (F.inv r) (F.f '' EndChart.base r') := by
    rintro F r r' hi hr' _ ⟨p, hp, rfl⟩
    rw [inv_of (hi.mono (base_mono hr')) hp, inv_of hi (base_mono hr' hp)]
  have hmaps : ∀ {F : EndChart} {r r' : ℝ}, InjOn F.f (EndChart.base r) → r' ≤ r →
      MapsTo (F.inv r) (F.f '' EndChart.base r') (EndChart.base r') := by
    rintro F r r' hi hr' _ ⟨p, hp, rfl⟩
    rwa [inv_of hi (base_mono hr' hp)]
  have hinvi : ∀ {F : EndChart} {r r' : ℝ}, InjOn F.f (EndChart.base r) → r' ≤ r →
      InjOn (F.inv r) (F.f '' EndChart.base r') := by
    rintro F r r' hi hr' _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ he
    rw [inv_of hi (base_mono hr' hp), inv_of hi (base_mono hr' hp')] at he
    rw [he]
  have hAc : ContinuousOn (a.place .right ∘ translate (-a.width) ∘ F.inv r) (F.f '' EndChart.base (min r ρ)) :=
    hW.cont.comp ((cont_inv hFc hFi).mono (image_mono (base_mono hr))) ((hmaps hFi hr).mono_right (base_mono hρ))
  have hAi : InjOn (a.place .right ∘ translate (-a.width) ∘ F.inv r) (F.f '' EndChart.base (min r ρ)) :=
    hW.inj.comp (hinvi hFi hr) ((hmaps hFi hr).mono_right (base_mono hρ))
  have hDc : ContinuousOn (fromWest a E ρ) (E.f '' EndChart.base (min r ρ)) :=
    hW.cont.comp ((cont_inv hEc hEi).mono (image_mono (base_mono hρ))) ((hmaps hEi hρ).mono_right (base_mono hρ))
  have hDi : InjOn (fromWest a E ρ) (E.f '' EndChart.base (min r ρ)) :=
    hW.inj.comp (hinvi hEi hρ) ((hmaps hEi hρ).mono_right (base_mono hρ))
  have hcF := cont_inv (hFc.mono (base_mono hr)) (hFi.mono (base_mono hr))
  have hcE := cont_inv (hEc.mono (base_mono hρ)) (hEi.mono (base_mono hρ))
  have hkF : IsCompact (F.f '' EndChart.base (min r ρ)) := (base_compact _).image_of_continuousOn (hFc.mono (base_mono hr))
  have hkE : IsCompact (E.f '' EndChart.base (min r ρ)) := (base_compact _).image_of_continuousOn (hEc.mono (base_mono hρ))
  have hmap : ∀ {F : EndChart}, InjOn F.f (EndChart.base (min r ρ)) →
      MapsTo (F.inv (min r ρ)) (F.f '' EndChart.base (min r ρ)) (EndChart.base (min r ρ)) := by
    rintro F hi _ ⟨p, hp, rfl⟩
    rwa [inv_of hi hp]
  have he : (A.X.path.part u 1).map (a.place .right ∘ translate (-a.width) ∘ F.inv r) = (D.X.path.part w 1).map (fromWest a E ρ) := by
    have h4 := congrArg (Curve.map · (a.place .right ∘ translate (-a.width))) h3
    rw [N17_2Chart.map_map hkF (base_compact _) h1.1 hcF (hmap (hFi.mono (base_mono hr))) (hW.cont.mono (base_mono hρ)),
      N17_2Chart.map_map hkE (base_compact _) h2.1 hcE (hmap (hEi.mono (base_mono hρ))) (hW.cont.mono (base_mono hρ))] at h4
    rw [N17_2Chart.map_congr h1.1 (g := (a.place .right ∘ translate (-a.width)) ∘ F.inv (min r ρ)) fun p hp => ?_, h4]
    · refine N17_2Chart.map_congr h2.1 fun p hp => ?_
      show _ = _
      simp only [fromWest, Function.comp_apply, hinv hEi hρ hp]
    · simp only [Function.comp_apply, hinv hFi hr hp]
  have sA : A.X.path.run '' Icc u 1 ⊆ F.f '' EndChart.base (min r ρ) := e1 ▸ h1.1
  have sD : D.X.path.run '' Icc w 1 ⊆ E.f '' EndChart.base (min r ρ) := e2 ▸ h2.1
  obtain ⟨h5, m, hm, h6⟩ := late_match hu hw hW.h₀.2 (hAc.mono sA) (hDc.mono sD) (hDi.mono sD) hD he
  have e3 : (D.X.path.part t₀ 1).trace = D.X.path.run '' Icc t₀ 1 := N15_1.trace_part _ hW.h₀.1.le hW.h₀.2.le le_rfl
  have hDc' : ContinuousOn (fromWest a E ρ) (D.X.path.part t₀ 1).trace :=
    (hW.cont.comp (cont_inv hEc hEi) (by rintro _ ⟨p, hp, rfl⟩; rwa [inv_of hEi hp])).mono hW.sub
  have h7 : fromWest a E ρ '' (D.X.path.run '' Icc t₀ 1) = (probe a .right b v).run '' Icc t₁ τ := by
    rw [← e3, ← trace_map' hDc', hW.arc, N15_1.trace_part _ hW.h₁.le hW.h₂.le hW.h₃.le]
  have h8 : fromWest a E ρ (D.X.path.run 1) = (probe a .right b v).run τ := by
    have h := congrArg Curve.finish hW.arc
    rwa [finish_map' hDc', N1_1J.part_finish, N1_1J.part_finish] at h
  exact ⟨u, hu, h1.1.trans (image_mono (base_mono hr)), hAc.mono sA, hAi.mono sA, h5.trans h8, m, hm, fun s hs => h7 ▸ h6 s hs⟩

/-- The weight of the probes on the genuine side is below the threshold. -/
theorem low_lt {a : Arrival} {b : ℝ} (hk : flowing a.k) (ha : a.jumpLaw) (hb : 0 < b) : low a b < avoid a.k := by
  have hl := N9_5Fin.lam_pos hk.1
  have h1 := (ha.2.2.1 .right).2
  have h2 := ha.2.2.2.2 .right
  have hP : period a.k = (4 - a.k) * lam a.k := N43_3Fin.period_dual a.k hk.1
  have h3 : a.jump .right / lam a.k < 2 - (4 - a.k) / 2 := by
    rw [div_lt_iff₀ hl]
    have : a.jump .right < 2 * lam a.k - period a.k / 2 := h1
    rw [hP] at this; linarith
  have h4 : 0 < b / lam a.k := div_pos hb hl
  unfold low avoid
  rw [h2]; linarith

/-- **The rule for the right side.** -/
theorem rule_right (hk : flowing k) (h4 : Open62_4) (hW : WestStep k) (hE : EastStep k) :
    RuleOn N43_3Fin.flip k {Side.right} := by
  intro Ω _ P d z θ b h A B Q s hs a hP hd hz hh hA hB hQ
  obtain rfl : s = .right := hs
  by_cases hb : 0 < b
  swap
  · exact Eventually.of_forall fun x r F' G' hf => absurd hf.2.2.1 hb
  obtain ⟨D, hD, hwest⟩ := hW P d z θ b h Q hP hd hz hh hb hQ
  have h62 := ae_all_iff.2 fun v : ℚ => h4 P k A (D v) hk hP hA (hD v)
  have hDs := ae_all_iff.2 fun v : ℚ => held_goes hk (hD v)
  filter_upwards [hwest, hE P d z θ b h B hP hd hz hh hb hB, h62, hDs, held_goes hk hA, held_goes hk hB]
    with x hw he h62 hDs hAs hBs r F' G' hf
  obtain ⟨f1, f2, -, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := hf
  have hsg : (Side.right).sign = 1 := rfl
  simp only [hsg, one_mul] at f11 f12
  have hav : ∀ v : ℚ, ∀ {E ρ t₀ t₁ τ}, West (a x) b (Q x) v (D v x) E ρ t₀ t₁ τ → commonTerminal (min r ρ) (A x) (D v x) F' E := by
    intro v E ρ t₀ t₁ τ hV
    have hρ : 0 < ρ := hV.sector.1
    have h0 : 0 < min r ρ := lt_min f9.1 hρ
    have hbl : 0 < b/lam k := div_pos hb (N9_5Fin.lam_pos hk.1)
    refine h62 v .right (low (a x) b) (b/lam k-2) ⟨f4, low_lt (a := a x) hk f2 hb⟩ (by linarith) f5 hV.weights f6 hV.life (min r ρ) F' E
      ⟨sector_mono f9 h0 (min_le_left _ _), sector_mono hV.sector h0 (min_le_right _ _), ?_, ?_⟩
    · have e1 := pull_mono f9 (min_le_left r ρ) k (A x).h
      have e2 := pull_mono hV.sector (min_le_right r ρ) k (D v x).h
      have e3 : F'.pull k r (A x).h = moveField (hCap r) ((-(a x).width : ℝ) : ℂ) 0 (slitF (a x) b) := f11
      have e4 : E.pull k ρ (D v x).h = moveField (hCap ρ) ((-(a x).width : ℝ) : ℂ) 0 (slitF (a x) b) := by
        rw [Complex.ofReal_neg]; exact hV.field
      rw [e1, e2, e3, e4, ← move_mono (min_le_left r ρ), ← move_mono (min_le_right r ρ)]
    · intro y hy
      have h1 := f13 ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
      refine closure_mono ?_ (isOpen_Ioo.inter_closure ⟨hy, h1⟩)
      rintro y' ⟨h2, h3, h4⟩
      refine ⟨⟨h2, h3.2⟩, h2, ?_⟩
      exact (hV.probes y' ⟨h2.1, h2.2.trans_le (min_le_right _ _)⟩ h4).2
  obtain ⟨v₀, -, E₀, ρ₀, t₀₀, t₁₀, τ₀, hV₀⟩ := hw f1 f2 f4 1 one_pos
  obtain ⟨u, hu, a1, a2, a3, a4, -⟩ := west_match hV₀ f9 (hDs v₀).simple (hav v₀ hV₀)
  have hBE := he f1 f2 f4 f7 f8 r G' f10 f12
  obtain ⟨τ₁, -, u', hu', b1, b2, b3, b4⟩ := hBE v₀ _ _ _ _ _ _ _ hV₀
  have eA : ((A x).X.path.part u 1).trace = (A x).X.path.run '' Icc u 1 := N15_1.trace_part _ hu.1.le hu.2.le le_rfl
  have eB : ((B x).X.path.part 0 u').trace = (B x).X.path.run '' Icc 0 u' := N15_1.trace_part _ le_rfl hu'.1.le hu'.2.le
  have sA : ((A x).X.path.part u 1).Simple := N62_4Cor.part_simple hu.1.le hu.2 le_rfl (hAs.simple.mono (Icc_subset_Icc_left hu.1.le))
  have sB : ((B x).X.path.part 0 u').Simple := N62_4Cor.part_simple le_rfl hu'.1 hu'.2.le (hBs.simple.mono (Icc_subset_Icc_right hu'.2.le))
  refine ⟨u, hu, u', hu', ⟨a1, u, ⟨hu.1.le, hu.2.le⟩, 1, ⟨hu.2.le, le_rfl⟩, rfl⟩, ⟨b1, 0, ⟨le_rfl, zero_le_one⟩, u', ⟨hu'.1.le, hu'.2.le⟩, rfl⟩, fun ε hε => ?_⟩
  obtain ⟨v, hv, E, ρ, t₀, t₁, τ, hV⟩ := hw f1 f2 f4 ε hε
  obtain ⟨w, hw', c1, c2, c3, c4, m, hm, c5⟩ := west_match hV f9 (hDs v).simple (hav v hV)
  obtain ⟨τ', hτ', w', hw'', d1, d2, d3, d4⟩ := hBE v _ _ _ _ _ _ _ hV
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

/-- **The assembly of 62.6.** -/
theorem assembly (h4 : Open62_4) (hW : ∀ k ∈ Ioo (2 : ℝ) 4, WestStep k) (hE : ∀ k ∈ Ioo (2 : ℝ) 4, EastStep k) (hM : MirrorStep)
    (hC : CopiesStep) : Goal62_6 := by
  intro K hK
  have hk : dual K ∈ Ioo (2 : ℝ) 4 := by
    have h0 : 0 < K := by linarith [hK.1]
    refine ⟨?_, ?_⟩ <;> unfold dual
    · rw [lt_div_iff₀ h0]; linarith [hK.2]
    · rw [div_lt_iff₀ h0]; linarith [hK.1]
  have h1 : RuleOn N43_3Fin.flip (dual K) {Side.right} := rule_right ⟨by linarith [hk.1], hk.2⟩ h4 (hW _ hk) (hE _ hk)
  have h2 : RuleOn N43_3Fin.flip (dual K) {Side.left} := hM _ hk @h1
  have h3 : continuationRule N43_3Fin.flip (dual K) := by
    refine @rule_of_sides N43_3Fin.flip (dual K) ?_
    intro Ω _ P d z θ b h A B Q s _
    cases s with
    | left => exact h2 P d z θ b h A B Q _ rfl
    | right => exact h1 P d z θ b h A B Q _ rfl
  exact ⟨@h3, hC K hK @h3⟩

end IGBlueprint.Lib.N62_6Fin
