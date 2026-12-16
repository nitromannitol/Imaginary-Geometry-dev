import IGBlueprint.Lib.N17_2Close

/-!
# Node 17.2: the chamber step

`chamber_step` passes from couplings at level `m` in every marked chamber inside `half` to
level `m + 1`. A small chamber is handled by the product coupling (`small_case`). Otherwise a far
cut point is chosen (`N17_2Far.exists_far_cut`), the observations of the two cuts are coupled
(`N17_2Layout.obs_couple`), and the coupling is glued back to the curves on full-measure sets
of well-behaved curves (`N17_2Root.coupledOn_glue`), where the deterministic step `glue_obs`
applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_2Big

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CoupledOn IGBlueprint.Lib.N17_2Mix
  IGBlueprint.Lib.N17_2Layout IGBlueprint.Lib.N17_2Cut

attribute [local instance] sphMetric sph_secondCountable

/-! ### Bits -/

/-- The curve encoding the bit `b₀`. -/
def bit0c : Curve := Curve.const (pt 0)

/-- The curve encoding the bit `b₁`. -/
def bit1c : Curve := Curve.const pole

theorem start_const (z : Sph) : (Curve.const z).start = z :=
  N4_3Rep.start_ofFun (f := fun _ => z) continuousOn_const

theorem bits_ne : bit0c ≠ bit1c := by
  intro h
  have e := congrArg Curve.start h
  rw [bit0c, bit1c, start_const, start_const] at e
  exact OnePoint.coe_ne_infty (0 : ℂ) e

theorem enc_inj {a b : Bool} (h : enc bit0c bit1c a = enc bit0c bit1c b) : a = b := by
  cases a <;> cases b
  · rfl
  · simp [enc] at h
    exact (bits_ne h).elim
  · simp [enc] at h
    exact (bits_ne h.symm).elim
  · rfl

/-! ### Full-measure sets -/

theorem exists_good {μ : Measure Curve} {p : Curve → Prop} (h : ∀ᵐ c ∂μ, p c) :
    ∃ G : Set Curve, MeasurableSet G ∧ μ Gᶜ = 0 ∧ ∀ c ∈ G, p c := by
  refine ⟨(toMeasurable μ {c | ¬p c})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 h
  · intro c hc
    by_contra hn
    exact hc (subset_toMeasurable _ _ hn)

/-! ### The deterministic step -/

theorem glue_obs {Λ : Type} {act : Λ → ℕ → Bool} {dsk : Λ → ℕ → Chamber}
    {ear : Λ → ℕ → ℕ → Bool} {C : Chamber} (hC : C.marked) {ε : ℝ} {m : ℕ} {z : Sph}
    (hz0 : ε / 32 ≤ sdist (C.chart z) C.enter) (hz1 : ε / 32 ≤ sdist (C.chart z) C.leave)
    {c c' : Curve} (hc : halfChord c) (hzc : z ∈ c.trace) (hc' : c'.trace ⊆ closure half)
    {L L' : Λ} {u v u' v' : ℕ → ℝ} {t' : ℝ}
    (hR : Realized act dsk ear L (sSup (c.times z)) c u v)
    (hR' : Realized act dsk ear L' t' c' u' v')
    (hobs : (pad C.chart bit0c bit1c (act L) (ear L) (fun i => c.part (u i) (v i)),
      pad C.chart bit0c bit1c (act L') (ear L') (fun i => c'.part (u' i) (v' i))) ∈
        piRel (Rel ε m)) :
    (mapK C.chart c, mapK C.chart c') ∈ N17_2Raw.E32 ε (m + 1) := by
  have hCc : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hC
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨h0, h1, htr⟩ := hc
  have hbit : ∀ k : ℕ ⊕ (ℕ × ℕ),
      pad C.chart bit0c bit1c (act L) (ear L) (fun i => c.part (u i) (v i)) (.inr k) =
        pad C.chart bit0c bit1c (act L') (ear L') (fun i => c'.part (u' i) (v' i)) (.inr k) :=
    fun k => hobs (.inr k)
  have hact : ∀ i, act L' i = act L i := fun i =>
    (enc_inj (a := act L i) (b := act L' i) (hbit (.inl i))).symm
  have hear : ∀ i j, ear L' i j = ear L i j := fun i j =>
    (enc_inj (a := ear L i j) (b := ear L' i j) (hbit (.inr (i, j)))).symm
  have hset : {i | act L' i = true} = {i | act L i = true} := by
    ext i
    rw [mem_setOf_eq, mem_setOf_eq, hact i]
  have hD : N17_2Glue.Data {i | act L i = true} u v :=
    ⟨fun i hi => ⟨(hR.2.1 i hi).1, (hR.2.1 i hi).2.1, (hR.2.1 i hi).2.2.1⟩,
      fun i hi j hj hij => (hR.2.2.1 i hi j hj hij).1, hR.2.2.2⟩
  have hD'0 : N17_2Glue.Data {i | act L' i = true} u' v' :=
    ⟨fun i hi => ⟨(hR'.2.1 i hi).1, (hR'.2.1 i hi).2.1, (hR'.2.1 i hi).2.2.1⟩,
      fun i hi j hj hij => (hR'.2.2.1 i hi j hj hij).1, hR'.2.2.2⟩
  have hD' : N17_2Glue.Data {i | act L i = true} u' v' := by
    rw [← hset]
    exact hD'0
  have he : ∀ i ∈ {i | act L i = true}, ∀ j ∈ {i | act L i = true}, i ≠ j →
      (ear L i j = true ↔ v i ≤ u j) := fun i hi j hj hij => (hR.2.2.1 i hi j hj hij).2
  have he' : ∀ i ∈ {i | act L i = true}, ∀ j ∈ {i | act L i = true}, i ≠ j →
      (ear L i j = true ↔ v' i ≤ u' j) := by
    intro i hi j hj hij
    rw [← hear i j]
    exact (hR'.2.2.1 i ((hact i).trans hi) j ((hact j).trans hj) hij).2
  obtain ⟨⟨ht0, ht1⟩, hrun⟩ := N17_2Step.sSup_times_spec hzc
  have hside : ∀ i ∈ {i | act L i = true}, v i ≤ sSup (c.times z) ∨ sSup (c.times z) ≤ u i :=
    fun i hi => (hR.2.1 i hi).2.2.2.1
  have h0' : c.run 0 = pt 0 := h0
  have h1' : c.run 1 = pole := h1
  have hfar0 : ε / 32 ≤ sdist (C.chart (c.run 0)) (C.chart (c.run (sSup (c.times z)))) := by
    rw [h0', hrun, hCc.1.2.1, CurveBorel.sdist_comm]
    exact hz0
  have hfar1 : ε / 32 ≤ sdist (C.chart (c.run (sSup (c.times z)))) (C.chart (c.run 1)) := by
    rw [h1', hrun, hCc.1.2.2]
    exact hz1
  have hp : ∀ i ∈ {i | act L i = true},
      ((c.part (u i) (v i)).map C.chart, (c'.part (u' i) (v' i)).map C.chart) ∈
        N17_2Raw.E32 ε m := by
    intro i hi
    have hi' : act L' i = true := (hact i).trans hi
    have hpi : (pad C.chart bit0c bit1c (act L) (ear L) (fun i => c.part (u i) (v i)) (.inl i),
        pad C.chart bit0c bit1c (act L') (ear L') (fun i => c'.part (u' i) (v' i)) (.inl i)) ∈
          N17_2Raw.E32 ε m := hobs (.inl i)
    have e1 : pad C.chart bit0c bit1c (act L) (ear L) (fun i => c.part (u i) (v i)) (.inl i) =
        mapK C.chart (c.part (u i) (v i)) := by
      show (if act L i = true then _ else _) = _
      rw [if_pos (show act L i = true from hi)]
    have e2 : pad C.chart bit0c bit1c (act L') (ear L') (fun i => c'.part (u' i) (v' i))
        (.inl i) = mapK C.chart (c'.part (u' i) (v' i)) := by
      show (if act L' i = true then _ else _) = _
      rw [if_pos hi']
    have t1 : (c.part (u i) (v i)).trace ⊆ closure half :=
      (hR.2.1 i hi).2.2.2.2.2.2.1.trans (closure_mono (hR.1.1 i hi).2)
    have t2 : (c'.part (u' i) (v' i)).trace ⊆ closure half :=
      (hR'.2.1 i hi').2.2.2.2.2.2.1.trans (closure_mono (hR'.1.1 i hi').2)
    rwa [e1, e2, mapK_of t1, mapK_of t2] at hpi
  rw [mapK_of htr, mapK_of hc']
  exact N17_2Step.chamber_glue hK htr hc' hCc.1.1.2 hD hD' he he' ht0 ht1 hside hfar0 hfar1 hp

/-! ### Small chambers -/

theorem ae_trace_in {f : SphereMap} (hf : ContinuousOn f (closure half)) {T : Set Sph}
    (hT : IsClosed T) (hmaps : MapsTo f (closure half) T) {μ : Measure Curve}
    (hμ : ∀ᵐ c ∂μ, c.trace ⊆ closure half) : ∀ᵐ c ∂inChart f μ, c.trace ⊆ T := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hm := N17_2Chart.aemeasurable_map hK hf hμ
  show ∀ᵐ c ∂μ.map (fun c : Curve => c.map f), c.trace ⊆ T
  rw [ae_map_iff hm (N17_2Chart.isClosed_traceIn (K := T) hT).measurableSet]
  filter_upwards [hμ] with c hc
  exact N17_2Comp.trace_map_subset hK hc hf hmaps hT

theorem small_case {μ₁ μ₂ : Measure Curve} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (htr₁ : ∀ᵐ c ∂μ₁, c.trace ⊆ closure half) (htr₂ : ∀ᵐ c ∂μ₂, c.trace ⊆ closure half)
    {C : Chamber} (hC : C.marked) {ε : ℝ} (hsmall : sDiam (closure C.U) < ε) (m : ℕ) :
    CoupledOn (N17_2Raw.E32 ε m) (inChart C.chart μ₁) (inChart C.chart μ₂) := by
  have hCc : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hC
  have hm1 : MapsTo C.chart half (closure C.U) := fun z hz =>
    subset_closure (hCc.1.1.1.2.2.1.mapsTo hz)
  have hmaps : MapsTo C.chart (closure half) (closure C.U) := by
    have h2 := hm1.closure_of_continuousOn hCc.1.1.2
    rwa [closure_closure] at h2
  have a1 := ae_trace_in hCc.1.1.2 isClosed_closure hmaps htr₁
  have a2 := ae_trace_in hCc.1.1.2 isClosed_closure hmaps htr₂
  have : IsProbabilityMeasure (inChart C.chart μ₁) := by
    unfold inChart
    infer_instance
  have : IsProbabilityMeasure (inChart C.chart μ₂) := by
    unfold inChart
    infer_instance
  refine ⟨(inChart C.chart μ₁).prod (inChart C.chart μ₂),
    ⟨Measure.fst_prod, Measure.snd_prod⟩, ?_⟩
  have n1 : inChart C.chart μ₁ {c | ¬c.trace ⊆ closure C.U} = 0 := ae_iff.1 a1
  have n2 : inChart C.chart μ₂ {c | ¬c.trace ⊆ closure C.U} = 0 := ae_iff.1 a2
  refine measure_mono_null (t := {c : Curve | ¬c.trace ⊆ closure C.U} ×ˢ univ ∪
    univ ×ˢ {c : Curve | ¬c.trace ⊆ closure C.U}) ?_ (measure_union_null ?_ ?_)
  · intro p hp
    by_contra hq
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, mem_setOf_eq, not_or,
      not_not] at hq
    exact hp (Or.inr ((N17_2Glue.fd_le_sDiam hq.1 hq.2 (N17_2Far.bdd_sdist _)).trans
      hsmall.le))
  · rw [Measure.prod_prod, n1, zero_mul]
  · rw [Measure.prod_prod, n2, mul_zero]

/-! ### The step -/

/-- **The chamber step.** -/
theorem chamber_step {Λ : Type} [MeasurableSpace Λ] {act : Λ → ℕ → Bool}
    {dsk : Λ → ℕ → Chamber} {ear : Λ → ℕ → ℕ → Bool}
    (hact : ∀ i, Measurable fun L => act L i)
    (hdsk : ∀ i, Measurable fun L => dsk L i)
    (hear : ∀ i j, Measurable fun L => ear L i j)
    (P : Measure Curve) [IsProbabilityMeasure P] [IsProbabilityMeasure (reverseLaw P)]
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) P = P)
    (hae : ∀ᵐ c ∂P, halfChord c ∧ frontier half ⊆ c.trace)
    (cuts : ∀ z ∈ frontier half \ {pt 0, pole}, ∃ ν,
      Cut act dsk ear P z (!true) ν ∧ Cut act dsk ear (reverseLaw P) z true ν)
    (ε : ℝ) (hε : 0 < ε) (m : ℕ)
    (ih : ∀ C : Chamber, C.marked → C.U ⊆ half →
      CoupledOn (N17_2Raw.E32 ε m) (inChart C.chart (reverseLaw P)) (inChart C.chart P)) :
    ∀ C : Chamber, C.marked → C.U ⊆ half →
      CoupledOn (N17_2Raw.E32 ε (m + 1)) (inChart C.chart (reverseLaw P))
        (inChart C.chart P) := by
  intro C hC hCh
  have hCc : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hC
  have hf := hCc.1.1.2
  have htr₂ : ∀ᵐ c ∂P, c.trace ⊆ closure half := hae.mono fun c hc => hc.1.2.2
  have htr₁ := N17_2Raw.reverseLaw_trace P htr₂
  have hdil₁ := N17_2Rev.reverseLaw_dil P hdil
  by_cases hsmall : sDiam (closure C.U) < ε
  · exact small_case htr₁ htr₂ hC hsmall (m + 1)
  obtain ⟨z, hz, hz0, hz1⟩ := N17_2Far.exists_far_cut C hC hCh hε (not_lt.1 hsmall)
  obtain ⟨ν, hcut₂, hcut₁⟩ := cuts z hz
  obtain ⟨D₁, u₁, v₁, K₁, hD₁, hu₁, hv₁, hK₁, hmap₁, hG₁, hR₁, hL₁⟩ :=
    cut_versions hact hdsk hcut₁
  obtain ⟨D₂, u₂, v₂, K₂, hD₂, hu₂, hv₂, hK₂, hmap₂, hG₂, hR₂, hL₂⟩ :=
    cut_versions hact hdsk hcut₂
  have hy₁ := measurable_cutPiece hu₁ hv₁
  have hy₂ := measurable_cutPiece hu₂ hv₂
  have hloc : ∀ᵐ L ∂(reverseLaw P).map D₁,
      iIndepFun (fun i : {i | act L i = true} => cutPiece u₁ v₁ i.val) (K₁ L) ∧
      iIndepFun (fun i : {i | act L i = true} => cutPiece u₂ v₂ i.val) (K₂ L) ∧
      ∀ i, act L i = true → CoupledOn (pre (mapK C.chart) (N17_2Raw.E32 ε m))
        ((K₁ L).map (cutPiece u₁ v₁ i)) ((K₂ L).map (cutPiece u₂ v₂ i)) := by
    rw [hmap₁]
    filter_upwards [hL₁, hL₂] with L h1 h2
    refine ⟨h1.2.1, h2.2.1, fun i hi => ?_⟩
    rw [h1.2.2 i hi, h2.2.2 i hi]
    exact marg_couple hdil₁ hdil htr₁ htr₂ ih hC hCh (h1.1 i hi).1 (h1.1 i hi).2
  have hobs := obs_couple hf bit0c bit1c hε.le hact hear hD₁ hD₂ (hmap₁.trans hmap₂.symm)
    hK₁ hK₂ hG₁ hG₂ hy₁ hy₂ hloc
  have hrev := N17_2Ends.ae_reverse P hae hz.1
  have g₁ : ∀ᵐ c ∂reverseLaw P, halfChord c ∧ z ∈ c.trace ∧
      Realized act dsk ear (D₁ c) (sSup (c.times z)) c (u₁ c) (v₁ c) := by
    filter_upwards [hrev, hR₁] with c h1 h2
    rw [if_pos rfl] at h2
    exact ⟨h1.1, h1.2, h2⟩
  have g₂ : ∀ᵐ c ∂P, c.trace ⊆ closure half ∧
      Realized act dsk ear (D₂ c) (if (!true) = true then sSup (c.times z)
        else c.firstTime {z}) c (u₂ c) (v₂ c) := by
    filter_upwards [htr₂, hR₂] with c h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨G₁, hG₁m, hG₁0, hG₁p⟩ := exists_good g₁
  obtain ⟨G₂, hG₂m, hG₂0, hG₂p⟩ := exists_good g₂
  have : Nonempty Curve := ⟨bit0c⟩
  have hF := N17_2Root.coupledOn_glue (reverseLaw P) P _ _
    (measurable_obs hf bit0c bit1c hact hear hD₁ hy₁)
    (measurable_obs hf bit0c bit1c hact hear hD₂ hy₂)
    (measurableSet_pre (measurable_mapK hf) (N17_2Raw.isClosed_E32 ε (m + 1)).measurableSet)
    hG₁m hG₂m hG₁0 hG₂0
    (fun c hc c' hc' h => glue_obs hC hz0 hz1 (hG₁p c hc).1 (hG₁p c hc).2.1 (hG₂p c' hc').1
      (hG₁p c hc).2.2 (hG₂p c' hc').2 h) hobs
  rw [inChart_eq htr₁, inChart_eq htr₂]
  exact coupledOn_map (measurable_mapK hf) (N17_2Raw.isClosed_E32 ε (m + 1)).measurableSet
    (fun p hp => hp) hF

end IGBlueprint.Lib.N17_2Big
