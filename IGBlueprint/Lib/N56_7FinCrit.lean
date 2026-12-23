import IGBlueprint.Lib.N56_7FinNull
import IGBlueprint.Lib.N38_5FinRim

/-!
# Node 56.7: the critical chord visits no point of a real null set twice

`rim_finite`: at every scale the repeated boundary points of a critical chord are finitely many, since the visits of different
points of a shore are ordered. `crit_null`: the law is invariant under dilations and a dilated countable set misses a null set
for almost every factor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (Vis Many isClosed_vis chartStep)
open IGBlueprint.Lib.N38_4Fin (Front Back Once visits_sep)
open IGBlueprint.Lib.N17_2Moves (Moves moves exists_not_Moves)

attribute [-instance] curveTopology

variable {K ε : ℝ} {c : Curve}

local notation "cl" => closure (half : Set Sph)

theorem vis_scale {δ δ' : ℝ} (h : δ' ≤ δ) {k : ℕ} {z : Sph} (hv : Vis c δ k z) : Vis c δ' k z := by
  obtain ⟨t, h1, h2, h3⟩ := hv
  exact ⟨t, h1, h2, fun i hi => h.trans (h3 i hi)⟩

/-- **The repeated points of one shore at one scale.** -/
theorem shore_finite (h1 : Front c) (h2 : Back c) (h3 : Once c) (hε : 0 < ε) (s : Side) :
    {x : ℝ | x ∈ s.ray ∧ Vis c ε 2 (realPt x)}.Finite := by
  set A : Set ℝ := (fun x => |x|) '' {x : ℝ | x ∈ s.ray ∧ Vis c ε 2 (realPt x)} with hA
  have hinj : InjOn (fun x : ℝ => |x|) {x : ℝ | x ∈ s.ray ∧ Vis c ε 2 (realPt x)} :=
    fun x hx y hy h => N38_4Fin.ray_inj hx.1 hy.1 h
  refine Finite.of_finite_image (f := fun x : ℝ => |x|) ?_ hinj
  by_contra hinf
  obtain ⟨m, hm⟩ := exists_not_Moves c hε
  refine hm ?_
  obtain ⟨F, hF, hFc⟩ := (show A.Infinite from hinf).exists_subset_card_eq m
  let e := F.orderEmbOfFin hFc
  have h4 : ∀ i : Fin m, ∃ x : ℝ, (x ∈ s.ray ∧ Vis c ε 2 (realPt x)) ∧ |x| = e i := fun i =>
    hF (F.orderEmbOfFin_mem hFc i)
  choose x hx hxe using h4
  choose T hT1 hT2 hT3 using fun i => (hx i).2
  have hsep : ∀ i j : Fin m, i < j → T i 2 ≤ T j 0 := fun i j hij =>
    visits_sep h1 h2 h3 (hx i).1 (hx j).1 (by rw [hxe, hxe]; exact e.strictMono hij) (hT2 i 1 (by norm_num))
      (hT2 j 0 (by norm_num))
  have hlt : ∀ a : Fin (2 * m), a.1 / 2 < m := fun a => by omega
  have hbound : ∀ i : Fin m, ε ≤ sdist (c.rep (T i 0)) (c.rep (T i 1)) := fun i => by
    have h5 : c.rep (T i 0) = realPt (x i) := hT2 i 0 (by norm_num)
    rw [h5]
    exact hT3 i 0 (by norm_num)
  let S : Fin (2 * m) → unitInterval := fun a => T ⟨a.1 / 2, hlt a⟩ (a.1 % 2)
  have hS0 : ∀ i : Fin m, S ⟨2 * i.1, by omega⟩ = T i 0 := fun i => by
    have e1 : (⟨2 * i.1 / 2, hlt ⟨2 * i.1, by omega⟩⟩ : Fin m) = i := Fin.ext (by simp)
    show T ⟨2 * i.1 / 2, _⟩ (2 * i.1 % 2) = _
    rw [e1, show 2 * i.1 % 2 = 0 by omega]
  have hS1 : ∀ i : Fin m, S ⟨2 * i.1 + 1, by omega⟩ = T i 1 := fun i => by
    have e1 : (⟨(2 * i.1 + 1) / 2, hlt ⟨2 * i.1 + 1, by omega⟩⟩ : Fin m) = i :=
      Fin.ext (by show (2 * i.1 + 1) / 2 = i.1; omega)
    show T ⟨(2 * i.1 + 1) / 2, _⟩ ((2 * i.1 + 1) % 2) = _
    rw [e1, show (2 * i.1 + 1) % 2 = 1 by omega]
  have hSm : Monotone S := fun a b hab => by
    have hab' : a.1 ≤ b.1 := hab
    rcases (Nat.div_le_div_right (c := 2) hab').eq_or_lt with h | h
    · have e1 : (⟨a.1 / 2, hlt a⟩ : Fin m) = ⟨b.1 / 2, hlt b⟩ := Fin.ext h
      show T ⟨a.1 / 2, _⟩ _ ≤ T ⟨b.1 / 2, _⟩ _
      rw [e1]; exact hT1 _ (by omega)
    · exact (hT1 _ (by omega : a.1 % 2 ≤ 2)).trans ((hsep _ _ (Fin.mk_lt_mk.2 h)).trans (hT1 _ (Nat.zero_le _)))
  have hmv : moves c.rep ε m := ⟨S, hSm, fun i => by rw [hS0, hS1]; exact hbound i⟩
  have h6 := (N17_2Moves.Moves_iff c.rep ε m).2 hmv
  rwa [N17_2Chart.ofRaw_rep] at h6

theorem rim_finite (h1 : Front c) (h2 : Back c) (h3 : Once c) (hε : 0 < ε) :
    {x : ℝ | x ≠ 0 ∧ Vis c ε 2 (realPt x)}.Finite := by
  refine ((shore_finite h1 h2 h3 hε .left).union (shore_finite h1 h2 h3 hε .right)).subset ?_
  rintro x ⟨hx, hv⟩
  obtain ⟨s, hs⟩ := N5_3Fin.ray_cases hx
  cases s
  · exact Or.inl ⟨hs, hv⟩
  · exact Or.inr ⟨hs, hv⟩

/-- A repeated point in a dilated open set is a measurable event. -/
theorem measurable_dil {U : Set ℝ} (hU : IsOpen U) :
    MeasurableSet {q : ℝ × Curve | ∃ x : ℝ, q.1 * x ∈ U ∧ Vis q.2 ε 2 (realPt x)} := by
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  have h1 : ∀ n k : ℕ, IsClosed {q : ℝ × Curve | ∃ x ∈ Icc (-(k : ℝ)) k, q.1 * x ∈ F n ∧ Vis q.2 ε 2 (realPt x)} :=
    fun n k => by
      have h2 : IsClosed {p : (ℝ × Curve) × Icc (-(k : ℝ)) k | p.1.1 * p.2 ∈ F n ∧ Vis p.1.2 ε 2 (realPt p.2)} := by
        have a1 : Continuous fun p : (ℝ × Curve) × Icc (-(k : ℝ)) k => p.1.1 * (p.2 : ℝ) := by fun_prop
        have a2 : Continuous fun p : (ℝ × Curve) × Icc (-(k : ℝ)) k => (p.1.2, realPt p.2) :=
          (continuous_snd.comp continuous_fst).prodMk
            (N8_1Fin.continuous_realPt.comp (continuous_subtype_val.comp continuous_snd))
        exact ((hF n).preimage a1).inter ((isClosed_vis ε 2).preimage a2)
      convert isClosedMap_fst_of_compactSpace _ h2 using 1
      ext q
      constructor
      · rintro ⟨x, hx, h⟩; exact ⟨(q, ⟨x, hx⟩), h, rfl⟩
      · rintro ⟨⟨q', x⟩, h, rfl⟩; exact ⟨x, x.2, h⟩
  convert MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => (h1 n k).measurableSet using 1
  ext q
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨x, hx, hv⟩
    rw [← hFU] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨n, k, x, abs_le.1 hk, hn, hv⟩
  · rintro ⟨n, k, x, -, hx, hv⟩
    exact ⟨x, hFU ▸ mem_iUnion.2 ⟨n, hx⟩, hv⟩

/-- **The critical chord visits no point of a real null set twice.** -/
theorem crit_null (hK : narrow K) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ c ∂critical K, ∀ x ∈ N, ¬ Many c 2 (realPt x) := by
  obtain ⟨U, hU, hA, hNU, h0U, hU0⟩ := N38_2Fin.exists_shrink hN 0 0
  have := N38_5Fin.crit_prob hK
  let M : ℕ → Set (ℝ × Curve) := fun j => ⋂ n, {q | ∃ x : ℝ, q.1 * x ∈ U n ∧ Vis q.2 (1 / ((j : ℝ) + 1)) 2 (realPt x)}
  have hM : ∀ j, MeasurableSet (M j) := fun j => MeasurableSet.iInter fun n => measurable_dil (hU n)
  have h1 : ∀ᵐ c ∂critical K, ∀ᵐ r ∂(volume : Measure ℝ), (r, c) ∈ (⋃ j, M j)ᶜ := by
    filter_upwards [N38_4Fin.frontStep K hK, N38_4Fin.backStep N38_4Fin.frontStep K hK, N38_4Fin.onceStep K hK]
      with c a1 a2 a3
    have h2 : ∀ᵐ r ∂(volume : Measure ℝ), ∀ j, (r, c) ∉ M j := by
      refine ae_all_iff.2 fun j => ?_
      have hf := rim_finite (ε := 1 / ((j : ℝ) + 1)) a1 a2 a3 (by positivity)
      have h3 : ∀ᵐ r ∂(volume : Measure ℝ), ∀ x ∈ {x : ℝ | x ≠ 0 ∧ Vis c (1 / ((j : ℝ) + 1)) 2 (realPt x)},
          r * x ∉ ⋂ n, U n := by
        refine (ae_ball_iff hf.countable).2 fun x hx => ?_
        have h4 : volume ((fun r : ℝ => r * x) ⁻¹' ⋂ n, U n) = 0 := by
          rw [Real.volume_preimage_mul_right hx.1, hU0, mul_zero]
        exact measure_eq_zero_iff_ae_notMem.1 h4
      filter_upwards [h3] with r h4 hr
      have h5 : ∀ x ∈ {x : ℝ | x ≠ 0 ∧ Vis c (1 / ((j : ℝ) + 1)) 2 (realPt x)}, ∀ᶠ n in atTop, r * x ∉ U n :=
        fun x hx => by
          have h6 := h4 x hx
          simp only [mem_iInter, not_forall] at h6
          obtain ⟨n, hn⟩ := h6
          filter_upwards [eventually_ge_atTop n] with k hk h7 using hn (hA hk h7)
      obtain ⟨n, hn⟩ := ((eventually_all_finite hf).2 h5).exists
      obtain ⟨x, hx, hv⟩ := mem_iInter.1 hr n
      refine hn x ⟨fun h => (h0U n).1 ?_, hv⟩ hx
      have h8 : r * x ∈ U n := hx
      rwa [h, mul_zero] at h8
    filter_upwards [h2] with r hr h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hr j hj
  have h2 : ∀ᵐ r ∂(volume : Measure ℝ), ∀ᵐ c ∂critical K, (r, c) ∈ (⋃ j, M j)ᶜ :=
    (Measure.ae_ae_comm (MeasurableSet.iUnion hM).compl).2 h1
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ᵐ c ∂critical K, (r, c) ∈ (⋃ j, M j)ᶜ := by
    have h3 : (∃ᵐ r ∂(volume : Measure ℝ), r ∈ Ioi (0 : ℝ)) := by
      rw [frequently_ae_mem_iff]; simp
    obtain ⟨r, h4, h5⟩ := (h3.and_eventually h2).exists
    exact ⟨r, h4, h5⟩
  have hsc := N17_3Fin.scaled_crit hK
  have hdc := N17_2Rev.continuous_dilation hr0
  rw [← hsc.dil r hr0]
  refine N19_1Cor.frame_ae (N38_5Fin.crit_map hK hdc.continuousOn) ?_
  filter_upwards [hr, hsc.trace, N38_5Fin.fixedStep K hK _ (N17_2Far.pt_real_mem 0)] with c h3 h4 h5 y hy hm
  have e : realPt y = dilation r (realPt (r⁻¹ * y)) := by
    rw [N61_1.dilation_realPt, mul_inv_cancel_left₀ hr0.ne']
  rw [e, chartStep (dilation r) c hdc.continuousOn (N61_1.dilation_injective hr0.ne').injOn h4 _
    (N9_8.realPt_mem_closure_half _) 2] at hm
  by_cases h0 : y = 0
  · rw [h0, mul_zero] at hm
    exact h5 hm
  obtain ⟨δ, hδ, hv⟩ := hm
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  refine h3 (mem_iUnion.2 ⟨j, mem_iInter.2 fun n => ⟨r⁻¹ * y, ?_, vis_scale hj.le hv⟩⟩)
  show r * (r⁻¹ * y) ∈ U n
  rw [mul_inv_cancel_left₀ hr0.ne']
  exact hNU y hy h0 h0 n

end IGBlueprint.Lib.N56_7Fin
