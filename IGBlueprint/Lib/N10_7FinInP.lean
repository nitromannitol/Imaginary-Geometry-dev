import IGBlueprint.Lib.N10_7FinIn

/-!
# Node 10.7: the events of one piece toward the tested end

`in_le`: a piece at the first admissible scale `b` rarely ends outside the ball of radius `R b`, and rarely
ends inside it after coming low. `cut_le`: a cut of the piece that stays in that ball rarely comes low.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (St st fill_bk emb_congr bk)
open IGBlueprint.Lib.N9_3Fin (Cht Rim cursor_facts prob_chordal Near' near_iff measurableSet_near)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The gate of a scale bounds the bank up to `e` times the radius `R b`. -/
theorem Gate.bank {s : Side} {R r : ℝ} {f : SphereMap} {w : Word} {b : ℝ} (h : Gate s R r f w b) :
    ∀ x ∈ Icc 0 (Real.exp 1 * (R * b)), f (realPt (s.sign * x)) ∉ lowC r := fun x hx =>
  h.2 x (by rwa [mul_assoc])

/-- **A piece toward the tested end.** -/
theorem in_le {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) {G : Set (List ℝ)} (hG : G.Finite) :
    ∃ C K c : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧
    ∀ {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
      [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
      {prior : Ω → X₀} {F : Ω → Pass}, Pass.fresh P k prior F → (∀ ω, (F ω).k = k) →
      (∀ ω, (F ω).side = s) → ∀ {e : X₀ → Z}, Measurable e → ∀ {φ : Z → BankMap}, Measurable φ →
      ∀ {R r L : ℝ}, 2 ≤ R → 0 < r → 0 ≤ L → ∀ m : ℕ,
      (∀ᵐ ω ∂P, Regular (F ω) ∧ (F ω).data.valid ∧ (∀ t, 0 ≤ t → (F ω).data.val t ≤ B) ∧
        Cht (fillChart (φ (e (prior ω)))) ∧
        (Act (F ω) m → ∀ σ, wts ((F ω).cursor m).w σ ∈ G)) →
      P {ω | Act (F ω) m ∧ ∃ n, First s R r (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart)
          ((F ω).cursor m).w n ∧ (pth (F ω) m ∈ Far (R * bs n) ∨
          ((pth (F ω) m).trace ⊆ lowC (R * bs n) ∧ ∃ q ∈ (pth (F ω) m).trace,
            fillChart (φ (e (prior ω))) (((F ω).cursor m).chart q) ∈ lowC (Real.exp (-L) * r)))} ≤
        ENNReal.ofReal (C * R ^ (-c) + K * Real.exp (-c * L)) := by
  obtain ⟨C, c₁, hC, hc₁, h1⟩ := die_side hk hG
  obtain ⟨K, c₂, hK, hc₂, h2⟩ := in_low hk hB
  refine ⟨C, K, min c₁ c₂, hC, hK, lt_min hc₁ hc₂, ?_⟩
  intro Ω X₀ Z _ _ _ _ _ P _ s prior F hF hFk hFs e he φ hφ R r L hR hr hL m hae
  have hR0 : 0 < R := by linarith
  let U : ℕ → Set ((Z × St) × Curve) := fun n => {z | z.2 ∈ Far (R * bs n) ∨
    (z.2.trace ⊆ lowC (R * bs n) ∧ Near' (φ z.1.1) z.1.2.2.2 (lowC (Real.exp (-L) * r)) z.2)}
  have hm1 : Measurable fun z : (Z × St) × Curve => φ z.1.1 :=
    hφ.comp (measurable_fst.comp measurable_fst)
  have hm2 : Measurable fun z : (Z × St) × Curve => z.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hU : ∀ n, MeasurableSet (U n) := fun n =>
    (measurable_snd (measurableSet_far _)).union
      ((measurable_snd (N17_2Chart.isClosed_traceIn (isClosed_lowC _)).measurableSet).inter
        (measurableSet_near hm1 hm2 measurable_snd (isCompact_lowC _)))
  have hfe : ∀ ω, Emb ((F ω).cursor m).chart →
      EqOn (fillChart (st ((F ω).cursor m)).2.2) ((F ω).cursor m).chart (closure half) :=
    fun ω h => fill_bk h.cont
  refine le_trans (measure_mono_ae ?_) (gate_le hk hF hFk hFs he hφ (r := r) hR0 m hU ?_)
  · filter_upwards [hae] with ω ⟨a1, a2, a4, a5, a6⟩ ⟨hA, n, hn, h3⟩
    have hT := (st_all (by rw [hFk]; exact hk) a2 a1 m hA.1).1.trav.emb
    refine ⟨hA, n, hn, h3.imp id fun h4 => ⟨h4.1, ?_⟩⟩
    obtain ⟨h5, q, hq, hql⟩ := h4
    have hsub := (a1 m hA.1 hA.2).walk.sub
    exact (near_iff (emb_congr hT (hfe ω hT)).maps).2
      ⟨hsub, q, hq, by rw [hfe ω hT (hsub hq)]; exact hql⟩
  · filter_upwards [hae] with ω ⟨a1, a2, a4, a5, a6⟩
    refine ⟨a1, a2, fun hA n hg => ?_⟩
    obtain ⟨c1, c2, c3, c4⟩ := cursor_facts (by rw [hFk]; exact hk) a2 a1 hB a4 hA.1
    rw [hFs] at c1 c2
    rw [hFk] at c2
    have hb := bs_pos n
    have hP := prob_chordal hk hA.2
    have e1 := h1 ((F ω).cursor m).w s (a6 hA) hA.2 c2 (bs n) R hb (fun x hx => hg.1 s x hx) hR
    have e2 := h2 hA.2 c1 c2 (a5.comp c3.cht) hr (by positivity : 0 < R * bs n) hL hg.bank
    have c5 := emb_congr c3 (hfe ω c3)
    refine (measure_mono (t := Far (R * bs n) ∪ {c | c.trace ⊆ closure half ∧ ∃ p ∈ c.trace,
      p ∈ lowC (R * bs n) ∧ (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart) p ∈
        lowC (Real.exp (-L) * r)}) ?_).trans (ofReal_bound hk hA.2 ?_)
    · rintro d (hd | ⟨hd1, hd2⟩)
      · exact Or.inl hd
      · obtain ⟨h5, q, hq, hql⟩ := (near_iff c5.maps).1 hd2
        rw [hfe ω c3 (h5 hq)] at hql
        exact Or.inr ⟨h5, q, hq, hd1 hq, hql⟩
    · refine (measureReal_union_le _ _).trans (add_le_add (e1.trans ?_) (e2.trans ?_))
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (neg_le_neg (min_le_left _ _))) hC.le
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le
        have := min_le_right c₁ c₂
        nlinarith

/-- **A cut of a piece in the ball.** -/
theorem cut_le {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
      [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
      {prior : Ω → X₀} {F : Ω → Pass}, Pass.fresh P k prior F → (∀ ω, (F ω).k = k) →
      (∀ ω, (F ω).side = s) → ∀ {e : X₀ → Z}, Measurable e → ∀ {φ : Z → BankMap}, Measurable φ →
      ∀ {R r L : ℝ}, 0 < R → 0 < r → 0 ≤ L → ∀ m : ℕ,
      ∀ {H : ℕ → Set Curve} {κ : ℕ → Curve → Curve}, (∀ n, MeasurableSet (H n)) →
      (∀ n, Measurable (κ n)) → (∀ n, ∀ c ∈ H n, (κ n c).trace ⊆ c.trace) →
      (∀ᵐ ω ∂P, Regular (F ω) ∧ (F ω).data.valid ∧ (∀ t, 0 ≤ t → (F ω).data.val t ≤ B) ∧
        Cht (fillChart (φ (e (prior ω))))) →
      P {ω | Act (F ω) m ∧ ∃ n, First s R r (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart)
          ((F ω).cursor m).w n ∧ pth (F ω) m ∈ H n ∧ (κ n (pth (F ω) m)).trace ⊆ lowC (R * bs n) ∧
          ∃ q ∈ (κ n (pth (F ω) m)).trace,
            fillChart (φ (e (prior ω))) (((F ω).cursor m).chart q) ∈ lowC (Real.exp (-L) * r)} ≤
        ENNReal.ofReal (K * Real.exp (-c * L)) := by
  obtain ⟨K, c, hK, hc, h2⟩ := in_low hk hB
  refine ⟨K, c, hK, hc, ?_⟩
  intro Ω X₀ Z _ _ _ _ _ P _ s prior F hF hFk hFs e he φ hφ R r L hR hr hL m H κ hH hκ hκc hae
  let U : ℕ → Set ((Z × St) × Curve) := fun n => {z | (z.2 ∈ H n ∧ z.2.trace ⊆ closure half) ∧
    ((κ n z.2).trace ⊆ lowC (R * bs n) ∧
      Near' (φ z.1.1) z.1.2.2.2 (lowC (Real.exp (-L) * r)) (κ n z.2))}
  have hm1 : Measurable fun z : (Z × St) × Curve => φ z.1.1 :=
    hφ.comp (measurable_fst.comp measurable_fst)
  have hm2 : Measurable fun z : (Z × St) × Curve => z.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hU : ∀ n, MeasurableSet (U n) := fun n =>
    ((measurable_snd (hH n)).inter
      (measurable_snd (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)).inter
      ((((hκ n).comp measurable_snd)
        (N17_2Chart.isClosed_traceIn (isClosed_lowC _)).measurableSet).inter
        (measurableSet_near hm1 hm2 ((hκ n).comp measurable_snd) (isCompact_lowC _)))
  have hfe : ∀ ω, Emb ((F ω).cursor m).chart →
      EqOn (fillChart (st ((F ω).cursor m)).2.2) ((F ω).cursor m).chart (closure half) :=
    fun ω h => fill_bk h.cont
  refine le_trans (measure_mono_ae ?_) (gate_le hk hF hFk hFs he hφ (r := r) hR m hU ?_)
  · filter_upwards [hae] with ω ⟨a1, a2, a4, a5⟩ ⟨hA, n, hn, h3, h4, q, hq, hql⟩
    have hT := (st_all (by rw [hFk]; exact hk) a2 a1 m hA.1).1.trav.emb
    have hsub := (a1 m hA.1 hA.2).walk.sub
    rw [hFk] at hsub
    have hsub' : (pth (F ω) m).trace ⊆ closure half := by unfold pth; rw [hFk]; exact hsub
    have hs2 := (hκc n _ h3).trans hsub'
    exact ⟨hA, n, hn, ⟨h3, hsub'⟩, h4, (near_iff (emb_congr hT (hfe ω hT)).maps).2
      ⟨hs2, q, hq, by rw [hfe ω hT (hs2 hq)]; exact hql⟩⟩
  · filter_upwards [hae] with ω ⟨a1, a2, a4, a5⟩
    refine ⟨a1, a2, fun hA n hg => ?_⟩
    obtain ⟨c1, c2, c3, c4⟩ := cursor_facts (by rw [hFk]; exact hk) a2 a1 hB a4 hA.1
    rw [hFs] at c1 c2
    rw [hFk] at c2
    have hb := bs_pos n
    have e2 := h2 hA.2 c1 c2 (a5.comp c3.cht) hr (by positivity : 0 < R * bs n) hL hg.bank
    have c5 := emb_congr c3 (hfe ω c3)
    refine (measure_mono ?_).trans (ofReal_bound hk hA.2 e2)
    rintro d ⟨⟨hd1, hd2⟩, hd3, hd4⟩
    obtain ⟨h5, q, hq, hql⟩ := (near_iff c5.maps).1 hd4
    rw [hfe ω c3 (h5 hq)] at hql
    exact ⟨hd2, q, hκc n d hd1 hq, hd3 hq, hql⟩

end IGBlueprint.Lib.N10_7Fin
