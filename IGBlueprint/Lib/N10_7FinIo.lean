import IGBlueprint.Lib.N10_7FinUni

/-!
# Node 10.7: pieces that come low

`Ψ` is an outer chart whose low end `lowC r` is tested. `out_le`: a piece launched from a high bank is
unlikely to come low.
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

theorem isCompact_lowC (r : ℝ) : IsCompact (lowC r) :=
  (isCompact_closedBall (0 : ℂ) r).image OnePoint.continuous_coe

/-- The bank from the tip on is off the disk of radius `r`. -/
def BankHigh (s : Side) (f : SphereMap) (r : ℝ) : Prop := ∀ q ∈ Rim s, f q ∉ lowC r

theorem rim_trace (s : Side) : (alongRay s).trace = Rim s := by
  rw [N7_3Fin.alongRay_trace]
  ext p
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact N9_3Fin.rim_real hx
  · intro hp
    rcases N9_3Fin.rim_cases hp with rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, rfl⟩

/-- A high bank makes the whole closed half-plane a region of the estimate. -/
theorem reg_high {f : SphereMap} {s : Side} {r : ℝ} (h : BankHigh s f r) :
    Reg f s (closure half \ {pt 0, pole}) r where
  isOpen := ⟨{pt 0, pole}ᶜ, (toFinite _).isClosed.isOpen_compl, by
    ext p; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto⟩
  zero := fun h0 => h0.2 (by simp)
  pole := fun h0 => h0.2 (by simp)
  high := fun p hp _ hp' => by
    refine h p ?_
    rcases hp' with h1 | h1
    · have h2 : p ∈ ({pt 0, pole} : Set Sph) := by
        by_contra h3; exact h1 ⟨hp, h3⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)

/-- A chord launched from a high bank rarely comes low. -/
theorem high_low {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {s : Side} {f : SphereMap} {r L : ℝ}, w.ready →
      (∀ z, 0 ≤ z → w.cum s z ≤ B) → (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → Cht f → 0 < r →
      0 ≤ L → BankHigh s f r → (chordal k w).real
        {c | c.trace ⊆ closure half ∧ ∃ p ∈ c.trace, f p ∈ lowC (Real.exp (-L) * r)} ≤
          K * Real.exp (-c * L) := by
  obtain ⟨K, c, hK, hc, h⟩ := low_bound hk hB
  refine ⟨K, c, hK, hc, fun {w s f r L} hw h1 h2 hf hr hL hb => ?_⟩
  have hP := prob_chordal hk hw
  refine le_trans (measureReal_mono ?_) (h hw h1 h2 hf.zp hr hL (reg_high hb))
  rintro d ⟨hd, p, hp, hpl⟩
  refine ⟨p, hp, ⟨hd hp, fun hp0 => ?_⟩, hpl⟩
  have h3 : lowC (Real.exp (-L) * r) ⊆ lowC r := lowC_mono (by
    have : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith)
  rcases hp0 with rfl | rfl
  · exact hb _ (Or.inl rfl) (h3 hpl)
  · exact hb _ (Or.inr (Or.inl rfl)) (h3 hpl)

theorem ofReal_bound {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) {S : Set Curve} {x : ℝ}
    (h : (chordal k w).real S ≤ x) : chordal k w S ≤ ENNReal.ofReal x := by
  have hP := prob_chordal hk hw
  rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k w) S)]
  exact ENNReal.ofReal_le_ofReal h

section

variable {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
  [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **A piece launched from a high bank.** -/
theorem out_le {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
      [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
      {prior : Ω → X₀} {F : Ω → Pass}, Pass.fresh P k prior F → (∀ ω, (F ω).k = k) →
      (∀ ω, (F ω).side = s) → ∀ {e : X₀ → Z}, Measurable e → ∀ {φ : Z → BankMap}, Measurable φ →
      ∀ {r L : ℝ}, 0 < r → 0 ≤ L → ∀ m : ℕ,
      (∀ᵐ ω ∂P, Regular (F ω) ∧ (F ω).data.valid ∧ (∀ t, 0 ≤ t → (F ω).data.val t ≤ B) ∧
        Cht (fillChart (φ (e (prior ω))))) →
      P {ω | Act (F ω) m ∧
          BankHigh s (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart) r ∧
          ∃ q ∈ (pth (F ω) m).trace, fillChart (φ (e (prior ω))) (((F ω).cursor m).chart q) ∈
            lowC (Real.exp (-L) * r)} ≤ ENNReal.ofReal (K * Real.exp (-c * L)) := by
  obtain ⟨K, c, hK, hc, hpc⟩ := high_low hk hB
  refine ⟨K, c, hK, hc, ?_⟩
  intro Ω X₀ Z _ _ _ _ _ P _ s prior F hF hFk hFs e he φ hφ r L hr hL m hae
  let U : Set ((Z × St) × Curve) := {z | ¬ Near' (φ z.1.1) z.1.2.2.2 (lowC r) (alongRay s) ∧
    Near' (φ z.1.1) z.1.2.2.2 (lowC (Real.exp (-L) * r)) z.2}
  have hm1 : Measurable fun z : (Z × St) × Curve => φ z.1.1 :=
    hφ.comp (measurable_fst.comp measurable_fst)
  have hm2 : Measurable fun z : (Z × St) × Curve => z.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hU : MeasurableSet U :=
    (measurableSet_near hm1 hm2 measurable_const (isCompact_lowC r)).compl.inter
      (measurableSet_near hm1 hm2 measurable_snd (isCompact_lowC _))
  have hsub : (alongRay s).trace ⊆ closure half := by
    rw [rim_trace]; exact N9_3Fin.rim_sub s
  refine le_trans (measure_mono_ae ?_) (piece_le hk hF hFk hFs he hU m (ε :=
    ENNReal.ofReal (K * Real.exp (-c * L))) ?_)
  · filter_upwards [hae] with ω ⟨a1, a2, a4, a5⟩ ⟨hA, hb, q, hq, hql⟩
    refine ⟨hA, ?_⟩
    obtain ⟨-, -, c3, c4⟩ := cursor_facts (by rw [hFk]; exact hk) a2 a1 hB a4 hA.1
    have hfe : EqOn (fillChart (st ((F ω).cursor m)).2.2) ((F ω).cursor m).chart
        (closure half) := fill_bk c3.cont
    have hmaps := (emb_congr c3 hfe).maps
    have hfit := a1 m hA.1 hA.2
    refine ⟨fun hn => ?_, (near_iff hmaps).2 ⟨hfit.walk.sub, q, hq, ?_⟩⟩
    · obtain ⟨-, p, hp, hpl⟩ := (near_iff hmaps).1 hn
      rw [rim_trace] at hp
      rw [hfe (N9_3Fin.rim_sub s hp)] at hpl
      exact hb p hp hpl
    · rw [hfe (hfit.walk.sub hq)]; exact hql
  · filter_upwards [hae] with ω ⟨a1, a2, a4, a5⟩
    refine ⟨a1, fun hA => ?_⟩
    obtain ⟨c1, c2, c3, c4⟩ := cursor_facts (by rw [hFk]; exact hk) a2 a1 hB a4 hA.1
    rw [hFs] at c1 c2
    rw [hFk] at c2
    have hfe : EqOn (fillChart (st ((F ω).cursor m)).2.2) ((F ω).cursor m).chart
        (closure half) := fill_bk c3.cont
    have c5 : Emb (fillChart (st ((F ω).cursor m)).2.2) := emb_congr c3 hfe
    by_cases hb : Near' (φ (e (prior ω))) (st ((F ω).cursor m)).2.2 (lowC r) (alongRay s)
    · rw [show {c | ((e (prior ω), st ((F ω).cursor m)), c) ∈ U} = ∅ from
        eq_empty_of_forall_notMem fun c hc => hc.1 hb, measure_empty]
      exact bot_le
    · have hbh : BankHigh s (fillChart (φ (e (prior ω))) ∘ fillChart (st ((F ω).cursor m)).2.2) r :=
        fun q hq hql => hb ((near_iff c5.maps).2 ⟨hsub, q, by rw [rim_trace]; exact hq, hql⟩)
      refine (measure_mono fun c hc => ?_).trans (ofReal_bound hk hA.2
        (hpc hA.2 c1 c2 (a5.comp c5.cht) hr hL hbh))
      exact (near_iff c5.maps).1 hc.2

end

end IGBlueprint.Lib.N10_7Fin
