import IGBlueprint.Lib.N47_2FinTipFib

/-!
# Node 47.2, a fresh field after a cut at a constant time

`c` is a random switch state on any probability space whose current field is fresh given an observation `R` on an
event `A`. `good_of_fresh`: the next strand is regular. `fresh_next`: after a cut at an interior tip at a constant
time the field is fresh again, given the observation with the record of the strand.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW Reg recT OwnT fixS)
open IGBlueprint.Lib.N40_1Fin (Fresh Ok rcd nxt nwd smp cut tm Ev nextW)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ} {A : Set Ω} {𝓡 : Type} [MeasurableSpace 𝓡] {R : Ω → 𝓡} {v : 𝓡 → Word}

/-- **The strand of a fresh field is regular**, and avoids the marks. -/
theorem ok_of_fresh (hk : flowing k) (hA : MeasurableSet A) {g : Ω → HField} (h : Fresh (P.restrict A) k R v g) :
    ∀ᵐ ω ∂P, ω ∈ A → (v (R ω)).ready → Ok (v (R ω)) (sampleStage (k, v (R ω), g ω)) := by
  have hm := N42_1Fin.measurableSet_ready h.mv
  have hn := h.mR.nullMeasurable hm
  have f3 := (h.restrict hm).comp (ψ := v) h.mv (v' := id) measurable_id (ae_of_all _ fun _ => rfl)
  have h1 := f3.ae_ok hk (ae_restrict_mem₀ hn)
  exact (ae_restrict_iff' hA).1 ((ae_restrict_iff'₀ hn).1 h1)

/-- The switch of angle `θ` at the constant time `q`. -/
def sw (θ : ℝ) (q : ℝ≥0) : Switch := (θ, fun _ _ => (q : ℝ≥0∞))

/-- The turned word given the observation. -/
def tv (k : ℝ) (v : 𝓡 → Word) (ℓ θ : ℝ) (r : 𝓡) : Word := turnW k (v r) (θ - ℓ)

/-- The observation with the record of the next strand, cut at the time `q`. -/
def nR (k : ℝ) (R : Ω → 𝓡) (v : 𝓡 → Word) (c : Ω → SwitchState) (ℓ θ : ℝ) (q : ℝ≥0) (ω : Ω) : 𝓡 × (Stage × Bool) :=
  rcd k (tv k v ℓ θ) (fun _ _ => (q : ℝ≥0∞)) (R ω, shift (c ω).h (θ * chi k))

/-- The state agrees with the observation. -/
structure Obsd (c : SwitchState) (v : Word) (ℓ : ℝ) : Prop where
  dn : c.done = false
  w : c.w = v
  l : c.last = ℓ
  ord : v.ordered

omit [MeasurableSpace 𝓡] in
theorem Obsd.turn {c : SwitchState} {r : 𝓡} {ℓ : ℝ} (h : Obsd c (v r) ℓ) (θ : ℝ) : c.turn k θ = tv k v ℓ θ r := by
  unfold SwitchState.turn tv turnW
  rw [h.w, h.l]

omit [MeasurableSpace 𝓡] in
theorem Obsd.runs {c : SwitchState} {r : 𝓡} {ℓ : ℝ} (h : Obsd c (v r) ℓ) (θ : ℝ) :
    c.runs k θ ↔ (tv k v ℓ θ r).ready := by
  rw [← h.turn θ]
  exact ⟨fun h3 => h3.2, fun h3 => ⟨h.dn, h3⟩⟩

omit [MeasurableSpace 𝓡] in
theorem Obsd.strand {c : SwitchState} {r : 𝓡} {ℓ : ℝ} (h : Obsd c (v r) ℓ) (θ : ℝ) :
    c.strand k θ = sampleStage (k, tv k v ℓ θ r, shift c.h (θ * chi k)) := by
  unfold SwitchState.strand
  rw [h.turn θ]

variable {c : Ω → SwitchState} {ℓ θ : ℝ} {q : ℝ≥0}

/-- The field with the height of the next angle is fresh. -/
theorem turn_fresh (hk : flowing k) (h : Fresh (P.restrict A) k R v fun ω => shift (c ω).h (ℓ * chi k)) (θ : ℝ) :
    Fresh (P.restrict A) k R (tv k v ℓ θ) fun ω => shift (c ω).h (θ * chi k) := by
  have h1 := h.turn hk (θ - ℓ)
  have e : (fun ω => shift (shift (c ω).h (ℓ * chi k)) ((θ - ℓ) * chi k)) = fun ω => shift (c ω).h (θ * chi k) := by
    funext ω
    rw [N25_2Pin.shift_shift, ← add_mul, add_sub_cancel]
  rw [e] at h1
  exact h1

/-- **The next strand.** -/
theorem good_of_fresh (hk : flowing k) (hA : MeasurableSet A)
    (h : Fresh (P.restrict A) k R v fun ω => shift (c ω).h (ℓ * chi k))
    (ho : ∀ᵐ ω ∂P, ω ∈ A → Obsd (c ω) (v (R ω)) ℓ) (θ : ℝ) :
    ∀ᵐ ω ∂P, ω ∈ A → (c ω).runs k θ → Reg ((c ω).turn k θ) ((c ω).strand k θ) ∧ 0 < ((c ω).strand k θ).life := by
  filter_upwards [ok_of_fresh hk hA (turn_fresh hk h θ), ho] with ω a1 a2 a3 a4
  have a5 := a1 a3 (((a2 a3).runs θ).1 a4)
  rw [(a2 a3).turn θ, (a2 a3).strand θ]
  exact ⟨a5.reg, a5.pos⟩

/-- **The pathwise facts at the next cut.** -/
theorem next_key (hk : flowing k) (hA : MeasurableSet A)
    (h : Fresh (P.restrict A) k R v fun ω => shift (c ω).h (ℓ * chi k))
    (ho : ∀ᵐ ω ∂P, ω ∈ A → Obsd (c ω) (v (R ω)) ℓ) (θ : ℝ) (q : ℝ≥0) :
    ∀ᵐ ω ∂P, ω ∈ A → (((tv k v ℓ θ (R ω)).ready ∧ (nR k R v c ℓ θ q ω).2 ∈ Ev) ↔ (c ω).available k (sw θ q)) ∧
      ((c ω).available k (sw θ q) →
        (nR k R v c ℓ θ q ω).2.1 = RootData.stopped ((c ω).strand k θ) q ∧ (nR k R v c ℓ θ q ω).2.1.life < ⊤ ∧
        nxt k (tv k v ℓ θ) (fun _ _ => (q : ℝ≥0∞)) (R ω, shift (c ω).h (θ * chi k)) =
          shift (cut (c ω) k (sw θ q)).h (θ * chi k) ∧
        Obsd (cut (c ω) k (sw θ q)) (nwd (tv k v ℓ θ) (nR k R v c ℓ θ q ω)) θ) := by
  filter_upwards [good_of_fresh hk hA h ho θ, ho] with ω a1 a2 hω
  have h2 := a2 hω
  have hgood := a1 hω
  rw [h2.turn θ, h2.runs θ] at hgood
  set v₁ := tv k v ℓ θ with hv₁
  have e3 : smp k v₁ (R ω, shift (c ω).h (θ * chi k)) = (c ω).strand k θ := (h2.strand θ).symm
  have e6 : (nR k R v c ℓ θ q ω).2 = recT (fun _ => (q : ℝ≥0∞)) ((c ω).strand k θ) := by
    show recT (fun _ => (q : ℝ≥0∞)) (smp k v₁ (R ω, shift (c ω).h (θ * chi k))) = _
    rw [e3]
  refine ⟨⟨fun h3 => ?_, fun h3 => ?_⟩, fun ha => ?_⟩
  · obtain ⟨g1, g2⟩ := hgood h3.1
    have h4 := h3.2
    rw [e6, N40_1Fin.mem_Ev g1 g2] at h4
    exact ⟨(h2.runs θ).2 h3.1, h4⟩
  · have h4 := (h2.runs θ).1 h3.1
    obtain ⟨g1, g2⟩ := hgood h4
    refine ⟨h4, ?_⟩
    rw [e6, N40_1Fin.mem_Ev g1 g2]
    exact h3.2
  · have h4 := (h2.runs θ).1 ha.1
    obtain ⟨g1, g2⟩ := hgood h4
    have hlt : (q : ℝ≥0∞) < ((c ω).strand k θ).life := ha.2.2.1
    have hq : 0 < q := N40_1Fin.tm_pos ha
    obtain ⟨d1, d2, d3⟩ := N40_1Fin.recT_cut g1 g2 (T := fun _ => (q : ℝ≥0∞)) hlt
    simp only [ENNReal.toNNReal_coe] at d1 d2
    refine ⟨by rw [e6]; exact d1, by rw [e6]; exact d3, ?_, rfl, ?_, rfl, ?_⟩
    · show (fixS (smp k v₁ (R ω, _))).active k _ (min (q : ℝ≥0∞) (smp k v₁ (R ω, _)).life).toNNReal = _
      rw [e3, N40_1Fin.fixS_reg g1 g2, min_eq_left hlt.le, ENNReal.toNNReal_coe]
      exact N42_1Fin.active_shift g1 hlt.le _ _
    · show ((c ω).strand k θ).reword ((c ω).turn k θ) q = nextW (v₁ (R ω)) (nR k R v c ℓ θ q ω).2.1
      rw [e6, d2, h2.turn θ]
    · show (nextW (v₁ (R ω)) (nR k R v c ℓ θ q ω).2.1).ordered
      rw [e6, d2]
      obtain ⟨W, -, -, -, -, -, -, h5⟩ := g1.alive hq hlt.le
      exact h5 (N42_1Fin.turnW_ordered h2.ord _)

/-- **The field after the cut is fresh again.** `B` is the event that the cut is at an interior tip. -/
theorem fresh_next (hk : flowing k) (hA : MeasurableSet A) {B : Set Ω} (hB : MeasurableSet B)
    (h : Fresh (P.restrict A) k R v fun ω => shift (c ω).h (ℓ * chi k))
    (ho : ∀ᵐ ω ∂P, ω ∈ A → Obsd (c ω) (v (R ω)) ℓ)
    (hAB : ∀ᵐ ω ∂P, ω ∈ B ↔ ω ∈ A ∧ (c ω).available k (sw θ q)) :
    Fresh (P.restrict B) k (nR k R v c ℓ θ q) (nwd (tv k v ℓ θ))
      fun ω => shift (cut (c ω) k (sw θ q)).h (θ * chi k) := by
  have key := next_key hk hA h ho θ q
  set v₁ := tv k v ℓ θ with hv₁
  set T : 𝓡 → Stage → ℝ≥0∞ := fun _ _ => (q : ℝ≥0∞) with hTd
  have f1 := turn_fresh hk h θ
  have hA1 : MeasurableSet {r | (v₁ r).ready} := N42_1Fin.measurableSet_ready f1.mv
  have hn1 := f1.mR.nullMeasurable hA1
  have f2 := f1.restrict hA1
  have hT : Measurable (Function.uncurry T) := measurable_const
  have hTo : ∀ r, OwnT (T r) := fun r => ⟨measurable_const, fun a b t _ => Iff.rfl⟩
  have f3 := f2.step hk (ae_restrict_mem₀ hn1) hT hTo
  set Q1 : Ω → 𝓡 × (Stage × Bool) := nR k R v c ℓ θ q with hQ1
  have hR1m : AEMeasurable Q1 (P.restrict A) :=
    (N40_1Fin.measurable_rcd f1.mv hT).comp_aemeasurable (f1.mR.prodMk f1.mg)
  have hA2 : MeasurableSet {p : 𝓡 × (Stage × Bool) | p.2 ∈ Ev} := measurable_snd N40_1Fin.measurableSet_Ev
  have hA3 : MeasurableSet {p : 𝓡 × (Stage × Bool) | p.2.1.life < ⊤} :=
    (PathMeasurable.measurable_life.comp (measurable_fst.comp measurable_snd)) measurableSet_Iio
  have f5 := f3.restrict hA2
  have hset : (Q1 ⁻¹' {p | p.2 ∈ Ev} ∩ ({ω | (Q1 ω).2.1.life < ⊤} ∩ (R ⁻¹' {r | (v₁ r).ready} ∩ A)) : Set Ω)
      =ᵐ[P] B := by
    filter_upwards [key, hAB] with ω h1 h0
    refine propext ⟨fun h2 => ?_, fun h2 => ?_⟩
    · exact h0.2 ⟨h2.2.2.2, (h1 h2.2.2.2).1.1 ⟨h2.2.2.1, h2.1⟩⟩
    · obtain ⟨h3, h4⟩ := h0.1 h2
      have h5 := (h1 h3).1.2 h4
      exact ⟨h5.2, ((h1 h3).2 h4).2.1, h5.1, h3⟩
  have hn2 : NullMeasurableSet (R ⁻¹' {r | (v₁ r).ready} ∩ A) P := (nullMeasurableSet_restrict hA.nullMeasurableSet).1 hn1
  have hm2 : NullMeasurableSet {ω | (Q1 ω).2.1.life < ⊤} (P.restrict (R ⁻¹' {r | (v₁ r).ready} ∩ A)) :=
    (hR1m.mono_set inter_subset_right).nullMeasurable hA3
  have hn3 := (nullMeasurableSet_restrict hn2).1 hm2
  have hm3 : NullMeasurableSet (Q1 ⁻¹' {p | p.2 ∈ Ev}) (P.restrict ({ω | (Q1 ω).2.1.life < ⊤} ∩
      (R ⁻¹' {r | (v₁ r).ready} ∩ A))) :=
    (hR1m.mono_set (inter_subset_right.trans inter_subset_right)).nullMeasurable hA2
  change Fresh ((((P.restrict A).restrict (R ⁻¹' {r | (v₁ r).ready})).restrict
    {ω | (Q1 ω).2.1.life < ⊤}).restrict (Q1 ⁻¹' {p | p.2 ∈ Ev})) k Q1 _ _ at f5
  rw [Measure.restrict_restrict₀ hn1, Measure.restrict_restrict₀ hm2, Measure.restrict_restrict₀ hm3] at f5
  refine (f5.congr_set hset).congr ((ae_restrict_iff' hB).2 ?_)
  filter_upwards [key, hAB] with ω h1 h0 hω
  obtain ⟨h3, h4⟩ := h0.1 hω
  exact ((h1 h3).2 h4).2.2.1

end IGBlueprint.Lib.N47_2FinTip
