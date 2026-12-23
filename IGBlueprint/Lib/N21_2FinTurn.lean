import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N20_1Rotate
import IGBlueprint.Lib.N21_3Pas
import IGBlueprint.S21Radial

/-! # Node 21.2: turning a reciprocal radial path by a common angle

`turnR c r` moves the driver and the single mark of `r` by the same angle `c`. It carries the
reciprocal radial law to the reciprocal radial law of the moved word (`radial_turn`). For
`c = 2πm` the disk evolution, the Poisson kernel and the innovation are unchanged. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_1R RadTransfer

variable {w v ρ : ℝ} {k : ℤ}

/-- Move the driver and the mark by the same angle. -/
def turnR (c : ℝ) (r : Radial) : Radial :=
  ⟨fun t => r.W t + c, fun i => if i = 0 then fun t => r.V 0 t + c else r.V i, r.life⟩

@[simp] theorem turnR_W (c : ℝ) (r : Radial) (t : ℝ≥0) : (turnR c r).W t = r.W t + c := rfl
@[simp] theorem turnR_V0 (c : ℝ) (r : Radial) (t : ℝ≥0) : (turnR c r).V 0 t = r.V 0 t + c := by
  simp [turnR]
theorem turnR_Vi (c : ℝ) (r : Radial) {i : ℕ} (hi : i ≠ 0) : (turnR c r).V i = r.V i := by
  simp [turnR, hi]
@[simp] theorem turnR_life (c : ℝ) (r : Radial) : (turnR c r).life = r.life := rfl

theorem turnR_turnR (c d : ℝ) (r : Radial) : turnR d (turnR c r) = turnR (c + d) r := by
  cases r
  simp only [turnR, Radial.mk.injEq, and_true, add_assoc, true_and]
  funext i
  by_cases hi : i = 0 <;> simp [hi, add_assoc]

theorem turnR_zero (r : Radial) : turnR 0 r = r := by
  cases r
  simp only [turnR, Radial.mk.injEq, and_true, add_zero, true_and]
  funext i
  by_cases hi : i = 0 <;> simp [hi]

/-- The action on the past. -/
def turnP (c : ℝ) (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) :
    (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ :=
  (fun s => p.1 s + c, fun i => if i = 0 then fun s => p.2.1 0 s + c else p.2.1 i, p.2.2)

theorem measurable_turnP (c : ℝ) : Measurable (turnP c) :=
  (Measurable.of_eval fun s => by fun_prop).prodMk (measurable_snd.comp (measurable_shP c))

theorem past_turnR (c : ℝ) (r : Radial) (t : ℝ≥0) : (turnR c r).past t = turnP c (r.past t) := by
  simp only [Radial.past, turnP, turnR]
  congr 2
  funext i
  by_cases hi : i = 0 <;> simp [hi]

theorem continuous_turnR_iff (c : ℝ) (r : Radial) :
    (Continuous (turnR c r).W ∧ ∀ i, Continuous ((turnR c r).V i)) ↔
      (Continuous r.W ∧ ∀ i, Continuous (r.V i)) := by
  have hs : ∀ f : ℝ≥0 → ℝ, Continuous (fun t => f t + c) ↔ Continuous f := fun f =>
    ⟨fun h => (h.add (continuous_const : Continuous fun _ : ℝ≥0 => -c)).congr fun t => by simp,
      fun h => h.add continuous_const⟩
  refine and_congr (hs _) (forall_congr' fun i => ?_)
  by_cases hi : i = 0
  · subst hi
    have e : (turnR c r).V 0 = fun t => r.V 0 t + c := by simp [turnR]
    rw [e, hs]
  · rw [turnR_Vi c r hi]

theorem measurable_turnR (c : ℝ) : Measurable (turnR c) := by
  have hobs := RadTransfer.measurable_obs
  have hm : Measurable fun r : Radial => ((turnR c r).W, (turnR c r).V, (turnR c r).life,
      decide (Continuous (turnR c r).W ∧ ∀ i, Continuous ((turnR c r).V i))) := by
    have e : (fun r : Radial => ((turnR c r).W, (turnR c r).V, (turnR c r).life,
        decide (Continuous (turnR c r).W ∧ ∀ i, Continuous ((turnR c r).V i)))) =
        (fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
          ((turnP c (p.1, p.2.1, p.2.2.1)).1, (turnP c (p.1, p.2.1, p.2.2.1)).2.1,
            p.2.2.1, p.2.2.2)) ∘
        (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := by
      funext r
      simp only [Function.comp_apply, turnP, Prod.mk.injEq]
      exact ⟨rfl, rfl, rfl, decide_eq_decide.2 (continuous_turnR_iff c r)⟩
    rw [e]
    refine Measurable.comp ?_ hobs
    have h3 : Measurable fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
        (p.1, p.2.1, p.2.2.1) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    exact (measurable_fst.comp ((measurable_turnP c).comp h3)).prodMk
      ((measurable_fst.comp (measurable_snd.comp ((measurable_turnP c).comp h3))).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact hm hT

theorem G_turnR (c : ℝ) (r : Radial) (k : ℤ) : G (turnR c r) k = G r k := by
  funext t; simp only [G, turnR_V0, turnR_W]; ring

theorem solves_turnR {r : Radial} {q μ : ℝ} {B : Angle} (c : ℝ)
    (h : r.solves q μ (a1 w v ρ k) B) : (turnR c r).solves q μ (a1 (w + c) (v + c) ρ k) B := by
  rw [solves_iff] at h ⊢
  unfold NF at h ⊢
  rw [G_turnR]
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hc := (continuous_turnR_iff c r).2 ⟨h1, h2⟩
  refine ⟨⟨hc.1, hc.2, fun i hi => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · rw [turnR_Vi c r (by omega)]; exact h3 i hi
  · obtain ⟨h6, h7⟩ := h4 t ht
    refine ⟨by simp only [turnR_W, turnR_life, h6], fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi; simp only [turnR_V0, turnR_life, h7 0]
    · rw [turnR_Vi c r hi]; exact h7 i
  · obtain ⟨h6, h7, ⟨h8, h9⟩, h10⟩ := h5 t ht
    exact ⟨h6, h7, ⟨h8, by rw [turnR_V0]; linarith⟩, by rw [turnR_W]; linarith⟩

theorem radialLaw_turnR {q μ : ℝ} {ν : Measure Radial} (c : ℝ)
    (h : RadialLaw q μ (a1 w v ρ k) ν) : RadialLaw q μ (a1 (w + c) (v + c) ρ k) (ν.map (turnR c)) := by
  obtain ⟨e, F, X, B, ⟨hP, hX, hB, hA, hs⟩, hl⟩ := h
  refine ⟨e, F, turnR c ∘ X, B, ⟨hP, (measurable_turnR c).comp hX, hB, fun t => ?_, ?_⟩, ?_⟩
  · have : (fun ω => (turnR c (X ω)).past t) = turnP c ∘ fun ω => (X ω).past t := by
      funext ω; exact past_turnR c (X ω) t
    show Measurable[F t] (fun ω => (turnR c (X ω)).past t)
    rw [this]
    exact (measurable_turnP c).comp (hA t)
  · filter_upwards [hs] with ω hω
    exact solves_turnR c hω
  · obtain ⟨hXm, hmap⟩ := hl
    refine ⟨(measurable_turnR c).comp_aemeasurable hXm, ?_⟩
    rw [← hmap, Measure.map_map (measurable_turnR c) hX]

/-- The reciprocal radial law exists and is unique. -/
theorem existsUnique_recip {q μ : ℝ} (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∃! ν, RadialLaw q μ (CircleWord.reciprocal w v ρ) ν := by
  set x := v + 2 * π - w with hxdef
  have hone : CircleWord.one w (w + x) ρ = a1 w (v + 2 * π) ρ 0 := by
    show (⟨w, [(w + x, ρ, 0)]⟩ : CircleWord) = ⟨w, [(v + 2 * π, ρ, 0)]⟩
    rw [show w + x = v + 2 * π by rw [hxdef]; ring]
  have hrec : CircleWord.reciprocal w v ρ = a1 w v ρ 1 := rfl
  have h1 : RadialLaw q μ (a1 w (v - -(2 * π)) ρ 0) (OneRadial q ρ μ w x) := by
    rw [sub_neg_eq_add, ← hone]
    exact OneUnique.radialLaw_radial hρ hx
  have h2 := radialLaw_shift (k := 1) (k' := 0) (by push_cast; ring) h1
  have key : ∀ ν, RadialLaw q μ (a1 w v ρ 1) ν → ν.map (Sh (2 * π)) = OneRadial q ρ μ w x := by
    intro ν hν
    have h3 := radialLaw_shift (c := 2 * π) (k := 0) (k' := 1) (v := v + 2 * π) (by push_cast; ring)
      (show RadialLaw q μ (a1 w (v + 2 * π - 2 * π) ρ 1) ν by rw [add_sub_cancel_right]; exact hν)
    rw [← hone] at h3
    exact OneUnique.radialLaw_unique hρ hx h3 (OneUnique.radialLaw_radial hρ hx)
  have hback : ∀ ν : Measure Radial, (ν.map (Sh (2 * π))).map (Sh (-(2 * π))) = ν := by
    intro ν
    rw [Measure.map_map (measurable_Sh _) (measurable_Sh _),
      show Sh (-(2 * π)) ∘ Sh (2 * π) = id from funext (Sh_Sh (2 * π)), Measure.map_id]
  rw [hrec]
  refine ⟨_, h2, fun ν hν => ?_⟩
  show ν = _
  rw [← hback ν, key ν hν]

theorem radialLaw_recip {q μ : ℝ} (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    RadialLaw q μ (CircleWord.reciprocal w v ρ) (radial q μ (CircleWord.reciprocal w v ρ)) :=
  Classical.epsilon_spec (existsUnique_recip hρ hx).exists

theorem radial_turn {q μ : ℝ} (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) (c : ℝ) :
    radial q μ (CircleWord.reciprocal (w + c) (v + c) ρ) =
      (radial q μ (CircleWord.reciprocal w v ρ)).map (turnR c) := by
  have hx' : (v + c) + 2 * π - (w + c) ∈ Icc 0 (2 * π) := by
    rwa [show (v + c) + 2 * π - (w + c) = v + 2 * π - w by ring]
  exact (existsUnique_recip hρ hx').unique (radialLaw_recip hρ hx')
    (radialLaw_turnR c (show RadialLaw q μ (a1 w v ρ 1) _ from radialLaw_recip hρ hx))

/-- Almost sure path facts for the reciprocal radial law. -/
theorem ae_recip {q μ : ℝ} (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), r.life = ⊤ ∧ Continuous r.W ∧
      (∀ i, Continuous (r.V i)) ∧ (∀ i, 1 ≤ i → r.V i = fun _ => 0) ∧ r.W 0 = w ∧ r.V 0 0 = v := by
  obtain ⟨e, F, X, B, ⟨hP, hX, hB, hA, hs⟩, hXm, hmap⟩ := radialLaw_recip (q := q) (μ := μ) hρ hx
  have hG : MeasurableSet {r : Radial | r.life = ⊤ ∧ Continuous r.W ∧
      (∀ i, Continuous (r.V i)) ∧ (∀ i, 1 ≤ i → r.V i = fun _ => 0) ∧ r.W 0 = w ∧ r.V 0 0 = v} := by
    have hS : MeasurableSet ({r : Radial | r.life = ⊤} ∩ (N21_3.Cset ∩ ((⋂ i : {i : ℕ // 1 ≤ i},
        ⋂ n : ℕ, {r : Radial | r.V i (TopologicalSpace.denseSeq ℝ≥0 n) = 0}) ∩
          ({r : Radial | r.W 0 = w} ∩ {r : Radial | r.V 0 0 = v})))) := by
      refine (OneUnique.measurable_life (measurableSet_singleton _)).inter
        (N21_3.measurableSet_Cset.inter ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
          RadTransfer.measurable_V _ _ (measurableSet_singleton _)).inter
          ((RadTransfer.measurable_W 0 (measurableSet_singleton _)).inter
            (RadTransfer.measurable_V 0 0 (measurableSet_singleton _)))))
    convert hS using 1
    ext r
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, N21_3.Cset, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hV =>
      and_congr_left fun _ => ⟨fun h i n => by rw [h i i.2], fun h i hi => ?_⟩
    exact Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) (hV i) continuous_const
      (by rintro _ ⟨n, rfl⟩; exact h ⟨i, hi⟩ n)
  have h0 : ∀ᵐ ω ∂e.law, B 0 ω = 0 := hB.1.toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [← hmap, ae_map_iff hXm hG]
  filter_upwards [hs, h0] with ω hω h0
  have hl := N21_3.life_eq_top_of_solves_sw (w := w) (v := v) (k := 1) hρ hω
  have hn := (solves_iff (w := w) (v := v) (ρ := ρ) (k := 1) _ _ _ _).1 hω
  unfold NF at hn
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hn
  obtain ⟨h6, h7, ⟨h8, h9⟩, h10⟩ := h5 0 (by simp)
  have hc : cotInt (G (X ω) 1) 0 = 0 := by simp [cotInt]
  rw [hc] at h9 h10
  exact ⟨hl, h1, h2, h3, by simpa [h0] using h10, by simpa using h9⟩

/-! ### Invariance of the disk evolution under full turns -/

section Full

variable (m : ℤ)

theorem cis_neg_add_turn (x : ℝ) : cis (-(x + 2 * π * m)) = cis (-x) := by
  unfold cis
  rw [show ((-(x + 2 * π * m) : ℝ) : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I +
    ((-m : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem cis_add_turn (x : ℝ) : cis (x + 2 * π * m) = cis x := by
  have := cis_neg_add_turn (-m) (-x)
  rw [show -(-x + 2 * π * ((-m : ℤ) : ℝ)) = x + 2 * π * m by push_cast; ring, neg_neg] at this
  exact this

theorem diskSol_turn (W : Angle) (t : ℝ≥0) (z : ℂ) (y : ℝ → ℂ) :
    DiskSol (fun s => W s + 2 * π * m) t z y ↔ DiskSol W t z y := by
  unfold DiskSol
  simp only [cis_neg_add_turn]

theorem radialDomain_turn (W : Angle) (t : ℝ≥0) :
    radialDomain (fun s => W s + 2 * π * m) t = radialDomain W t := by
  unfold radialDomain
  simp only [diskSol_turn]

theorem radialMap_turn (W : Angle) (t : ℝ≥0) :
    radialMap (fun s => W s + 2 * π * m) t = radialMap W t := by
  funext z
  unfold radialMap
  simp only [funext fun y => propext (diskSol_turn m W t z y)]

theorem radialInv_turn (W : Angle) (t : ℝ≥0) :
    radialInv (fun s => W s + 2 * π * m) t = radialInv W t := by
  unfold radialInv
  simp only [radialDomain_turn, radialMap_turn]

theorem radialTip_turn (W : Angle) (t : ℝ≥0) :
    radialTip (fun s => W s + 2 * π * m) t = radialTip W t := by
  unfold radialTip
  rw [radialInv_turn, cis_add_turn]

theorem poisson_turn (r : Radial) (t : ℝ≥0) :
    (turnR (2 * π * m) r).poisson t = r.poisson t := by
  funext z
  unfold Radial.poisson Radial.dom Radial.g
  show (if z ∈ radialDomain (fun s => r.W s + 2 * π * m) t then _ else _) = _
  rw [radialDomain_turn, turnR_W, cis_neg_add_turn]
  show (if _ then (radQ (radialMap (fun s => r.W s + 2 * π * m) t z * _)).re else _) = _
  rw [radialMap_turn]

theorem tip_turn (r : Radial) : (turnR (2 * π * m) r).tip = r.tip := by
  funext t; exact radialTip_turn m r.W t

theorem residual_turn (r : Radial) (t : ℝ≥0) :
    (turnR (2 * π * m) r).residual t = r.residual t := by
  unfold Radial.residual Radial.trace
  rw [tip_turn]

theorem innovation_turn (r : Radial) (c q b : ℝ) (t : ℝ≥0) :
    (turnR c r).innovation (a1 (w + c) (v + c) ρ k) q b t = r.innovation (a1 w v ρ k) q b t := by
  unfold Radial.innovation
  rw [sum_eq, sum_eq, gap_a1, gap_a1, G_turnR, turnR_W]
  show (r.W t + c - (w + c) + _) / _ - _ = (r.W t - w + _) / _ - _
  rw [show r.W t + c - (w + c) = r.W t - w by ring]
  rfl

end Full

end IGBlueprint.Lib.N21_2Fin
