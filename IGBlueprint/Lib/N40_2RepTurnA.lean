import IGBlueprint.Lib.N40_2RepStep
import IGBlueprint.Lib.N21_2FinShift

/-!
# Node 40.2, repaired form: turning a word with many places, the radial law

`tw c a` moves the driver and all places of `a` by `c`, `turnA n c r` the driver and the first `n` places of a radial path.
`radial_tw`: the radial law of `tw c a` is the image of the radial law of `a`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor

variable {a : CircleWord} {c q μ : ℝ} {n : ℕ} {r : Radial}

def tw (c : ℝ) (a : CircleWord) : CircleWord := ⟨a.w + c, a.data.map fun x => (x.1 + c, x.2)⟩

theorem len_tw (c : ℝ) (a : CircleWord) : (tw c a).data.length = a.data.length := by simp [tw]

/-- The same place. -/
def ix (c : ℝ) (a : CircleWord) : (tw c a).Idx ≃ a.Idx := finCongr (len_tw c a)

theorem ix_val (i : (tw c a).Idx) : (ix c a i).val = i.val := rfl

theorem get_tw (i : (tw c a).Idx) : (tw c a).data.get i = ((a.data.get (ix c a i)).1 + c, (a.data.get (ix c a i)).2) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  exact List.getElem_map _

theorem idx_lt (i : (tw c a).Idx) : i.val < a.data.length := i.2.trans_eq (len_tw c a)

theorem v_tw (i : (tw c a).Idx) : (tw c a).v i = a.v (ix c a i) + c := by unfold CircleWord.v; rw [get_tw]
theorem ρ_tw (i : (tw c a).Idx) : (tw c a).ρ i = a.ρ (ix c a i) := by unfold CircleWord.ρ; rw [get_tw]
theorem turns_tw (i : (tw c a).Idx) : (tw c a).turns i = a.turns (ix c a i) := by unfold CircleWord.turns; rw [get_tw]
theorem offset_tw (i : (tw c a).Idx) : (tw c a).offset i = a.offset (ix c a i) := by
  unfold CircleWord.offset; rw [turns_tw]
theorem gap_tw (i : (tw c a).Idx) : (tw c a).gap i = a.gap (ix c a i) := by
  unfold CircleWord.gap; rw [v_tw, offset_tw]; show _ - (a.w + c) = _; ring

theorem sum_tw (f : (tw c a).Idx → ℝ) (g : a.Idx → ℝ) (h : ∀ i, f i = g (ix c a i)) : ∑ i, f i = ∑ i, g i :=
  Fintype.sum_equiv (ix c a) f g h

theorem total_tw : (tw c a).total = a.total := sum_tw _ _ ρ_tw

theorem strength_tw : (tw c a).strength q = a.strength q := by unfold CircleWord.strength; rw [total_tw]

theorem ordered_tw : (tw c a).ordered ↔ a.ordered := by
  constructor
  · intro h
    refine ⟨fun i k hik => ?_, fun i => ?_⟩
    · have hm : Monotone (tw c a).gap := h.1
      have h1 := hm (a := (ix c a).symm i) (b := (ix c a).symm k) hik
      rwa [gap_tw, gap_tw, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    · have h1 := h.2 ((ix c a).symm i)
      rwa [gap_tw, Equiv.apply_symm_apply] at h1
  · intro h
    exact ⟨fun i k hik => by rw [gap_tw, gap_tw]; exact h.1 hik, fun i => by rw [gap_tw]; exact h.2 _⟩

theorem atGap_tw (x : ℝ) : (tw c a).atGap x = a.atGap x := by
  unfold CircleWord.atGap
  exact sum_tw _ (fun i => if a.gap i = x then a.ρ i else 0) fun i => by rw [gap_tw, ρ_tw]

theorem killed_tw : (tw c a).killed ↔ a.killed := by unfold CircleWord.killed; rw [atGap_tw, atGap_tw]

/-- Move the driver and the first `n` places. -/
def turnA (n : ℕ) (c : ℝ) (r : Radial) : Radial :=
  ⟨fun t => r.W t + c, fun i t => if i < n then r.V i t + c else r.V i t, r.life⟩

theorem turnA_V {i : ℕ} (h : i < n) (t : ℝ≥0) : (turnA n c r).V i t = r.V i t + c := ite_eq_left h
theorem turnA_V' {i : ℕ} (h : ¬ i < n) : (turnA n c r).V i = r.V i := funext fun _ => ite_eq_right h

theorem turnA_turnA (c d : ℝ) (r : Radial) : turnA n d (turnA n c r) = turnA n (c + d) r := by
  cases r
  simp only [turnA, Radial.mk.injEq, and_true, add_assoc, true_and]
  funext i t
  by_cases hi : i < n <;> simp [hi, add_assoc]

theorem turnA_zero (r : Radial) : turnA n 0 r = r := by
  cases r
  simp only [turnA, Radial.mk.injEq, and_true, add_zero, true_and]
  funext i t
  by_cases hi : i < n <;> simp [hi]

theorem tw_tw (c d : ℝ) (a : CircleWord) : tw d (tw c a) = tw (c + d) a := by
  unfold tw; simp [add_assoc, Function.comp_def]

theorem tw_zero (a : CircleWord) : tw 0 a = a := by unfold tw; simp

theorem atCut_turnA (t : ℝ≥0) : (turnA a.data.length c r).atCut (tw c a) t = tw c (r.atCut a t) := by
  unfold Radial.atCut
  show (⟨_, _⟩ : CircleWord) = ⟨_, _⟩
  congr 1
  refine List.ext_getElem (by simp [tw]) fun i h1 h2 => ?_
  have hi : i < a.data.length := by simpa using h2
  have hi' : i < (tw c a).data.length := by rw [len_tw]; exact hi
  have e1 := ρ_tw (c := c) (a := a) ⟨i, hi'⟩
  have e2 := turns_tw (c := c) (a := a) ⟨i, hi'⟩
  simp only [List.getElem_ofFn, List.getElem_map]
  rw [turnA_V hi, e1, e2]; rfl

/-- The action on the past. -/
def turnQ (n : ℕ) (c : ℝ) (z : PastR) : PastR :=
  (fun s => z.1 s + c, fun i s => if i < n then z.2.1 i s + c else z.2.1 i s, z.2.2)

theorem measurable_shiftV (n : ℕ) (c : ℝ) :
    Measurable fun V : ℕ → ℝ≥0 → ℝ => fun (i : ℕ) (s : ℝ≥0) => if i < n then V i s + c else V i s := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
  have h : Measurable fun V : ℕ → ℝ≥0 → ℝ => V i s := (measurable_pi_apply s).comp (measurable_pi_apply i)
  by_cases hi : i < n
  · simp only [hi, ite_true]; exact h.add_const c
  · simp only [hi, ite_false]; exact h

theorem measurable_turnQ (n : ℕ) (c : ℝ) : Measurable (turnQ n c) :=
  (Measurable.of_eval fun s => by fun_prop).prodMk
    (((measurable_shiftV n c).comp measurable_snd.fst).prodMk measurable_snd.snd)

theorem past_turnA (t : ℝ≥0) : (turnA n c r).past t = turnQ n c (r.past t) := rfl

theorem continuous_turnA_iff : (Continuous (turnA n c r).W ∧ ∀ i, Continuous ((turnA n c r).V i)) ↔
    (Continuous r.W ∧ ∀ i, Continuous (r.V i)) := by
  have hs : ∀ f : ℝ≥0 → ℝ, Continuous (fun t => f t + c) ↔ Continuous f := fun f =>
    ⟨fun h => (h.add (continuous_const : Continuous fun _ : ℝ≥0 => -c)).congr fun t => by simp,
      fun h => h.add continuous_const⟩
  refine and_congr (hs _) (forall_congr' fun i => ?_)
  by_cases hi : i < n
  · rw [show (turnA n c r).V i = fun t => r.V i t + c from funext (turnA_V hi), hs]
  · rw [turnA_V' hi]

theorem measurable_turnA (n : ℕ) (c : ℝ) : Measurable (turnA n c) := by
  have hobs := RadTransfer.measurable_obs
  have hm : Measurable fun r : Radial => ((turnA n c r).W, (turnA n c r).V, (turnA n c r).life,
      decide (Continuous (turnA n c r).W ∧ ∀ i, Continuous ((turnA n c r).V i))) := by
    have e : (fun r : Radial => ((turnA n c r).W, (turnA n c r).V, (turnA n c r).life,
        decide (Continuous (turnA n c r).W ∧ ∀ i, Continuous ((turnA n c r).V i)))) =
        (fun z : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
          ((fun s => z.1 s + c, fun i s => if i < n then z.2.1 i s + c else z.2.1 i s, z.2.2.1, z.2.2.2) :
            (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool)) ∘
        (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := by
      funext r
      simp only [Function.comp_apply, Prod.mk.injEq]
      exact ⟨rfl, rfl, rfl, decide_eq_decide.2 continuous_turnA_iff⟩
    rw [e]
    refine Measurable.comp ?_ hobs
    exact (Measurable.of_eval fun s => by fun_prop).prodMk
      (((measurable_shiftV n c).comp measurable_snd.fst).prodMk measurable_snd.snd)
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact hm hT

theorem gap_turnA (i : (tw c a).Idx) : (turnA a.data.length c r).gap (tw c a) i = r.gap a (ix c a i) := by
  funext t
  unfold Radial.gap
  rw [turnA_V (idx_lt i), offset_tw]
  show _ - (r.W t + c) = r.V i.val t + _ - _; ring

theorem solves_turnA {B : Angle} (h : r.solves q μ a B) : (turnA a.data.length c r).solves q μ (tw c a) B := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hc := (continuous_turnA_iff (n := a.data.length) (c := c)).2 ⟨h1, h2⟩
  refine ⟨⟨hc.1, hc.2, fun i hi => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · rw [len_tw] at hi; rw [turnA_V' (by omega)]; exact h3 i hi
  · obtain ⟨h6, h7⟩ := h4 t ht
    refine ⟨congrArg (· + c) h6, fun i => ?_⟩
    show (if _ then _ else _) = if _ then r.V i _ + c else r.V i _
    rw [h7 i]; rfl
  · obtain ⟨h6, h7, h8, h10⟩ := h5 t ht
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [atCut_turnA]; exact ordered_tw.2 h6
    · rw [atCut_turnA, killed_tw]; exact h7
    · rw [gap_turnA]; exact (h8 _).1
    · rw [gap_turnA, v_tw, turnA_V (idx_lt i)]
      have := (h8 (ix c a i)).2
      rw [ix_val] at this
      rw [this]; ring
    · rw [sum_tw _ (fun i => a.ρ i * cotInt (r.gap a i) t) fun i => by rw [gap_turnA, ρ_tw]]
      show r.W t + c = a.w + c + _ + _ - _
      rw [h10]; ring

theorem radialLaw_turnA {ν : Measure Radial} (c : ℝ) (h : RadialLaw q μ a ν) :
    RadialLaw q μ (tw c a) (ν.map (turnA a.data.length c)) := by
  obtain ⟨e, F, X, B, ⟨hP, hX, hB, hA, hs⟩, hl⟩ := h
  refine ⟨e, F, turnA a.data.length c ∘ X, B, ⟨hP, (measurable_turnA _ c).comp hX, hB, fun t => ?_, ?_⟩, ?_⟩
  · have : (fun ω => (turnA a.data.length c (X ω)).past t) = turnQ a.data.length c ∘ fun ω => (X ω).past t := rfl
    show Measurable[F t] (fun ω => (turnA a.data.length c (X ω)).past t)
    rw [this]
    exact (measurable_turnQ _ c).comp (hA t)
  · filter_upwards [hs] with ω hω
    exact solves_turnA hω
  · obtain ⟨hXm, hmap⟩ := hl
    refine ⟨(measurable_turnA _ c).comp_aemeasurable hXm, ?_⟩
    rw [← hmap, Measure.map_map (measurable_turnA _ c) hX]

theorem radial_spec (hq : 0 < q) (ha : a.ordered) : RadialLaw q μ a (radial q μ a) :=
  Classical.epsilon_spec (N21_1Pair.existsUnique_radialLaw_all hq ha).exists

theorem radial_tw (hq : 0 < q) (ha : a.ordered) (c : ℝ) :
    radial q μ (tw c a) = (radial q μ a).map (turnA a.data.length c) :=
  N21_1Pair.radialLaw_unique hq (radial_spec hq (ordered_tw.2 ha)) (radialLaw_turnA c (radial_spec hq ha))

/-! ### Full turns -/

variable (m : ℤ)

theorem poisson_turnA (r : Radial) (t : ℝ≥0) : (turnA n (2 * π * m) r).poisson t = r.poisson t :=
  N21_2Fin.poisson_turn m r t

theorem inv_turnA (r : Radial) : (turnA n (2 * π * m) r).inv = r.inv := by
  funext t; exact N21_2Fin.radialInv_turn m r.W t

theorem tip_turnA (r : Radial) : (turnA n (2 * π * m) r).tip = r.tip := N21_2Fin.tip_turn m r

theorem residual_turnA (r : Radial) (t : ℝ≥0) : (turnA n (2 * π * m) r).residual t = r.residual t :=
  N21_2Fin.residual_turn m r t

theorem innovation_turnA (r : Radial) (q b : ℝ) (t : ℝ≥0) :
    (turnA a.data.length c r).innovation (tw c a) q b t = r.innovation a q b t := by
  unfold Radial.innovation
  rw [sum_tw _ (fun i => a.ρ i * cotInt (r.gap a i) t) fun i => by rw [gap_turnA, ρ_tw]]
  show (r.W t + c - (a.w + c) + _) / _ - _ = _
  rw [show r.W t + c - (a.w + c) = r.W t - a.w by ring]

theorem harmonic_tw (hq : 0 < q) (C : ℝ) (z : ℂ) :
    (tw (2 * π * m) a).harmonic q C z = a.harmonic q C z - m * ((a.total + 2) * π / Real.sqrt q) := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  unfold CircleWord.harmonic
  rw [sum_tw _ (fun i => a.ρ i * a.v i + a.ρ i * (2 * π * m)) fun i => by rw [v_tw, ρ_tw]; ring,
    sum_tw _ (fun i => a.ρ i / Real.sqrt q * (1 - z * cis (-a.v i)).arg) fun i => by
      rw [v_tw, ρ_tw, N21_2Fin.cis_neg_add_turn], Finset.sum_add_distrib, ← Finset.sum_mul]
  show C - (a.w + 2 * π * m + _) / _ - 2 / _ * (1 - z * cis (-(a.w + 2 * π * m))).arg - _ = _
  rw [N21_2Fin.cis_neg_add_turn]
  unfold CircleWord.total
  field_simp
  ring

end IGBlueprint.Lib.N40_2Rep
