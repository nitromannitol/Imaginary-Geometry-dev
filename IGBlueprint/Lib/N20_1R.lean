import IGBlueprint.Lib.N20_1G

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Node 20.1: the reciprocal start is a one-force start

The words `CircleWord.reciprocal w v ρ = ⟨w, [(v, ρ, 1)]⟩` and `CircleWord.one w (v + 2π) ρ`
have the same gap `v + 2π - w`. A radial path solves one exactly when its force coordinate moved
by `-2π` solves the other (`solves_shift`). Hence their laws correspond (`radialLaw_shift`) and
the driver laws agree (`REC`).
-/

namespace IGBlueprint.Lib.N20_1R

open IGBlueprint IGBlueprint.Lib

/-- A one-mark word with `k` turns. -/
def a1 (w v ρ : ℝ) (k : ℤ) : CircleWord := ⟨w, [(v, ρ, k)]⟩

variable {w v ρ : ℝ} {k : ℤ}

theorem idx_eq (i : (a1 w v ρ k).Idx) : i = ⟨0, Nat.one_pos⟩ :=
  Fin.ext (by have := i.isLt; simp [a1] at this; omega)

theorem sum_eq (f : (a1 w v ρ k).Idx → ℝ) : ∑ i, f i = f ⟨0, Nat.one_pos⟩ :=
  Fintype.sum_eq_single _ fun i hi => absurd (idx_eq i) hi

theorem atCut_a1 (r : Radial) (t : ℝ≥0) :
    r.atCut (a1 w v ρ k) t = a1 (r.W t) (r.V 0 t) ρ k := rfl

/-- The gap of the single mark. -/
def G (r : Radial) (k : ℤ) (t : ℝ≥0) : ℝ := r.V 0 t + 2 * π * (k : ℝ) - r.W t

theorem gap_a1 (r : Radial) (i : (a1 w v ρ k).Idx) : r.gap (a1 w v ρ k) i = G r k := by
  rw [idx_eq i]; rfl

theorem ordered_a1 {w' v' : ℝ} :
    (a1 w' v' ρ k).ordered ↔ v' + 2 * π * (k : ℝ) - w' ∈ Icc 0 (2 * π) := by
  constructor
  · intro h; exact h.2 ⟨0, Nat.one_pos⟩
  · intro h
    refine ⟨fun i j _ => by rw [idx_eq i, idx_eq j], fun i => ?_⟩
    rw [idx_eq i]; exact h

theorem killed_a1 {w' v' : ℝ} :
    (a1 w' v' ρ k).killed ↔
      (if v' + 2 * π * (k : ℝ) - w' = 0 then ρ else 0) ≤ -2 ∨
        (if v' + 2 * π * (k : ℝ) - w' = 2 * π then ρ else 0) ≤ -2 := by
  unfold CircleWord.killed CircleWord.atGap
  rw [sum_eq, sum_eq]
  rfl

/-- The solution condition for a one-mark word, in normal form. -/
def NF (r : Radial) (q μ w v ρ : ℝ) (k : ℤ) (B : Angle) (c : ℝ) : Prop :=
  (Continuous r.W ∧ (∀ i, Continuous (r.V i)) ∧ (∀ i, 1 ≤ i → r.V i = fun _ => 0) ∧
    ∀ t : ℝ≥0, r.life ≤ (t : ℝ≥0∞) →
      r.W t = r.W r.life.toNNReal ∧ ∀ i, r.V i t = r.V i r.life.toNNReal) ∧
  ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life →
    G r k t ∈ Icc 0 (2 * π) ∧
    (((if G r k t = 0 then ρ else 0) ≤ -2 ∨ (if G r k t = 2 * π then ρ else 0) ≤ -2) ↔
      (t : ℝ≥0∞) = r.life) ∧
    (noCollisionTime (G r k) t ∧ r.V 0 t + c = v + cotInt (G r k) t) ∧
    r.W t = w + Real.sqrt q * B t + q * μ * t - ρ * cotInt (G r k) t / 2

theorem solves_iff (r : Radial) (q μ : ℝ) (B : Angle) :
    r.solves q μ (a1 w v ρ k) B ↔ NF r q μ w v ρ k B 0 := by
  unfold Radial.solves Radial.frozen NF
  simp only [atCut_a1, ordered_a1, killed_a1, gap_a1, add_zero]
  have hG : ∀ t, r.V 0 t + 2 * π * (k : ℝ) - r.W t = G r k t := fun t => rfl
  simp only [hG]
  have hall : ∀ P : (a1 w v ρ k).Idx → Prop, (∀ i, P i) ↔ P ⟨0, Nat.one_pos⟩ :=
    fun P => ⟨fun h => h _, fun h i => by rw [idx_eq i]; exact h⟩
  refine and_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    ⟨fun h i hi => h i hi, fun h i hi => h i hi⟩ Iff.rfl))) (forall_congr' fun t =>
      imp_congr_right fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
  · exact (hall _).trans Iff.rfl
  · rw [sum_eq]; rfl

/-- Move the force coordinate by `c`. -/
def Sh (c : ℝ) (r : Radial) : Radial :=
  ⟨r.W, fun i => if i = 0 then fun t => r.V 0 t + c else r.V i, r.life⟩

theorem Sh_Sh (c : ℝ) (r : Radial) : Sh (-c) (Sh c r) = r := by
  cases r
  simp only [Sh, Radial.mk.injEq, true_and, and_true]
  funext i t
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

theorem G_Sh (c : ℝ) (r : Radial) (k : ℤ) : G (Sh c r) k = fun t => r.V 0 t + c + 2 * π * (k : ℝ) - r.W t := by
  funext t; simp [G, Sh]

theorem NF_Sh {r : Radial} {q μ : ℝ} {B : Angle} {c d : ℝ} {k k' : ℤ}
    (hk : c + 2 * π * (k : ℝ) = 2 * π * (k' : ℝ)) :
    NF (Sh c r) q μ w v ρ k B d ↔ NF r q μ w v ρ k' B (c + d) := by
  have hG : G (Sh c r) k = G r k' := by
    rw [G_Sh]; funext t; simp only [G]; linarith [hk]
  unfold NF
  rw [hG]
  have hW : (Sh c r).W = r.W := rfl
  have hl : (Sh c r).life = r.life := rfl
  have hV0 : ∀ t, (Sh c r).V 0 t = r.V 0 t + c := fun t => by simp [Sh]
  have hVi : ∀ i, i ≠ 0 → (Sh c r).V i = r.V i := fun i hi => by simp [Sh, hi]
  simp only [hW, hl, hV0, add_assoc]
  refine and_congr (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))) Iff.rfl
  · constructor
    · intro h i
      by_cases hi : i = 0
      · subst hi
        have h0 : Continuous fun t => r.V 0 t + c := by
          have := h 0; rwa [show (Sh c r).V 0 = fun t => r.V 0 t + c by simp [Sh]] at this
        exact (h0.add (continuous_const : Continuous fun _ : ℝ≥0 => -c)).congr fun t => by simp
      · rw [← hVi i hi]; exact h i
    · intro h i
      by_cases hi : i = 0
      · subst hi
        rw [show (Sh c r).V 0 = fun t => r.V 0 t + c by simp [Sh]]
        exact (h 0).add continuous_const
      · rw [hVi i hi]; exact h i
  · exact forall_congr' fun i => imp_congr_right fun hi => by
      rw [hVi i (by omega)]
  · refine forall_congr' fun t => imp_congr_right fun _ => and_congr Iff.rfl ?_
    constructor
    · intro h i
      by_cases hi : i = 0
      · subst hi; have := h 0; rw [hV0, hV0] at this; linarith
      · have := h i; rwa [hVi i hi] at this
    · intro h i
      by_cases hi : i = 0
      · subst hi; rw [hV0, hV0, h 0]
      · rw [hVi i hi]; exact h i

/-- The past of a moved path is a measurable function of the past. -/
def shP (c : ℝ) (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) :
    (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ :=
  (p.1, fun i => if i = 0 then fun s => p.2.1 0 s + c else p.2.1 i, p.2.2)

theorem measurable_shP (c : ℝ) : Measurable (shP c) := by
  refine measurable_fst.prodMk (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    exact Measurable.of_eval fun s => by fun_prop
  · simp only [if_neg hi]
    exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)

theorem past_Sh (c : ℝ) (r : Radial) (t : ℝ≥0) : (Sh c r).past t = shP c (r.past t) := by
  simp only [Radial.past, shP, Sh]
  congr 2
  funext i
  by_cases hi : i = 0 <;> simp [hi]

theorem measurable_Sh (c : ℝ) : Measurable (Sh c) := by
  have hobs := RadTransfer.measurable_obs
  have hcont : ∀ r : Radial, (Continuous (Sh c r).W ∧ ∀ i, Continuous ((Sh c r).V i)) ↔
      (Continuous r.W ∧ ∀ i, Continuous (r.V i)) := fun r => by
    refine and_congr Iff.rfl ⟨fun h i => ?_, fun h i => ?_⟩
    · by_cases hi : i = 0
      · subst hi
        have h0 : Continuous fun t => r.V 0 t + c := by
          have := h 0; rwa [show (Sh c r).V 0 = fun t => r.V 0 t + c by simp [Sh]] at this
        exact (h0.add (continuous_const : Continuous fun _ : ℝ≥0 => -c)).congr fun t => by simp
      · have := h i; simpa [Sh, hi] using this
    · by_cases hi : i = 0
      · subst hi
        rw [show (Sh c r).V 0 = fun t => r.V 0 t + c by simp [Sh]]
        exact (h 0).add continuous_const
      · simpa [Sh, hi] using h i
  have hm : Measurable fun r : Radial => ((Sh c r).W, (Sh c r).V, (Sh c r).life,
      decide (Continuous (Sh c r).W ∧ ∀ i, Continuous ((Sh c r).V i))) := by
    have e : (fun r : Radial => ((Sh c r).W, (Sh c r).V, (Sh c r).life,
        decide (Continuous (Sh c r).W ∧ ∀ i, Continuous ((Sh c r).V i)))) =
        (fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
          ((shP c (p.1, p.2.1, p.2.2.1)).1, (shP c (p.1, p.2.1, p.2.2.1)).2.1, p.2.2.1, p.2.2.2)) ∘
        (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := by
      funext r
      simp only [Function.comp_apply, shP, Prod.mk.injEq]
      refine ⟨rfl, ?_, rfl, ?_⟩
      · funext i; by_cases hi : i = 0 <;> simp [Sh, hi]
      · simp only [hcont]
    rw [e]
    refine Measurable.comp ?_ hobs
    have h3 : Measurable fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
        (p.1, p.2.1, p.2.2.1) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    exact (measurable_fst.comp ((measurable_shP c).comp h3)).prodMk
      ((measurable_fst.comp (measurable_snd.comp ((measurable_shP c).comp h3))).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact hm hT

/-- **Transport of radial laws** between one-mark words whose gaps agree. -/
theorem radialLaw_shift {q μ c : ℝ} {k k' : ℤ} {ν : Measure Radial}
    (hk : c + 2 * π * (k : ℝ) = 2 * π * (k' : ℝ)) (h : RadialLaw q μ (a1 w (v - c) ρ k') ν) :
    RadialLaw q μ (a1 w v ρ k) (ν.map (Sh c)) := by
  obtain ⟨e, F, X, B, ⟨hP, hX, hB, hA, hs⟩, hl⟩ := h
  refine ⟨e, F, Sh c ∘ X, B, ⟨hP, (measurable_Sh c).comp hX, hB, fun t => ?_, ?_⟩, ?_⟩
  · have : (fun ω => (Sh c (X ω)).past t) = shP c ∘ fun ω => (X ω).past t := by
      funext ω; exact past_Sh c (X ω) t
    show Measurable[F t] (fun ω => (Sh c (X ω)).past t)
    rw [this]
    exact (measurable_shP c).comp (hA t)
  · filter_upwards [hs] with ω hω
    rw [solves_iff] at hω ⊢
    refine (NF_Sh hk).2 ?_
    unfold NF at hω ⊢
    refine ⟨hω.1, fun t ht => ?_⟩
    obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hω.2 t ht
    exact ⟨h1, h2, ⟨h3, by linarith⟩, h5⟩
  · obtain ⟨hXm, hmap⟩ := hl
    refine ⟨(measurable_Sh c).comp_aemeasurable hXm, ?_⟩
    rw [← hmap, Measure.map_map (measurable_Sh c) hX]

theorem measurable_W : Measurable fun r : Radial => r.W :=
  measurable_fst.comp RadTransfer.measurable_obs

/-- **(REC)**: the reciprocal start has the driver law of the one-force start with the same gap. -/
theorem REC (q ρ μ w v : ℝ) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    (radial q μ (CircleWord.reciprocal w v ρ)).map Radial.W =
      (OneRadial q ρ μ w (v + 2 * π - w)).map Radial.W := by
  set x := v + 2 * π - w with hxdef
  have hone : CircleWord.one w (w + x) ρ = a1 w (v + 2 * π) ρ 0 := by
    show (⟨w, [(w + x, ρ, 0)]⟩ : CircleWord) = ⟨w, [(v + 2 * π, ρ, 0)]⟩
    rw [show w + x = v + 2 * π by rw [hxdef]; ring]
  have hrec : CircleWord.reciprocal w v ρ = a1 w v ρ 1 := rfl
  have h1 : RadialLaw q μ (a1 w (v - -(2 * π)) ρ 0) (OneRadial q ρ μ w x) := by
    rw [sub_neg_eq_add, ← hone]; exact OneUnique.radialLaw_radial hρ hx
  have h2 := radialLaw_shift (k := 1) (k' := 0) (by push_cast; ring) h1
  have hR : RadialLaw q μ (a1 w v ρ 1) (radial q μ (CircleWord.reciprocal w v ρ)) := by
    rw [hrec]; exact Classical.epsilon_spec ⟨_, h2⟩
  have h3 := radialLaw_shift (c := 2 * π) (k := 0) (k' := 1) (v := v + 2 * π) (by push_cast; ring)
    (show RadialLaw q μ (a1 w (v + 2 * π - 2 * π) ρ 1) _ by rw [add_sub_cancel_right]; exact hR)
  rw [← hone] at h3
  have hu := OneUnique.radialLaw_unique hρ hx h3 (OneUnique.radialLaw_radial hρ hx)
  unfold OneRadial
  rw [← hu, Measure.map_map measurable_W (measurable_Sh _)]
  rfl

end IGBlueprint.Lib.N20_1R
