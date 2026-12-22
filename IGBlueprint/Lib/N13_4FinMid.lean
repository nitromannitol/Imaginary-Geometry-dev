import IGBlueprint.Lib.N13_4FinTrf
import IGBlueprint.Lib.N10_3FinFar

/-!
# Node 13.4: the law of the middle piece when the stubs shrink

`mid_lim`: a word has on each side one mark that tends to the origin, marks that converge to distinct points of the
side, and one mark that tends to infinity. Its chordal law converges to the law of the word with the first mark at
the origin and without the last one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N8_2Fin (U)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### Tests -/

theorem approx_tendsto {a : ℕ → ℝ≥0∞} {a' : ℝ≥0∞} (ha' : a' ≠ ⊤) (h : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → ∃ (b : ℕ → ℝ≥0∞)
    (b' : ℝ≥0∞), Tendsto b atTop (𝓝 b') ∧ a' ≤ b' + ε ∧ b' ≤ a' + ε ∧ ∀ᶠ n in atTop, a n ≤ b n + ε ∧ b n ≤ a n + ε) :
    Tendsto a atTop (𝓝 a') := by
  refine (ENNReal.tendsto_nhds ha').2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact .of_forall fun n => ⟨by simp, by simp⟩
  have h3 : ε / 3 + ε / 3 + ε / 3 = ε := ENNReal.add_thirds ε
  have h30 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  have h3t : ε / 3 ≠ ⊤ := fun h => hε' (by rw [← h3, h]; simp)
  obtain ⟨b, b', hb, h1, h2, h4⟩ := h (ε / 3) h30 h3t
  have hbt : b' ≠ ⊤ := (h2.trans_lt (ENNReal.add_lt_top.2 ⟨ha'.lt_top, h3t.lt_top⟩)).ne
  filter_upwards [h4, (ENNReal.tendsto_nhds hbt).1 hb (ε / 3) h30] with n hn hn'
  refine ⟨tsub_le_iff_right.2 ?_, ?_⟩
  · calc a' ≤ b' + ε / 3 := h1
      _ ≤ b n + ε / 3 + ε / 3 := by gcongr; exact tsub_le_iff_right.1 hn'.1
      _ ≤ a n + ε / 3 + ε / 3 + ε / 3 := by gcongr; exact hn.2
      _ = a n + ε := by rw [add_assoc, add_assoc, ← add_assoc (ε / 3), h3]
  · calc a n ≤ b n + ε / 3 := hn.1
      _ ≤ b' + ε / 3 + ε / 3 := by gcongr; exact hn'.2
      _ ≤ a' + ε / 3 + ε / 3 + ε / 3 := by gcongr
      _ = a' + ε := by rw [add_assoc, add_assoc, ← add_assoc (ε / 3), h3]

theorem test_real {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞} (T : N10_3Fin.Test Φ M) (μ : Measure Curve) [IsProbabilityMeasure μ] :
    ∫⁻ c, Φ c ∂μ = ENNReal.ofReal (∫ c, (Φ c).toReal ∂μ) := by
  have ht : ∀ c, Φ c ≠ ⊤ := fun c => ((T.bdd c).trans_lt T.fin.lt_top).ne
  rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound T.meas.ennreal_toReal.aestronglyMeasurable M.toReal
    (.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_mono T.fin (T.bdd c)))
    (.of_forall fun c => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun c => (ENNReal.ofReal_toReal (ht c)).symm

/-- Convergence of the tests gives convergence against bounded Lipschitz functions. -/
theorem lip_of_test {ν : ℕ → Measure Curve} {ν' : Measure Curve} [∀ n, IsProbabilityMeasure (ν n)]
    [IsProbabilityMeasure ν'] (h : ∀ (Φ : Curve → ℝ≥0∞) (M : ℝ≥0∞), N10_3Fin.Test Φ M →
      Tendsto (fun n => ∫⁻ c, Φ c ∂ν n) atTop (𝓝 (∫⁻ c, Φ c ∂ν'))) {g : Curve → ℝ} (hg : LipT g) :
    Tendsto (fun n => ∫ c, g c ∂ν n) atTop (𝓝 (∫ c, g c ∂ν')) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hg
  have h0 : ∀ c, 0 ≤ g c + C := fun c => by linarith [(abs_le.1 (hC c)).1]
  have T : N10_3Fin.Test (fun c => ENNReal.ofReal (g c + C)) (ENNReal.ofReal (C + C)) := by
    refine ⟨ENNReal.continuous_ofReal.comp (hK.continuous.add continuous_const), fun ε hε => ?_, fun c =>
      ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hC c)).2]), ENNReal.ofReal_ne_top⟩
    obtain ⟨η, hη0, hη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hη0' : (0 : ℝ) < η := by exact_mod_cast hη0
    refine ⟨η / (K + 1), by positivity, fun a b hab => ?_⟩
    have h1 : g a ≤ g b + η := by
      have h2 := hK.dist_le_mul a b
      rw [Real.dist_eq] at h2
      have h3 : (K : ℝ) * dist a b ≤ η := by
        calc (K : ℝ) * dist a b ≤ (K + 1) * (η / (K + 1)) :=
              mul_le_mul (by linarith) hab dist_nonneg (by positivity)
          _ = η := by field_simp
      linarith [(abs_le.1 h2).2]
    refine le_trans ?_ (add_le_add le_rfl hη.le)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (h0 b) η.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have e : ∀ (ρ : Measure Curve) [IsProbabilityMeasure ρ],
      (∫⁻ c, ENNReal.ofReal (g c + C) ∂ρ).toReal = ∫ c, g c ∂ρ + C := fun ρ _ => by
    have hi : Integrable g ρ := Integrable.of_bound hK.continuous.measurable.aestronglyMeasurable C (.of_forall hC)
    have h1 := ofReal_integral_eq_lintegral_ofReal (f := fun c => g c + C) (hi.add (integrable_const C)) (.of_forall h0)
    rw [← h1, ENNReal.toReal_ofReal (integral_nonneg h0), integral_add hi (integrable_const C)]
    simp
  have h1 := h _ _ T
  have h2 : ∫⁻ c, ENNReal.ofReal (g c + C) ∂ν' ≠ ⊤ := by
    have h1 := ofReal_integral_eq_lintegral_ofReal (f := fun c => g c + C)
      ((Integrable.of_bound (μ := ν') hK.continuous.measurable.aestronglyMeasurable C
        (.of_forall hC)).add (integrable_const C)) (.of_forall h0)
    rw [← h1]
    exact ENNReal.ofReal_ne_top
  have h3 := (ENNReal.tendsto_toReal h2).comp h1
  have h4 := h3.sub_const C
  simp only [Function.comp_apply, e, add_sub_cancel_right] at h4
  exact h4

/-! ### Words given by partial sums -/

variable {m : Side → ℕ}

/-- Strictly ordered positions; the first one may be the origin. -/
structure Str (x : Arr m) : Prop where
  ray : ∀ s i, x s i ∈ s.ray ∨ x s i = 0
  mono : ∀ s, StrictMono fun i => |x s i|

theorem Str.pls {x : Arr m} (h : Str x) : Pls x := fun s =>
  ⟨fun i => by
    rcases h.ray s i with h1 | h1
    · exact le_of_lt h1
    · rw [h1, mul_zero], (h.mono s).monotone⟩

/-- The weights with given partial sums. -/
def jw (B : ∀ s, Fin (m s + 1) → ℝ) : Arr m := fun s => jmp (B s)

theorem cum_jw {x : Arr m} (hx : Str x) {B : ∀ s, Fin (m s + 1) → ℝ} (h0 : ∀ s, B s 0 = 0) (s : Side) (r : ℝ) :
    ∃ j, (wdA x (jw B)).cum s r = B s j := by
  obtain ⟨j, hj⟩ := initial (hx.mono s) r
  refine ⟨j, ?_⟩
  rw [cum_wdA, Finset.sum_congr rfl fun i _ => if_congr (hj i) rfl rfl]
  exact (tele (B s) j).trans (by rw [h0, sub_zero])

theorem av_jw {k : ℝ} {x : Arr m} (hx : Str x) {B : ∀ s, Fin (m s + 1) → ℝ} (h0 : ∀ s, B s 0 = 0)
    (hB : ∀ s j, avoid k ≤ B s j) : Av k (wdA x (jw B)) :=
  ⟨ordered_wdA hx.pls _, fun s r _ => by obtain ⟨j, hj⟩ := cum_jw hx h0 s r; rw [hj]; exact hB s j⟩

theorem bdd_jw {k : ℝ} (hk : ordinary k) {x : Arr m} (hx : Str x) {B : ∀ s, Fin (m s + 1) → ℝ} (h0 : ∀ s, B s 0 = 0)
    (hB : ∀ s j, avoid k ≤ B s j) {C : ℝ} (hC : ∀ s j, |B s j| ≤ C) :
    N10_3Fin.Bdd (avoid k) C (wdA x (jw B)) :=
  ⟨(av_jw hx h0 hB).legal hk, (av_jw hx h0 hB).2, fun s r _ => by
    obtain ⟨j, hj⟩ := cum_jw hx h0 s r; rw [hj]; exact hC s j⟩

theorem absMass_ofFn {n : ℕ} (x ρ : Fin n → ℝ) : N6_1.absMass (List.ofFn fun i => (x i, ρ i)) = ∑ i, |ρ i| := by
  rw [N8_2Fin.absMass_eq, List.map_ofFn, List.sum_ofFn]
  rfl

theorem stat_jw {x : Arr m} (hx : Str x) {B B' : ∀ s, Fin (m s + 1) → ℝ} (h0 : ∀ s, B s 0 = B' s 0)
    (h1 : ∀ s, B s (Fin.last _) = B' s (Fin.last _)) (hd : ∀ s i, jmp (B s) i ≠ jmp (B' s) i → x s i ≠ 0) (s : Side) :
    Stat (x s) (jw B s) (jw B' s) := by
  refine ⟨?_, fun i hi => ⟨hd s i hi, fun j hj he => hj ?_⟩⟩
  · show ∑ i, jmp (B' s) i = ∑ i, jmp (B s) i
    rw [tele_all, tele_all, h0, h1]
  · exact (hx.mono s).injective (show |x s j| = |x s i| by rw [he])

/-! ### The three words -/

variable {q : Side → ℕ}

/-- The partial sums: zero, the values `β`, and a last value. -/
def bV (β : ∀ s, Fin (q s + 1) → ℝ) (e : Side → ℝ) : ∀ s, Fin (q s + 2 + 1) → ℝ := fun s =>
  Fin.cons (α := fun _ => ℝ) 0 (Fin.snoc (α := fun _ => ℝ) (β s) (e s))

/-- The partial sums of the word with one mark. -/
def bU (β : ∀ s, Fin (q s + 1) → ℝ) : ∀ s, Fin (q s + 2 + 1) → ℝ := fun s =>
  Fin.cons (α := fun _ => ℝ) 0 fun _ => β s 0

variable {β : ∀ s, Fin (q s + 1) → ℝ} {e : Side → ℝ}

theorem bV_val (s : Side) (j : Fin (q s + 2 + 1)) : bV β e s j = 0 ∨ (∃ i, bV β e s j = β s i) ∨ bV β e s j = e s := by
  refine Fin.cases (.inl rfl) (fun j => ?_) j
  refine Fin.lastCases (.inr (.inr ?_)) (fun i => .inr (.inl ⟨i, ?_⟩)) j
  · show Fin.snoc (α := fun _ => ℝ) (β s) (e s) (Fin.last _) = _
    rw [Fin.snoc_last]
  · show Fin.snoc (α := fun _ => ℝ) (β s) (e s) i.castSucc = _
    rw [Fin.snoc_castSucc]

theorem jV_zero (s : Side) : jmp (bV β e s) 0 = β s 0 := by
  show Fin.snoc (α := fun _ => ℝ) (β s) (e s) (Fin.castSucc 0) - 0 = _
  rw [Fin.snoc_castSucc, sub_zero]

theorem jV_mid (s : Side) (i : Fin (q s)) : jmp (bV β e s) i.castSucc.succ = jmp (β s) i := by
  show Fin.snoc (α := fun _ => ℝ) (β s) (e s) i.succ.castSucc - Fin.snoc (α := fun _ => ℝ) (β s) (e s) i.castSucc.castSucc = _
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

theorem jV_cast (e' : Side → ℝ) (s : Side) (i : Fin (q s + 1)) :
    jmp (bV β e s) i.castSucc = jmp (bV β e' s) i.castSucc := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (jV_zero s).trans (jV_zero s).symm
  · exact (jV_mid (e := e) s i).trans (jV_mid (e := e') s i).symm

theorem jU_zero (s : Side) : jmp (bU β s) 0 = β s 0 := sub_zero _

theorem jU_succ (s : Side) (i : Fin (q s + 1)) : jmp (bU β s) i.succ = 0 := sub_self _

theorem cum_split (x : Arr fun s => q s + 2) (s : Side) (r : ℝ) :
    (wdA x (jw (bV β e))).cum s r = (if |x s 0| ≤ r then β s 0 else 0) +
      ((∑ i : Fin (q s), if |x s i.castSucc.succ| ≤ r then jmp (β s) i else 0) +
        if |x s (Fin.last _)| ≤ r then e s - β s (Fin.last _) else 0) := by
  rw [cum_wdA, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_)
  · rw [show jw (bV β e) s 0 = β s 0 from jV_zero s]
  · rw [show jw (bV β e) s i.castSucc.succ = jmp (β s) i from jV_mid s i]
  · refine if_congr Iff.rfl ?_ rfl
    show Fin.snoc (α := fun _ => ℝ) (β s) (e s) (Fin.last _) - Fin.snoc (α := fun _ => ℝ) (β s) (e s) (Fin.last _).castSucc = _
    rw [Fin.snoc_last, Fin.snoc_castSucc]

theorem law_U {k : ℝ} (hk : ordinary k) {x : Arr fun s => q s + 2} (hx : Str x) :
    chordal k (wdA x (jw (bU β))) = chordal k (U (β .left 0) (β .right 0) (|x .left 0|, |x .right 0|)) := by
  refine N14_1.chordal_eq_of_cum hk.1 (ordered_wdA hx.pls _) (N8_2Fin.ordered_U (abs_nonneg _) (abs_nonneg _))
    fun s r _ => ?_
  rw [N10_3Fin.cum_U (abs_nonneg _) (abs_nonneg _), cum_wdA, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by
    rw [show jw (bU β) s i.succ = 0 from jU_succ s i, ite_self], add_zero, show jw (bU β) s 0 = β s 0 from jU_zero s]
  cases s <;> rfl

end IGBlueprint.Lib.N13_4Fin
