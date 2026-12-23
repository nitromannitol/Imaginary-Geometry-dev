import IGBlueprint.Lib.N13_4FinUlim
import IGBlueprint.Lib.N9_3FinSide
import IGBlueprint.Lib.N9_4FinBn

/-!
# Node 13.4: the marks of the first chart

`Clr h y S`: the path `y` stays away from the marks of the shape `S` at the relative distance `h`. `resB_le`: then the powers of
the side derivatives at the marks are bounded. `U_clear`: with large probability for the laws `U` the path after the first
segment is clear of all marks of the first chart, uniformly in the two segments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The path stays away from the marks. -/
def Clr (h : ℝ) (y : Curve) (S : Shp) : Prop :=
  ∀ s i, ∀ z ∈ ball ((S.x s i : ℝ) : ℂ) (h * |S.x s i|), pt z ∉ y.trace

/-- The sum of the exponents after the first cut. -/
def Kr (k : ℝ) {S : Shp} (σ : Vals S) : ℝ :=
  ∑ j, |reversalExponent k (jmp (cutV (σ .left)) j)| + ∑ j, |reversalExponent k (jmp (cutV (σ .right)) j)|

theorem log_side {y : Curve} (hy : Middle y) {x h : ℝ} (hx : x ≠ 0) (hh : 0 < h) (hh1 : h ≤ 1)
    (hs : ∃ s : Side, x ∈ s.ray) (hb : ∀ z ∈ ball (x : ℂ) (h * |x|), pt z ∉ y.trace) :
    |Real.log (sideD y x)| ≤ Real.log (48 / h) := by
  obtain ⟨s, hs⟩ := hs
  have h1 := N9_4Fin.Good.ge ⟨hy, fun s => nrm_of_middle hy s⟩ hs
  have h2 := N9_3Fin.sideD_le hy.2.1 hy.1 hx hh hb
  have h3 : (48 / h)⁻¹ ≤ sideD y x := by
    refine le_trans ?_ h1
    rw [inv_div, div_le_div_iff_of_pos_right (by norm_num)]; exact hh1
  have h0 : 0 < sideD y x := lt_of_lt_of_le (by norm_num) h1
  rw [abs_le]
  refine ⟨?_, Real.log_le_log h0 h2⟩
  rw [← Real.log_inv]
  exact Real.log_le_log (by positivity) h3

theorem resE_le {k : ℝ} {y : Curve} (hy : Middle y) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {S : Shp} (hc : Clr h y S)
    (σ : Vals S) (s : Side) :
    |resE k y (S.x s) (σ s)| ≤ (∑ j, |reversalExponent k (jmp (σ s) j)|) * Real.log (48 / h) := by
  unfold resE
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (log_side hy (N7_2Fin.ray_ne (S.mem s i)) hh hh1 ⟨s, S.mem s i⟩ (hc s i)) (abs_nonneg _)

section
variable {e : StubPair} {A B h₁ h₂ : SphereMap} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ} {S : Shp} {σ : Vals S}
  (T : Two id e A B a b h₁ h₂ r₁ r₂)
include T

/-- **The powers at the marks are bounded for clear paths.** -/
theorem resB_le {k : ℝ} {y : Curve} (hy : Middle y) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hc : Clr h y (T.S₁ S)) :
    |resB k y (T.S₁ S) (T.σ₁ σ)| ≤ Kr k σ * Real.log (48 / h) := by
  unfold resB Kr
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (resE_le hy hh hh1 hc (T.σ₁ σ) .left) (resE_le hy hh hh1 hc (T.σ₁ σ) .right))

theorem x₁_eq (s : Side) (i : Fin (S.n s + 1)) : (T.S₁ S).x s i = s.sign * r₁ s |S.posn s i| := rfl

theorem x₁_abs (s : Side) (i : Fin (S.n s + 1)) : |(T.S₁ S).x s i| = r₁ s |S.posn s i| := by
  rw [x₁_eq T, N13_1Fin.abs_sign_mul, abs_of_pos (T.s₁.pos _ _ (abs_nonneg _))]

theorem σ₂_abs (s : Side) (j) : |T.σ₂ σ s j| ≤ bdV σ := by
  have h0 : 0 ≤ bdV σ := (abs_nonneg _).trans (le_bdV σ s 0)
  refine Fin.cases ?_ (fun i => ?_) j
  · show |(0 : ℝ)| ≤ _; rwa [abs_zero]
  · show |cutV (σ s.opp) i.rev| ≤ _
    generalize i.rev = i'
    refine Fin.cases ?_ (fun i => ?_) i'
    · show |(0 : ℝ)| ≤ _; rwa [abs_zero]
    · exact le_bdV σ s.opp i

end

theorem yy_mem {b C : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} (sb : Stub b) (hs : Slit b h r) (hC : Middle C) {z : ℂ}
    (hz : z ≠ 0) (h1 : pt z ∈ (yy b h C).trace) : pt (((-1 : ℝ) : ℂ) * z⁻¹) ∈ b.trace ∪ h '' C.trace := by
  have h2 : (yy b h C).trace = exchange '' (zz b h C).trace := N6_6Pocket.trace_changeEnds _
  rw [h2] at h1
  obtain ⟨p, hp, he⟩ := h1
  have h3 : p = pt (((-1 : ℝ) : ℂ) * z⁻¹) := by
    rw [← N3_2.exchange_exchange p, he, N17_2Raw.exchange_pt hz]
  rw [← h3]
  have h4 : (zz b h C).trace = b.trace ∪ (C.map h).trace := N7_3Fin.trace_join (zz_facts sb hs hC).1
  rw [h4, (N7_3Fin.map_facts hC.1.2.2 (hs.fine sb).cont).2.2] at hp
  exact hp

/-- **The middle piece approaches the image of a mark which its path approaches.** -/
theorem near_mark {b C : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} (sb : Stub b) (hs : Slit b h r) (hC : Middle C) {ρ M δ : ℝ}
    (hn : Nr h (352 * ρ)) (hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖value (b.run u)‖ ≤ 2 * ρ) {x : ℝ} (hx : x ≠ 0) (hxM : |x| ≤ M)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 3) (hρ : 352 * M * ρ ≤ δ) {z : ℂ} (hz : z ∈ ball (x : ℂ) (δ * |x|))
    (h1 : pt z ∈ (yy b h C).trace) :
    ∃ p ∈ C.trace, (id p : Sph) ∈ pt '' closedBall ((-x⁻¹ : ℝ) : ℂ) (3 * δ * |(-x⁻¹ : ℝ)|) := by
  have hx0 : 0 < |x| := abs_pos.2 hx
  have hM : 0 < M := hx0.trans_le hxM
  have hzx : ‖z - x‖ < δ * |x| := by rwa [mem_ball, dist_eq_norm] at hz
  have hzn : |x| / 2 ≤ ‖z‖ := by
    have h2 : ‖(x : ℂ)‖ ≤ ‖z‖ + ‖z - x‖ := by
      have := norm_sub_norm_le (x : ℂ) z
      rw [norm_sub_rev] at this; linarith
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    nlinarith
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hzn; linarith
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set w : ℂ := ((-1 : ℝ) : ℂ) * z⁻¹ with hw
  set X : ℝ := -x⁻¹ with hX
  have hXa : |X| = |x|⁻¹ := by rw [hX, abs_neg, abs_inv]
  have hXM : M⁻¹ ≤ |X| := by rw [hXa]; exact inv_anti₀ hx0 hxM
  have hX0 : 0 < |X| := by rw [hXa]; positivity
  have hwX : ‖w - X‖ ≤ 2 * δ * |X| := by
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    have e1 : w - X = (z - x) * (z⁻¹ * (x : ℂ)⁻¹) := by
      rw [hw, hX]; push_cast; field_simp; ring
    rw [e1, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs, hXa]
    have h3 : ‖z - x‖ * ‖z‖⁻¹ ≤ 2 * δ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hzp]; nlinarith
    calc ‖z - x‖ * (‖z‖⁻¹ * |x|⁻¹) = (‖z - x‖ * ‖z‖⁻¹) * |x|⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hρX : 352 * ρ ≤ δ * |X| := by
    have h3 : 352 * ρ ≤ δ * M⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hM]; linarith
    exact h3.trans (mul_le_mul_of_nonneg_left hXM hδ.le)
  rcases yy_mem sb hs hC hz0 h1 with ⟨u, hu, he⟩ | ⟨q, hq, he⟩
  · exfalso
    have h2 := hb u hu
    rw [show b.run u = pt w from he] at h2
    have h3 : ‖w‖ ≤ 2 * ρ := h2
    have h4 : |X| ≤ ‖w‖ + ‖w - X‖ := by
      have := norm_sub_norm_le (X : ℂ) w
      rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at this; linarith
    have h5 : 0 ≤ ρ := by linarith [norm_nonneg w]
    nlinarith
  · have hqp : q ≠ pole := fun h => by
      rw [h, hs.chart.2.2] at he
      exact OnePoint.coe_ne_infty _ he.symm
    obtain ⟨u, rfl⟩ : ∃ u : ℂ, q = pt u := ⟨value q, (N17_2Chart.pt_value hqp).symm⟩
    obtain ⟨w', hw', hn'⟩ := hn u (mem_hbar (hC.1.2.2 hq))
    have h2 : w' = w := OnePoint.coe_injective (hw'.symm.trans he)
    rw [h2] at hn'
    refine ⟨pt u, hq, u, ?_, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    calc ‖u - X‖ = ‖(w - X) - (w - u)‖ := by congr 1; ring
      _ ≤ ‖w - X‖ + ‖w - u‖ := norm_sub_le _ _
      _ ≤ _ := by linarith

theorem cht_id : N9_3Fin.Cht (id : SphereMap) := N7_3Fin.Emb.id.cht

/-- **The paths under `U` are clear of the marks of the first chart.** -/
theorem U_clear {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (hσ : ∀ s j, avoid k ≤ σ s j) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∃ n₀ : ℝ, ∀ n, n₀ ≤ n → ∀ e : StubPair, e.inside half n →
      ∃ a b h₁ h₂ r₁ r₂, ∃ T : Two id e h₁ (h₁ ∘ exchange ∘ h₂) a b h₁ h₂ r₁ r₂,
        T.law k σ {C | Middle C ∧ ¬ Clr h (yy b h₂ C) (T.S₁ S)} ≤ ENNReal.ofReal ε := by
  set N : ℝ := (S.n .left + 1 : ℕ) + (S.n .right + 1 : ℕ) with hN
  have hN0 : 0 < N := by positivity
  have hB : 0 ≤ bdV σ := (abs_nonneg _).trans (le_bdV σ .left 0)
  obtain ⟨η, hη, hη1, H⟩ := N9_3Fin.piece_bound hk hB (ε := ε / N) (by positivity)
  set M : ℝ := 1 + (∑ i, |S.posn .left i| + ∑ i, |S.posn .right i|) with hM
  have hpos : ∀ s i, |S.posn s i| + 1 ≤ M := fun s i => by
    have h : ∀ s, 0 ≤ ∑ i, |S.posn s i| := fun s => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 := Finset.single_le_sum (f := fun i => |S.posn s i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hl := h .left
    have hr := h .right
    cases s
    · linarith
    · linarith
  have hM1 : 1 ≤ M := by linarith [hpos .left 0, abs_nonneg (S.posn .left 0)]
  set δ : ℝ := η / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 3 := by rw [hδ]; linarith
  refine ⟨δ, hδ0, by linarith, -Real.log (δ / (352 * M)), fun n hn e he => ?_⟩
  have hρ : Real.exp (-n) ≤ δ / (352 * M) := by
    rw [← Real.exp_log (show 0 < δ / (352 * M) by positivity)]
    exact Real.exp_le_exp.2 (by linarith)
  have hρ' : 352 * M * Real.exp (-n) ≤ δ := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at hρ
  have hρ0 := Real.exp_pos (-n)
  have hρ2 : 352 * Real.exp (-n) ≤ 1 := by nlinarith
  have hn' : 352 ≤ Real.exp n := by
    rw [Real.exp_neg] at hρ2
    have := Real.exp_pos n
    rwa [← div_eq_mul_inv, div_le_iff₀ this, one_mul] at hρ2
  obtain ⟨a, b, h₁, h₂, r₁, r₂, T, -, n₁, n₂, hb⟩ := two_near hn' he
  refine ⟨a, b, h₁, h₂, r₁, r₂, T, ?_⟩
  set x : ∀ s, Fin (S.n s + 1) → ℝ := fun s i => (T.S₁ S).x s i with hx
  have hxr : ∀ s i, x s i ∈ s.ray := fun s i => (T.S₁ S).mem s i
  have hx0 : ∀ s i, x s i ≠ 0 := fun s i => N7_2Fin.ray_ne (hxr s i)
  have hxM : ∀ s i, |x s i| ≤ M := fun s i => by
    rw [show |x s i| = _ from x₁_abs T s i]
    have := (abs_le.1 (place_near T.s₁ n₁ s (abs_nonneg (S.posn s i)))).2
    linarith [hpos s i]
  set A : ∀ s, Fin (S.n s + 1) → Set Curve := fun s i =>
    {C | ∃ p ∈ C.trace, (id p : Sph) ∈ pt '' closedBall ((-(x s i)⁻¹ : ℝ) : ℂ) (η * |(-(x s i)⁻¹ : ℝ)|)} with hA
  have hsub : {C | Middle C ∧ ¬ Clr δ (yy b h₂ C) (T.S₁ S)} ⊆ (⋃ i, A .left i) ∪ ⋃ i, A .right i := by
    rintro C ⟨hC, hn⟩
    have key : ∃ s i, C ∈ A s i := by
      by_contra hcon
      push Not at hcon
      refine hn fun s i z hz hzt => hcon s i ?_
      have h3 := near_mark T.sb T.s₂ hC n₂ hb (hx0 s i) (hxM s i) hδ0 hδ1 hρ' hz hzt
      rwa [show 3 * δ = η by rw [hδ]; ring] at h3
    obtain ⟨s, i, h⟩ := key
    cases s
    · exact .inl (mem_iUnion.2 ⟨i, h⟩)
    · exact .inr (mem_iUnion.2 ⟨i, h⟩)
  have hgt := avoid_gt' hk
  have hσ₂ := (T.σ₂_ge hk hσ).2
  have hbd : ∀ s i, T.law k σ (A s i) ≤ ENNReal.ofReal (ε / N) := fun s i => by
    unfold Two.law
    rw [tl_chordal hk.1 _ (T.σ₂_zero σ)]
    have hX0 : -(x s i)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (hx0 s i))
    refine H (s := s) ((T.S₂ S).ready fun s => hgt.trans_le (hσ₂ s 0)) (fun z hz => ?_) (fun z hz => ?_) cht_id
      (abs_pos.2 hX0) fun p _ hpr hpb => ?_
    · obtain ⟨j, hj⟩ := (T.S₂ S).cum_val (T.σ₂ σ) s hz
      rw [hj]; exact (le_abs_self _).trans (σ₂_abs T s j)
    · obtain ⟨j, hj⟩ := (T.S₂ S).cum_val (T.σ₂ σ) s.opp hz
      rw [hj]; exact hσ₂ _ _
    · obtain ⟨z, hz, he⟩ := hpb
      have he : pt z = p := he
      rw [mem_ball, dist_eq_norm] at hz
      rcases hpr with h | h | ⟨t, ht, h⟩
      · rw [h] at he
        rw [OnePoint.coe_injective he, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hz
        exact lt_irrefl _ hz
      · rw [h] at he; exact OnePoint.coe_ne_infty _ he
      · have h2 : z = (t : ℂ) := OnePoint.coe_injective (he.trans h.symm)
        rw [h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz
        have h3 : 0 < s.sign * (x s i)⁻¹ := by
          have h4 : 0 < s.sign * x s i := hxr s i
          have h5 : (s.sign * x s i)⁻¹ = s.sign * (x s i)⁻¹ := by
            rw [mul_inv]; congr 1; cases s <;> norm_num [Side.sign]
          rw [← h5]; exact inv_pos.2 h4
        have h6 : 0 < s.sign * t := ht
        have h7 : |t - -(x s i)⁻¹| = s.sign * (t + (x s i)⁻¹) := by
          rw [sub_neg_eq_add, ← abs_of_pos (show 0 < s.sign * (t + (x s i)⁻¹) by rw [mul_add]; linarith), N13_1Fin.abs_sign_mul]
        have h8 : |-(x s i)⁻¹| = s.sign * (x s i)⁻¹ := by
          rw [abs_neg, ← abs_of_pos h3, N13_1Fin.abs_sign_mul]
        rw [h7, h8, mul_add] at hz
        linarith
  have hsum : ∀ s, T.law k σ (⋃ i, A s i) ≤ ENNReal.ofReal ((S.n s + 1 : ℕ) * (ε / N)) := fun s => by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hbd s i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hsum .left) (hsum .right)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  show N * (ε / N) = ε
  field_simp

end IGBlueprint.Lib.N13_4Fin
