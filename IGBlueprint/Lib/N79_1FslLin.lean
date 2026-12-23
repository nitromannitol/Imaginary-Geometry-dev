import IGBlueprint.Lib.N79_1FslStb
import IGBlueprint.Lib.N79_1FobMen

/-!
# Node 79.1, second line: `LineStep`

`Along`: the lifted tip of the path goes to the logarithm of the second line (`N79_1Fcv.along`). As this logarithm is one-to-one, the lifted tip is one-to-one in the time (`tip_inj`,
`start_ne`), so a prime end of a bank has only one time, and near a prime end the times are near (`times_near`). The second line is one-to-one on short pieces of times, since its
logarithm is; and two prime ends of one bank do not have the same time, since the times are monotone and the inverse map is constant on no arc (`bank_arc`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fbi
open IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fcv
open IGBlueprint.Lib.N76_10Fin (Flow)

variable {p : PairParameters} {v : ℝ} {k : Smp p} {r : Radial} {T : ℝ≥0 → ℝ} {n : ℤ}

/-- What is used of the path and its clock. -/
structure Along (p : PairParameters) (v : ℝ) (k : Smp p) (r : Radial) (T : ℝ≥0 → ℝ) (n : ℤ) : Prop where
  one : Fine (one p k)
  two : Fine (two p k)
  flow : Flow r.W
  cont : ContinuousOn T (Ioi 0)
  mono : StrictMonoOn T (Ioi 0)
  vis : ∀ t, 0 < t → Vis (N79_1Fog.one p k) 1 (lft r.W (off p v k) t)
  eq : ∀ t, 0 < t → Psi (N79_1Fog.one p k) 1 (lft r.W (off p v k) t) = deck n ((N79_1Fog.two p k).tipLog (T t))

theorem deck_cancel {n : ℤ} {z w : ℂ} (h : deck n z = deck n w) : z = w := by
  unfold deck at h; exact add_right_cancel h

namespace Along
variable (h : Along p v k r T n)
include h

/-- The chart at the tip is the point of the line, at all positive times. -/
theorem val {s : ℝ≥0} (hs : 0 < s) : chart p v k (radialTip r.W s) = (N79_1Fog.two p k).η (T s) := by
  rw [chart_lft h.flow.cont h.flow.gen h.one (h.vis s hs), h.eq s hs, N29_5Fin.exp_deck, h.two.exp]

theorem tip_inj {s u : ℝ≥0} (hs : 0 < s) (hu : 0 < u) (he : radialCoverTip r.W s = radialCoverTip r.W u) : s = u := by
  have h1 := h.eq s hs
  rw [show lft r.W (off p v k) s = lft r.W (off p v k) u by unfold lft; rw [he], h.eq u hu] at h1
  exact h.mono.injOn hs hu (h.two.line.inj (deck_cancel h1)).symm

theorem lft_cont : Continuous (lft r.W (off p v k)) := (cover_cont h.flow).add continuous_const

theorem lft_im (s : ℝ≥0) : 0 ≤ (lft r.W (off p v k) s).im := by
  have h1 := (radialCoverInv_spec h.flow.cont (h.flow.gen s)).2.2.1 (show (r.W s : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)
  have h2 : 0 ≤ (radialCoverTip r.W s).im := h1
  simpa [lft] using h2

/-- The path does not come back to its start in the cover. -/
theorem start_ne {u : ℝ≥0} (hu : 0 < u) : radialCoverTip r.W 0 ≠ radialCoverTip r.W u := by
  intro he
  have e0 : lft r.W (off p v k) 0 = lft r.W (off p v k) u := by unfold lft; rw [he]
  have hu2 : 0 < u / 2 := half_pos hu
  set s : ℕ → ℝ≥0 := fun m => u / 2 / (m + 1) with hs
  have s0 : ∀ m, 0 < s m := fun m => by positivity
  have sa : Antitone s := fun a b hab => by
    simp only [hs]
    gcongr
  have sl : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((u / 2 : ℝ≥0) : ℝ) * (1 / ((m : ℝ) + 1))) atTop (𝓝 (((u / 2 : ℝ≥0) : ℝ) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at h1
    refine NNReal.tendsto_coe.1 (h1.congr fun m => ?_)
    simp only [hs]; push_cast; ring
  have hv : Vis (N79_1Fog.one p k) 1 (lft r.W (off p v k) 0) := e0 ▸ h.vis u hu
  have l1 : Tendsto (fun m => Psi (N79_1Fog.one p k) 1 (lft r.W (off p v k) (s m))) atTop (𝓝 (Psi (N79_1Fog.one p k) 1 (lft r.W (off p v k) 0))) :=
    (Psi_cont h.one.gen hv).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(h.lft_cont.tendsto 0).comp sl, Eventually.of_forall fun m => h.lft_im _⟩)
  rw [e0, h.eq u hu] at l1
  have l2 : Tendsto (fun m => (N79_1Fog.two p k).tipLog (T (s m))) atTop (𝓝 ((N79_1Fog.two p k).tipLog (T u))) := by
    have h1 := l1.sub_const (deck n 0)
    have e : ∀ z, deck n z - deck n 0 = z := fun z => by unfold deck; ring
    rw [e] at h1
    exact h1.congr fun m => by rw [h.eq _ (s0 m), e]
  have Ta : Antitone fun m => T (s m) := fun a b hab => h.mono.monotoneOn (s0 b) (s0 a) (sa hab)
  have T1 : ∀ m, T (s m) ≤ T (u / 2) := fun m => by
    have : s m ≤ s 0 := sa (Nat.zero_le m)
    have h0 : s 0 = u / 2 := by simp [hs]
    exact h.mono.monotoneOn (s0 m) hu2 (h0 ▸ this)
  have T2 : T (u / 2) < T u := h.mono hu2 hu (half_lt_self hu)
  have hdi : Tendsto (fun m => T (s m)) atTop atBot ∨ ∃ l, Tendsto (fun m => T (s m)) atTop (𝓝 l) := by
    by_cases hb : BddBelow (range fun m => T (s m))
    · exact Or.inr ⟨_, tendsto_atTop_ciInf Ta hb⟩
    · refine Or.inl (tendsto_atTop_atBot_of_antitone Ta fun b => ?_)
      by_contra hn
      push Not at hn
      exact hb ⟨b, by rintro _ ⟨m, rfl⟩; exact (hn m).le⟩
  rcases hdi with hb | ⟨l, hl⟩
  · have h1 := h.two.line.lo.comp hb
    exact not_tendsto_nhds_of_tendsto_atBot h1 _ ((Complex.continuous_re.tendsto _).comp l2)
  · have h1 := tendsto_nhds_unique ((h.two.cont.tendsto l).comp hl) l2
    have h2 := le_of_tendsto hl (Eventually.of_forall T1)
    rw [h.two.line.inj h1] at h2
    linarith

/-- **Near a prime end the times are near.** -/
theorem times_near {u : ℝ≥0} (hu : 0 < u) (t : ℝ≥0) {N : Set ℝ≥0} (hN : N ∈ 𝓝 u) :
    ∀ᶠ z in 𝓝 (radialCoverTip r.W u), ∀ s ≤ t, radialCoverTip r.W s = z → s ∈ N := by
  have hK : IsClosed (radialCoverTip r.W '' (Icc 0 t \ interior N)) :=
    ((isCompact_Icc.diff isOpen_interior).image (cover_cont h.flow)).isClosed
  have hn : radialCoverTip r.W u ∈ (radialCoverTip r.W '' (Icc 0 t \ interior N))ᶜ := by
    rintro ⟨s, hs, he⟩
    rcases eq_or_ne s 0 with rfl | h0
    · exact h.start_ne hu he
    · exact hs.2 (h.tip_inj (pos_iff_ne_zero.2 h0) hu he ▸ mem_interior_iff_mem_nhds.2 hN)
  filter_upwards [hK.isOpen_compl.mem_nhds hn] with z hz s hs he
  by_contra hno
  exact hz ⟨s, ⟨⟨zero_le, hs⟩, fun h' => hno (interior_subset h')⟩, he⟩

/-- **The second line on a bank**: `S` is the time of the birth, `c` the turn between the lifts. -/
theorem bank_arc {t : ℝ≥0} {B : Set ℝ} (hBo : IsOpen B) (hBc : B.OrdConnected) {c : ℂ} (hc : Complex.exp (Complex.I * c) = 1) {S : ℝ → ℝ≥0}
    (hS : ∀ θ ∈ B, 0 < S θ ∧ S θ < t ∧ radialCoverInv r.W t θ = radialCoverTip r.W (S θ) + c) (hm : MonotoneOn S B ∨ AntitoneOn S B)
    {θ : ℝ} (hθ : θ ∈ B) {u : ℝ≥0} (hu : 0 < u) (he : radialCoverInv r.W t θ = radialCoverTip r.W u + c) {a : ℝ} (ha : T u < a) :
    ∃ R > 0, (∀ y ∈ Ioo (-R) R, chart p v k (r.inv t (cis (θ + y))) ∈ (N79_1Fog.two p k).trace a) ∧
      InjOn (fun y : ℝ => chart p v k (r.inv t (cis (θ + y)))) (Ioo (-R) R) := by
  obtain ⟨sc, -, -, -, -, se, -⟩ := radialCoverInv_spec h.flow.cont (h.flow.gen t)
  have hci : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by unfold cis; rw [mul_comm]
  -- the values
  have hinv : ∀ x ∈ B, r.inv t (cis x) = radialTip r.W (S x) := fun x hx => by
    have h1 := se (x : ℂ) (by simp)
    rw [hci, (hS x hx).2.2, mul_add, Complex.exp_add, hc, mul_one, radialCoverTip_exp h.flow.cont (h.flow.gen _)] at h1
    exact h1.symm
  have hval : ∀ x ∈ B, chart p v k (r.inv t (cis x)) = (N79_1Fog.two p k).η (T (S x)) := fun x hx => by rw [hinv x hx, h.val (hS x hx).1]
  -- the times near `u`
  have hTu : ContinuousAt T u := h.cont.continuousAt (Ioi_mem_nhds hu)
  have hN : {s : ℝ≥0 | T s < a ∧ dist ((N79_1Fog.two p k).tipLog (T s)) ((N79_1Fog.two p k).tipLog (T u)) < 1} ∈ 𝓝 u :=
    (hTu.eventually_lt continuousAt_const ha).and ((ContinuousAt.comp (g := (N79_1Fog.two p k).tipLog) h.two.cont.continuousAt hTu).eventually (ball_mem_nhds _ one_pos))
  have hcy : Tendsto (fun y : ℝ => radialCoverInv r.W t ((θ + y : ℝ) : ℂ) - c) (𝓝 0) (𝓝 (radialCoverTip r.W u)) := by
    have h1 : Tendsto (fun y : ℝ => ((θ + y : ℝ) : ℂ)) (𝓝 0) (𝓝[{z : ℂ | 0 ≤ z.im}] (θ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y => by simp⟩
      have : Continuous fun y : ℝ => ((θ + y : ℝ) : ℂ) := by fun_prop
      simpa using this.tendsto 0
    have h2 := ((sc (θ : ℂ) (by simp)).tendsto.comp h1).sub_const c
    rwa [he, add_sub_cancel_right] at h2
  have hB0 : ∀ᶠ y : ℝ in 𝓝 0, θ + y ∈ B := by
    have hcc : Continuous fun y : ℝ => θ + y := by fun_prop
    have : Tendsto (fun y : ℝ => θ + y) (𝓝 0) (𝓝 θ) := by simpa using hcc.tendsto 0
    exact this.eventually (hBo.mem_nhds hθ)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 (hB0.and (hcy.eventually (h.times_near hu t hN)))
  have hall : ∀ y ∈ Ioo (-R) R, θ + y ∈ B ∧ T (S (θ + y)) < a ∧ dist ((N79_1Fog.two p k).tipLog (T (S (θ + y)))) ((N79_1Fog.two p k).tipLog (T u)) < 1 := fun y hy => by
    obtain ⟨b1, b2⟩ := hball (show dist y 0 < R by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 hy)
    exact ⟨b1, b2 _ (hS _ b1).2.1.le (by rw [(hS _ b1).2.2, add_sub_cancel_right])⟩
  -- equal values come from equal times
  have hT : ∀ y ∈ Ioo (-R) R, ∀ z ∈ Ioo (-R) R, chart p v k (r.inv t (cis (θ + y))) = chart p v k (r.inv t (cis (θ + z))) → S (θ + y) = S (θ + z) := fun y hy z hz hyz => by
    obtain ⟨b1, -, b3⟩ := hall y hy
    obtain ⟨c1, -, c3⟩ := hall z hz
    rw [hval _ b1, hval _ c1, ← h.two.exp, ← h.two.exp] at hyz
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hyz
    have h1 : dist ((N79_1Fog.two p k).tipLog (T (S (θ + y)))) ((N79_1Fog.two p k).tipLog (T (S (θ + z)))) < 2 := by
      have := dist_triangle_right ((N79_1Fog.two p k).tipLog (T (S (θ + y)))) ((N79_1Fog.two p k).tipLog (T (S (θ + z)))) ((N79_1Fog.two p k).tipLog (T u))
      linarith
    have h2 : m = 0 := by
      by_contra h0
      have h5 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      rw [hm, dist_eq_norm, add_sub_cancel_left, show ((m : ℂ) * (2 * π * Complex.I)) = ((m * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h1
      nlinarith [Real.pi_gt_three]
    rw [h2, Int.cast_zero, zero_mul, add_zero] at hm
    exact h.mono.injOn (hS _ b1).1 (hS _ c1).1 (h.two.line.inj hm)
  -- two prime ends of the bank have two times
  have hlt : ∀ y ∈ Ioo (-R) R, ∀ z ∈ Ioo (-R) R, y < z → S (θ + y) ≠ S (θ + z) := fun y hy z hz hyz hs => by
    refine ArcNonconstancy.not_const_on_arc (extended_radialInv h.flow.cont (h.flow.gen t)) (a := θ + y) (b := θ + z) (by linarith) (pt (radialTip r.W (S (θ + y)))) fun x hx => ?_
    have b1 := (hall y hy).1
    have c1 := (hall z hz).1
    have hxB : x ∈ B := hBc.out b1 c1 (Ioo_subset_Icc_self hx)
    have hx1 : S x = S (θ + y) := by
      rcases hm with hm | hm
      · exact le_antisymm (hs ▸ hm hxB c1 hx.2.le) (hm b1 hxB hx.1.le)
      · exact le_antisymm (hm b1 hxB hx.1.le) (hs ▸ hm hxB c1 hx.2.le)
    show pt (radialInv r.W t (cis x)) = _
    rw [← hx1, ← hinv x hxB]; rfl
  refine ⟨R, hR, fun y hy => ?_, fun y hy z hz hyz => ?_⟩
  · rw [hval _ (hall y hy).1]
    exact mem_insert_of_mem _ ⟨_, (hall y hy).2.1.le, rfl⟩
  · have h1 := hT y hy z hz hyz
    rcases lt_trichotomy y z with h2 | h2 | h2
    · exact absurd h1 (hlt y hy z hz h2)
    · exact h2
    · exact absurd h1.symm (hlt z hz y hy h2)

/-- **The second line near a prime end of a bank.** -/
theorem line_arc {α β w x : ℝ} (hM : Marked r (forceWord w x α β)) {t : ℝ≥0} {θ : ℝ} {u : ℝ≥0} (hb : Born r t θ u) {a : ℝ} (ha : T u < a) :
    ∃ R > 0, (∀ y ∈ Ioo (-R) R, chart p v k (r.inv t (cis (θ + y))) ∈ (N79_1Fog.two p k).trace a) ∧
      InjOn (fun y : ℝ => chart p v k (r.inv t (cis (θ + y)))) (Ioo (-R) R) := by
  have hW := h.flow.cont
  have hg := h.flow.gen
  obtain ⟨hu, -, ⟨hθ, he⟩ | ⟨hθ, he⟩⟩ := hb
  · have h0 : ∀ x : ℝ, ∃ a : ℝ≥0, x ∈ Ioo (r.W t) (r.V 0 t) → (0 < a ∧ a < t ∧ radialCoverInv r.W t x = radialCoverTip r.W a) ∧ Runs r.W t x 0 a := fun x => by
      by_cases hx : x ∈ Ioo (r.W t) (r.V 0 t)
      · obtain ⟨a, a1, a2, a3, a4⟩ := low_info hM hg hx
        exact ⟨a, fun _ => ⟨⟨a1, a2, a3⟩, a4⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose S hS using h0
    refine h.bank_arc isOpen_Ioo ordConnected_Ioo (c := 0) (by simp) (S := S) (fun x hx => ?_) (Or.inr fun x hx y hy hxy => ?_) hθ hu (by rw [he, add_zero]) ha
    · obtain ⟨⟨b1, b2, b3⟩, -⟩ := hS x hx
      exact ⟨b1, b2, by rw [b3, add_zero]⟩
    · rcases hxy.lt_or_eq with h1 | rfl
      · exact runs_low hW h1 (hS x hx).2 (hS y hy).2
      · exact le_rfl
  · have h0 : ∀ x : ℝ, ∃ a : ℝ≥0, x ∈ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π) →
        (0 < a ∧ a < t ∧ radialCoverInv r.W t x = radialCoverTip r.W a + 2 * π) ∧ Runs r.W t x (2 * π) a := fun x => by
      by_cases hx : x ∈ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π)
      · obtain ⟨a, a1, a2, a3, a4⟩ := high_info hM hg hx
        exact ⟨a, fun _ => ⟨⟨a1, a2, a3⟩, a4⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose S hS using h0
    refine h.bank_arc isOpen_Ioo ordConnected_Ioo (c := 2 * π) (by rw [mul_comm]; exact Complex.exp_two_pi_mul_I) (S := S) (fun x hx => ?_)
      (Or.inl fun x hx y hy hxy => ?_) hθ hu he ha
    · obtain ⟨⟨b1, b2, b3⟩, -⟩ := hS x hx
      exact ⟨b1, b2, b3⟩
    · rcases hxy.lt_or_eq with h1 | rfl
      · exact runs_high hW h1 (hS x hx).2 (hS y hy).2
      · exact le_rfl

end Along

/-- Almost every sample has its path along the second line, with the clock `clk`. -/
theorem ae_along (hp : p.good) {Y : Smp p → Radial} (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) :
    ∀ᵐ k ∂wpField (ps p).r, ∃ n, Along p v k (Y k) (clk p v Y k) n := by
  filter_upwards [hY, ae_sheet hp, ae_lifts hp] with k hk ⟨f1, f2, hM⟩ ⟨i, j, hi, hj⟩
  obtain ⟨T, hT⟩ := hk.line
  have hc : Clock p v k (Y k) (clk p v Y k) := Classical.epsilon_spec (p := Clock p v k (Y k)) ⟨T, hT⟩
  obtain ⟨h1, h2⟩ := along hk f1 f2 (hM i j hi hj) hc.1 hc.2.1 hc.2.2
  exact ⟨j - i, f1, f2, h1, hc.1, hc.2.1, fun t ht => (h2 t ht).1, fun t ht => (h2 t ht).2⟩

/-- **`LineStep`, in its exact words.** -/
theorem lineStep : LineStep := by
  intro p hp v Y _ hY hH
  filter_upwards [hY, hH, ae_along hp hY] with k hk hh ⟨n, hA⟩ t ht N j c _ hB θ u hb a ha1 ha2
  obtain ⟨R, hR, h1, h2⟩ := hA.line_arc hk.marked hb ha1
  refine same_of_bank hA.one.gen hk.marked.1.1 (hk.gen t) (hull_maps (hh t ht)) (hB a ha2.le) (fun z hz hn => hn (Or.inr ?_)) hR h1 h2
  exact insert_subset_insert (image_mono (Iic_subset_Iic.2 ha2.le)) hz

end IGBlueprint.Lib.N79_1Fsl
