import IGBlueprint.Lib.N32_2FinDefs
import IGBlueprint.Lib.N32_1FinBr
import IGBlueprint.Lib.N32_1FinWorld
import IGBlueprint.Lib.N29_1SideTranslate

/-!
# Node 32.2, step 7, part 2: a dilation carries the order of the seeds along

`lt_scale` (deterministic): if the rays of one world, multiplied by `exp d`, are the rays of another world up to a shift of
the time by `d`, then the orders agree. The lifts of the rays differ by the translation by `d` and a number of turns, and the
order is read from the sides of these lifts (`region` of node 32.1). `lt_dil`: almost surely this holds for the field and its
dilation by `2`. `near_lt`, `near_gt`: the points before (after) `0` contain all points of `S` in some ball.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

section Det

variable {k k' : ℝ} {e e' g g' : ℂ → PlaneRay} {S S' : Set ℂ} {u v : ℂ} {d : ℝ}

/-- The lifts of a dilated ray. -/
theorem line_scale {E G : PlaneRay} (hE : Nice E) (hG : Nice G)
    (h : ∀ t, (Real.exp d : ℂ) * pos G v t = pos E (Real.exp d * v) (t + d)) :
    ∃ n : ℤ, ∀ (m : ℤ) (z : ℂ), (z + d ∈ upSet (line E (m + n)) ↔ z ∈ upSet (line G m)) ∧
      (z + d ∈ downSet (line E (m + n)) ↔ z ∈ downSet (line G m)) := by
  obtain ⟨n, hn⟩ := lifts_differ (f := fun t : ℝ => line G 0 t + d) (g := fun t : ℝ => line E 0 (t + d))
    ((properLine hG 0).cont.add continuous_const) ((properLine hE 0).cont.comp (continuous_id.add continuous_const))
    (fun t => by
      have h1 := exp_line (v := v) hG 0 t
      have h2 := exp_line (v := Real.exp d * v) hE 0 (t + d)
      have h3 := h t
      rw [← h1, ← h2, mul_add] at h3
      rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm]
      exact add_right_cancel h3) 0
  refine ⟨n, fun m z => N29_1.sides_translate (properLine hG m) (properLine hE (m + n)) ?_ z⟩
  have h4 : ∀ t, line E (m + n) (t + d) = line G m t + d := fun t => by
    have h5 := hn t
    have h6 := line_turn E 0 (m + n) (t + d)
    have h7 := line_turn G 0 m t
    rw [zero_add] at h6 h7
    have h8 : turn (m + n) = turn m + turn n := by unfold turn; push_cast; ring
    rw [h6, h7, h8, add_right_comm, h5]; ring
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t - d, rfl⟩, by have := h4 (t - d); rw [sub_add_cancel] at this; exact this.symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + d, h4 t⟩

/-- **A dilation carries the order along.** -/
theorem lt_scale (W : World k e e' S) (W' : World k' g g' S') (hS : ∀ u ∈ S', (Real.exp d : ℂ) * u ∈ S)
    (hu : u ∈ S') (hv : v ∈ S') (h : ∀ t, (Real.exp d : ℂ) * pth g v t = pth e (Real.exp d * v) (t + d))
    (h' : ∀ t, (Real.exp d : ℂ) * pth g' v t = pth e' (Real.exp d * v) (t + d)) :
    Lt g u v ↔ Lt e (Real.exp d * u) (Real.exp d * v) := by
  by_cases huv : u = v
  · subst huv; exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩
  have hne : (Real.exp d : ℂ) * u ≠ Real.exp d * v := (mul_right_injective₀ (exp_ne d)).ne huv
  refine and_congr (iff_of_true huv hne) ?_
  obtain ⟨m₀, hd⟩ := W'.alt v hv
  obtain ⟨n, hn⟩ := line_scale (W.nL _ (hS v hv)) (W'.nL v hv) h
  obtain ⟨n', hn'⟩ := line_scale (W.nR _ (hS v hv)) (W'.nR v hv) h'
  have hD : Alt (e (Real.exp d * v)) (e' (Real.exp d * v)) (m₀ + n - n') := fun m => by
    have e1 : m + (m₀ + n - n') = m - n' + m₀ + n := by ring
    have e2 : m + 1 = m - n' + 1 + n' := by ring
    obtain ⟨h1, h2⟩ := hd (m - n')
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h3 := (hn' (m - n') (z - d)).2
      rw [sub_add_cancel, sub_add_cancel] at h3
      have h4 := (hn (m - n' + m₀) (z - d)).2.2 (h1 (h3.1 hz))
      rwa [sub_add_cancel, ← e1] at h4
    · have h3 := (hn (m - n' + m₀) (z - d)).2
      rw [sub_add_cancel, ← e1] at h3
      have h4 := (hn' (m - n' + 1) (z - d)).2.2 (h2 (h3.1 hz))
      rwa [sub_add_cancel, ← e2] at h4
  rw [idx_shift_iff W (hS v hv) 0 n, (region W (hS u hu) (hS v hv) hne hD n).1, (region W' hu hv huv hd 0).1,
    show n + 1 - (m₀ + n - n') = 0 + 1 - m₀ + n' by ring]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    refine ⟨a + d, ⟨?_, (hn' _ a).2.2 h2⟩, ?_⟩
    · have := (hn 0 a).1.2 h1; rwa [zero_add] at this
    · rw [← h3, Complex.exp_add, ← Complex.ofReal_exp]; ring
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    have e3 : a = a - d + d := (sub_add_cancel _ _).symm
    refine ⟨a - d, ⟨(hn 0 _).1.1 ?_, (hn' _ _).2.1 ?_⟩, ?_⟩
    · rwa [zero_add, ← e3]
    · rwa [← e3]
    · refine mul_right_injective₀ (exp_ne d) ?_
      show (Real.exp d : ℂ) * (Complex.exp (a - d) + v) = Real.exp d * u
      rw [← h3, mul_add, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; ring

/-- The points of `S` in some ball are before `v`. -/
theorem near_lt (W : World k e e' S) (hS : Dense S) (hv : v ∈ S) :
    ∃ c ∈ S, ∃ ε > 0, ∀ u ∈ S, dist u c < ε → Lt e u v := by
  obtain ⟨m₀, hd⟩ := W.alt v hv
  obtain ⟨c, hc, -, -, -, -, h, -⟩ := farStep k e e' S W S Subset.rfl hS v hv 0
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (open_lf W hv m₀) c (lf_of_lt W hc hv hd h)
  exact ⟨c, hc, ε, hε, fun u hu h2 => lt_of_lf W hu hv hd (h1 h2)⟩

/-- The points of `S` in some ball are after `v`. -/
theorem near_gt (W : World k e e' S) (hS : Dense S) (hv : v ∈ S) :
    ∃ c ∈ S, ∃ ε > 0, ∀ u ∈ S, dist u c < ε → Lt e v u := by
  obtain ⟨m₀, hd⟩ := W.alt v hv
  obtain ⟨-, -, c, hc, -, -, -, h⟩ := farStep k e e' S W S Subset.rfl hS v hv 0
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (open_rt W hv m₀) c (rt_of_lt W hc hv hd h)
  exact ⟨c, hc, ε, hε, fun u hu h2 => lt_of_rt W hu hv hd (h1 h2)⟩

end Det

section Prob

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- **The dilation by 2 of the field.** -/
theorem lt_dil (hk : flowing k) (hF : PlaneVersion (sd k) F) {S : Set ℂ} (hSc : S.Countable) (h2 : ∀ u ∈ S, 2 * u ∈ S) :
    ∀ᵐ h ∂plaw (sd k), ∀ u ∈ S, ∀ v ∈ S,
      Lt (rays F (π / 2) (dilP k (Real.log 2) h)) u v ↔ Lt (rays F (π / 2) h) (2 * u) (2 * v) := by
  have e2 : (Real.exp (Real.log 2) : ℂ) = 2 := by rw [Real.exp_log two_pos]; norm_num
  have hW := worldStep hk hF S hSc
  filter_upwards [hW, (dilP_law hk (Real.log 2)).quasiMeasurePreserving.ae hW,
    (ae_ball_iff hSc).2 fun v _ => ln_dil hk hF (π / 2) (Real.log 2) v,
    (ae_ball_iff hSc).2 fun v _ => ln_dil hk hF (-π / 2) (Real.log 2) v] with h W W' h3 h4 u hu v hv
  have := lt_scale W W' (d := Real.log 2) (by rwa [e2]) hu hv (h3 v hv) (h4 v hv)
  rwa [e2] at this

end Prob

end IGBlueprint.Lib.N32_2Fin
