import IGBlueprint.Lib.N40_3FinEnd
import IGBlueprint.Lib.ExtMillerWuJt

/-!
# Node 40.3: the switch by dimensions of contact sets

The step at the switch without small delays. `gd k Δ`: the dimension of the contacts of two flow lines whose heights differ
by `Δ` (Miller–Wu); it decreases in `Δ`.
* `WallPart`: the contacts of the switched ray after its last switch with a wall have at most the dimension `gd` of the
  height difference.
* `MeetOld`, `MeetNew`: soon after the switch two rays with different last angles (or the old ray and the switched ray) have
  a contact set of dimension more than every number below `gd` of their height difference.

If the angles are close then `MeetOld`/`MeetNew` give a larger dimension than `WallPart` allows on a wall. So the new ray
cannot stay on the wrong side of the wall: `soon_step`. A chain of angles gives every switch (`N40_3FinRetAsm`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (run)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- The dimension of the contacts of two flow lines whose heights differ by `Δ`. -/
def gd (k Δ : ℝ) : ℝ := ExtMillerWu.dI k (Δ / lam k - 2)

theorem gd_eq (k Δ : ℝ) : gd k Δ = 2 - (Δ / lam k + k / 2) * (Δ / lam k - k / 2 + 4) / (2 * k) := by
  unfold gd ExtMillerWu.dI; congr 3 <;> ring

/-- The dimension decreases with the height difference. -/
theorem gd_lt {k Δ Δ' : ℝ} (hk : flowing k) (h0 : 0 ≤ Δ) (h : Δ < Δ') : gd k Δ' < gd k Δ := by
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have h1 : Δ / lam k < Δ' / lam k := div_lt_div_of_pos_right h hl
  have h2 : 0 ≤ Δ / lam k := div_nonneg h0 hl.le
  rw [gd_eq, gd_eq]
  have h3 : (Δ / lam k + k / 2) * (Δ / lam k - k / 2 + 4) < (Δ' / lam k + k / 2) * (Δ' / lam k - k / 2 + 4) := by
    have := hk.1; have := hk.2
    exact mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  have h4 := div_lt_div_of_pos_right h3 (show 0 < 2 * k by linarith [hk.1])
  linarith

theorem gd_le {k Δ Δ' : ℝ} (hk : flowing k) (h0 : 0 ≤ Δ) (h : Δ ≤ Δ') : gd k Δ' ≤ gd k Δ := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (gd_lt hk h0 h).le

theorem gd_crit {k : ℝ} (hk : flowing k) : gd k (lam k * (k / 2)) = 0 := by
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  rw [gd_eq, mul_div_cancel_left₀ _ hl.ne']
  have := hk.1
  field_simp; ring

/-- Above the critical height difference the number is not positive. -/
theorem gap_of_gd {k Δ : ℝ} (hk : flowing k) (h : 0 < gd k Δ) : Δ / lam k < k / 2 := by
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  by_contra h1
  have h2 : lam k * (k / 2) ≤ Δ := by rw [not_lt, le_div_iff₀ hl] at h1; linarith
  have h3 := gd_le hk (mul_nonneg hl.le (by linarith [hk.1])) h2
  linarith [gd_crit hk]

/-- **Contacts with a wall.** The points, after the last switch, at which the logarithm of a confined ray is on a wall. -/
def WallPart : Prop :=
  ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid → ∀ α ∈ ({π/2, 3*π/2} : Set ℝ), ∀ᵐ h ∂wpField p.r,
    (∀ t, Band p h.rep ((run u p h.rep).e.tipLog t)) → ∀ a, (∀ i ∈ (run u p h.rep).stages, i.2 ≤ a) →
      dimH (Complex.exp '' ((run u p h.rep).e.tipLog '' Ioi a ∩ range (wl p α h.rep))) ≤
        ENNReal.ofReal (gd p.q (|α - (run u p h.rep).angle| * p.σ))

/-- Two paths meet, soon after the time `s`, in a set of dimension more than `d`. -/
def Rich (d : ℝ) (x y : ℝ → ℂ) (s : ℝ) : Prop :=
  ∀ ε > 0, ¬ dimH (ex x '' Ioo s (s+ε) ∩ ex y '' Ioo s (s+ε)) ≤ ENNReal.ofReal d

/-- **The old ray and the switched ray** meet in a large set soon after the switch. -/
def MeetOld : Prop :=
  ∀ (K : ℝ) (p : Seed) (θ₀ : ℝ) (v : List (PlaneStop × ℝ)) (T : PlaneStop) (θ d : ℝ), p.sector K → (snoc θ₀ v T θ).valid →
    ∀ᵐ h ∂wpField p.r,
      let c := run ⟨θ₀, v⟩ p h.rep
      c.done = false → ∀ s, T c.stages c.e = some s → c.angle ≠ θ → 0 ≤ d → d < gd p.q (|c.angle - θ| * p.σ) →
        Rich d c.e.tipLog (run (snoc θ₀ v T θ) p h.rep).e.tipLog s

/-- **Two switched rays** with different angles meet in a large set soon after the switch. -/
def MeetNew : Prop :=
  ∀ (K : ℝ) (p : Seed) (θ₀ : ℝ) (v : List (PlaneStop × ℝ)) (T : PlaneStop) (θ θ' d : ℝ), p.sector K →
    (snoc θ₀ v T θ).valid → (snoc θ₀ v T θ').valid → θ ≠ θ' → 0 ≤ d → d < gd p.q (|θ - θ'| * p.σ) → ∀ᵐ h ∂wpField p.r,
      let c := run ⟨θ₀, v⟩ p h.rep
      c.done = false → ∀ s, T c.stages c.e = some s →
        Rich d (run (snoc θ₀ v T θ) p h.rep).e.tipLog (run (snoc θ₀ v T θ') p h.rep).e.tipLog s

/-- **The step.** `x` stays on the closed side `e` of the wall `f`, and the contacts of `x` with `f` have dimension at most `d`.
If `x` and `y` meet soon after `s` in a set of larger dimension, then `y` is on the closed side `e` after `s`. -/
theorem soon_step {f x y : ℝ → ℂ} {k D s d : ℝ} {e : Side} (hf : ProperLine f) (hx : Continuous x) (hy : ProperLine y)
    (hR : ∀ r q, s < q → f r = y q → NR k D (ex f) (ex y) r q) (he : ¬ Dir k D e) (h0 : x s = y s)
    (hb : ∀ t, x t ∈ closure (sd1 f e))
    (hd : dimH (Complex.exp '' (x '' Ioi s ∩ range f)) ≤ ENNReal.ofReal d) (hr : Rich d x y s) {t : ℝ} (ht : s < t) :
    y t ∈ closure (sd1 f e) := by
  by_contra hn
  have h1 : ∀ r ∈ Ioc s t, y r ∉ sd1 f e := fun r hr h => hn (stays hf hy hR he hr.1.le h hr.2)
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 (hx.continuousAt (x := s)) 1 one_pos
  obtain ⟨δ', hδ', h3⟩ := Metric.continuousAt_iff.1 (hy.cont.continuousAt (x := s)) 1 one_pos
  obtain ⟨-, hS'o, hdisj, -⟩ := (pair_sd f e).props hf
  refine hr (min (t - s) (min δ δ')) (lt_min (by linarith) (lt_min hδ hδ')) (le_trans (dimH_mono ?_) hd)
  rintro w ⟨⟨u, hu, rfl⟩, u', hu', h4⟩
  have m1 := min_le_left (t - s) (min δ δ')
  have m2 := (min_le_right (t - s) (min δ δ')).trans (min_le_left _ _)
  have m3 := (min_le_right (t - s) (min δ δ')).trans (min_le_right _ _)
  have d1 := h2 (x := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have d2 := h3 (x := u') (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu'.1, hu'.2])
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h4 : Complex.exp (y u') = Complex.exp (x u))
  have h5 : ‖(n * (2 * π * Complex.I) : ℂ)‖ < 2 := by
    have h6 : (n * (2 * π * Complex.I) : ℂ) = (y u' - y s) - (x u - x s) := by rw [hn', h0]; ring
    rw [h6]
    rw [dist_eq_norm] at d1 d2
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hn0 : n = 0 := by
    by_contra h6
    have h7 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h6
    rw [norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h5
    nlinarith [Real.pi_gt_three]
  have h6 : y u' = x u := by rw [hn', hn0]; simp
  refine ⟨x u, ⟨⟨u, hu.1, rfl⟩, ?_⟩, rfl⟩
  by_contra hL
  have h7 := (pair_sd f e).mem hf (h6 ▸ hL) (h1 u' ⟨hu'.1, by linarith [hu'.2]⟩)
  rw [h6] at h7
  exact Set.disjoint_left.1 (hdisj.closure_left hS'o) (hb u) h7

end IGBlueprint.Lib.N40_3Fin
