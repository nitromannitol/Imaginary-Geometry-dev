import IGBlueprint.Lib.N14_1FinTrcFwdSpl
import IGBlueprint.Lib.N10_7FinCap

/-!
# No return behind a low route

`Beh Φ w j β g K`: the chart `Φ` with a low route `K`; the marks of the word `w` are on the side `j`, and the points between two marks are high.
* `Beh.ratio`: the marks are in a cluster, which is short when `g` is large.
* `sgl_ret`: the word with one mark. **`no_ret`**: a chord of the word `w` rarely comes back to the high part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N10_7Fin (Zp Reg lowC mem_lowC eA eA_pos)

attribute [-instance] curveTopology

variable {Φ : SphereMap} {K : Set Sph} {j : Side} {β g : ℝ} {w : Word} {k : ℝ}

/-- The chart behind a low route, and the marks. -/
structure Beh (Φ : SphereMap) (w : Word) (j : Side) (β g : ℝ) (K : Set Sph) : Prop where
  zp : Zp Φ
  zpe : Zp (exchange ∘ Φ)
  route : Low Φ β K
  inf : ¬ high β (Φ pole)
  ray : ∀ m ∈ w.atSide j, m.1 ∈ j.ray
  clus : ∀ m ∈ w.atSide j, ∀ m' ∈ w.atSide j, ∀ x ∈ j.ray, |m.1| < |x| → |x| < |m'.1| → high (β + g) (Φ (realPt x))

/-- The low route meets each circle. -/
theorem Low.circle (h : Low Φ β K) {r : ℝ} (hr : 0 < r) : ∃ z : ℂ, pt z ∈ K ∧ 0 ≤ z.im ∧ ‖z‖ = r := by
  obtain ⟨b, hb, hbr⟩ := h.far r
  obtain ⟨z, h1, h2, h3⟩ := N14_1FinTrcRom.hit (c := 0) h.conn h.sub h.zero (r := r) (by simpa using hr) (.inr ⟨b, hb, by simpa using hbr⟩)
  exact ⟨z, h1, h2, by simpa using h3⟩

/-- **The marks are in a short cluster.** -/
theorem Beh.ratio (h : Beh Φ w j β g K) (hg : 0 < g) {m m' : ℝ × ℝ} (hm : m ∈ w.atSide j) (hm' : m' ∈ w.atSide j) :
    |m'.1| ≤ Real.exp (2 * π * (eA / g)) * |m.1| := by
  have h1 : 0 < |m.1| := abs_pos.2 (ray_ne (h.ray m hm))
  have hE : 1 ≤ Real.exp (2 * π * (eA / g)) := Real.one_le_exp (by have := eA_pos; positivity)
  rcases le_or_gt |m'.1| |m.1| with h2 | h2
  · exact h2.trans (le_mul_of_one_le_left h1.le hE)
  obtain ⟨u, u1, u2, -, u3, u4, u5⟩ := N10_7Fin.exists_cutL (L := g) (R := Real.exp (β + g)) hg (Real.exp_pos _)
  have hu : Tfn u (eA / g) := ⟨u1, u2, u5⟩
  have e1 : Real.exp (-g) * Real.exp (β + g) = Real.exp β := by rw [← Real.exp_add]; congr 1; ring
  rw [e1] at u3
  have lo : ∀ p, ¬ high β p → ext u p = 1 := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := N10_8Fin.not_high.1 hp
    exact u3 z (by simpa using hz)
  have hi : ∀ p, high (β + g) p → ext u p = 0 := fun p hp => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine u4 z (not_lt.1 fun h3 => ?_)
      exact N10_8Fin.high_notMem hp ⟨z, by simpa using h3.le, rfl⟩
  have key := N14_1FinTrcRom.ratio (c := 0) h.zp hu (by simp) h1 h2 (c₀ := 0) (c₁ := 1) (by norm_num) (fun r hr => by
    have hr0 : 0 < r := h1.trans hr.1
    have hab : |j.sign * r| = r := by rw [abs_mul, sgn_abs, one_mul, abs_of_pos hr0]
    refine ⟨((j.sign * r : ℝ) : ℂ), hi _ (h.clus m hm m' hm' (j.sign * r) ?_ (by rw [hab]; exact hr.1) (by rw [hab]; exact hr.2)), by simp, ?_⟩
    · cases j <;> simp [Side.ray, Side.sign, hr0]
    · rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, hab]) (fun r hr => by
    obtain ⟨z, z1, z2, z3⟩ := h.route.circle (h1.trans hr.1)
    exact ⟨z, lo _ (h.route.low _ z1), z2, by rw [sub_zero, z3]⟩)
  rw [← div_le_iff₀ h1]
  exact (Real.log_le_iff_le_exp (div_pos (h1.trans h2) h1)).1 key

/-- The part which is higher than the level `h`, a closed set. -/
def Ret (Φ : SphereMap) (h : ℝ) : Set Sph := closure half ∩ Φ ⁻¹' {p | low h p}ᶜ

theorem Ret.closed (hΦ : Zp Φ) (h : ℝ) : IsClosed (Ret Φ h) :=
  hΦ.cont.preimage_isClosed_of_isClosed isClosed_closure (N14_1.isOpen_low h).isClosed_compl

theorem exch_low {h : ℝ} {p : Sph} (hp : ¬ low h p) : exchange p ∈ lowC (Real.exp (-h)) := by
  have h0 : p ≠ pt 0 := fun e => hp (.inl e)
  induction p using OnePoint.rec with
  | infty => rw [show OnePoint.infty = pole from rfl, N6_3.exchange_pole, mem_lowC]; simpa using (Real.exp_pos _).le
  | coe z =>
    have hz : z ≠ 0 := fun e => h0 (by rw [e]; rfl)
    have h1 : h ≤ Real.log ‖z‖ := not_lt.1 fun h2 => hp (.inr ⟨OnePoint.coe_ne_infty _, h2⟩)
    have h2 := (Real.le_log_iff_exp_le (norm_pos_iff.2 hz)).1 h1
    show exchange (pt z) ∈ _
    rw [N6_3.exchange_pt hz, mem_lowC, norm_neg, norm_inv, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h2

/-- **The word with one mark.** -/
theorem sgl_ret (hk : ordinary k) {r : ℝ} (hr : -2 < r) : ∃ K₀ c : ℝ, 0 < K₀ ∧ 0 < c ∧ ∀ (Φ : SphereMap) (w : Word) (j : Side) (β g : ℝ) (K : Set Sph),
    Beh Φ w j β g K → 1 ≤ g → ∀ x : ℝ, 0 < x →
      (chordal k (sgl j (j.sign * x) r)).real {c | (c.trace ∩ Ret Φ (β + g)).Nonempty} ≤ K₀ * Real.exp (-c * g) := by
  obtain ⟨a, C, ha, hC, hd⟩ := N10_7Fin.disk_gen hk (r := min 0 r) (B := |r|) (lt_min (by norm_num) hr) (abs_nonneg r)
  obtain ⟨K₁, c, hK, hc, hl⟩ := N10_7Fin.low_of_disk a C ha hC
  refine ⟨2 * K₁ * Real.exp c, c, by positivity, hc, fun Φ w j β g K h hg x hx => ?_⟩
  have hw : (sgl j (j.sign * x) r).legal := sgl_legal (by cases j <;> simp [Side.sign, hx.le]) hr
  have hwr := N5_2.ready_of_legal hw
  obtain ⟨r1, r2⟩ := split (Φ := Φ) (β' := β + 1 / 2) (β₁ := β + 1) h.zp.cont h.route (by linarith) (by linarith) h.inf j
  have hP : IsProbabilityMeasure (chordal k (sgl j (j.sign * x) r)) := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hwr.1
  have dk : ∀ (i : Side) (y : ℂ), y.im = bankCoord i → ∀ h ∈ Ioo (0 : ℝ) 1, (chordal k (sgl j (j.sign * x) r)).real {c | enters c (ball y h)} ≤ C * h ^ a :=
    fun i y hy => hd _ i hwr (fun σ z _ => (sgl_bdd j _ r).2 σ z) y hy fun z _ => by
      rcases side_or i j with rfl | rfl
      · rw [cum_sgl]; split_ifs
        · exact min_le_right _ _
        · exact min_le_left _ _
      · rw [cum_nil (sgl_at j _ r).2]; exact min_le_left _ _
  have a1 := hl (L := g - 1) hk hwr h.zpe (Real.exp_pos (-(β + 1))) (by linarith) r1 fun y _ hy _ _ => dk _ y hy
  have a2 := hl (L := g - 1) hk hwr h.zpe (Real.exp_pos (-(β + 1))) (by linarith) r2 fun y _ hy _ _ => dk _ y hy
  have e1 : Real.exp (-(g - 1)) * Real.exp (-(β + 1)) = Real.exp (-(β + g)) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-c * (g - 1)) = Real.exp c * Real.exp (-c * g) := by rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2] at a1 a2
  have h3 : {c : Curve | (c.trace ∩ Ret Φ (β + g)).Nonempty} ⊆
      {c | ∃ p ∈ c.trace, p ∈ Wing Φ (β + 1 / 2) j ∧ (exchange ∘ Φ) p ∈ lowC (Real.exp (-(β + g)))} ∪
        {c | ∃ p ∈ c.trace, p ∈ Hi Φ (β + 1 / 2) \ Wing Φ (β + 1 / 2) j ∧ (exchange ∘ Φ) p ∈ lowC (Real.exp (-(β + g)))} := by
    rintro c ⟨p, hp, p1, p2⟩
    have p3 : p ∈ Hi Φ (β + 1 / 2) := ⟨p1, high_of (by linarith) p2⟩
    by_cases p4 : p ∈ Wing Φ (β + 1 / 2) j
    · exact .inl ⟨p, hp, p4, exch_low p2⟩
    · exact .inr ⟨p, hp, ⟨p3, p4⟩, exch_low p2⟩
  calc _ ≤ _ := measureReal_mono h3
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ K₁ * (Real.exp c * Real.exp (-c * g)) + K₁ * (Real.exp c * Real.exp (-c * g)) := add_le_add a1 a2
    _ = _ := by ring

end IGBlueprint.Lib.N14_1FinTrcFwd
