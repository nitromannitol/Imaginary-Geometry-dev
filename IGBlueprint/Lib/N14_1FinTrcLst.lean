import IGBlueprint.Lib.N14_1FinTrcFwdChr
import IGBlueprint.Lib.N77_3FinGwd
import IGBlueprint.Lib.N14_1FinTrcFwdRed
import IGBlueprint.Lib.N77_3FinFac

/-!
# The last region: general facts on charts of the half plane

* `mo A t s`: the real Moebius map `x ↦ t - A / (x + s)`, with its inverse `mo A (-s) (-t)`.
* `inc3`: a chart which fixes `0` and `∞` and is real off two intervals, one on each side of `0`, is increasing off these intervals.
* `back`: a connected set in the image of a chart has a connected preimage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcLst
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N6_4Fin (rl)
open IGBlueprint.Lib.N77_3Fin.Sup (rl_of real_rl)

theorem real_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective h)

theorem real_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _

theorem real_zero : realPt 0 = pt 0 := congrArg pt Complex.ofReal_zero

theorem pole_closed : pole ∈ closure half := N4_5.pole_mem_closure_half

/-! ### Real Moebius maps -/

/-- The map `x ↦ t - A / (x + s)`. -/
def mo (A t s : ℝ) : SphereMap := N17_2Chart.aff A t ∘ exchange ∘ N17_2Chart.aff 1 s

theorem mo_cht {A : ℝ} (hA : 0 < A) (t s : ℝ) : Cht (mo A t s) :=
  (N7_3Fin.Emb.aff hA t).cht.comp (N9_3Fin.cht_exchange.comp (N7_3Fin.Emb.aff one_pos s).cht)

theorem mo_pole (A t s : ℝ) : mo A t s pole = realPt t := by
  show N17_2Chart.aff A t (exchange pole) = _
  rw [N17_2Ends.exchange_pole, N17_2Chart.aff_pt, mul_zero, zero_add]; rfl

theorem mo_pt (A t s : ℝ) {z : ℂ} (hz : z + s ≠ 0) : mo A t s (pt z) = pt (t - A / (z + s)) := by
  show N17_2Chart.aff A t (exchange (N17_2Chart.aff 1 s (pt z))) = _
  have h0 : ((1 : ℝ) : ℂ) * z + s ≠ 0 := by rwa [Complex.ofReal_one, one_mul]
  rw [N17_2Chart.aff_pt, N6_3.exchange_pt h0, N17_2Chart.aff_pt]
  refine congrArg pt ?_
  push_cast; rw [one_mul]; field_simp; ring

theorem mo_real (A t s : ℝ) {x : ℝ} (hx : x + s ≠ 0) : mo A t s (realPt x) = realPt (t - A / (x + s)) := by
  have h1 : (x : ℂ) + s ≠ 0 := by rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.2 hx
  show mo A t s (pt x) = _
  rw [mo_pt _ _ _ h1]; refine congrArg pt ?_; push_cast; rfl

theorem mo_ne (A t s : ℝ) : mo A t s (realPt (-s)) = pole := by
  show N17_2Chart.aff A t (exchange (N17_2Chart.aff 1 s (pt ((-s : ℝ) : ℂ)))) = _
  rw [N17_2Chart.aff_pt, show ((1 : ℝ) : ℂ) * ((-s : ℝ) : ℂ) + s = 0 by push_cast; ring, N17_2Ends.exchange_pt_zero]; rfl

theorem mo_mo {A : ℝ} (hA : 0 < A) (t s : ℝ) (p : Sph) : mo A t s (mo A (-s) (-t) p) = p := by
  induction p using OnePoint.rec with
  | infty => exact (congrArg _ (mo_pole A (-s) (-t))).trans (mo_ne A t s)
  | coe z =>
    show mo A t s (mo A (-s) (-t) (pt z)) = pt z
    have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
    by_cases h : z = t
    · have h1 : mo A (-s) (-t) (realPt t) = pole := by have := mo_ne A (-s) (-t); rwa [neg_neg] at this
      rw [h, show pt (t : ℂ) = realPt t from rfl, h1, mo_pole]
    · have h1 : z + ((-t : ℝ) : ℂ) ≠ 0 := by push_cast; rw [← sub_eq_add_neg]; exact sub_ne_zero.2 h
      have h2 : z - t ≠ 0 := sub_ne_zero.2 h
      have h3 : ((-s : ℝ) : ℂ) - A / (z + ((-t : ℝ) : ℂ)) + s = -(A / (z - t)) := by push_cast; rw [← sub_eq_add_neg]; ring
      rw [mo_pt _ _ _ h1, mo_pt _ _ _ (by rw [h3]; exact neg_ne_zero.2 (div_ne_zero hA' h2)), h3]
      refine congrArg pt ?_
      field_simp; ring

/-- A real Moebius map keeps the closed half plane. -/
theorem mo_image {A : ℝ} (hA : 0 < A) (t s : ℝ) : mo A t s '' closure half = closure half := by
  refine (mo_cht hA t s).maps.image_subset.antisymm fun p hp => ⟨_, (mo_cht hA (-s) (-t)).maps hp, mo_mo hA t s p⟩

/-! ### Charts which fix `0` and `∞` -/

theorem emb {φ : SphereMap} (h : Cht φ) (ht : φ pole = pole) : N7_3Fin.Emb φ := ⟨h.cont, h.inj, ht, h.up, h.diff⟩

theorem rl_inj {φ : SphereMap} (h : Cht φ) {x y : ℝ} (hx : ∃ z, φ (realPt x) = realPt z) (hy : ∃ z, φ (realPt y) = realPt z)
    (e : rl φ x = rl φ y) : x = y :=
  real_inj (h.inj (real_closed x) (real_closed y) (by rw [real_rl hx, real_rl hy, e]))

/-- **Beyond a point from which on the chart is real, it is above all other values.** -/
theorem far_up {φ : SphereMap} (h : Cht φ) (ht : φ pole = pole) {r x y : ℝ} (hr : ∀ z, r ≤ z → ∃ v, φ (realPt z) = realPt v)
    (hx : ∃ v, φ (realPt x) = realPt v) (hy : r ≤ y) (hxy : x < y) : rl φ x < rl φ y := by
  have E := emb h ht
  have hm := N77_3Fin.Sup.Emb.strict E hr
  by_contra hn
  have hne : rl φ x ≠ rl φ y := fun e => hxy.ne (rl_inj h hx (hr y hy) e)
  have hlt : rl φ y < rl φ x := lt_of_le_of_ne (not_lt.1 hn) hne.symm
  -- the values go to infinity
  have h1 : ∃ z, y < z ∧ rl φ x < rl φ z := by
    by_contra hb
    push Not at hb
    have h2 : Tendsto (fun z : ℝ => φ (realPt z)) atTop (𝓝 pole) := by
      have h3 : Tendsto (fun z : ℝ => realPt (Side.right.sign * z)) atTop (𝓝[closure half] pole) := N77_3Fin.real_far .right
      have h4 := (h.cont pole pole_closed).tendsto.comp h3
      rw [ht] at h4
      refine h4.congr fun z => ?_
      show φ (realPt ((1 : ℝ) * z)) = _
      rw [one_mul]
    have hK : IsClosed (realPt '' Icc (rl φ y) (rl φ x)) := (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
    obtain ⟨v, _, hv⟩ := hK.mem_of_tendsto h2 (by
      filter_upwards [eventually_gt_atTop y] with z hz
      exact ⟨rl φ z, ⟨(hm hy (hy.trans hz.le) hz).le, hb z hz⟩, (real_rl (hr z (hy.trans hz.le))).symm⟩)
    exact real_pole _ hv
  obtain ⟨z, hz, h2⟩ := h1
  obtain ⟨m, hm1, hm2⟩ := intermediate_value_Icc hz.le (N77_3Fin.Sup.Emb.rl_cont E).continuousOn ⟨hlt.le, h2.le⟩
  exact absurd (rl_inj h (hr m (hy.trans hm1.1)) hx hm2) (hxy.trans_le hm1.1).ne'

theorem strictOn {φ : SphereMap} (h : Cht φ) (ht : φ pole = pole) {S : Set ℝ} (hS : S.OrdConnected) (hr : ∀ y ∈ S, ∃ t, φ (realPt y) = realPt t) :
    StrictMonoOn (rl φ) S := N77_3Fin.Sup.Emb.strictOn (emb h ht) hS hr

/-- The same on the left. -/
theorem far_down {φ : SphereMap} (h : Cht φ) (ht : φ pole = pole) {r x y : ℝ} (hr : ∀ z, z ≤ r → ∃ v, φ (realPt z) = realPt v)
    (hx : ∃ v, φ (realPt x) = realPt v) (hy : y ≤ r) (hxy : y < x) : rl φ y < rl φ x := by
  have E := emb h ht
  have hm := strictOn h ht ordConnected_Iic hr
  by_contra hn
  have hne : rl φ x ≠ rl φ y := fun e => hxy.ne (rl_inj h hx (hr y hy) e).symm
  have hlt : rl φ x < rl φ y := lt_of_le_of_ne (not_lt.1 hn) hne
  have h1 : ∃ z, z < y ∧ rl φ z < rl φ x := by
    by_contra hb
    push Not at hb
    have h2 : Tendsto (fun z : ℝ => φ (realPt (-z))) atTop (𝓝 pole) := by
      have h3 : Tendsto (fun z : ℝ => realPt (Side.left.sign * z)) atTop (𝓝[closure half] pole) := N77_3Fin.real_far .left
      have h4 := (h.cont pole pole_closed).tendsto.comp h3
      rw [ht] at h4
      refine h4.congr fun z => ?_
      show φ (realPt ((-1 : ℝ) * z)) = _
      rw [neg_one_mul]
    have hK : IsClosed (realPt '' Icc (rl φ x) (rl φ y)) := (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
    obtain ⟨v, _, hv⟩ := hK.mem_of_tendsto h2 (by
      filter_upwards [eventually_gt_atTop (-y)] with z hz
      have hz' : -z < y := by linarith
      exact ⟨rl φ (-z), ⟨hb _ hz', (hm (hz'.le.trans hy) hy hz').le⟩, (real_rl (hr _ (hz'.le.trans hy))).symm⟩)
    exact real_pole _ hv
  obtain ⟨z, hz, h2⟩ := h1
  obtain ⟨m, hm1, hm2⟩ := intermediate_value_Icc hz.le (N77_3Fin.Sup.Emb.rl_cont E).continuousOn ⟨h2.le, hlt.le⟩
  exact absurd (rl_inj h (hr m (hm1.2.trans hy)) hx hm2) (hm1.2.trans_lt hxy).ne

/-- **A chart which is real off two intervals on the two sides of `0` is increasing there.** -/
theorem inc3 {φ : SphereMap} (h : Cht φ) (ht : φ pole = pole) {l₁ l₂ r₁ r₂ : ℝ} (hl : l₂ ≤ 0) (hr : 0 ≤ r₁)
    (hR : ∀ x, x ∉ Ioo l₁ l₂ → x ∉ Ioo r₁ r₂ → ∃ v, φ (realPt x) = realPt v) {x y : ℝ} (hx : x ∉ Ioo l₁ l₂) (hx' : x ∉ Ioo r₁ r₂)
    (hy : y ∉ Ioo l₁ l₂) (hy' : y ∉ Ioo r₁ r₂) (hxy : x < y) : rl φ x < rl φ y := by
  have vx := hR x hx hx'
  have vy := hR y hy hy'
  by_cases h1 : r₂ ≤ y ∧ 0 ≤ y
  · exact far_up h ht (r := max r₂ 0) (fun z hz => hR z (fun hn => by linarith [hn.2, (le_max_right r₂ 0).trans hz])
      fun hn => by linarith [hn.2, (le_max_left r₂ 0).trans hz]) vx (max_le h1.1 h1.2) hxy
  by_cases h2 : x ≤ l₁ ∧ x ≤ 0
  · exact far_down h ht (r := min l₁ 0) (fun z hz => hR z (fun hn => by linarith [hn.1, hz.trans (min_le_left l₁ 0)])
      fun hn => by linarith [hn.1, hz.trans (min_le_right l₁ 0)]) vy (le_min h2.1 h2.2) hxy
  have h3 : y ≤ r₁ := by
    by_contra hn
    rw [not_le] at hn
    exact h1 ⟨not_lt.1 fun h4 => hy' ⟨hn, h4⟩, by linarith⟩
  have h4 : l₂ ≤ x := by
    by_contra hn
    rw [not_le] at hn
    exact h2 ⟨not_lt.1 fun h4 => hx ⟨h4, hn⟩, by linarith⟩
  exact strictOn h ht (ordConnected_Icc (a := l₂) (b := r₁)) (fun z hz => hR z (fun hn => by linarith [hn.2, hz.1]) fun hn => by linarith [hn.1, hz.2])
    ⟨h4, hxy.le.trans h3⟩ ⟨h4.trans hxy.le, h3⟩ hxy

/-! ### The inverse of a chart -/

/-- The inverse of a chart on the image of the closed half plane. -/
def inv (φ : SphereMap) : SphereMap := InverseOn φ (closure half)

theorem inv_spec {φ : SphereMap} {p : Sph} (hp : p ∈ φ '' closure half) : inv φ p ∈ closure half ∧ φ (inv φ p) = p := Classical.epsilon_spec hp

theorem inv_eq {φ : SphereMap} (h : Cht φ) {p : Sph} (hp : p ∈ closure half) : inv φ (φ p) = p :=
  h.inj (inv_spec ⟨p, hp, rfl⟩).1 hp (inv_spec ⟨p, hp, rfl⟩).2

theorem inv_cont {φ : SphereMap} (h : Cht φ) : ContinuousOn (inv φ) (φ '' closure half) := (Inv_spec h).1

/-- A connected set in the image has a connected preimage. -/
theorem back {φ : SphereMap} (h : Cht φ) {S : Set Sph} (hS : IsPreconnected S) (hs : S ⊆ φ '' closure half) : IsPreconnected (inv φ '' S) :=
  hS.image _ ((inv_cont h).mono hs)

end IGBlueprint.Lib.N14_1FinTrcLst
