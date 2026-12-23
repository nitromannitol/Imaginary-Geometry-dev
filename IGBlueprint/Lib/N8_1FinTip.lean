import IGBlueprint.Lib.N8_1FinKey
import IGBlueprint.Lib.N7_3FinDone

/-!
# Node 8.1: the last piece of a pass and the motion of the boundary

`Tip k s c θ Θ B`: the chart `θ` beyond the last curve `c` of a pass on the side `s`, the homeomorphism
`Θ` of the line that it induces on the opposite side, and the heights `B w` in this chart when the last
word is `w`. When the marks of `w` are moved by `T`, the heights in the chart are moved by
`Θ⁻¹ ∘ T ∘ Θ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (Fit Hgt Trav Last Side1 Emb seen realPt_mem sign_ne sign_sq sign_opp
  realPt_zero side1_incident hgt_pocket low_pocket low_ray last_alongRay breaks_valid)

/-- The motion of the opposite side under the chart beyond a chord. -/
theorem exists_theta {s : Side} {A : Curve} {r : Pocket} (hr : Side1 s A r) :
    ∃ Θ : ℝ ≃o ℝ, Θ 0 = 0 ∧ ∀ y, 0 ≤ s.opp.sign * y → r.chart (realPt y) = realPt (Θ y) := by
  set o := s.opp with ho
  let g : ℝ → ℝ := fun y => (value (r.chart (realPt y))).re
  have hg0 : g 0 = 0 := by
    show (value (r.chart (realPt 0))).re = 0
    rw [realPt_zero, hr.ends.1]
    rfl
  have hg : ∀ y, 0 ≤ o.sign * y → r.chart (realPt y) = realPt (g y) := by
    intro y hy
    rcases hy.eq_or_lt with h | h
    · have e : y = 0 := (mul_eq_zero.1 h.symm).resolve_left (sign_ne _)
      rw [e, hg0, realPt_zero, hr.ends.1]
    · obtain ⟨z, hz, e⟩ := hr.to_opp (y := y) h
      have : g y = z := by
        show (value (r.chart (realPt y))).re = z
        rw [← e]
        rfl
      rw [this, e]
  have hpos : ∀ y, 0 < o.sign * y → 0 < o.sign * g y := by
    intro y hy
    obtain ⟨z, hz, e⟩ := hr.to_opp (y := y) hy
    rw [hg y hy.le] at e
    rw [← N7_3Fin.realPt_inj e]
    exact hz
  let F : ℝ → ℝ := fun y => if 0 ≤ o.sign * y then g y else y
  have hFs : ∀ y, 0 ≤ o.sign * y → F y = g y := fun y hy => ite_eq_left hy
  have hFn : ∀ y, o.sign * y < 0 → F y = y := fun y hy => ite_eq_right (not_le.2 hy)
  have hgc : ContinuousOn g {y | 0 ≤ o.sign * y} := by
    intro y hy
    have h1 : Tendsto (fun z => r.chart (realPt z)) (𝓝[{y | 0 ≤ o.sign * y}] y)
        (𝓝 (r.chart (realPt y))) :=
      (hr.emb.cont _ (realPt_mem y)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(continuous_realPt.tendsto y).mono_left nhdsWithin_le_nhds, .of_forall fun z => realPt_mem z⟩)
    rw [hg y hy] at h1
    refine (tendsto_realPt (h1.congr' ?_)).mono_right (le_of_eq rfl)
    filter_upwards [self_mem_nhdsWithin] with z hz using hg z hz
  have hFc : Continuous F := by
    refine continuous_if_le continuous_const (continuous_const.mul continuous_id) hgc
      continuousOn_id fun y hy => ?_
    have e : y = 0 := (mul_eq_zero.1 hy.symm).resolve_left (sign_ne _)
    rw [e, hg0]
  have hsgn : ∀ y, 0 ≤ o.sign * y → 0 ≤ o.sign * F y := by
    intro y hy
    rw [hFs y hy]
    rcases hy.eq_or_lt with h | h
    · have e : y = 0 := (mul_eq_zero.1 h.symm).resolve_left (sign_ne _)
      rw [e, hg0, mul_zero]
    · exact (hpos y h).le
  have hFi : Function.Injective F := by
    intro y z e
    rcases le_or_gt 0 (o.sign * y) with hy | hy <;> rcases le_or_gt 0 (o.sign * z) with hz | hz
    · rw [hFs y hy, hFs z hz] at e
      refine N7_3Fin.realPt_inj (hr.emb.inj (realPt_mem y) (realPt_mem z) ?_)
      rw [hg y hy, hg z hz, e]
    · have := hsgn y hy
      rw [e, hFn z hz] at this
      exact absurd this (not_le.2 hz)
    · have := hsgn z hz
      rw [← e, hFn y hy] at this
      exact absurd this (not_le.2 hy)
    · rwa [hFn y hy, hFn z hz] at e
  have hFsu : Function.Surjective F := by
    intro z
    rcases lt_trichotomy (o.sign * z) 0 with hz | hz | hz
    · exact ⟨z, hFn z hz⟩
    · have e : z = 0 := (mul_eq_zero.1 hz).resolve_left (sign_ne _)
      exact ⟨0, by rw [hFs 0 (by simp), hg0, e]⟩
    · have h1 := hr.base
      rw [Pocket.base, bank, hr.side] at h1
      have h2 : realPt z ∈ s.opp.physicalRay := ⟨z, hz, rfl⟩
      rw [← h1] at h2
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h2
      have hy' : 0 < o.sign * y := hy
      refine ⟨y, ?_⟩
      rw [hFs y hy'.le]
      rw [hg y hy'.le] at e
      exact N7_3Fin.realPt_inj e
  have hmono : StrictMono F := by
    refine (hFc.strictMono_of_inj hFi).resolve_right fun ha => ?_
    have h1 : F (-o.sign) = -o.sign := hFn _ (by rw [mul_neg, sign_sq]; norm_num)
    have h2 : F (-2 * o.sign) = -2 * o.sign := hFn _ (by
      rw [mul_left_comm, sign_sq]; norm_num)
    rcases lt_or_gt_of_ne (sign_ne o) with h | h
    · have := ha (show -o.sign < -2 * o.sign by linarith)
      rw [h1, h2] at this
      linarith
    · have := ha (show -2 * o.sign < -o.sign by linarith)
      rw [h1, h2] at this
      linarith
  refine ⟨hmono.orderIsoOfSurjective F hFsu, ?_, fun y hy => ?_⟩
  · show F 0 = 0
    rw [hFs 0 (by simp), hg0]
  · show _ = realPt (F y)
    rw [hFs y hy, hg y hy]

/-- The chart beyond the last curve, with the heights read in it. -/
structure Tip (s : Side) (c : Curve) (θ : SphereMap) (Θ : ℝ ≃o ℝ) (B : Word → ℝ → ℝ) : Prop where
  last : Last s θ c
  zero : Θ 0 = 0
  real : ∀ y, 0 ≤ s.opp.sign * y → θ (realPt y) = realPt (Θ y)
  move : ∀ T : ℝ ≃o ℝ, T 0 = 0 → ∀ w y, B (mvW T w) (Θ.symm (T (Θ y))) = B w y

/-- The reading of the heights at the end of the pass from the state `x`. -/
structure Ok (k : ℝ) (s : Side) (u : Wall) (θ : SphereMap) (B : Word → ℝ → ℝ) (x : St) : Prop where
  jump : ∃ J : Finset ℝ, ∀ y ∉ J, ∀ᶠ z in 𝓝 y, B x.2.1 z = B x.2.1 y
  hgt : Hgt k s u (ch x ∘ θ) (B x.2.1)
  low : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (ch x ∘ θ) (realPt y) ∉ s.opp.physicalRay →
    seen s u (ch x ∘ θ) y ≤ 0

variable {k : ℝ} {s : Side}

theorem tip_active (k : ℝ) {w : Word} {a : Stage} (ha : Fit s w a) (hl : a.life = ⊤) :
    ∃ θ Θ B, Tip s a.path θ Θ B ∧ ∀ (u : Wall) (x : St), Inv k s u x → Ok k s u θ B x := by
  have hfin : a.path.finish = pole := StrongMarkov.path_finish' ha.gen hl
  obtain ⟨-, h1⟩ := side1_incident ha.walk ha.simple hfin
  set r := incident a.path s.opp.sign with hr
  obtain ⟨Θ, h0, hΘ⟩ := exists_theta h1
  have hray : ∀ {T : ℝ ≃o ℝ}, T 0 = 0 → ∀ y, T y ∈ s.opp.ray ↔ y ∈ s.opp.ray := fun h y =>
    ray_mv h s.opp y
  have h0' : Θ.symm 0 = 0 := by rw [← h0, Θ.symm_apply_apply, h0]
  refine ⟨r.chart, Θ, fun w => r.pocketHeights w k, ⟨h1.last, h0, hΘ, fun T hT w y => ?_⟩,
    fun u x hx => ⟨⟨_, N4_5PointMean.piecewiseConstant_heights h1.chord k x.2.1⟩,
      hgt_pocket hx.trav hx.hgt h1 ha.thin, low_pocket hx.trav hx.hgt h1 ha.thin⟩⟩
  have hiff : Θ.symm (T (Θ y)) ∈ s.opp.ray ↔ y ∈ s.opp.ray := by
    rw [hray h0', hray hT, hray h0]
  unfold Pocket.pocketHeights
  rw [h1.side]
  by_cases hy : y ∈ s.opp.ray
  · rw [ite_eq_left (hiff.2 hy), ite_eq_left hy]
    have e : ∀ z, z ∈ s.opp.ray → r.atReal z = Θ z := fun z hz => by
      show (value (r.chart (realPt z))).re = Θ z
      rw [hΘ z (le_of_lt hz)]
      rfl
    rw [e _ (hiff.2 hy), e _ hy, Θ.apply_symm_apply, heights_mv hT]
  · rw [ite_eq_right (hiff.not.2 hy), ite_eq_right hy]

theorem tip_ray (hk : ordinary k) (s : Side) :
    ∃ θ Θ B, Tip s (alongRay s) θ Θ B ∧ ∀ (u : Wall) (x : St), Inv k s u x → ¬ x.2.1.ready →
      sit s x.2.1 = ∅ → Ok k s u θ B x := by
  refine ⟨id, OrderIso.refl ℝ, fun w => w.heights k, ⟨last_alongRay s, rfl, fun _ _ => rfl,
    fun T hT w y => heights_mv hT w k y⟩, fun u x hx hr hE =>
      ⟨⟨x.2.1.breaks, fun y hy => breaks_valid x.2.1 k y hy⟩, hx.hgt, low_ray hk hx.ord hx.hgt hr hE⟩⟩

end IGBlueprint.Lib.N8_1Fin
