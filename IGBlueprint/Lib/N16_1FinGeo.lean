import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.N15_5FinJoin

/-!
# Node 16.1: matching the chart of the future with the pocket chart of the flow line

`chart_match`: a chart with the boundary behaviour of the normalized left pocket chart of `A` is that chart.
`banks_match`: at the first visit of `-x`, let `A` be the left boundary of the past, read through
`T z = -1/z - 1/x`.  Then, up to a dilation, `T ∘ ψ ∘ mob ℓ⁻¹` is the left pocket chart of `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib

theorem neg_not_half (y : ℝ) : realPt y ∉ half := N7_3Fin.realPt_not_half y

theorem left_ray {t : ℝ} : t ∈ Side.left.ray ↔ t < 0 := by
  show 0 < (-1 : ℝ) * t ↔ _
  constructor <;> intro h <;> linarith

theorem right_ray {t : ℝ} : t ∈ Side.left.opp.ray ↔ 0 < t := by
  show 0 < (1 : ℝ) * t ↔ _
  constructor <;> intro h <;> linarith

variable {A X : Curve} {G p ψ : SphereMap} {D U : Region} {x ℓ : ℝ}

theorem chart_match (hp : N3_2.Fit A .left p) (hG : Extended G half D) (hD : D ⊆ half \ A.trace)
    (shore : ∀ t < 0, G (realPt t) ∉ half ∧ G (realPt t) ∉ A.trace)
    (opp : ∀ t > 0, G (realPt t) ∈ A.trace) (h0 : G (pt 0) ∈ A.trace) (h1 : G pole ∈ A.trace)
    (hm : G (realPt (-1)) = realPt (-1)) : EqOn G p (closure half) := by
  have him : G '' half = D := hG.1.2.2.1.image_eq
  have hGr : Extended G half (G '' half) := him.symm ▸ hG
  have hins : G '' half ⊆ half \ A.trace := him.symm ▸ hD
  have hcl : closure (G '' half) ∩ (half \ A.trace) ⊆ G '' half := by
    have hc : closure (G '' half) ⊆ G '' closure half :=
      closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image_of_continuousOn hG.2).isClosed
    rintro y ⟨hy, hw, hn⟩
    obtain ⟨x, hx, rfl⟩ := hc hy
    by_cases hm : x ∈ half
    · exact ⟨x, hm, rfl⟩
    by_cases hp : x = pole
    · exact (hn (hp.symm ▸ h1)).elim
    obtain ⟨t, rfl⟩ := N4_5B.frontier_real ⟨hx, hm⟩ hp
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact ((shore t ht).1 hw).elim
    · exact (hn (by rw [N7_3Fin.realPt_zero]; exact h0)).elim
    · exact (hn (opp t ht)).elim
  have hs : Side.left.sign = -1 := rfl
  have hn := (shore (-1) (by norm_num)).2
  rw [hm] at hn
  have hb1 : realPt (-1) ∈ closure (G '' half) := by
    have h' := hG.2.image_closure (mem_image_of_mem G (N9_8.realPt_mem_closure_half (-1)))
    rwa [hm] at h'
  have hb2 : realPt (-1) ∈ closure (p '' half) := by
    have h' := hp.ext.2.image_closure (mem_image_of_mem p (N9_8.realPt_mem_closure_half (-1)))
    have hq : p (realPt (-1)) = realPt (-1) := hp.mark
    rwa [hq] at h'
  have e := N6_6Region.region_at hGr.1.2.1 hp.ext.1.2.1 hins hp.inside hcl hp.rel_closed hn hb1 hb2
  have hg := hp.ext
  rw [← e] at hg
  refine N6_6.eqOn_of_signs (T := A.trace) (σ := -1) (by norm_num) hGr hg hp.inj
    (fun _ hu h => N17_2Comp.pole_not_mem_half (h ▸ (hins hu).1))
    (fun t ht => (shore t (by linarith)).2) (fun t ht => opp t (by linarith))
    (fun t ht => (hp.shore t (left_ray.2 (by linarith))).2)
    (fun t ht => hp.opposite t (right_ray.2 (by linarith))) ?_ (hm.trans hp.mark.symm)
  have := hp.entry
  rwa [N7_3Fin.realPt_zero] at this

/-! ### Values on the real line -/

theorem mob_zero (v : ℝ) : mob v (pt 0) = pt 0 := by
  unfold mob
  rw [N7_1C.exchange_zero, show translate (-(v : ℂ)) pole = pole from rfl, N7_1C.exchange_pole]

theorem mob_pole {v : ℝ} (hv : v ≠ 0) : mob v pole = realPt v⁻¹ := by
  unfold mob
  rw [N7_1C.exchange_pole, translate_pt, zero_add, ← Complex.ofReal_neg]
  rw [show pt ((-v : ℝ) : ℂ) = realPt (-v) from rfl, DefectA03.exchange_realPt (neg_ne_zero.2 hv), inv_neg,
    neg_neg]

theorem mob_real {v t : ℝ} (h : 1 + v * t ≠ 0) : mob v (realPt t) = realPt (t / (1 + v * t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [N7_3Fin.realPt_zero, mob_zero, zero_div, N7_3Fin.realPt_zero]
  unfold mob
  rw [DefectA03.exchange_realPt ht]
  have e : translate (-(v : ℂ)) (realPt (-t⁻¹)) = realPt (-(1 + v * t) / t) := by
    show pt (((-t⁻¹ : ℝ) : ℂ) + -(v : ℂ)) = pt ((-(1 + v * t) / t : ℝ) : ℂ)
    congr 1
    rw [← Complex.ofReal_neg, ← Complex.ofReal_add]
    congr 1
    field_simp
    ring
  rw [e, DefectA03.exchange_realPt (div_ne_zero (neg_ne_zero.2 h) ht)]
  congr 1
  field_simp

theorem mob_blow {v t : ℝ} (ht : t ≠ 0) (h : 1 + v * t = 0) : mob v (realPt t) = pole := by
  unfold mob
  rw [DefectA03.exchange_realPt ht]
  have e : translate (-(v : ℂ)) (realPt (-t⁻¹)) = pt 0 := by
    show pt (((-t⁻¹ : ℝ) : ℂ) + -(v : ℂ)) = pt 0
    congr 1
    rw [← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
    field_simp
    linarith
  rw [e, N7_1C.exchange_zero]

/-- The change of coordinates sending `-x`, `0`, `∞` to `0`, `∞`, `-1/x`. -/
def turn (x : ℝ) : SphereMap := fun z => exchange (mob x⁻¹ z)

theorem mob_turn (x : ℝ) : Mob (turn x) := mob_exchange.comp (mob_mob x⁻¹)

theorem turn_eq (x : ℝ) (z : Sph) : turn x z = translate (-((x⁻¹ : ℝ) : ℂ)) (exchange z) := by
  unfold turn mob
  rw [N3_2.exchange_exchange]

theorem turn_zero (x : ℝ) : turn x (pt 0) = pole := by
  rw [turn_eq, N7_1C.exchange_zero]; rfl

theorem turn_pole (x : ℝ) : turn x pole = realPt (-x⁻¹) := by
  rw [turn_eq, N7_1C.exchange_pole, translate_pt, zero_add, ← Complex.ofReal_neg]
  rfl

theorem turn_real (x : ℝ) {t : ℝ} (ht : t ≠ 0) : turn x (realPt t) = realPt (-t⁻¹ - x⁻¹) := by
  rw [turn_eq, DefectA03.exchange_realPt ht]
  show pt (((-t⁻¹ : ℝ) : ℂ) + -((x⁻¹ : ℝ) : ℂ)) = pt ((-t⁻¹ - x⁻¹ : ℝ) : ℂ)
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_add, sub_eq_add_neg]

theorem turn_mark (hx : 0 < x) : turn x (realPt (-x)) = pt 0 := by
  rw [turn_real x (neg_ne_zero.2 hx.ne'), inv_neg, neg_neg, sub_self, N7_3Fin.realPt_zero]

theorem turn_neg (hx : 0 < x) {y : ℝ} (hy : y < -x ∨ 0 < y) : ∃ s < 0, turn x (realPt y) = realPt s := by
  have hy0 : y ≠ 0 := by rcases hy with h | h <;> [exact (by linarith : y < 0).ne; exact h.ne']
  refine ⟨_, ?_, turn_real x hy0⟩
  have hxi := inv_pos.2 hx
  rcases hy with h | h
  · have h1 : (-y)⁻¹ < x⁻¹ := (inv_lt_inv₀ (by linarith) hx).2 (by linarith)
    rw [inv_neg] at h1
    linarith
  · have := inv_pos.2 h
    linarith

end IGBlueprint.Lib.N16_1Fin
