import IGBlueprint.Lib.N42_1FinThr
import IGBlueprint.Lib.N7_3FinFit

/-!
# Node 72.7, `PairStep` and `LiftStep`: the word at the tip

`cum_tip`: at a visit to a real point `x` the word at the tip has at `0` the sum of the word up to `x`; `cum_off`: on a side which is not visited the sum at `0` is `0`.
`ready_tip`: so the word at the tip is ready unless the visited point has a sum `≤ -2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fpl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin

variable {v : Word} {a : Stage} {t : ℝ≥0} {s : Side} {x : ℝ}

theorem cum_pushed {W : ℝ → ℝ} {t : ℝ} (s : Side) :
    (pushed v W t).cum s 0 = ((v.atSide s).map fun p => if loc s W t p.1 = 0 then p.2 else 0).sum := by
  rw [N14_1.cum_list', atSide_pushed, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => if_congr abs_nonpos_iff rfl rfl

theorem cum_tip (h : Reg v a) (hv : v.ordered) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hx : x ∈ s.ray) (he : a.η t = (x : ℂ)) :
    (a.reword v t).cum s 0 = v.cum s |x| := by
  obtain ⟨W, rfl, -, -, -, -, h4, -⟩ := h.alive ht0 ht
  obtain ⟨b, hb, hbW, hbη, -⟩ := h.exists_fine ht0 ht
  have hl : Lnd s b.toDrive.realDriver t x := lnd_of hb.good ht0 hx (by rw [hbη t le_rfl, he]) fun u hu e => by
    rw [hbη u hu.le, ← he] at e
    exact hu.ne (h.inj ((ENNReal.coe_le_coe.2 hu.le).trans ht) ht e)
  have e : b.toDrive.realDriver = a.toDrive.realDriver := by unfold Drive.realDriver; rw [hbW]
  rw [e] at hl
  rw [h4, cum_pushed, N14_1.cum_list']
  congr 1
  refine List.map_congr_left fun p hp => if_congr ?_ rfl rfl
  have h5 := ordered_side hv hp
  rw [hl.iff, abs_ray hx]
  have : |p.1| = s.sign * p.1 := by
    cases s <;> simp only [Side.sign] at h5 ⊢
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  rw [this]

theorem cum_off (h : Reg v a) (hv : v.ordered) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hn : ∀ x ∈ s.ray, a.η t ≠ (x : ℂ)) :
    (a.reword v t).cum s 0 = 0 := by
  obtain ⟨W, -, hd, -, -, h3, h4, -⟩ := h.alive ht0 ht
  rw [h4, cum_pushed]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  refine ite_eq_right fun h0 => ?_
  have h5 := ordered_side hv hp
  have hgeo := h.geo ht0 ht
  have h6 : Tendsto (fun r : ℝ => a.zipChart t (realPt (s.sign * r))) (𝓝[>] 0) (𝓝 (a.zipChart t (pt 0))) := by
    have h7 : Tendsto (fun r : ℝ => realPt (s.sign * r)) (𝓝[>] 0) (𝓝[closure half] (pt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => realPt_mem _⟩
      have h8 : Continuous fun r : ℝ => realPt (s.sign * r) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
      have h9 := (h8.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [mul_zero, realPt_zero] at h9
      exact h9
    refine (hgeo.cont (pt 0) ?_).tendsto.comp h7
    rw [← realPt_zero]; exact realPt_mem 0
  have htip : a.zipChart t (pt 0) = pt (a.η t) := by
    rw [hgeo.tip]
    obtain ⟨R, hR, hRu⟩ := h.segment_eq t
    rw [hR, N4_3Rep.finish_ofRaw, hRu]
    simp
  rw [htip] at h6
  have hC : IsClosed ((fun y : ℝ => realPt y) '' {y | s.sign * p.1 ≤ s.sign * y} ∪ {pole}) := by
    have h7 : IsClosed (pt '' ((fun y : ℝ => (y : ℂ)) '' {y | s.sign * p.1 ≤ s.sign * y}) ∪ {pole}) := by
      have h8 : IsClosed ((fun y : ℝ => (y : ℂ)) '' {y | s.sign * p.1 ≤ s.sign * y}) :=
        Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ (isClosed_le continuous_const (by fun_prop))
      have h9 : (pt '' ((fun y : ℝ => (y : ℂ)) '' {y | s.sign * p.1 ≤ s.sign * y}) ∪ {pole})ᶜ =
          pt '' ((fun y : ℝ => (y : ℂ)) '' {y | s.sign * p.1 ≤ s.sign * y})ᶜ := by
        ext q
        cases q using OnePoint.rec with
        | infty => exact ⟨fun h => absurd (Or.inr rfl) h, fun ⟨z, _, hz⟩ => absurd hz (OnePoint.coe_ne_infty z)⟩
        | coe z =>
          constructor
          · exact fun h => ⟨z, fun h' => h (Or.inl ⟨z, h', rfl⟩), rfl⟩
          · rintro ⟨z', h1, h2⟩ (⟨z'', h3, h4⟩ | h3)
            · exact h1 (OnePoint.coe_injective (h4.trans h2.symm) ▸ h3)
            · exact OnePoint.coe_ne_infty z h3
      rw [← isOpen_compl_iff, h9]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h8.isOpen_compl
    rw [image_image] at h7
    exact h7
  have h10 := hC.mem_of_tendsto h6 (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h11 : 0 < s.sign * (s.sign * r) := by rw [← mul_assoc, sign_sq, one_mul]; exact hr
    obtain ⟨z, h12, h13, h14⟩ := hd.surj h5 (y := s.sign * r) (by rw [h0, mul_zero]; exact h11)
    refine Or.inl ⟨z, h12.le, ?_⟩
    have := h3 z h13
    rw [h14] at this
    exact this.symm)
  rcases h10 with ⟨y, hy, hy'⟩ | h10
  · have h11 : a.η t = (y : ℂ) := (OnePoint.coe_injective hy').symm
    rcases (h5.trans hy).eq_or_lt with h12 | h12
    · have h13 : y = 0 := (mul_eq_zero.1 h12.symm).resolve_left (sign_ne s)
      rw [h13, Complex.ofReal_zero, ← h.gen.1.1] at h11
      exact ht0.ne' (h.inj ht (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ a.life by simp) h11)
    · exact hn y h12 h11
  · exact absurd h10 (OnePoint.coe_ne_infty _)

/-- **The word at the tip at a visit to a real point.** -/
theorem ready_tip (h : Reg v a) (hv : v.ordered) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hx : x ∈ s.ray) (he : a.η t = (x : ℂ)) :
    (a.reword v t).ready ↔ -2 < v.cum s |x| := by
  obtain ⟨-, -, -, -, -, -, -, h5⟩ := h.alive ht0 ht
  rw [ready_iff, ← cum_tip h hv ht0 ht hx he]
  refine ⟨fun h1 => h1.2 s, fun h1 => ⟨h5 hv, fun s' => ?_⟩⟩
  by_cases hs : s' = s
  · rw [hs]; exact h1
  · rw [cum_off h hv ht0 ht fun y hy h2 => ?_]
    · norm_num
    · rw [he] at h2
      have h3 : x = y := Complex.ofReal_injective h2
      exact hs (side_unique (h3 ▸ hy) hx)

/-- The word at the tip off the line. -/
theorem ready_off (h : Reg v a) (hv : v.ordered) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hn : ∀ x : ℝ, a.η t ≠ (x : ℂ)) :
    (a.reword v t).ready := by
  obtain ⟨-, -, -, -, -, -, -, h5⟩ := h.alive ht0 ht
  exact ready_iff.2 ⟨h5 hv, fun s' => by rw [cum_off h hv ht0 ht fun y _ => hn y]; norm_num⟩

end IGBlueprint.Lib.N72_7Fin.Fpl
