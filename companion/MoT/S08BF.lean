import MoT.S08BE
import MoT.S08EF

/-!
# Piece 8b, part F: the free end, the future curve, the component in the half-plane of the time `v`

`free_end`, `sides_analytic`: reflection in the coordinate `w = -exp(-z)`. `ahead_later`: the future curve is the curve of the driver after
`v`. `ahead_tip`: it starts at `0`. `isComp`: the image of the moving strip is a component of `ℍ` minus the future curve.
`displacement`: the transition maps are translations of the strip.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric Bornology IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull)
open scoped NNReal Real

namespace MoT.S08B
open Anc8 S08A S08E

theorem real_frontier (r : ℝ) : (r : ℂ) ∈ frontier (points hWin) := by
  have h1 : frontier QuantumZipper.H = closure QuantumZipper.H \ QuantumZipper.H := QuantumZipper.isOpen_H.frontier_eq
  show (r : ℂ) ∈ frontier QuantumZipper.H
  rw [h1, InteractingSLE.closure_H]
  exact ⟨by show 0 ≤ (r : ℂ).im; simp, fun h => by have h : 0 < (r : ℂ).im := h; simp at h⟩

namespace Cut
variable {a : Stage} {T : ℝ≥0} {g : ArcGap a T} {ψ : ℂ → ℂ} {x y : ℝ → ℝ} {v : ℝ≥0} (C : Cut a g ψ x y v)
include C

/-- **The sides of the right half-strip are on the real line, off the tip and the force.** -/
theorem sides {r : ℝ} (hr : 0 < r) {y₀ : ℝ} (hy : y₀ = 0 ∨ y₀ = π) :
    ∃ s : ℝ, s ≠ 0 ∧ s ≠ forceAt a v ∧ Tendsto (strip a ψ x v) (edge r y₀) (𝓝 (s : ℂ)) := by
  rcases hy with rfl | rfl
  · obtain ⟨t, ht, e⟩ := run_time C.ch g C.arc (r + x v)
    have h1 : t < v := by
      by_contra! hle
      have h2 := C.arc.run.anti.antitoneOn ⟨NNReal.coe_lt_coe.2 C.mem.1, NNReal.coe_lt_coe.2 C.mem.2⟩
        ⟨NNReal.coe_lt_coe.2 ht.1, NNReal.coe_lt_coe.2 ht.2⟩ (NNReal.coe_le_coe.2 hle)
      linarith
    have h3 := C.low_real ⟨ht.1, h1⟩
    rwa [e, add_sub_cancel_right] at h3
  · have h1 := force_lt C.ch g C.mem (C.y_mem (r + x v)).1
    exact ⟨_, ((force_pos C.ch g C.mem).trans h1).ne', h1.ne', C.up_real r⟩

/-- The chart in the coordinate `w = -exp(-z)` near a real point `|p| < 1`. -/
theorem refl {p : ℝ} (hp : |p| < 1) : ∃ b G ε, ε ≤ 1 - |p| ∧ ReflH (fun w => strip a ψ x v (ofH w)) p b G ε ∧ (p = 0 → b 0 = forceAt a v) := by
  have key : ∀ r : ℝ, |r| < 1 → ∃ s : ℝ, Tendsto (fun w => strip a ψ x v (ofH w)) (𝓝[QuantumZipper.H] (r : ℂ)) (𝓝 (s : ℂ)) := by
    intro r hr
    rcases lt_trichotomy r 0 with h | rfl | h
    · obtain ⟨s, -, -, hs⟩ := C.sides (r := -Real.log (-r)) (by
        rw [abs_of_neg h] at hr; exact neg_pos.2 (Real.log_neg (by linarith) hr)) (Or.inl rfl)
      exact ⟨s, hs.comp (tendsto_ofH_neg h)⟩
    · exact ⟨_, C.pos_force.comp (by simpa using tendsto_ofH_zero)⟩
    · obtain ⟨s, -, -, hs⟩ := C.sides (r := -Real.log r) (by
        rw [abs_of_pos h] at hr; exact neg_pos.2 (Real.log_neg h hr)) (Or.inr rfl)
      exact ⟨s, hs.comp (tendsto_ofH_pos h)⟩
  choose! b hb using key
  obtain ⟨G, ε, h1, h2⟩ := exists_reflH (K := fun w => strip a ψ x v (ofH w)) (p := p) (b := b) (sub_pos.2 hp)
    (C.diff.comp ofH_diff fun w hw => ofH_mem hw) (fun w hw => C.maps (ofH_mem hw)) fun r hr => hb r (by
      have := abs_sub_abs_le_abs_sub r p; linarith)
  refine ⟨b, G, ε, h1, h2, fun _ => ?_⟩
  have hNe : (𝓝[QuantumZipper.H] ((0 : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [InteractingSLE.closure_H]; show 0 ≤ ((0 : ℝ) : ℂ).im; simp)
  have h3 := hb 0 (by simp)
  have h4 : Tendsto (fun w => strip a ψ x v (ofH w)) (𝓝[QuantumZipper.H] ((0 : ℝ) : ℂ)) (𝓝 (forceAt a v : ℂ)) :=
    C.pos_force.comp (by simpa using tendsto_ofH_zero)
  exact Complex.ofReal_injective (tendsto_nhds_unique h3 h4)

theorem conf : Conf (strip a ψ x v) quantumStrip hWin := ⟨C.diff, C.inj, C.maps⟩

/-- **The free end of the moving strip.** -/
theorem free_end : Anc6.FreeEnd .half (strip a ψ x v) 0 (forceAt a v) := by
  obtain ⟨b, G, ε, hε1, R, hb⟩ := C.refl (p := 0) (by simp)
  have hb0 := hb rfl
  have hG0 : G 0 = forceAt a v := by
    have h1 := R.real 0 (by rw [Complex.ofReal_zero]; exact mem_ball_self R.pos)
    rw [hb0] at h1; simpa using h1
  simp only [abs_zero, sub_zero] at hε1
  have hpos := R.pos
  have R' := R
  obtain ⟨-, hGd, hGi, hGu, -, -, hGa⟩ := R
  rw [Complex.ofReal_zero] at hGd hGi hGu hGa
  have hneg : ∀ {ζ : ℂ}, ζ ∈ ball (0 : ℂ) ε → -ζ ∈ ball (0 : ℂ) ε := fun hζ => by simpa using hζ
  refine ⟨C.conf, (by have := real_frontier 0; rwa [Complex.ofReal_zero] at this), real_frontier _, ?_, (fun h => nomatch h), ?_, ?_, ?_⟩
  · exact_mod_cast (force_pos C.ch g C.mem).ne
  · intro r hr y₀ hy
    obtain ⟨s, h1, h2, h3⟩ := C.sides hr hy
    exact ⟨s, real_frontier s, by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
  · have ho : IsOpen (G '' ball 0 ε) := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hGd hGi
    obtain ⟨ρ, hρ, h1⟩ := Metric.isOpen_iff.1 ho (forceAt a v) ⟨0, mem_ball_self hpos, hG0⟩
    refine ⟨ρ, hρ, ?_⟩
    rintro ζ ⟨hζ, hζH⟩
    obtain ⟨w, hw, rfl⟩ := h1 hζ
    have h2 : 0 < w.im := hGa w hw hζH
    have hwH : w ∈ QuantumZipper.H := h2
    have h3 : ‖w‖ < 1 := (mem_ball_zero_iff.1 hw).trans_le hε1
    have h4 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h] at h2; simp at h2
    refine ⟨ofH w, ?_, (hGu w hw h2).symm⟩
    have h6 : 0 < (ofH w).re := by rw [ofH_re]; exact neg_pos.2 (Real.log_neg h4 h3)
    have h7 : IsOpen (S ∩ {z : ℂ | 0 < z.re}) := isOpen_S.inter (isOpen_lt continuous_const Complex.continuous_re)
    have h8 : S ∩ {z : ℂ | 0 < z.re} ⊆ {z | z ∈ stripArea ∧ 0 < z.re} := fun z hz => ⟨mem_S.1 hz.1, hz.2⟩
    exact interior_maximal h8 h7 ⟨ofH_mem hwH, h6⟩
  · refine ⟨ε, hpos, fun ζ => G (-ζ), hGd.comp (by fun_prop) fun ζ hζ => hneg hζ, fun ζ hζ ζ' hζ' e => ?_, by simpa using hG0, fun z hz hzb => ?_⟩
    · exact neg_injective (hGi (hneg hζ) (hneg hζ') e)
    · have h1 : strip a ψ x v z = strip a ψ x v (ofH (toH z)) := by rw [ofH_toH hz]
      rw [h1]
      exact (hGu (toH z) (hneg hzb) (toH_mem hz)).symm

theorem image_strip : strip a ψ x v '' S = a.centered v '' g.inside := by
  rw [← C.bij.image_eq, image_image]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z + x v, add_mem_S _ hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z + ((-x v : ℝ) : ℂ), add_mem_S _ hz, ?_⟩
    show a.centered v (ψ (z + ((-x v : ℝ) : ℂ) + x v)) = _
    rw [show z + ((-x v : ℝ) : ℂ) + x v = z by push_cast; ring]

theorem out_ahead {t : ℝ≥0} (ht : t ∈ Ioo v g.1.2) : a.η t ∈ QuantumZipper.H \ fwdHull a.realDriver v :=
  eta_out C.ch ht.1 (eta_pos C.ch g ⟨C.mem.1.trans ht.1, ht.2⟩)

/-- **The moving strip is a component of the half-plane minus the future curve.** -/
theorem isComp : IsComp (H \ ahead a v '' Ioo v g.1.2) (strip a ψ x v '' S) := by
  have h := C.ch
  rw [C.image_strip]
  have hJ := jordan_loop h g
  have hD := inside_out h g C.mem.2
  obtain ⟨z₀, hz₀⟩ : g.inside.Nonempty := ⟨_, C.bij.mapsTo (mid_mem 0)⟩
  have hcD : ContinuousOn (a.centered v) g.inside := fun z hz => (centered_at h (hD hz)).continuousWithinAt
  have hsub : a.centered v '' g.inside ⊆ H \ ahead a v '' Ioo v g.1.2 := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨centered_mem h (hD hz), ?_⟩
    rintro ⟨t, ht, e⟩
    have h1 : a.η t = z := QuantumZipper.FwdHolo.injOn_fwdMap (cW h) v.coe_nonneg (C.out_ahead ht) (hD hz) e
    exact hz.1 (h1 ▸ Or.inl ⟨t, ⟨(C.mem.1.trans ht.1).le, ht.2.le⟩, rfl⟩)
  have hz₁ : a.centered v z₀ ∈ a.centered v '' g.inside := ⟨z₀, hz₀, rfl⟩
  refine ⟨a.centered v z₀, hsub hz₁, Subset.antisymm
    (((InteractingSLE.WangWu.isPreconnected_jordanIn hJ).image _ hcD).subset_connectedComponentIn hz₁ hsub) fun w hw => ?_⟩
  set B := connectedComponentIn (H \ ahead a v '' Ioo v g.1.2) (a.centered v z₀) with hB
  have hBs : B ⊆ H \ ahead a v '' Ioo v g.1.2 := connectedComponentIn_subset _ _
  have hBc : IsPreconnected (back a v '' B) := isPreconnected_connectedComponentIn.image _ ((back_cont h v).mono fun z hz =>
    le_of_lt (show 0 < z.im from (hBs hz).1))
  have hBt : back a v '' B ⊆ H \ a.track g.1.2 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := back_mem h (v := v) (hBs hz).1
    refine ⟨h1.1, ?_⟩
    rintro ⟨s, hs, e⟩
    have h1' := h1
    rw [← e] at h1 h2
    rcases le_or_gt s v with h3 | h3
    · refine h1.2 ?_
      rw [hull_eq h]
      exact ⟨h1.1, Or.inl (subset_closure ⟨s, ⟨bot_le, h3⟩, rfl⟩)⟩
    · rcases hs.2.eq_or_lt with h4 | h4
      · have h5 : 0 < (a.η s).im := h1.1
        rw [h4, gap_im₁ g h] at h5
        exact lt_irrefl _ h5
      · exact (hBs hz).2 ⟨s, ⟨h3, h4⟩, h2⟩
  have hz₂ : z₀ ∈ back a v '' B := ⟨_, mem_connectedComponentIn (hsub hz₁), back_centered h (hD hz₀)⟩
  obtain ⟨z₃, hz₃, he⟩ := isComp_inside h (⟨g.1, g.2.1, le_rfl⟩ : ArcGap a g.1.2)
  have he' : g.inside = connectedComponentIn (H \ a.track g.1.2) z₃ := he
  have h6 := hBc.subset_connectedComponentIn hz₂ hBt
  rw [← connectedComponentIn_eq (he' ▸ hz₀), ← he'] at h6
  exact ⟨back a v w, h6 ⟨w, hw, rfl⟩, (back_mem h (hBs hw).1).2⟩

/-- **The future curve is the curve of the driver after `v`.** -/
theorem ahead_later {t : ℝ≥0} (ht : t ∈ Ioo v g.1.2) :
    Tendsto (fwdMapInv (later a v) (t - v)) (𝓝[H] 0) (𝓝 (ahead a v t)) := by
  have h := C.ch
  have h0 : (0 : ℝ) ≤ t - v := sub_nonneg.2 (NNReal.coe_le_coe.2 ht.1.le)
  have h1 := (trace h).tendsto_fwdMapInv_tip (cW h) (W0 h) t.coe_nonneg
  simp only [Real.toNNReal_coe] at h1
  refine ((centered_at h (C.out_ahead ht)).tendsto.comp h1).congr' (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
  have h2 := QuantumZipper.RS.fwdMapInv_add_shift (cW h) (W0 h) v.coe_nonneg h0 hw
  rw [add_sub_cancel] at h2
  show a.centered v (fwdMapInv a.realDriver t w) = _
  rw [h2]
  exact QuantumZipper.RS.fwdMap_fwdMapInv (cW h) (W0 h) v.coe_nonneg
    (QuantumZipper.RS.fwdMapInv_mem_H (QuantumZipper.RS.continuous_shiftDrive (cW h) v) (QuantumZipper.RS.shiftDrive_zero _ _) h0 hw)

theorem ahead_end : Tendsto (ahead a v) (𝓝[<] g.1.2) (𝓝 (flow a v g.q : ℂ)) := by
  refine (tendsto_real C.ch g C.mem (gap_lt g C.ch)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · rw [ArcGap.q, ← real_eq (gap_im₁ g C.ch)]
    exact (C.ch.cont.tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT C.mem.2] with t ht using (C.out_ahead ht).1

theorem ahead_norm {t : ℝ≥0} (ht : t ∈ Ioo v g.1.2) {M : ℝ} (hM : ∀ r ∈ Icc (0 : ℝ) (t - v), |later a v r| ≤ M) :
    ‖ahead a v t‖ ≤ 24 * M + 8 * Real.sqrt (t - v) := by
  have h := C.ch
  have h1 := (trace h).tendsto_fwdMapInv_tip (cW h) (W0 h) t.coe_nonneg
  simp only [Real.toNNReal_coe] at h1
  have h2 : Tendsto (fun w => a.centered v (fwdMapInv a.realDriver t w) - w) (𝓝[QuantumZipper.H] 0) (𝓝 (ahead a v t - 0)) :=
    ((centered_at h (C.out_ahead ht)).tendsto.comp h1).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [sub_zero] at h2
  have hNe : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [InteractingSLE.closure_H]; show 0 ≤ (0 : ℂ).im; simp)
  refine le_of_tendsto h2.norm (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
  have h3 := InteractingSLE.YuanCorollary13.norm_fwdMap_sub_fwdMap_le (cW h) v.coe_nonneg (NNReal.coe_lt_coe.2 ht.1) hM
    (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (cW h) (W0 h) t.coe_nonneg hw)
  rwa [QuantumZipper.RS.fwdMap_fwdMapInv (cW h) (W0 h) t.coe_nonneg hw] at h3

/-- **The future curve starts at the tip.** -/
theorem ahead_tip : Tendsto (ahead a v) (𝓝[>] v) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 ((cW C.ch).continuousAt (x := (v : ℝ))) (ε / 96) (by positivity)
  have hd : 0 < min δ ((ε / 32) ^ 2) := lt_min hδ (by positivity)
  have h2 : ∀ᶠ t : ℝ≥0 in 𝓝[>] v, dist t v < min δ ((ε / 32) ^ 2) := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v hd)
  filter_upwards [h2, Ioo_mem_nhdsGT C.mem.2] with t h3 ht
  have h0 : (0 : ℝ) < t - v := sub_pos.2 (NNReal.coe_lt_coe.2 ht.1)
  rw [NNReal.dist_eq, abs_of_pos h0] at h3
  have h4 := C.ahead_norm ht (M := ε / 96) fun r hr => by
    have h5 := h1 (x := v + r) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1]; exact hr.2.trans_lt (h3.trans_le (min_le_left _ _)))
    exact le_of_lt (by rwa [Real.dist_eq] at h5)
  have h6 : Real.sqrt (t - v) ≤ ε / 32 := Real.sqrt_le_iff.2 ⟨by positivity, (h3.trans_le (min_le_right _ _)).le⟩
  rw [dist_zero_right]
  linarith

end Cut
end MoT.S08B
