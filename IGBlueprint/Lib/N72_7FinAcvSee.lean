import IGBlueprint.Lib.N72_7FinAcvSep
import IGBlueprint.Lib.N72_7FinAcvFld
import IGBlueprint.Lib.N72_7FinAcwWrd

/-!
# Node 72.7, `WinStep`: from rational times to the time `s`

`beyond_px`: a point beyond `y` on the line is a point between `y` and the far point on the circle. `sees_of`: if at a dense set of times before `s` the path is an initial part of the chord, and the
chord does not hit `y`, then at the time `s` the path is an initial part of the chord which does not meet the arc from `y` to the far point before its end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (chS ze ze_im chS_cont w_dom w_open w_zero w_compact)
open IGBlueprint.Lib.N24_1Fin (inv_f)

variable {p : ConeProfile} {y ρ e : ℝ} {b : CircleWord} {r : Radial}

/-- A point beyond `y` on the line is a point between `y` and the far point on the circle. -/
theorem beyond_px (h0 : 0 < ρ) (h : Far p y ρ e b) {u : ℝ} (hu : px y e b.w < u) : ∃ θ ∈ Ioo y (b.w + e), px θ e b.w = u := by
  obtain ⟨s1, s2, s3⟩ := h.sins h0
  have hc : Continuous fun θ : ℝ => Real.sin ((θ - b.w) / 2) - u * Real.sin ((b.w + e - θ) / 2) := by fun_prop
  have hye : y ≤ b.w + e := by linarith [h.lo]
  have a1 : Real.sin ((y - b.w) / 2) - u * Real.sin ((b.w + e - y) / 2) < 0 := by
    have := (div_lt_iff₀ s2).1 hu
    linarith
  have a2 : 0 < Real.sin ((b.w + e - b.w) / 2) - u * Real.sin ((b.w + e - (b.w + e)) / 2) := by
    rw [sub_self, zero_div, Real.sin_zero, mul_zero, sub_zero, add_sub_cancel_left]; exact s3
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Ioo hye hc.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨a1, a2⟩)
  refine ⟨θ, hθ, ?_⟩
  have h4 : 0 < Real.sin ((b.w + e - θ) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1, h.wd.gap, h.hi])
  have he' : Real.sin ((θ - b.w) / 2) - u * Real.sin ((b.w + e - θ) / 2) = 0 := he
  unfold px
  rw [div_eq_iff h4.ne']; linarith

theorem dom_anti (hr : Whole r) {s t : ℝ≥0} (h : s ≤ t) : r.dom t ⊆ r.dom s := by
  rw [w_dom hr, w_dom hr]
  exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right h)))

theorem tr_mono {s t : ℝ≥0} (h : s ≤ t) : r.trace s ⊆ r.trace t := image_mono (Icc_subset_Icc_right h)

/-- The chord does not hit `y`: so the path does not, too. -/
theorem miss_y (h0 : 0 < ρ) (h : Far p y ρ e b) {q : Sph} (hq : q ∈ closure half) (he : chS (opb b e) q = pt (cis y)) : q = realPt (px y e b.w) := by
  obtain ⟨s1, s2, s3⟩ := h.sins h0
  have hz : 0 < (opb b e).z.im := ze_im (h.ioo h0)
  rcases N5_3Fin.closed_half_cases hq with rfl | ⟨ζ, hζ, rfl⟩
  · have h1 : (opb b e).poleImage = cis y := OnePoint.coe_injective he
    rw [pole_opb] at h1
    have := cis_inj h1 (abs_lt.2 ⟨by linarith [h.lo, Real.pi_pos], by linarith [h.wd.gap, h.hi]⟩)
    linarith [h.lo]
  · have h1 : (opb b e).f ζ = (opb b e).f (px y e b.w) := (OnePoint.coe_injective he).trans (f_px s2.ne' s3.ne').symm
    have h2 := congrArg (opb b e).inv h1
    rw [inv_f hz hζ, inv_f hz (by simp)] at h2
    rw [h2]; rfl

theorem const_fun (x : Sph) : Curve.const x = Curve.ofFun fun _ => x := rfl

theorem arc_zero (r : Radial) : r.arc 0 = Curve.const (pt (r.tip 0)) := by
  rw [N47_2Fin.arc_def r 0, const_fun]
  exact N1_2.ofFun_congr fun v _ => by simp [N47_2Fin.arcF]

theorem const_cmap (x : Sph) (F : SphereMap) : (Curve.const x).map F = Curve.const (F x) := by
  rw [const_fun (F x)]
  refine N1_2.ofFun_congr fun v hv => congrArg F ?_
  have h : (Curve.const x).trace = {x} := by
    rw [const_fun, N5_2.trace_ofFun continuousOn_const]
    exact (nonempty_Icc.2 zero_le_one).image_const x
  have h1 : (Curve.const x).run v ∈ (Curve.const x).trace := ⟨v, hv, rfl⟩
  rw [h] at h1; exact h1

/-- **From rational times to the time `s`.** -/
theorem sees_of {K : ℝ} (h0 : 0 < ρ) (h : Far p y ρ e b) (hr : Whole r) (hA : N23_1Fin.AllGen r.W) (hw : r.W 0 = b.w) {s : ℝ≥0} (hl : ∀ s' < s, cis y ∈ closure (r.dom s'))
    (hz : cis (b.w + e) ∈ closure (r.dom s) \ r.trace s) {g : HField} (hC : (crd K (opb b e).word g).trace ⊆ closure half)
    (hy : realPt (px y e b.w) ∉ (crd K (opb b e).word g).trace) {S : Set ℝ≥0} (hS : Dense S) (h0S : 0 ∈ S)
    (hp : ∀ t ∈ S, t ≤ s → ∃ τ ∈ Icc (0 : ℝ) 1, r.arc t = ((crd K (opb b e).word g).part 0 τ).map (chS (opb b e))) : Sees K y e b r s g := by
  set C := crd K (opb b e).word g with hCd
  have hF : ContinuousOn (chS (opb b e)) (closure half) := chS_cont (ze_im (h.ioo h0))
  have ht : ∀ a ∈ Icc (0 : ℝ) 1, (C.part 0 a).trace ⊆ closure half := fun a ha => (N72_2Fin.Leg.trace_mono ⟨a, ha, rfl⟩).trans hC
  rcases (zero_le : 0 ≤ s).eq_or_lt with h1 | h1
  · subst h1
    obtain ⟨τ, hτ, he⟩ := hp 0 h0S le_rfl
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, fun t ht => absurd ht.1 (not_le.2 ht.2)⟩
    have h2 : chS (opb b e) (C.run 0) ∈ (r.arc 0).trace := by
      rw [he, tr_map (ht τ hτ) hF, N15_1.trace_part C le_rfl hτ.1 hτ.2]
      exact ⟨_, ⟨0, ⟨le_rfl, hτ.1⟩, rfl⟩, rfl⟩
    have h3 : pt (r.tip 0) = chS (opb b e) (C.run 0) := by
      rw [hr.arc_trace] at h2
      obtain ⟨_, ⟨v, hv, rfl⟩, h4⟩ := h2
      rw [← h4, le_antisymm hv.2 hv.1]
    rw [arc_zero, N7_3Fin.part_same, const_cmap, h3]
  obtain ⟨u, hu, hul⟩ : ∃ u : ℕ → ℝ≥0, (∀ n, u n ∈ Ioo 0 s ∧ u n ∈ S) ∧ Tendsto u atTop (𝓝 s) := by
    obtain ⟨v, -, hv, hvl⟩ := exists_seq_strictMono_tendsto' h1
    choose u hu1 hu2 using fun n => hS.exists_between (hv n).2
    exact ⟨u, fun n => ⟨⟨(hv n).1.trans (hu2 n).1, (hu2 n).2⟩, hu1 n⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le hvl tendsto_const_nhds (fun n => (hu2 n).1.le) fun n => (hu2 n).2.le⟩
  obtain ⟨σ, hσ, e1, e2⟩ := lim_prefix hr h1 (fun n => (hu n).1.2.le) hul hC hF fun n => hp _ (hu n).2 (hu n).1.2.le
  refine ⟨σ, hσ, e1, fun t ht' => ?_⟩
  obtain ⟨n, hn⟩ := e2 t ht'
  have hun : u n < s := (hu n).1.2
  obtain ⟨s1, s2, s3⟩ := h.sins h0
  refine ⟨fun hq => ?_, fun v hv => ?_⟩
  · rw [hq] at hn
    obtain ⟨x, hx, hxe⟩ := hn
    have : x = cis (b.w + e) := (OnePoint.coe_injective hxe).trans (pole_opb b e)
    exact hz.2 (tr_mono hun.le (this ▸ hx))
  · by_contra hlt
    rw [not_lt] at hlt
    have hne : px y e b.w ≠ v := fun he => hy (he ▸ hv ▸ ⟨t, ⟨ht'.1, ht'.2.le.trans hσ.2⟩, rfl⟩)
    obtain ⟨θ, hθ, hθe⟩ := beyond_px h0 h (lt_of_le_of_ne hlt hne)
    have h4 : Real.sin ((b.w + e - θ) / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1, h.wd.gap, h.hi])).ne'
    rw [hv] at hn
    obtain ⟨x, hx, hxe⟩ := hn
    have h5 : x = cis θ := by
      have : pt x = pt ((opb b e).f (v : ℝ)) := hxe
      rw [OnePoint.coe_injective this, ← hθe, f_px h4 s3.ne']
    have g1 := h.wd.gap
    have g2 := h.lo
    have g3 := h.hi
    refine arc_miss hA (t := u n) (y := y) (z := b.w + e) ⟨by rw [hw]; linarith, by rw [hw]; linarith⟩ ⟨by rw [hw]; linarith, by rw [hw]; linarith⟩ ⟨hθ.1.le, hθ.2.le⟩
      ⟨hl _ hun, fun hyt => ?_⟩ ⟨closure_mono (dom_anti hr hun.le) hz.1, fun h6 => hz.2 (tr_mono hun.le h6)⟩ (h5 ▸ hx)
    obtain ⟨τ, hτ, he⟩ := hp _ (hu n).2 hun.le
    have h6 : pt (cis y) ∈ (r.arc (u n)).trace := by rw [hr.arc_trace]; exact ⟨_, hyt, rfl⟩
    rw [he, tr_map (ht τ hτ) hF] at h6
    obtain ⟨q, hq, hqe⟩ := h6
    exact hy (miss_y h0 h (ht τ hτ hq) hqe ▸ N72_2Fin.Leg.trace_mono ⟨τ, hτ, rfl⟩ hq)

end IGBlueprint.Lib.N72_7Fin.Acn
