import IGBlueprint.Lib.N53_2FinFoo
import IGBlueprint.Lib.N53_2FinFlk

/-!
# Node 53.2: the past in the logarithmic plane, and the flank of the cut

`Pas S r`: the points of the path `S` up to the time `r` (in the parameter `Real.sigmoid`). `Fl l A`: the hydrodynamic chart of the cut, followed by the chart
of the cell, in logarithmic coordinates. `strip_data`: the past with its two feet satisfies `Raw`, and `Fl` satisfies `Flank`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk lineArc_injOn continuous_pk pk_injective exists_lt lineArc_mid lt_strictMono)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N48_2Fin (Fc Ex)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l : Lens} {τ W₀ : ℝ} {U : Window} {A : Curve}

/-- The past in the logarithmic plane. -/
def Pas (S : ℝ → ℂ) (r : ℝ) : Set ℂ := {z | ∃ q ∈ Icc 0 r, stp S q = pk z}

/-- The flank of the cut in logarithmic coordinates. -/
def Fl (l : Lens) (A : Curve) (z : ℂ) : ℂ := unpack (l.chart (exchange (A.hydroChart (pt z))))

theorem exch_H {ζ : ℂ} (h : ζ ∈ H) : exchange (pt ζ) = pt (-ζ⁻¹) ∧ -ζ⁻¹ ∈ H := by
  refine ⟨?_, N48_2Fin.inv_H h⟩
  have h0 : ζ ≠ 0 := N43_5Fin.ne_zero_of_H h
  have h1 : invert (pt ζ) = pt ζ⁻¹ := by
    show (if (ζ : ℂ) = 0 then pole else pt ζ⁻¹) = _
    exact ite_eq_right h0
  show dilation (-1) (invert (pt ζ)) = _
  rw [h1]
  show pt (((-1 : ℝ) : ℂ) * ζ⁻¹) = _
  congr 1; push_cast; ring

theorem hyd_cl (C : CCut A W₀) {z : ℂ} (hz : 0 ≤ z.im) : A.hydroChart (pt z) ∈ closure half := by
  have hc := C.cut.hydroAt.hydro.1.2
  have hm : MapsTo A.hydroChart half half := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hx
    rw [C.chart w (le_of_lt hw)]
    exact ⟨_, N48_2Fin.Fc_mem C.cut hw, rfl⟩
  exact (hm.closure_of_continuousOn hc) (N59_2Fin.pt_mem_closure hz)

/-- The flank inside. -/
theorem Fl_H (hv : l.valid) (C : CCut A W₀) {z : ℂ} (hz : z ∈ H) : Fc A z ∈ H ∧ Fl l A z = l.liftMap (-(Fc A z)⁻¹) ∧ Fl l A z ∈ points l.dom := by
  have h1 := N48_2Fin.Fc_mem C.cut hz
  obtain ⟨h2, h3⟩ := exch_H h1
  have h4 : Fl l A z = l.liftMap (-(Fc A z)⁻¹) := by
    show unpack (l.chart (exchange (A.hydroChart (pt z)))) = unpack (l.chart (pt _))
    rw [C.chart z (le_of_lt hz), h2]
  obtain ⟨w, hw, e⟩ := hv.2.1 (show pt (-(Fc A z)⁻¹) ∈ half from ⟨_, h3, rfl⟩)
  refine ⟨h1, h4, ?_⟩
  rw [h4]
  show unpack (l.chart (pt _)) ∈ _
  rw [← e, N29_5Fin.packed_eq, N29_5Fin.unpack_pk]; exact hw

theorem Fl_diff (hv : l.valid) (C : CCut A W₀) : DifferentiableOn ℂ (Fl l A) H ∧ InjOn (Fl l A) H := by
  obtain ⟨h1, h2⟩ := N34_5FinDsk.lift_conf hv
  have hF := C.cut.conf
  have h0 : ∀ z ∈ H, Fc A z ≠ 0 := fun z hz => N43_5Fin.ne_zero_of_H (Fl_H hv C hz).1
  refine ⟨DifferentiableOn.congr (f := fun z => l.liftMap (-(Fc A z)⁻¹)) ?_ fun z hz => (Fl_H hv C hz).2.1, fun z hz w hw e => ?_⟩
  · exact h1.comp ((hF.1.inv h0).neg) fun z hz => (exch_H (Fl_H hv C hz).1).2
  · rw [(Fl_H hv C hz).2.1, (Fl_H hv C hw).2.1] at e
    have h3 := h2 (exch_H (Fl_H hv C hz).1).2 (exch_H (Fl_H hv C hw).1).2 e
    exact hF.2.injOn hz hw (inv_injective (neg_injective h3))

theorem Fl_tend (hv : l.valid) (hc : IsCompact (closure (points l.dom))) (C : CCut A W₀) (t : ℝ) :
    Tendsto (Fl l A) (𝓝[H] (t : ℂ)) (𝓝 (Fl l A t)) := by
  have hC : ContinuousOn A.hydroChart (closure half) := C.cut.hydroAt.hydro.1.2
  have h1 : ContinuousOn (fun z : ℂ => exchange (A.hydroChart (pt z))) {z | 0 ≤ z.im} :=
    N17_2Rev.continuous_exchange.comp_continuousOn (hC.comp OnePoint.continuous_coe.continuousOn fun z hz => N59_2Fin.pt_mem_closure hz)
  have h2 : ContinuousOn (Fl l A) {z | 0 ≤ z.im} := (lens_cont hv hc).comp h1 fun z hz => exch_closure (hyd_cl C hz)
  exact (h2 t (show 0 ≤ ((t : ℝ) : ℂ).im by simp)).mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => show 0 ≤ z.im from hz.le)

/-- The value on the line. -/
theorem Fl_real (hv : l.valid) (hc : IsCompact (closure (points l.dom))) (C : CCut A W₀) (t : ℝ) :
    pt (pk (Fl l A t)) = l.chart (exchange (pt (Fc A t))) := by
  have h0 : (0 : ℝ) ≤ ((t : ℝ) : ℂ).im := by simp
  have h1 := (lens_point hv hc (exch_closure (hyd_cl C h0))).1
  rw [C.chart _ h0] at h1
  show pt (pk (unpack (l.chart (exchange (A.hydroChart (pt t)))))) = _
  rw [C.chart _ h0]; exact h1

theorem Fl_at (hv : l.valid) (hc : IsCompact (closure (points l.dom))) (C : CCut A W₀) {t : ℝ} {z : ℂ}
    (h : l.chart (exchange (pt (Fc A t))) = pt (pk z)) : Fl l A t = z :=
  pk_injective (OnePoint.coe_injective ((Fl_real hv hc C t).trans h))

section
variable (H : Run a c T B φ S)
include H

theorem pas_closed {r : ℝ} (hr : r ≤ 1) : IsClosed (Pas S r) := by
  have h1 : IsCompact (stp S '' Icc 0 r) := isCompact_Icc.image_of_continuousOn ((stp_cont H.cS H.top H.bot).mono (Icc_subset_Icc le_rfl hr))
  have h2 : Pas S r = pk ⁻¹' (stp S '' Icc 0 r) := by
    ext z; exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, e⟩, fun ⟨q, hq, e⟩ => ⟨q, hq, e⟩⟩
  rw [h2]; exact h1.isClosed.preimage continuous_pk

theorem pas_gap {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : z ∈ Pas S r) : z ∉ downSet a.pos ∧ z ∉ upSet c.pos := by
  obtain ⟨q, hq, e⟩ := hz
  have hd : ∀ x : ℂ, x ∉ N29_5Fin.Diam → pk z ≠ x := fun x hx h => hx (h ▸ N29_5Fin.pk_mem z)
  rcases N29_5Fin.Icc_cases (show q ∈ Icc (0 : ℝ) 1 from ⟨hq.1, hq.2.trans hr⟩) with rfl | rfl | h
  · rw [stp_zero] at e; exact absurd e.symm (hd _ N29_5Fin.one_notMem_Diam)
  · rw [stp_one] at e; exact absurd e.symm (hd _ N29_5Fin.neg_one_notMem_Diam)
  · rw [stp_mid S h] at e
    rw [← pk_injective e]; exact H.in_gap _

/-- **The foot on a wall**, in the parameter of the line. -/
theorem line_foot {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ} {P : ℝ → ℝ} {s : Side} (W : Wal a c T f Z u w) (hP : Pst T φ S f Z u w P)
    (hl : l ∈ T) (hτ : τ ∈ Ioo (0 : ℝ) 1) (C : CCut ((B l).part 0 τ) W₀)
    (hb : ∀ x : ℝ, 0 < s.sign * x → ∃ y ∈ Ioo (u l) (w l), l.chart (exchange (realPt x)) = pt (lineArc f y)) :
    ∃ l₀ : ℝ, l.chart (exchange (realPt (s.sign * ((B l).part 0 τ).halfCut.extent s 1))) = pt (pk (f l₀)) ∧
      (∀ t, f t ∈ Pas S (Real.sigmoid (φ l τ)) ↔ l₀ ≤ t) ∧ Real.sigmoid l₀ ∉ Z ∧
      ∀ ρ > 0, ∀ᶠ t in 𝓝[<] l₀, f t ∈ closure (Fl l ((B l).part 0 τ) '' (IGBlueprint.H ∩ ball ((((B l).part 0 τ).endImage s : ℝ) : ℂ) ρ)) := by
  obtain ⟨y₀, hy₀, h1, h2, h3⟩ := foot_wall H W hl hb hP hτ C
  have hv := (H.inc l hl).1
  have hc := H.cpt l hl
  have hy01 : y₀ ∈ Ioo (0 : ℝ) 1 := ⟨(W.Zs (W.uZ l hl)).1.trans_lt hy₀.1, hy₀.2.trans_le (W.Zs (W.wZ l hl)).2⟩
  have hsig : ∀ t : ℝ, lineArc f (Real.sigmoid t) = pk (f t) := fun t => by rw [lineArc_mid (sig_mem t), lt_sig]
  have hle : ∀ t, y₀ ≤ Real.sigmoid t ↔ lt y₀ ≤ t := fun t => by
    conv_rhs => rw [← lt_sig t]
    exact (lt_strictMono.le_iff_le hy01 (sig_mem t)).symm
  refine ⟨lt y₀, by rw [h1, lineArc_mid hy01], fun t => ?_, by rw [sig_lt hy01]; exact W.free l hl y₀ hy₀, fun ρ hρ => ?_⟩
  · rw [← hle, ← h2 _ (Ioo_subset_Icc_self (sig_mem t)), hsig]; rfl
  · obtain ⟨y₁, hy₁, h4⟩ := h3 ρ hρ
    have h5 : ∀ᶠ t in 𝓝[<] (lt y₀), Real.sigmoid t ∈ Ioo y₁ y₀ := by
      have h6 : Tendsto Real.sigmoid (𝓝[<] (lt y₀)) (𝓝 (Real.sigmoid (lt y₀))) := continuous_sigmoid.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [sig_lt hy01] at h6
      filter_upwards [h6 (Ioi_mem_nhds hy₁), self_mem_nhdsWithin] with t h7 h8
      refine ⟨h7, ?_⟩
      have h9 := Real.sigmoid_lt_iff.2 (show t < lt y₀ from h8)
      rwa [sig_lt hy01] at h9
    filter_upwards [h5] with t ht
    obtain ⟨v, hv1, hv2⟩ := h4 _ ht
    rw [hsig] at hv2
    have h6 := Fl_tend hv hc C v
    rw [Fl_at hv hc C hv2] at h6
    have := N29_3R.neBot v
    refine mem_closure_of_tendsto h6 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (show (v : ℂ) ∈ ball ((((B l).part 0 τ).endImage s : ℝ) : ℂ) ρ by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hv1))] with z hz1 hz2
    exact ⟨z, ⟨hz1, hz2⟩, rfl⟩

end
end IGBlueprint.Lib.N53_2Fin
