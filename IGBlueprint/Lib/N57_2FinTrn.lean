import IGBlueprint.Lib.N57_2FinFld
import IGBlueprint.Lib.N29_7FinPhase

/-!
# Node 57.2: the secants of the lifted chart in the half-plane

`sgp W T S`: from the lift `S` of the secants of `ph` that of the secants of `pz`, the chart in the half-plane. `sgp_pair`: it is a pair lift on each set
of finite points of the closed half-plane where the chart is injective. `sgp_diag`: its values on the diagonal are `sg`. `turn_arg`: the angle which
a pair lift has on the diagonal is a lift of the angle of the derivative.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2FinLaw (argMul argInv argDiv isOpen_H convex_H)

theorem arg_cl {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) : ContinuousWithinAt Complex.arg {z | 0 ≤ z.im} z := by
  by_cases hs : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg hs).continuousWithinAt
  · have h1 : z.re ≤ 0 ∧ z.im = 0 := by
      rw [Complex.mem_slitPlane_iff] at hs; push Not at hs; exact ⟨hs.1, hs.2⟩
    exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (h1.1.lt_of_ne fun e => h0 (Complex.ext e h1.2)) h1.2

theorem inv_cl {z : ℂ} (h : 0 ≤ z.im) : 0 ≤ (-z⁻¹).im := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]; exact div_nonneg h (Complex.normSq_nonneg _)

/-- The secants of the chart in the half-plane. -/
def sgp (W : Angle) (T : ℝ≥0) (S : ℂ × ℂ → ℝ) (z w : ℂ) : ℝ :=
  S (-z⁻¹, -w⁻¹) + ((-z⁻¹).arg - (ph W T (-z⁻¹)).arg) + ((-w⁻¹).arg - (ph W T (-w⁻¹)).arg)

/-- What `exists_sig` gives. -/
structure Sg (W : Angle) (T : ℝ≥0) (S : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn S (Ep W T)
  arg : ∀ x ∈ Ep W T, ArgOf (S x) (dslope (ph W T) x.1 x.2)
  diag : ∀ w ∈ H, S (w, w) = dp W T w
  far : ∃ R, ∀ x ∈ Ep W T, R < ‖x.1 - x.2‖ → |S x| ≤ π / 2

variable {W : Angle} {T : ℝ≥0} {S : ℂ × ℂ → ℝ} (hA : AllGen W) (hS : Sg W T S)

theorem ep_conn : IsPreconnected (Ep W T) := by
  refine (convex_H.prod convex_H).isPreconnected.subset_closure (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2, Or.inl hx⟩) fun x hx => ?_
  rw [closure_prod_eq]
  exact ⟨N47_2FinLaw.cl_iff.2 hx.1, N47_2FinLaw.cl_iff.2 hx.2.1⟩

theorem ep_swap {x : ℂ × ℂ} (h : x ∈ Ep W T) : x.swap ∈ Ep W T :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.1.symm, h.2.symm⟩⟩

theorem ds_swap (f : ℂ → ℂ) (a b : ℂ) : dslope f a b = dslope f b a := by
  by_cases h : a = b
  · rw [h]
  · rw [dslope_of_ne _ (Ne.symm h), dslope_of_ne _ h, slope_comm]

include hS in
theorem Sg.symm {x : ℂ × ℂ} (h : x ∈ Ep W T) : S x = S x.swap := by
  have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  have hII : (Complex.I, Complex.I) ∈ Ep W T := ⟨le_of_lt hI, le_of_lt hI, Or.inl ⟨hI, hI⟩⟩
  have h1 := N29_1.connected_turn_constant (ep_conn (W := W) (T := T)) (d := fun x => S x - S x.swap)
    (hS.cont.sub (hS.cont.comp continuous_swap.continuousOn fun x hx => ep_swap hx)) (fun x hx => by
      have h2 := hS.arg _ (ep_swap hx)
      rw [show dslope (ph W T) x.swap.1 x.swap.2 = dslope (ph W T) x.1 x.2 from ds_swap _ _ _] at h2
      exact N27_1Fin.argOf_diff (hS.arg x hx) h2) h hII
  simpa [sub_eq_zero] using h1

/-- A set of finite points on which the chart is injective. -/
structure Dom (W : Angle) (T : ℝ≥0) (V : Set ℂ) : Prop where
  im : ∀ z ∈ V, 0 ≤ z.im
  ne : ∀ z ∈ V, z ≠ 0
  ph : ∀ z ∈ V, ph W T (-z⁻¹) ≠ 0
  inj : InjOn (fun z => IGBlueprint.Lib.N57_2Fin.ph W T (-z⁻¹)) V

variable {V : Set ℂ}

theorem Dom.ep (hV : Dom W T V) {z w : ℂ} (hz : z ∈ V) (hw : w ∈ V) (h : z ≠ w) : (-z⁻¹, -w⁻¹) ∈ Ep W T :=
  ⟨inv_cl (hV.im z hz), inv_cl (hV.im w hw), Or.inr ⟨fun e => h (inv_injective (neg_injective e)), fun e => h (hV.inj hz hw e)⟩⟩

include hA in
theorem ph_inv_cont (hV : Dom W T V) : ContinuousOn (fun z => ph W T (-z⁻¹)) V :=
  (ph_cont hA).comp (fun z hz => ((continuousAt_inv₀ (hV.ne z hz)).neg).continuousWithinAt) fun z hz => inv_cl (hV.im z hz)

include hA in
theorem df_cont (hV : Dom W T V) : ContinuousOn (fun z => (-z⁻¹).arg - (ph W T (-z⁻¹)).arg) V := fun z hz => by
  have h1 := inv_cl (hV.im z hz)
  have h2 : -z⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (hV.ne z hz))
  exact (ContinuousWithinAt.comp (g := Complex.arg) (f := fun z : ℂ => -z⁻¹) (t := {z | 0 ≤ z.im}) (arg_cl h1 h2)
    ((continuousAt_inv₀ (hV.ne z hz)).neg).continuousWithinAt fun z hz => inv_cl (hV.im z hz)).sub
    (ContinuousWithinAt.comp (g := Complex.arg) (f := fun z : ℂ => ph W T (-z⁻¹)) (t := {z | 0 ≤ z.im}) (arg_cl (ph_im hA h1) (hV.ph z hz))
    (ph_inv_cont hA hV z hz) fun z hz => ph_im hA (inv_cl (hV.im z hz)))

include hA hS in
/-- **The secants of the chart in the half-plane.** -/
theorem sgp_pair (hV : Dom W T V) : PairLift V (pz W T) (sgp W T S) := by
  have h1 := df_cont hA hV
  refine ⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩
  · refine ((hS.cont.comp (f := fun x : ℂ × ℂ => (-x.1⁻¹, -x.2⁻¹)) (fun x hx => ?_) fun x hx => hV.ep hx.1 hx.2.1 hx.2.2).add
      (h1.comp continuousOn_fst fun x hx => hx.1)).add (h1.comp continuousOn_snd fun x hx => hx.2.1)
    exact (((continuousAt_inv₀ (hV.ne _ hx.1)).comp continuousAt_fst).neg.prodMk ((continuousAt_inv₀ (hV.ne _ hx.2.1)).comp continuousAt_snd).neg).continuousWithinAt
  · have he := hV.ep hz hw hzw
    have hz0 := hV.ne z hz
    have hw0 := hV.ne w hw
    have p1 := hV.ph z hz
    have p2 := hV.ph w hw
    have hne : -w⁻¹ ≠ -z⁻¹ := fun e => hzw (inv_injective (neg_injective e)).symm
    have a1 := hS.arg _ he
    simp only at a1
    rw [dslope_of_ne _ hne, slope_def_field] at a1
    have a2 := argMul (argMul a1 (argDiv (N27_1Fin.argOf_arg (neg_ne_zero.2 (inv_ne_zero hz0))) (N27_1Fin.argOf_arg p1)))
      (argDiv (N27_1Fin.argOf_arg (neg_ne_zero.2 (inv_ne_zero hw0))) (N27_1Fin.argOf_arg p2))
    suffices e : (pz W T w - pz W T z) / (w - z) = (ph W T (-w⁻¹) - ph W T (-z⁻¹)) / (-w⁻¹ - -z⁻¹) * (-z⁻¹ / ph W T (-z⁻¹)) * (-w⁻¹ / ph W T (-w⁻¹)) by
      rw [e]; exact a2
    unfold pz
    have h3 : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    have h4 : -w⁻¹ - -z⁻¹ ≠ 0 := sub_ne_zero.2 hne
    have h5 : -w⁻¹ - -z⁻¹ = (w - z) / (z * w) := by field_simp; ring
    rw [h5]
    generalize ph W T (-z⁻¹) = p at p1 ⊢
    generalize ph W T (-w⁻¹) = q at p2 ⊢
    field_simp
    ring
  · have := hS.symm (hV.ep hz hw hzw)
    unfold sgp
    rw [this]; show S (-w⁻¹, -z⁻¹) + _ + _ = _; ring

theorem sgp_diag (hS : Sg W T S) {z : ℂ} (hz : z ∈ H) : sgp W T S z z = sg W T z := by
  unfold sgp sg; rw [hS.diag _ (neg_inv_mem hz)]; ring

include hA hS in
theorem sgp_cont {z : ℂ} (hz : z ∈ H) : Tendsto (fun x : ℂ × ℂ => sgp W T S x.1 x.2) (𝓝 (z, z)) (𝓝 (sg W T z)) := by
  rw [← sgp_diag hS hz]
  have hz' := neg_inv_mem hz
  have h0 := H_ne hz
  have c0 : ContinuousAt (fun z : ℂ => -z⁻¹) z := (continuousAt_inv₀ h0).neg
  have c1 : ContinuousAt S (-z⁻¹, -z⁻¹) := (hS.cont.mono fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2, Or.inl hx⟩).continuousAt ((isOpen_H.prod isOpen_H).mem_nhds ⟨hz', hz'⟩)
  have c2 : ContinuousAt (fun z : ℂ => (-z⁻¹).arg - (ph W T (-z⁻¹)).arg) z :=
    (ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => -z⁻¹) (arg_contH.continuousAt (isOpen_H.mem_nhds hz')) c0).sub
      (ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => ph W T (-z⁻¹)) (arg_contH.continuousAt (isOpen_H.mem_nhds (ph_pos hA hz')))
        (ContinuousAt.comp (g := ph W T) (f := fun z : ℂ => -z⁻¹) ((ph_diff hA).continuousOn.continuousAt (isOpen_H.mem_nhds hz')) c0))
  have c3 : ContinuousAt (fun x : ℂ × ℂ => S (-x.1⁻¹, -x.2⁻¹)) (z, z) :=
    ContinuousAt.comp (g := S) (f := fun x : ℂ × ℂ => (-x.1⁻¹, -x.2⁻¹)) c1
      ((ContinuousAt.comp (x := (z, z)) (g := fun z : ℂ => -z⁻¹) (f := Prod.fst) c0 continuousAt_fst).prodMk
        (ContinuousAt.comp (x := (z, z)) (g := fun z : ℂ => -z⁻¹) (f := Prod.snd) c0 continuousAt_snd))
  exact ((c3.add (ContinuousAt.comp (x := (z, z)) (g := fun z : ℂ => (-z⁻¹).arg - (ph W T (-z⁻¹)).arg) (f := Prod.fst) c2 continuousAt_fst)).add
    (ContinuousAt.comp (x := (z, z)) (g := fun z : ℂ => (-z⁻¹).arg - (ph W T (-z⁻¹)).arg) (f := Prod.snd) c2 continuousAt_snd)).tendsto

/-- **The angle on the diagonal.** -/
theorem turn_arg {F : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hL : PairLift H F L) :
    Lift H F (fun z => limUnder (𝓝[≠] z) (L z)) ∧ ∀ z ∈ H, Tendsto (L z) (𝓝[≠] z) (𝓝 (limUnder (𝓝[≠] z) (L z))) := by
  obtain ⟨Θ, h1, h2, h3⟩ := N29_7Fin.turn_diag hd hi hL
  have e : ∀ z ∈ H, limUnder (𝓝[≠] z) (L z) = Θ (z, z) := fun z hz => N29_7Fin.turn_lim h1 h3 hz
  refine ⟨⟨(h1.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩).congr e, fun z hz => ?_⟩, fun z hz => ?_⟩
  · show ArgOf (limUnder (𝓝[≠] z) (L z)) _
    rw [e z hz, ← dslope_same F z]; exact h2 (z, z) ⟨hz, hz⟩
  · rw [e z hz]
    have h4 : ContinuousAt Θ (z, z) := h1.continuousAt ((isOpen_H.prod isOpen_H).mem_nhds ⟨hz, hz⟩)
    have h5 : Tendsto (fun w => Θ (z, w)) (𝓝[≠] z) (𝓝 (Θ (z, z))) :=
      (ContinuousAt.comp (x := z) (g := Θ) (f := fun w => (z, w)) h4 (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_H.mem_nhds hz)] with w hw hw'
    exact (h3 (z, w) ⟨hz, hw'⟩ (Ne.symm hw)).symm

end IGBlueprint.Lib.N57_2Fin
