import IGBlueprint.Lib.N53_3FinRlB
import IGBlueprint.Lib.N53_3FinBaW

/-!
# Node 53.3: two charts with a common tail

`F = E ∘ G` on the half-plane, `E` is near `I z` far up, and a tail `X` starts at the common boundary value `F e = E b`. `flank_const`: the lift of the secants of
`G` from `x` to `e` is the difference between the argument of `F` at another boundary point `y` and the late argument there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ba

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)

variable {E F G : ℂ → ℂ} {θE θF : ℂ → ℝ} {x y e a b c : ℝ} {X : ℝ → ℂ} {β : ℝ → ℝ} {S S' : ℂ × ℂ → ℝ}

theorem I_mem : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp

/-- The lift inside does not depend on the first real point. -/
theorem sc2_indep (hS : Sc2 F θF x e S) (hS' : Sc2 F θF y e S') {z : ℂ} (hz : z ∈ H) : S (z, e) = S' (z, e) := by
  have hs : ∀ x : ℝ, H ×ˢ Hx e ⊆ Hx x ×ˢ Hx e := fun x => prod_mono (subset_insert _ _) Subset.rfl
  have h1 := N29_1.connected_turn_constant (d := fun p : ℂ × ℂ => S p - S' p) (convex_H.prod (convex_Hx e)).isPreconnected
    ((hS.cont.mono (hs x)).sub (hS'.cont.mono (hs y)))
    (fun p hp => N27_1Fin.argOf_diff (hS.arg p.1 (hs x hp).1 p.2 hp.2) (hS'.arg p.1 (hs y hp).1 p.2 hp.2))
    (show (z, (e : ℂ)) ∈ H ×ˢ Hx e from ⟨hz, mem_insert _ _⟩) (show (Complex.I, Complex.I) ∈ H ×ˢ Hx e from ⟨I_mem, Or.inr I_mem⟩)
  have h2 := hS.diag _ I_mem
  have h3 := hS'.diag _ I_mem
  rw [h2, h3, sub_self] at h1; linarith

/-- The chart `G` between two charts. -/
structure Mid (E F G : ℂ → ℂ) (x e a b : ℝ) : Prop where
  diff : DifferentiableOn ℂ G H
  inj : InjOn G H
  maps : MapsTo G H H
  cx : ContinuousOn G (Hx x)
  ce : ContinuousOn G (Hx e)
  vx : G x = a
  ve : G e = b
  eqx : ∀ z ∈ Hx x, F z = E (G z)
  eqe : ∀ z ∈ Hx e, F z = E (G z)

theorem Mid.mx (h : Mid E F G x e a b) : MapsTo G (Hx x) (Hx a) := by
  rintro z (rfl | hz)
  · rw [h.vx]; exact mem_insert _ _
  · exact Or.inr (h.maps hz)

theorem Mid.me (h : Mid E F G x e a b) : MapsTo G (Hx e) (Hx b) := by
  rintro z (rfl | hz)
  · rw [h.ve]; exact mem_insert _ _
  · exact Or.inr (h.maps hz)

/-- The argument of the derivative of the middle chart. -/
def thG (θE θF : ℂ → ℝ) (G : ℂ → ℂ) (z : ℂ) : ℝ := θF z - θE (G z)

theorem argOf_div {u v : ℝ} {z w q : ℂ} (hz : ArgOf u z) (hw : ArgOf v w) (e : z = w * q) : ArgOf (u - v) q := by
  have hq : q ≠ 0 := fun h => hz.1 (by rw [e, h, mul_zero])
  have h1 := N4_1.argOf_mul' hw (N27_4Fin.argOf_arg hq)
  rw [← e] at h1
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff hz h1
  refine ⟨hq, ?_⟩
  have h2 : u - v = q.arg + n * fullTurn := by linarith
  rw [h2]
  have h3 := (N27_4Fin.argOf_arg hq).2
  have h4 : cis (q.arg + n * fullTurn) = cis q.arg := by
    unfold cis fullTurn
    rw [show ((q.arg + n * (2 * π) : ℝ) : ℂ) * Complex.I = q.arg * Complex.I + n * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h4]; exact h3

theorem Mid.adm (h : Mid E F G x e a b) (hF : Adm F θF x e) (hE : Adm E θE a b) : Adm G (thG θE θF G) x e := by
  refine ⟨h.diff, h.inj, ⟨hF.lift.1.sub (hE.lift.1.comp h.diff.continuousOn h.maps), fun z hz => ?_⟩, h.cx, h.ce, fun z hz e' => ?_, fun z hz e' => ?_,
    hF.ne, fun e' => ?_⟩
  · refine argOf_div (hF.lift.2 z hz) (hE.lift.2 _ (h.maps hz)) ?_
    have h1 : HasDerivAt (fun w => E (G w)) (deriv E (G z) * deriv G z) z :=
      (hE.diff.differentiableAt (isOpen_H.mem_nhds (h.maps hz))).hasDerivAt.comp z (h.diff.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt
    rw [← h1.deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_H.mem_nhds hz] with w hw using h.eqx w (Or.inr hw)
  · rw [h.vx] at e'; exact real_notMem a (e' ▸ h.maps hz)
  · rw [h.ve] at e'; exact real_notMem b (e' ▸ h.maps hz)
  · rw [h.vx, h.ve] at e'; exact hE.ne (Complex.ofReal_injective e')

theorem Mid.sc2 (h : Mid E F G x e a b) (hF : Adm F θF x e) (hE : Adm E θE a b) (hS : Sc2 F θF x e S) (hS' : Sc2 E θE a b S') :
    Sc2 G (thG θE θF G) x e (fun p => S p - S' (G p.1, G p.2)) := by
  have hG := h.adm hF hE
  refine ⟨hS.cont.sub (hS'.cont.comp ((h.cx.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
    (h.ce.comp continuous_snd.continuousOn fun p hp => hp.2)) fun p hp => ⟨h.mx hp.1, h.me hp.2⟩), fun z hz w hw => ?_, fun z hz => ?_⟩
  · refine argOf_div (hS.arg z hz w hw) (hS'.arg _ (h.mx hz) _ (h.me hw)) ?_
    rcases hG.cases hz hw with ⟨h1, h2⟩ | ⟨hne, hne'⟩
    · by_cases hzw : w = z
      · subst hzw
        rw [dslope_same, dslope_same, dslope_same]
        have h1 : HasDerivAt (fun w => E (G w)) (deriv E (G w) * deriv G w) w :=
          (hE.diff.differentiableAt (isOpen_H.mem_nhds (h.maps h2))).hasDerivAt.comp w (h.diff.differentiableAt (isOpen_H.mem_nhds h2)).hasDerivAt
        rw [← h1.deriv]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [isOpen_H.mem_nhds h2] with w hw using h.eqx w (Or.inr hw)
      · have hG' : G w ≠ G z := fun e' => hzw (h.inj h2 h1 e')
        rw [dslope_of_ne _ hzw, dslope_of_ne _ hzw, dslope_of_ne _ hG', slope_def_field, slope_def_field, slope_def_field, h.eqx z hz, h.eqe w hw,
          div_mul_div_cancel₀ (sub_ne_zero.2 hG')]
    · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, dslope_of_ne _ hne', slope_def_field, slope_def_field, slope_def_field, h.eqx z hz, h.eqe w hw,
        div_mul_div_cancel₀ (sub_ne_zero.2 hne')]
  · show S (z, z) - S' (G z, G z) = _
    rw [hS.diag z hz, hS'.diag _ (h.maps hz)]; rfl

/-- **The constant of the middle chart.** -/
theorem flank_const (hA : Adm F θF x e) (hB : Adm F θF y e) (hxe : x < e) (hE : Adm E θE a b) (hab : a < b) (hfar : Far E θE) (h : Mid E F G x e a b)
    (hX : ContinuousOn X (Ici 0)) (ht : Tendsto (fun t => (X t).re) atTop atTop) (hX0 : X 0 = F e) (hXE : ∀ t, 0 ≤ t → ∀ z ∈ H, X t ≠ E z)
    (hXx : ∀ t, 0 ≤ t → X t ≠ F x) (hXy : ∀ t, 0 ≤ t → X t ≠ F y) (hβ : Late X (F y) β) (hc : ∀ S, Sc2 F θF y e S → Nn S e y = β 0 + c) :
    ∃ S, Sc2 G (thG θE θF G) x e S ∧ S (x, e) = c := by
  obtain ⟨S₁, hS₁⟩ := hA.exists_sc2
  obtain ⟨S₂, hS₂⟩ := hB.exists_sc2
  obtain ⟨S₃, hS₃⟩ := hE.exists_sc2
  have hXF : ∀ t, 0 ≤ t → ∀ z ∈ H, X t ≠ F z := fun t h0 z hz => by rw [h.eqx z (Or.inr hz)]; exact hXE t h0 _ (h.maps hz)
  obtain ⟨α, hα⟩ := late_exists hX ht hXx
  obtain ⟨γ, hγ⟩ := late_exists hX ht (fun t h0 => hXF t h0 _ I_mem)
  have k1 := late_move hX ht (convex_Hx x) hA.cx (fun t h0 z hz => by
      rcases hz with rfl | hz
      · exact hXx t h0
      · exact hXF t h0 z hz) (hS₁.nn_cont hA) (fun z hz => by rw [hX0]; exact hS₁.nn_arg hA hz) (mem_insert _ _) (Or.inr I_mem) hα hγ
  have k2 := late_move hX ht (convex_Hx y) hB.cx (fun t h0 z hz => by
      rcases hz with rfl | hz
      · exact hXy t h0
      · exact hXF t h0 z hz) (hS₂.nn_cont hB) (fun z hz => by rw [hX0]; exact hS₂.nn_arg hB hz) (mem_insert _ _) (Or.inr I_mem) hβ hγ
  have k3 : Nn S₁ e Complex.I = Nn S₂ e Complex.I := by unfold Nn; rw [sc2_indep hS₁ hS₂ I_mem]
  have k4 := hc S₂ hS₂
  have eFx : F x = E a := by rw [h.eqx _ (mem_insert _ _), h.vx]
  have eFe : F e = E b := by rw [h.eqe _ (mem_insert _ _), h.ve]
  have k5 := windq hE hfar hX (fun t h0 => eFx ▸ hXx t h0) hXE ht (eFe.symm.trans hX0.symm) hα.cont (fun t h0 => eFx ▸ hα.arg t h0) (eFx ▸ hα.late) hS₃
  refine ⟨_, h.sc2 hA hE hS₁ hS₃, ?_⟩
  show S₁ (x, e) - S₃ (G x, G e) = c
  rw [h.vx, h.ve]
  have k6 : Nn S₁ e x = S₁ (x, e) := by rw [Nn, dn_right hxe, add_zero]
  have k7 : Nn S₃ b a = S₃ (a, b) := by rw [Nn, dn_right hab, add_zero]
  rw [k6] at k1
  rw [k7] at k5
  rw [k5]; linarith

end IGBlueprint.Lib.N53_3Fin.Ba
