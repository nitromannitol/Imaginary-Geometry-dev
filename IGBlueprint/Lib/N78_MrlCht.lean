import IGBlueprint.Lib.N79_1FedChaBac
import IGBlueprint.Lib.N79_1FedConCht
import IGBlueprint.Lib.N79_1PosStaCodE
import IGBlueprint.Lib.N62_1FinOut
import IGBlueprint.Lib.N78_MocFbs

/-!
# Node 78.1, `RealStep`: the slit chart near a free real point

`Win`: the slit chart `Uy L y`, reflected in a ball about a real point outside the corners, with its inverse on a half disc of the plane of the field; there the
pulled field, read back by the inverse, is the field itself. `exists_win`: about each free real point there is such a window with rational data.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mrl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N79_1Fed (Cht Back)
open IGBlueprint.Lib.N79_1Fed.Cha (Good real_mem mem_hd bk bk_left bk_spec exists_ext exists_turn exists_back)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N62_2Fin (Hyd)
open IGBlueprint.Lib.N62_1Fin (out_im out_arg)
open IGBlueprint.AnnularCut (halfDisc)

variable {L : Curve} {z : ℂ} {γ : Ray} {x l r y : ℝ}

/-- A window of the slit chart at the real line. -/
structure Win (L : Curve) (y : ℝ) (Υ Φ : ℂ → ℂ) (a : ℂ → ℝ) (x₀ δ c ε : ℝ) : Prop where
  cht : Cht Υ x₀ δ
  bck : Back Υ Φ a x₀ δ c ε
  eq : ∀ v ∈ ball (x₀ : ℂ) δ, 0 ≤ v.im → Υ v = Uy L y v
  fld : ∀ (q : ℝ) (h : HField), coordField (halfDisc c ε) Φ a (chi q) (pullAdd hWin (Uy L y) (my q L y) h) = restrictField (halfDisc c ε) h

theorem mem_H {v : ℂ} : v ∈ H ↔ 0 < v.im := Iff.rfl

theorem shift_cont (y : ℝ) : Continuous fun v : ℂ => v + (y : ℂ) := by fun_prop

/-- The argument of the slit chart is the argument which vanishes on the real line. -/
theorem arg_eq (h : Hyd z γ L x l r) {Υ : ℂ → ℂ} {A : ℂ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ) (hx : x₀ + y < l ∨ r < x₀ + y)
    (he : ∀ v ∈ ball (x₀ : ℂ) δ, 0 ≤ v.im → Υ v = Uy L y v) (a1 : ContinuousOn A (ball (x₀ : ℂ) δ))
    (a2 : ∀ v ∈ ball (x₀ : ℂ) δ, ArgOf (A v) (deriv Υ v)) (a3 : A x₀ = 0) {v : ℂ} (hv : v ∈ H ∩ ball (x₀ : ℂ) δ) :
    L.hydroArg (v + (y : ℂ)) = A v := by
  have hH : IsOpen H := N1_1.isOpen_H
  have hcv : Convex ℝ H := convex_halfSpace_im_gt 0
  have hpre : IsPreconnected (H ∩ ball (x₀ : ℂ) δ) := (hcv.inter (convex_ball _ _)).isPreconnected
  obtain ⟨l1, l2⟩ := h.lift.1
  have hc : ContinuousOn (fun v => L.hydroArg (v + (y : ℂ)) - A v) (H ∩ ball (x₀ : ℂ) δ) :=
    (l1.comp (shift_cont y).continuousOn fun v hv => add_mem y hv.1).sub (a1.mono inter_subset_right)
  have hd : ∀ v ∈ H ∩ ball (x₀ : ℂ) δ, ∃ j : ℤ, L.hydroArg (v + (y : ℂ)) - A v = j * fullTurn := fun v hv => by
    have e : deriv Υ v = deriv (hf L) (v + (y : ℂ)) := by
      have h1 : Υ =ᶠ[𝓝 v] fun u => hf L (u + (y : ℂ)) := by
        filter_upwards [(hH.inter isOpen_ball).mem_nhds hv] with u hu using he u hu.2 (le_of_lt hu.1)
      rw [h1.deriv_eq, deriv_comp_add_const]
    exact N27_1Fin.argOf_diff (l2 _ (add_mem y hv.1)) (e ▸ a2 v hv.2)
  have hne : (𝓝[H] (x₀ : ℂ)).NeBot := InteractingSLE.FiniteEndpoint.neBot_nhdsWithin_H (by simp)
  have hxB : (x₀ : ℂ) ∈ ball (x₀ : ℂ) δ := mem_ball_self hδ
  have t1 : Tendsto (fun v => L.hydroArg (v + (y : ℂ))) (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
    refine (out_arg h hx).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 := (shift_cont y).tendsto (x₀ : ℂ)
      rw [← Complex.ofReal_add] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using add_mem y hu
  have t2 : Tendsto A (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
    have h1 := (a1.continuousAt (isOpen_ball.mem_nhds hxB)).tendsto
    rw [a3] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have t3 := t1.sub t2
  rw [sub_zero] at t3
  have t4 : Tendsto (fun u => L.hydroArg (u + (y : ℂ)) - A u) (𝓝[H] (x₀ : ℂ)) (𝓝 (L.hydroArg (v + (y : ℂ)) - A v)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxB)] with u hu hu'
    exact N29_1.connected_turn_constant hpre hc hd hv ⟨hu, hu'⟩
  linarith [tendsto_nhds_unique t3 t4]

/-- The pulled field, read back by the inverse. -/
theorem fld_back (h : Hyd z γ L x l r) {Υ Φ : ℂ → ℂ} {a A : ℂ → ℝ} {x₀ δ c ε : ℝ} (hB : Back Υ Φ a x₀ δ c ε)
    (hΦ : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → Φ ζ ∈ ball (x₀ : ℂ) δ ∧ Υ (Φ ζ) = ζ ∧ DifferentiableAt ℂ Φ ζ) (hlow : ∀ v ∈ ball (x₀ : ℂ) δ, 0 < (Υ v).im → 0 < v.im)
    (he : ∀ v ∈ ball (x₀ : ℂ) δ, 0 ≤ v.im → Υ v = Uy L y v) (hA : ∀ v ∈ H ∩ ball (x₀ : ℂ) δ, L.hydroArg (v + (y : ℂ)) = A v)
    (ha : ∀ ζ, a ζ = -A (Φ ζ)) (q : ℝ) (g : HField) :
    coordField (halfDisc c ε) Φ a (chi q) (pullAdd hWin (Uy L y) (my q L y) g) = restrictField (halfDisc c ε) g := by
  have hε := hB.pos
  have hin : ∀ ζ ∈ points (halfDisc c ε), 0 < ζ.im ∧ ‖ζ + c‖ < 2 * ε := fun ζ hζ =>
    ⟨(mem_hd.1 hζ).1, by have := (mem_hd.1 hζ).2; linarith⟩
  have hup : ∀ ζ ∈ points (halfDisc c ε), Φ ζ ∈ H := fun ζ hζ => by
    obtain ⟨h1, h2, -⟩ := hΦ ζ (hin ζ hζ).2
    exact hlow _ h1 (by rw [h2]; exact (hin ζ hζ).1)
  have hUd : DifferentiableOn ℂ (Uy L y) H := h.near.diff.comp (by fun_prop) fun v hv => add_mem y hv
  have hUi : InjOn (Uy L y) H := fun u hu v hv e => add_right_cancel (h.near.inj (add_mem y hu) (add_mem y hv) e)
  have hUm : MapsTo (Uy L y) H H := fun v hv => (h.bij.mapsTo (add_mem y hv)).1
  have hmc : ContinuousOn (my q L y) H :=
    (continuousOn_const.sub (continuousOn_const.mul (h.lift.1.1.comp (shift_cont y).continuousOn fun v hv => add_mem y hv))).add continuousOn_const
  have hac : ContinuousOn (fun ζ => -chi q * a ζ) (points (halfDisc c ε)) :=
    continuousOn_const.mul (hB.lift.1.mono fun ζ hζ => mem_hd.2 (hin ζ hζ))
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := halfDisc c ε) hUd hUi hUm hmc
    (fun ζ hζ => (hΦ ζ (hin ζ hζ).2).2.2.differentiableWithinAt)
    (fun u hu v hv e => by rw [← (hΦ u (hin u hu).2).2.1, ← (hΦ v (hin v hv).2).2.1, e]) hup hac,
    ← N79_1PosSta.pull_restrict (fun ζ hζ => (hin ζ hζ).1)]
  refine N21_2Fin.pullAdd_congr_window g (fun ζ hζ => ?_) fun ζ hζ => ?_
  · obtain ⟨h1, h2, -⟩ := hΦ ζ (hin ζ hζ).2
    show Uy L y (Φ ζ) = ζ
    rw [← he _ h1 (le_of_lt (hup ζ hζ)), h2]
  · obtain ⟨h1, -, -⟩ := hΦ ζ (hin ζ hζ).2
    show my q L y (Φ ζ) + -chi q * a ζ = 0
    unfold my
    rw [ha, hA _ ⟨hup ζ hζ, h1⟩]; ring

/-- **A window with rational data about a free real point.** -/
theorem exists_win (h : Hyd z γ L x l r) {t₀ η : ℝ} (hη : 0 < η) (ho : ∀ t : ℝ, |t - t₀| < η → t + y < l ∨ r < t + y) :
    ∃ x₀ δ c ε : ℚ, |t₀ - x₀| < δ ∧ (∀ t : ℝ, |t - x₀| < δ → |t - t₀| < η) ∧ (∀ s : ℝ, |s + c| < ε → |s - (hf L ((t₀ + y : ℝ) : ℂ)).re| < η) ∧
      ‖Uy L y t₀ + c‖ < ε ∧ ∃ (Υ Φ : ℂ → ℂ) (a : ℂ → ℝ), Win L y Υ Φ a x₀ δ c ε := by
  obtain ⟨δ, d1, d2⟩ := exists_rat_btwn (show (0:ℝ) < η / 2 by linarith)
  obtain ⟨x₀, x1, x2⟩ := exists_rat_btwn (show t₀ - δ < t₀ + δ by linarith)
  have hxt : |t₀ - x₀| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
  have hin : ∀ t : ℝ, |t - x₀| < δ → |t - t₀| < η := fun t ht => by
    have := abs_sub_le t x₀ t₀
    rw [abs_sub_comm (x₀ : ℝ) t₀] at this; linarith
  have hball : ∀ v ∈ ball ((x₀ : ℝ) : ℂ) (δ : ℝ), v.im = 0 → v = ((v.re : ℝ) : ℂ) ∧ |v.re - x₀| < δ := fun v hv h0 => by
    have e : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
    rw [e] at hv
    exact ⟨e, real_mem.1 hv⟩
  obtain ⟨Υ, hG, he⟩ := exists_ext (ψ := Uy L y) (x := (x₀ : ℝ)) (r := (δ : ℝ)) d1
    (h.near.diff.comp (by fun_prop) fun v hv => add_mem y hv.1) (fun u hu v hv e => add_right_cancel (h.near.inj (add_mem y hu.1) (add_mem y hv.1) e))
    (h.near.cont.comp (shift_cont y).continuousOn fun v hv => by
      have h1 : 0 ≤ v.im := hv.1
      simpa using h1)
    (fun v hv h0 => by
      obtain ⟨e, h1⟩ := hball v hv h0
      rw [e]
      show (hf L (((v.re : ℝ) : ℂ) + (y : ℂ))).im = 0
      rw [← Complex.ofReal_add]
      exact out_im h (ho _ (hin _ h1)))
    fun v hv => (h.bij.mapsTo (add_mem y hv.1)).1
  obtain ⟨A, a1, a2, a3⟩ := exists_turn hG
  have htb : ((t₀ : ℝ) : ℂ) ∈ ball ((x₀ : ℝ) : ℂ) (δ : ℝ) := real_mem.2 hxt
  have hU0 : Uy L y t₀ = (((hf L ((t₀ + y : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    show hf L ((t₀ : ℂ) + (y : ℂ)) = _
    rw [← Complex.ofReal_add]
    exact Complex.ext rfl ((out_im h (ho t₀ (by simpa using hη))).trans (Complex.ofReal_im _).symm)
  set s₀ : ℝ := (hf L ((t₀ + y : ℝ) : ℂ)).re with hs₀
  have hopen : IsOpen (Υ '' ball ((x₀ : ℝ) : ℂ) (δ : ℝ)) := (QuantumZipper.CA.univalentOPH isOpen_ball hG.cht.diff hG.cht.inj).open_target
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hopen (Υ t₀) (mem_image_of_mem _ htb)
  rw [he _ htb (by simp), hU0] at hb
  obtain ⟨ε, e1, e2⟩ := exists_rat_btwn (show (0:ℝ) < min (ρ / 4) (η / 4) from lt_min (by linarith) (by linarith))
  obtain ⟨c, c1, c2⟩ := exists_rat_btwn (show -s₀ - (ε : ℝ) < -s₀ + ε by linarith)
  have e3 := e2.trans_le (min_le_left _ _)
  have e4 := e2.trans_le (min_le_right _ _)
  have hsc : |s₀ + c| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
  have hcov : ∀ ζ : ℂ, ‖ζ + ((c : ℝ) : ℂ)‖ < 2 * (ε : ℝ) → ζ ∈ Υ '' ball ((x₀ : ℝ) : ℂ) (δ : ℝ) := fun ζ hζ => hb (by
    rw [mem_ball_iff_norm, show ζ - (s₀ : ℂ) = (ζ + ((c : ℝ) : ℂ)) - ((s₀ + c : ℝ) : ℂ) by push_cast; ring]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  have hB := exists_back hG a1 a2 a3 e1 hcov
  have hx0 : |((x₀ : ℝ)) - x₀| < δ := by simpa using d1
  refine ⟨x₀, δ, c, ε, hxt, hin, fun s hs => ?_, ?_, Υ, _, _, hG.cht, hB, he, fld_back h hB (A := A) (fun ζ hζ => ?_) hG.low he (fun v hv => ?_) fun ζ => rfl⟩
  · have := abs_sub (s + c) (s₀ + c)
    rw [show s + c - (s₀ + c) = s - s₀ by ring] at this
    linarith
  · rw [hU0, ← Complex.ofReal_ratCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact hsc
  · obtain ⟨h1, h2, h3⟩ := bk_spec hG hcov hζ
    exact ⟨h1, h2, h3.differentiableAt⟩
  · exact arg_eq h d1 (ho _ (hin _ hx0)) he a1 a2 (a3 _ hx0) hv

end IGBlueprint.Lib.N78_Mrl
