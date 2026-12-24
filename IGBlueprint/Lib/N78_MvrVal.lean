import IGBlueprint.Lib.N78_MvrBnk
import IGBlueprint.Lib.N62_5FinVal

/-!
# Node 78.1, one seed line alone: the values

`diag_int`: near a boundary point of a frame, an argument `A` of `f'` is the argument of the cover plus one integer. `val_at`: the limit of the mean at
a bank, with this integer. `run_val`: one value along a run. `seed_val`: the two values at a point between a run backward and a run forward.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mvr

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Bk Times bk_sub)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm exists_disk Z_ne)
open IGBlueprint.Lib.N29_8Fin (reading reading_left reading_right)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {f gL ζ : ℂ → ℂ} {Z T : ℝ → ℝ} {e : PlaneRay} {q s t a b x₀ : ℝ} {d : Side} {r : ℝ → ℝ} {A : ℂ → ℝ}
  {k θ : ℝ} {S : Set ℂ} {m : ℂ → ℝ}

/-- The argument of `f'` read in the cover, with the integer `n`. -/
def Dg (A : ℂ → ℝ) (e : PlaneRay) (q : ℝ) (gL ζ : ℂ → ℂ) (n : ℤ) (y : ℂ) : Prop :=
  A y = Lam e q (ζ y, ζ y) + (gL y).im + (deriv ζ y).arg + n * (2 * π)

/-- **The integer near a boundary point of a frame.** -/
theorem diag_int (he : Fine e) (hf : Frm f z e q a b gL ζ Z) (hA : Lift QH f A) (hx : x₀ ∈ Ioo a b) :
    ∃ n : ℤ, ∃ δ > 0, Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo a b ∧ ∀ y ∈ QH ∩ ball (x₀ : ℂ) δ, Dg A e q gL ζ n y := by
  obtain ⟨δ, hD⟩ := exists_disk hf hx one_pos
  set B : Set ℂ := QH ∩ ball (x₀ : ℂ) δ with hB
  have hBH : B ⊆ QH := inter_subset_left
  have hre : ∀ y ∈ B, 0 < (deriv ζ y).re := fun y hy => by simpa only [dslope_same] using hD.slope (y, y) ⟨hy, hy⟩
  have hLS := Lam_spec he.gen q
  have hdc : ContinuousOn (deriv ζ) QH := (hf.zd.deriv H_open).continuousOn
  obtain ⟨n, hn⟩ := arg_const (S := B) (N29_7Fin.convex_H.inter (convex_ball _ _)).isPreconnected (x := A)
    (y := fun y => Lam e q (ζ y, ζ y) + (gL y).im + (deriv ζ y).arg) (z := deriv f) (hA.1.mono hBH) (by
      refine ContinuousOn.add (ContinuousOn.add ?_ (Complex.continuous_im.comp_continuousOn (hf.gd.continuousOn.mono hBH))) fun y hy => ?_
      · exact hLS.cont.comp (f := fun y => (ζ y, ζ y)) ((hf.zd.continuousOn.prodMk hf.zd.continuousOn).mono hBH)
          fun y hy => Or.inl ⟨hf.zm (hBH hy), hf.zm (hBH hy)⟩
      · exact ContinuousAt.comp_continuousWithinAt (f := deriv ζ) (x := y) (Complex.continuousAt_arg (Or.inl (hre y hy)))
          ((hdc y (hBH hy)).mono hBH)) (fun y hy => hA.2 y (hBH hy)) fun y hy => by
    have hyH := hBH hy
    have h1 := hLS.arg (ζ y, ζ y) (Or.inl ⟨hf.zm hyH, hf.zm hyH⟩)
    rw [dslope_same] at h1
    have h2 : ArgOf (gL y).im (cexp (gL y)) := by
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have h3 : ArgOf (deriv ζ y).arg (deriv ζ y) := argOf_principal fun h0 => by
      have := hre y hy; rw [h0] at this; simp at this
    have h4 := N29_1.argOf_product (N29_1.argOf_product h1 h2) h3
    convert h4 using 1
    have d1 : HasDerivAt ζ (deriv ζ y) y := (hf.zd.differentiableAt (H_open.mem_nhds hyH)).hasDerivAt
    have d2 : HasDerivAt (Psi e q) (deriv (Psi e q) (ζ y)) (ζ y) :=
      ((Psi_diff he.gen q).differentiableAt (H_open.mem_nhds (hf.zm hyH))).hasDerivAt
    have d3 := (d2.comp y d1).cexp
    have h5 : (fun y => cexp ((Psi e q ∘ ζ) y)) =ᶠ[𝓝 y] fun y => f y - z := by
      filter_upwards [H_open.mem_nhds hyH] with v hv
      rw [Function.comp_apply, hf.eq v hv, hf.ge v hv]
    have h6 := h5.deriv_eq
    rw [d3.deriv, deriv_sub_const] at h6
    rw [← h6, Function.comp_apply, hf.eq y hyH]
    ring
  exact ⟨n, δ, hD.pos, fun x hx => (hD.sub x hx).1, hn⟩

/-- **The exterior mean at a bank.** (`N43_3Fin.Rst.local_lim`, with `Dg`.) -/
theorem ext_lim (hk : flowing k) (he : Fine e) (h : Frm f z e q a b gL ζ Z) {x : ℝ} (hx : x ∈ Ioo a b) (hb : Z x ∈ Bk d e q) {n : ℤ}
    (hd : ∀ᶠ y in 𝓝[QH] (x : ℂ), Dg A e q gL ζ n y) :
    Tendsto (fun y => e.extMean (.flow k 0 0) q (f y - z) - chi k * A y) (𝓝[QH] (x : ℂ)) (𝓝 (d.select (-lam k) (lam k) - n * (2 * π * chi k))) := by
  have hgood := N26_1Fin.flow_good k hk
  have hA : (Seed.flow k 0 0).A = 0 := by
    show (Seed.flow k 0 0).r / fullTurn - (Seed.flow k 0 0).σ = 0
    rw [← PlaneTurn.flow_turn hk.1]
    unfold fullTurn
    field_simp
    ring
  have hr : Tendsto (fun y => reading e (.flow k 0 0) q (ζ y)) (𝓝[QH] (x : ℂ)) (𝓝 (d.select (-lam k) (lam k))) := by
    have h1 : Tendsto ζ (𝓝[QH] (x : ℂ)) (𝓝[IGBlueprint.H] (Z x : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨h.edge.lim x hx, by
      filter_upwards [self_mem_nhdsWithin] with y hy using h.zm hy⟩
    cases d
    · exact (reading_left he.gen hgood hb).comp h1
    · exact (reading_right he.gen hgood hb).comp h1
  have hs : Tendsto (fun y => (deriv ζ y).arg) (𝓝[QH] (x : ℂ)) (𝓝 0) := by
    obtain ⟨c, hc, h1⟩ := h.edge.slope x hx
    have h2 : Tendsto (fun y : ℂ => (y, y)) (𝓝[QH] (x : ℂ)) (𝓝[QH ×ˢ QH] ((x : ℂ), (x : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => (y, y)).tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hy, hy⟩⟩
    have h3 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using hc))).tendsto.comp (h1.comp h2)
    rw [Complex.arg_ofReal_of_nonneg hc.le] at h3
    refine h3.congr fun y => ?_
    simp only [Function.comp_apply, dslope_same]
  have h4 := (hr.sub (hs.const_mul (chi k))).sub_const ((n : ℝ) * (2 * π * chi k))
  rw [mul_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hd] with y hy hyd
  rw [hyd]
  unfold reading
  rw [h.eq y hy, h.ge y hy, hA]
  show _ - (0 + chi k) * _ - 0 * _ - chi k * _ - _ - _ = _
  ring

/-- **The limit of the mean at a bank.** -/
theorem val_at (hk : flowing k) (he : Fine e) (hR : Reads hWin z γ e q) (hB : Bnk k θ z S m e q) (h : Cht z γ f s t) (hO : Out z γ f q)
    (hS : MapsTo f QH S) (hs : Ioo a b ⊆ Ioo s t) (hf : Frm f z e q a b gL ζ Z) (hT : Times e q T) (hb : ∀ x ∈ Ioo a b, Z x ∈ Bk d e q)
    {x : ℝ} (hx : x ∈ Ioo a b) {n : ℤ} (hd : ∀ᶠ y in 𝓝[QH] (x : ℂ), Dg A e q gL ζ n y) :
    Tendsto (fun y => m (f y) - chi k * A y) (𝓝[QH] (x : ℂ)) (𝓝 (d.select (-lam k) (lam k) - θ * chi k - n * (2 * π * chi k))) := by
  obtain ⟨ρ, hLo⟩ := N27_1Fin.exists_loc (d := d) he hT (hb x hx)
  obtain ⟨δ, hD⟩ := exists_disk hf hx hLo.rpos
  have hδ := hD.pos
  have hex : ∀ y ∈ QH, pt (f y - z) ∈ unboundedComp (e.trace q) := by rw [trace_eq he hR le_rfl]; exact hO
  have htr : ∀ x ∈ Ioo a b, f x - z ∈ e.trace q := fun x hx => by
    have h1 := hT.val _ (bk_sub (hb x hx))
    exact Or.inr ⟨T (Z x), h1.2.2, bank_eta he hf hT hx (hb x hx)⟩
  set R := δ / 2 with hRdef
  have hR0 : 0 < R := by positivity
  have hR1 : ∀ y ∈ Icc (-R) R, x + y ∈ Ioo (x - δ) (x + δ) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcl : ∀ w ∈ closure (halfDisk R), 0 ≤ w.im ∧ ‖w‖ ≤ R := fun w hw => by
    have h2 : IsClosed ({w : ℂ | 0 ≤ w.im} ∩ {w : ℂ | ‖w‖ ≤ R}) :=
      (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)
    exact h2.closure_subset_iff.2 (fun v hv => ⟨(show 0 < v.im from hv.1).le, (mem_ball_zero_iff.1 hv.2).le⟩) hw
  have him : ∀ w : ℂ, ((x : ℂ) + w).im = w.im := fun w => by simp
  have hcase : ∀ w ∈ closure (halfDisk R), ((x : ℂ) + w) ∈ QH ∨ ∃ u ∈ Ioo (x - δ) (x + δ), (x : ℂ) + w = (u : ℂ) := fun w hw => by
    obtain ⟨h2, h3⟩ := hcl w hw
    rcases h2.lt_or_eq with h4 | h4
    · exact Or.inl (show 0 < ((x : ℂ) + w).im by rw [him]; exact h4)
    · refine Or.inr ⟨x + w.re, hR1 _ (abs_le.1 ((Complex.abs_re_le_norm w).trans h3)), Complex.ext (by simp) (by simp [← h4])⟩
  have hQ : ∀ w ∈ halfDisk R, (x : ℂ) + w ∈ QH := fun w hw => by show 0 < ((x : ℂ) + w).im; rw [him]; exact hw.1
  have hne : ∀ y ∈ QH, ∀ u ∈ Ioo (x - δ) (x + δ), f y ≠ f u := fun y hy u hu h0 => by
    have h1 := htr u (hD.sub u hu).1
    rw [← h0, trace_eq he hR le_rfl] at h1
    exact h.off_past hR.live hy h1
  have hch : N30_4Fin.Chart (fun w => f (x + w)) R := by
    refine ⟨hR0, ?_, ?_, ?_⟩
    · refine h.cont.comp (by fun_prop) fun w hw => ?_
      rcases hcase w hw with h2 | ⟨u, hu, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨u, hs (hD.sub u hu).1, h2.symm⟩
    · intro v hv w hw hvw
      have hvw' : f (x + v) = f (x + w) := hvw
      rcases hcase v hv with h2 | ⟨u, hu, h2⟩ <;> rcases hcase w hw with h3 | ⟨u', hu', h3⟩
      · exact add_left_cancel (h.inj h2 h3 hvw')
      · rw [h3] at hvw'; exact absurd hvw' (hne _ h2 u' hu')
      · rw [h2] at hvw'; exact absurd hvw'.symm (hne _ h3 u hu)
      · rw [h2, h3] at hvw'
        by_contra hc
        refine (Z_ne he hf hLo hD hu hu' fun h0 => hc ?_).2 hvw'
        rw [← h0] at h3
        exact add_left_cancel (h2.trans h3.symm)
    · exact h.diff.comp (by fun_prop) hQ
  have h2 := hB _ R hch (fun y hy => by
      show f ((x : ℂ) + (y : ℂ)) - z ∈ _
      rw [← Complex.ofReal_add]; exact htr _ (hD.sub _ (hR1 y ⟨hy.1.le, hy.2.le⟩)).1) (fun w hw => hS (hQ w hw))
      (fun w hw => hex _ (hQ w hw)) 0 ⟨by linarith, hR0⟩
  have h3 : Tendsto (fun y : ℂ => y - x) (𝓝[QH] (x : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℂ => y - x) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - x)) := (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact (by simpa using this : Tendsto (fun y : ℂ => y - x) (𝓝 (x : ℂ)) (𝓝 ((0 : ℝ) : ℂ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      show 0 < (y - x).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hy
  have h4 := ((h2.comp h3).add (ext_lim hk he hf hx (hb x hx) hd)).sub_const (θ * chi k)
  rw [zero_add] at h4
  rw [show d.select (-lam k) (lam k) - θ * chi k - n * (2 * π * chi k) = d.select (-lam k) (lam k) - n * (2 * π * chi k) - θ * chi k by ring]
  refine h4.congr fun y => ?_
  simp only [Function.comp_apply, add_sub_cancel]
  ring

/-- What is known about one ray and its mean. -/
structure Sit (k θ : ℝ) (z : ℂ) (γ : Ray) (S : Set ℂ) (m : ℂ → ℝ) : Prop where
  flow : flowing k
  pl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q ∧ Bnk k θ z S m e q

theorem Sit.reads (h : Sit k θ z γ S m) : Pl z γ := fun q hq => by obtain ⟨e, h1, h2, -⟩ := h.pl q hq; exact ⟨e, h1, h2⟩

theorem dg_ev {n : ℤ} {δ x : ℝ} (hd : ∀ y ∈ QH ∩ ball (x₀ : ℂ) δ, Dg A e q gL ζ n y) (hx : x ∈ Ioo (x₀ - δ) (x₀ + δ)) :
    ∀ᶠ y in 𝓝[QH] (x : ℂ), Dg A e q gL ζ n y := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (N43_3Fin.Rst.real_ball.2 hx))] with y h1 h2
    using hd y ⟨h1, h2⟩

/-- The value at the side `d` with the integer `n`. -/
def vl (k θ : ℝ) (d : Side) (n : ℤ) : ℝ := d.select (-lam k) (lam k) - θ * chi k - n * (2 * π * chi k)

/-- **The value near a point of a run.** -/
theorem run_near (hS : Sit k θ z γ S m) (h : Cht z γ f s t) (hm : MapsTo f QH S) (hA : Lift QH f A) (hr : Tm z γ f d s t r) (hx : x₀ ∈ Ioo s t) :
    ∃ δ > 0, ∃ n : ℤ, ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), Tendsto (fun y => m (f y) - chi k * A y) (𝓝[QH] (x : ℂ)) (𝓝 (vl k θ d n)) := by
  obtain ⟨q, hq, hlt, hO⟩ := exists_out h hS.reads hr hx
  obtain ⟨e, he, hR, hB⟩ := hS.pl q hq
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  obtain ⟨a, b, gL, ζ, Z, hab, hs, hf, hb, -⟩ := bank_at he hR h hO hr hx hlt hT
  obtain ⟨n, δ, hδ, hsub, hd⟩ := diag_int he hf hA hab
  exact ⟨δ, hδ, n, fun x hx => val_at hS.flow he hR hB h hO hm hs hf hT hb (hsub hx) (dg_ev hd hx)⟩

/-- A value at one point of a run holds along the run. -/
theorem run_all (hS : Sit k θ z γ S m) (h : Cht z γ f s t) (hm : MapsTo f QH S) (hA : Lift QH f A) (hr : Tm z γ f d s t r) (hx : x₀ ∈ Ioo s t)
    {v : ℝ} (hv : Tendsto (fun y => m (f y) - chi k * A y) (𝓝[QH] (x₀ : ℂ)) (𝓝 v)) :
    ∀ x ∈ Ioo s t, Tendsto (fun y => m (f y) - chi k * A y) (𝓝[QH] (x : ℂ)) (𝓝 v) :=
  N62_5Fin.bank_all (fun x hx => by
    obtain ⟨δ, hδ, n, h1⟩ := run_near hS h hm hA hr hx
    exact ⟨δ, hδ, _, h1⟩) hx hv

/-- **One value along a run.** -/
theorem run_val (hS : Sit k θ z γ S m) (h : Cht z γ f s t) (hm : MapsTo f QH S) (hA : Lift QH f A) (hr : Tm z γ f d s t r) (hst : s < t) :
    ∃ n : ℤ, ∀ x ∈ Ioo s t, Tendsto (fun y => m (f y) - chi k * A y) (𝓝[QH] (x : ℂ)) (𝓝 (vl k θ d n)) := by
  obtain ⟨x₀, h1, h2⟩ := exists_between hst
  obtain ⟨δ, hδ, n, h3⟩ := run_near hS h hm hA hr ⟨h1, h2⟩
  exact ⟨n, run_all hS h hm hA hr ⟨h1, h2⟩ (h3 x₀ ⟨by linarith, by linarith⟩)⟩

/-- **The two values at a point between a run backward and a run forward.** -/
theorem seed_val (hS : Sit k θ z γ S m) (h : Cht z γ f s t) (hm : MapsTo f QH S) (hA : Lift QH f A) (hx : x₀ ∈ Ioo s t) {r₁ r₂ : ℝ → ℝ}
    (h₁ : Tm z γ f .right s x₀ r₁) (h₂ : Tm z γ f .left x₀ t r₂) : ∃ n : ℤ,
      (∀ x ∈ Ioo s x₀, Tendsto (fun y => m (f y) - chi k * A y) (𝓝[QH] (x : ℂ)) (𝓝 (vl k θ .right (n + 1)))) ∧
      ∀ x ∈ Ioo x₀ t, Tendsto (fun y => m (f y) - chi k * A y) (𝓝[QH] (x : ℂ)) (𝓝 (vl k θ .left n)) := by
  obtain ⟨x₁, a1, a2⟩ := exists_between hx.1
  obtain ⟨x₂, b1, b2⟩ := exists_between hx.2
  have c1 := h.sub le_rfl hx.2.le
  have c2 := h.sub hx.1.le le_rfl
  obtain ⟨q₁, hq₁, l1, O1⟩ := exists_out c1 hS.reads h₁ ⟨a1, a2⟩
  obtain ⟨q₂, hq₂, l2, O2⟩ := exists_out c2 hS.reads h₂ ⟨b1, b2⟩
  obtain ⟨q, hq, l1, l2, hO⟩ : ∃ q : ℚ, (q : ℝ) ∈ Alive (around hWin z) γ ∧ r₁ x₁ ≤ q ∧ r₂ x₂ ≤ q ∧ Out z γ f q := by
    rcases le_total (q₁ : ℝ) q₂ with h3 | h3
    · exact ⟨q₂, hq₂, l1.le.trans h3, l2.le, O2⟩
    · exact ⟨q₁, hq₁, l1.le, l2.le.trans h3, O1⟩
  obtain ⟨e, he, hR, hB⟩ := hS.pl q hq
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  obtain ⟨δ, hδ, gL, ζ, Z, hs, hf, hL, hRb⟩ := cusp_at he hR h hO hx h₁ h₂ ⟨x₁, ⟨a1, a2⟩, l1⟩ ⟨x₂, ⟨b1, b2⟩, l2⟩
  obtain ⟨n, δ', hδ', hsub, hd⟩ := diag_int he hf hA (show x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) from ⟨by linarith, by linarith⟩)
  have s1 : Ioo (x₀ - δ) x₀ ⊆ Ioo (x₀ - δ) (x₀ + δ) := Ioo_subset_Ioo_right (by linarith)
  have s2 : Ioo x₀ (x₀ + δ) ⊆ Ioo (x₀ - δ) (x₀ + δ) := Ioo_subset_Ioo_left (by linarith)
  have hsh : ∀ y, y ∈ QH → Dg A e q gL ζ n y →
      Dg A e q (fun y => gL y - 2 * π * ((1 : ℤ) : ℂ) * I) (fun y => ζ y + 2 * π * ((1 : ℤ) : ℂ)) (n + 1) y := fun y hy h1 => by
    unfold Dg at h1 ⊢
    have h2 := lam_shift he.gen 1 (p := (ζ y, ζ y)) (s := q) (Or.inl ⟨hf.zm hy, hf.zm hy⟩)
    simp only at h2
    rw [h2, deriv_add_const, h1]
    simp
    ring
  refine ⟨n, ?_, ?_⟩
  · have hm1 : x₀ - min δ δ' / 2 ∈ Ioo s x₀ ∧ x₀ - min δ δ' / 2 ∈ Ioo (x₀ - δ) x₀ ∧ x₀ - min δ δ' / 2 ∈ Ioo (x₀ - δ') (x₀ + δ') := by
      have := lt_min hδ hδ'
      have e1 := min_le_left δ δ'
      have e2 := min_le_right δ δ'
      have h3 : x₀ - min δ δ' / 2 ∈ Ioo (x₀ - δ) x₀ := ⟨by linarith, by linarith⟩
      exact ⟨⟨(hs (s1 h3)).1, h3.2⟩, h3, ⟨by linarith, by linarith⟩⟩
    refine run_all hS c1 hm hA h₁ hm1.1 ?_
    refine val_at (d := .right) hS.flow he hR hB h hO hm (s1.trans hs) ((hf.shift 1).sub s1) hT (fun x hx => by
      show Z x + 2 * π * ((1 : ℤ) : ℝ) ∈ Rb e q
      simpa using hRb x hx) hm1.2.1 ?_
    filter_upwards [self_mem_nhdsWithin, dg_ev hd hm1.2.2] with y hy h4 using hsh y hy h4
  · have hm1 : x₀ + min δ δ' / 2 ∈ Ioo x₀ t ∧ x₀ + min δ δ' / 2 ∈ Ioo x₀ (x₀ + δ) ∧ x₀ + min δ δ' / 2 ∈ Ioo (x₀ - δ') (x₀ + δ') := by
      have := lt_min hδ hδ'
      have e1 := min_le_left δ δ'
      have e2 := min_le_right δ δ'
      have h3 : x₀ + min δ δ' / 2 ∈ Ioo x₀ (x₀ + δ) := ⟨by linarith, by linarith⟩
      exact ⟨⟨h3.1, (hs (s2 h3)).2⟩, h3, ⟨by linarith, by linarith⟩⟩
    refine run_all hS c2 hm hA h₂ hm1.1 ?_
    exact val_at (d := .left) hS.flow he hR hB h hO hm (s2.trans hs) (hf.sub s2) hT hL hm1.2.1 (dg_ev hd hm1.2.2)

end IGBlueprint.Lib.N78_Mvr
