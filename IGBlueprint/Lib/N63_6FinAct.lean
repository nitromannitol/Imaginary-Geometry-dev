import IGBlueprint.Lib.N63_6FinHsc
import IGBlueprint.Lib.N62_8FinBkEx

/-!
# Node 63.6: the restarted fields differ by a scaling
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_eq)
open QuantumZipper (Hbar)

variable {k r s : ℝ} {φ θ φ' θ' : ℂ → ℂ} {w w' : Word} {a a' : Stage} {f f' : HField} {V : Set (Word × (Curve × HField))}
  {τ τ' : ℝ≥0} {x x' : ℝ}

/-- The restarted field is the field in the chart of the remaining domain. -/
theorem active_eq (h : Reg w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) (g : HField) :
    coordField hWin (zipMap a t) (zipArg a t) (chi k) g = a.active k g t := by
  refine N4_6FieldRead.pullAdd_congr_on g (fun z hz => zip_eq h ht hz) fun z _ => ?_
  simp only [zipArg]; ring

theorem Land.far_neg (L : Land r w a τ x) : ∃ R : ℝ, 0 < R ∧ ∀ t > R, (∃ y < (0:ℝ), zipMap a τ ((-t:ℝ):ℂ) = y) ∧
    ∀ᶠ z in 𝓝[QuantumZipper.H] ((-t:ℝ):ℂ), |zipArg a τ z| < 1 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := τ)).exists_bound_of_continuousOn L.reg.cont.continuousOn
  have h1 := L.lmap.plate.far.eventually (eventually_gt_atTop C)
  rw [eventually_inf_principal] at h1
  have h2 : ∀ᶠ z in comap norm atTop, z ∈ Hbar → C < ‖zipMap a τ z‖ := by rwa [comap_norm_atTop]
  obtain ⟨R, hR⟩ := (eventually_atTop.1 (eventually_comap.1 h2))
  obtain ⟨R', hR'⟩ := L.lmap.tame 1 one_pos
  refine ⟨max 1 (max R R'), by positivity, fun t ht => ?_⟩
  have t0 : 0 < t := one_pos.trans ((le_max_left _ _).trans_lt ht)
  have t1 : R < t := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht
  have t2 : R' < t := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht
  refine ⟨?_, by simpa [Side.sign] using (hR' t t2).2⟩
  have h3 := hR t t1.le ((-t:ℝ):ℂ) (by rw [norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos t0]) (real_bar _)
  rcases L.lmap.base t t0 with h4 | ⟨y, hy, h4⟩
  · obtain ⟨u, hu, h5⟩ := h4
    have h6 : a.η u = zipMap a τ ((-t:ℝ):ℂ) := by simpa [Side.sign] using h5
    rw [← h6] at h3
    exact absurd (hC u hu) (not_le.2 h3)
  · exact ⟨-y, by linarith, by simpa [Side.sign] using h4⟩

theorem lift_scale {l : ℝ} (hl : 0 < l) {F : ℂ → ℂ} {b : ℂ → ℝ} (hF : DifferentiableOn ℂ F QuantumZipper.H)
    (h : Lift QuantumZipper.H F b) : Lift QuantumZipper.H (fun z => F (l*z)) (fun z => b (l*z)) := by
  have hm : MapsTo (fun z : ℂ => (l:ℂ)*z) QuantumZipper.H QuantumZipper.H := fun z hz => by
    show 0 < ((l:ℂ)*z).im
    rw [im_ofReal_mul]; exact mul_pos hl hz
  refine ⟨h.1.comp (by fun_prop) hm, fun z hz => ?_⟩
  have h1 : HasDerivAt (fun z : ℂ => F (l*z)) (deriv F (l*z) * l) z := by
    have h2 := (hF.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hm hz))).hasDerivAt
    have h3 : HasDerivAt (fun z : ℂ => (l:ℂ)*z) (l:ℂ) z := by simpa using (hasDerivAt_id z).const_mul (l:ℂ)
    exact h2.comp z h3
  rw [h1.deriv]
  have h4 : ArgOf 0 (l:ℂ) := by simpa [cis] using N6_3Arg.argOf_mul hl 0
  simpa using N4_5X.argOf_mul (h.2 _ (hm hz)) h4

namespace Pair

variable (P : Pair k r s φ θ φ' θ' w w' a a' f f' V τ τ' x x')
include P

/-- **The restarted fields differ by the scaling.** -/
theorem active {l : ℝ} (hl : 0 < l) (h : ∀ ζ ∈ Hbar, zipMap a' τ' (l*ζ) = P.jp P.two.S ζ) :
    a.active k (targetField k (-r) f) τ =
      coordField hWin (fun z => (l:ℂ)*z) (fun _ => 0) (chi k) (a'.active k (targetField k (-s) f') τ') := by
  have T := P.two
  have hH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hP := P.land.lmap.plate
  have hP' := P.land'.lmap.plate
  have hsm : MapsTo (fun z : ℂ => (l:ℂ)*z) QuantumZipper.H QuantumZipper.H := fun z hz => by
    show 0 < ((l:ℂ)*z).im
    rw [im_ofReal_mul]; exact mul_pos hl hz
  have hlC : (l:ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  set m : ℂ → ℂ := fun ζ => bk T.S (tm r (zipMap a τ ζ)) with hmdef
  have hmv : ∀ ζ ∈ Hbar, m ζ ∈ ball (0:ℂ) 1 ∧ 0 ≤ (m ζ).im ∧ φ (m ζ) = tm r (zipMap a τ ζ) ∧ φ' (m ζ) = tm s (zipMap a' τ' (l*ζ)) := by
    intro ζ hζ
    obtain ⟨v, hv, h0, h1, h2⟩ := P.val hζ
    have e : m ζ = v := by rw [hmdef]; show bk T.S (tm r (zipMap a τ ζ)) = v; rw [← h1, bk_app _ hv]
    rw [e]
    exact ⟨hv, h0, h1, by rw [h ζ hζ, P.jp_eq hv h1, tm_ti T.spos h2]⟩
  have hmc : ContinuousOn m Hbar := by
    intro ζ hζ
    obtain ⟨v, hv, h0, h1, h2⟩ := P.val hζ
    have c1 : ContinuousWithinAt (fun ζ => tm r (zipMap a τ ζ)) Hbar ζ :=
      (tm_diff (P.land.ne hζ)).continuousAt.comp_continuousWithinAt (hP.cont ζ hζ)
    exact ContinuousAt.comp_continuousWithinAt (f := fun ζ => tm r (zipMap a τ ζ))
      ((bk_diff T.S).differentiableAt ((img_open T.S).mem_nhds ⟨v, hv, h1⟩)).continuousAt c1
  have hmd : DifferentiableOn ℂ m QuantumZipper.H := by
    intro ζ hζ
    obtain ⟨v, hv, h0, h1, h2⟩ := P.val (H_Hbar hζ)
    have c1 : DifferentiableWithinAt ℂ (fun ζ => tm r (zipMap a τ ζ)) QuantumZipper.H ζ :=
      (tm_diff (P.land.ne (H_Hbar hζ))).differentiableAt.comp_differentiableWithinAt ζ (hP.hol ζ hζ)
    exact DifferentiableAt.comp_differentiableWithinAt (f := fun ζ => tm r (zipMap a τ ζ)) ζ
      ((bk_diff T.S).differentiableAt ((img_open T.S).mem_nhds ⟨v, hv, h1⟩)) c1
  have hmi : InjOn m QuantumZipper.H := by
    intro ζ hζ ξ hξ he
    have h1 := (hmv ζ (H_Hbar hζ)).2.2.1
    rw [he, (hmv ξ (H_Hbar hξ)).2.2.1] at h1
    exact (hP.inj hξ hζ (tm_inj T.rpos (P.land.ne (H_Hbar hξ)) (P.land.ne (H_Hbar hζ)) h1)).symm
  have hreal : ∀ {v : ℂ}, v ∈ ball (0:ℂ) 1 → v.im = 0 → v.re ∈ Ioo (-1:ℝ) 1 ∧ v = ((v.re:ℝ):ℂ) := fun hv h0 =>
    ⟨abs_lt.1 ((abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hv)), Complex.ext rfl (by simp [h0])⟩
  have hmm : MapsTo m QuantumZipper.H (halfDisk 1) := by
    intro ζ hζ
    obtain ⟨h1, h2, h3, -⟩ := hmv ζ (H_Hbar hζ)
    refine ⟨lt_of_le_of_ne h2 fun h4 => ?_, h1⟩
    have h5 : 0 < (φ (m ζ)).im := by rw [h3]; exact tm_H T.rpos (hP.up hζ)
    obtain ⟨h6, h7⟩ := hreal h1 h4.symm
    rw [h7, T.S.real h6] at h5
    simp at h5
  have key := field_move (V := hWin) (k := k) (m := m) (M := zipMap a τ) (b := zipArg a τ) (M' := fun ζ => zipMap a' τ' (l*ζ))
    (b' := fun ζ => zipArg a' τ' (l*ζ)) T.rpos T.spos (convex_halfSpace_im_gt 0).isPreconnected T.S T.S' T.fld
    hmd hmi hmm hP.hol hP.inj hP.up hP.lift (hP'.hol.comp (by fun_prop) hsm)
    (fun z hz y hy he => mul_left_cancel₀ hlC (hP'.inj (hsm hz) (hsm hy) he)) (fun z hz => hP'.up (hsm hz))
    (lift_scale hl hP'.hol hP'.lift) (fun u hu => (hmv u (H_Hbar hu)).2.2.1.symm) (fun u hu => (hmv u (H_Hbar hu)).2.2.2.symm) ?_
  · rw [active_eq P.land.reg (P.land.all τ), ] at key
    rw [key, ← active_eq P.land'.reg (P.land'.all τ')]
    refine (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hWin) (chi k) hP'.hol hP'.inj hP'.up hP'.lift.1
      (by fun_prop) (fun z _ y _ he => mul_left_cancel₀ hlC he) hsm continuousOn_const (fun z _ => rfl) (fun z _ => ?_) _).symm
    simp
  · obtain ⟨R, hR0, hR⟩ := P.land.far_neg
    obtain ⟨R', hR0', hR'⟩ := P.land'.far_neg
    obtain ⟨t, ht1, ht2⟩ : ∃ t, R < t ∧ R' < l*t := by
      refine ⟨max R (R'/l) + 1, by linarith [le_max_left R (R'/l)], ?_⟩
      have := le_max_right R (R'/l)
      rw [div_le_iff₀ hl] at this
      nlinarith
    obtain ⟨⟨y, hy, h1⟩, h2⟩ := hR t ht1
    obtain ⟨⟨y', hy', h1'⟩, h2'⟩ := hR' (l*t) ht2
    have el : (l:ℂ)*((-t:ℝ):ℂ) = ((-(l*t):ℝ):ℂ) := by push_cast; ring
    have hbar := real_bar (-t)
    obtain ⟨q1, q2, q3, -⟩ := hmv _ hbar
    have hmr : (m ((-t:ℝ):ℂ)).im = 0 := im_zero_of (of_sym T.S) q1 (by rw [q3, h1, tm_real]; exact ofReal_im _)
    obtain ⟨g1, g2⟩ := hreal q1 hmr
    have hsc : Tendsto (fun z : ℂ => (l:ℂ)*z) (𝓝[QuantumZipper.H] ((-t:ℝ):ℂ)) (𝓝[QuantumZipper.H] ((-(l*t):ℝ):ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hsm hz⟩
      rw [← el]
      exact ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    have cM : ∀ {b : Stage} {σ : ℝ≥0} {v : Word} {X q : ℝ} (L : Land q v b σ X) {p z : ℝ}, zipMap b σ (p:ℂ) = z →
        Tendsto (zipMap b σ) (𝓝[QuantumZipper.H] (p:ℂ)) (𝓝[QuantumZipper.H] (z:ℂ)) := by
      intro b σ v X q L p z e
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using L.lmap.plate.up hz⟩
      rw [← e]
      exact (L.lmap.plate.cont _ (real_bar p)).tendsto.mono_left (nhdsWithin_mono _ H_Hbar)
    have small : ∀ {g : ℂ → ℝ} {F : Filter ℂ}, Tendsto g F (𝓝 0) → ∀ᶠ z in F, |g z| < 1 := fun hg => by
      filter_upwards [hg.eventually (ball_mem_nhds (0:ℝ) one_pos)] with u hu
      simpa [Real.dist_eq] using hu
    have e1 := small ((targ_zero (r := r) (hy.trans T.rpos) T.rpos).comp (cM P.land h1))
    have e2 := small ((targ_zero (r := s) (hy'.trans T.spos) T.spos).comp ((cM P.land' h1').comp hsc))
    have cm : Tendsto m (𝓝[QuantumZipper.H] ((-t:ℝ):ℂ)) (𝓝 (m ((-t:ℝ):ℂ))) :=
      (hmc _ hbar).tendsto.mono_left (nhdsWithin_mono _ H_Hbar)
    have ct : ∀ {L Θ : ℂ → ℂ}, Sym L Θ → Tendsto (fun z => (Θ (m z)).im) (𝓝[QuantumZipper.H] ((-t:ℝ):ℂ)) (𝓝 0) := by
      intro L Θ S
      have h3 := (continuous_im.continuousAt.comp (S.thol.differentiableAt (isOpen_ball.mem_nhds q1)).continuousAt).tendsto.comp cm
      have h4 : (Θ (m ((-t:ℝ):ℂ))).im = 0 := by rw [g2]; exact S.realT g1
      simp only [Function.comp_apply, h4] at h3
      exact h3
    have hne : (𝓝[QuantumZipper.H] ((-t:ℝ):ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [cl_H]; exact hbar)
    obtain ⟨u, ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩, u7⟩⟩ := ((((((eventually_mem_nhdsWithin.and h2).and (hsc.eventually h2')).and e1).and
      e2).and (small (ct T.S))).and (small (ct T.S'))).exists
    exact ⟨u, u1, u2, u3, u4, u5, u6, u7⟩

end Pair

end IGBlueprint.Lib.N63_6Fin
