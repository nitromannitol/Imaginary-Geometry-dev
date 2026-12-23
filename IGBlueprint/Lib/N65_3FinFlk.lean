import IGBlueprint.Lib.N65_3FinCnr
import IGBlueprint.Lib.N62_8FinDetDsc
import IGBlueprint.Lib.N27_1FinRdB

/-!
# Node 65.3: a flank with a constant boundary value

`flank`: a passage `P` runs along a real interval of a half disc chart `Ψ`, from the point `0` on or up to it. If the field in the chart has the
constant boundary value `v` there, then the secants of `P` from the end `0` are the lift of the chart plus `turn k σ v P.offset`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin

/-- The constant between the secants of a passage and the lift of the chart, on its side `σ`, for the boundary value `v`. -/
def turn (k : ℝ) (σ : Side) (v o : ℝ) : ℝ := (v - σ.sign * lam k - o) / chi k + σ.select 0 π

/-- A half disc chart with its lifts. -/
structure Cht (U : Window) (r : ℝ) (Ψ : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (α : ℂ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn Ψ (base r)
  inj : InjOn Ψ (base r)
  diff : DifferentiableOn ℂ Ψ (halfDisk r)
  pair : PairLift (base r) Ψ L
  diag : ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))
  maps : MapsTo Ψ (halfDisk r) (points U)

/-- The half-open interval on the side `ς`. -/
def seg (ς : Side) (r : ℝ) : Set ℝ := {y | ς.sign * y ∈ Ico 0 r}

variable {k r v : ℝ} {U : Window} {h : Fld U} {Ψ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {P : Passage} {σ ς : Side} {ω : ℝ → ℝ} {S : Set ℝ}

theorem seg_base {y : ℝ} (hy : y ∈ seg ς r) : (y : ℂ) ∈ base r := by
  have h : ς.sign * y ∈ Ico 0 r := hy
  cases ς <;> simp only [Side.sign] at h <;> exact real_mem_base ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

theorem seg_conn : IsPreconnected (seg ς r) := by
  refine OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ?_⟩
  have h1 : ς.sign * x ∈ Ico 0 r := hx
  have h2 : ς.sign * y ∈ Ico 0 r := hy
  show ς.sign * z ∈ Ico 0 r
  cases ς <;> simp only [Side.sign] at h1 h2 ⊢ <;> constructor <;> linarith [hz.1, hz.2, h1.1, h1.2, h2.1, h2.2]

theorem half_shift {y s : ℝ} (hs : |y| + s ≤ r) : (∀ z ∈ base s, (y : ℂ) + z ∈ base r) ∧ ∀ z ∈ halfDisk s, (y : ℂ) + z ∈ halfDisk r := by
  have key : ∀ z : ℂ, ‖z‖ < s → ‖(y : ℂ) + z‖ < r := fun z hz => by
    have := norm_add_le (y : ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith
  refine ⟨fun z hz => ⟨by simpa using hz.1, key z hz.2⟩, fun z hz => ⟨?_, ?_⟩⟩
  · show 0 < ((y : ℂ) + z).im
    have : 0 < z.im := hz.1
    simpa using this
  · rw [mem_ball_zero_iff]; exact key z (mem_ball_zero_iff.1 hz.2)

/-- The chart of the passage at an inner point. -/
theorem side_at (hT : Cht U r Ψ L α) (hω : ContinuousOn ω (seg ς r)) (hm : StrictMonoOn (fun y => σ.opp.sign * ω y) (seg ς r))
    (hP : ∀ y ∈ seg ς r, ω y ∈ P.I ∧ Ψ (y : ℝ) = P.pos (ω y)) {y s : ℝ} (hs0 : 0 < s) (hs : |y| + s ≤ r)
    (hsJ : Ioo (y - s) (y + s) ⊆ seg ς r) :
    SideChart P σ (ω y) s (fun z => Ψ (y + z)) (fun z w => L (y + z) (y + w)) (fun z => α (y + z)) fun x => ω (y + x) := by
  obtain ⟨s1, s2⟩ := half_shift hs
  have hx : ∀ x ∈ Ioo (-s) s, y + x ∈ seg ς r := fun x hx => hsJ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨hs0, hT.cont.comp (by fun_prop) s1, fun z hz w hw e => add_left_cancel (hT.inj (s1 z hz) (s1 w hw) e),
    hT.diff.comp (by fun_prop) s2, ⟨?_, fun z hz w hw hzw => ?_⟩, fun z hz => ?_, by simp, hω.comp (by fun_prop) hx,
    fun a ha b hb hab => hm (hx a ha) (hx b hb) (by linarith), fun x hx' => ?_⟩
  · exact hT.pair.1.comp (f := fun p : ℂ × ℂ => ((y : ℂ) + p.1, (y : ℂ) + p.2)) (by fun_prop) fun p hp =>
      ⟨s1 _ hp.1, s1 _ hp.2.1, fun e => hp.2.2 (add_left_cancel e)⟩
  · have h1 := hT.pair.2 _ (s1 z hz) _ (s1 w hw) fun e => hzw (add_left_cancel e)
    refine ⟨?_, h1.2⟩
    have := h1.1
    rwa [add_sub_add_left_eq_sub] at this
  · refine (hT.diag _ (s2 z hz)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun w : ℂ => (y : ℂ) + w).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw e using hw (add_left_cancel e)
  · have := hP _ (hx x hx')
    refine ⟨this.1, ?_⟩
    rw [← this.2]; push_cast; rfl

/-- **The secants near an inner point.** -/
theorem flank_near (hk : flowing k) (hT : Cht U r Ψ L α) (hω : ContinuousOn ω (seg ς r))
    (hm : StrictMonoOn (fun y => σ.opp.sign * ω y) (seg ς r)) (hP : ∀ y ∈ seg ς r, ω y ∈ P.I ∧ Ψ (y : ℝ) = P.pos (ω y))
    {y : ℝ} (hy : ς.sign * y ∈ Ioo 0 r) (hB : Banked k h P (ω y))
    (hv : ∀ s > 0, Ioo (y - s) (y + s) ⊆ {x | ς.sign * x ∈ Ioo 0 r} →
      boundaryValue (coordField (hCap s) (fun z => Ψ (y + z)) (fun z => α (y + z)) (chi k) h) (Ioo (-s) s) v) :
    ∃ s > 0, Ioo (y - s) (y + s) ⊆ {x | ς.sign * x ∈ Ioo 0 r} ∧ ∀ x ∈ Ioo (y - s) (y + s), x ≠ y →
      P.arg (min (ω x) (ω y)) (max (ω x) (ω y)) = L (x : ℝ) (y : ℝ) + turn k σ v P.offset := by
  have hχ := chi_pos hk
  have hya : |y| = ς.sign * y := by
    cases ς <;> simp only [Side.sign] at hy ⊢
    · rw [abs_of_neg (by linarith [hy.1])]; ring
    · rw [abs_of_pos (by linarith [hy.1])]; ring
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s > 0, |y| + s ≤ r ∧ Ioo (y - s) (y + s) ⊆ {x | ς.sign * x ∈ Ioo 0 r} := by
    refine ⟨min |y| (r - |y|), lt_min (hya ▸ hy.1) (by linarith [hya ▸ hy.2]), by linarith [min_le_right |y| (r - |y|)], fun x hx => ?_⟩
    have a1 := min_le_left |y| (r - |y|)
    have a2 := min_le_right |y| (r - |y|)
    rw [hya] at a1 a2 hx
    show ς.sign * x ∈ Ioo 0 r
    cases ς <;> simp only [Side.sign] at a1 a2 hx hy ⊢ <;> constructor <;> linarith [hx.1, hx.2]
  have hJ : Ioo (y - s) (y + s) ⊆ seg ς r := fun x hx => ⟨(hs2 hx).1.le, (hs2 hx).2⟩
  obtain ⟨s', hs', h1⟩ := hB σ s _ _ _ _ (side_at hT hω hm hP hs hs1 hJ) fun z hz => hT.maps ((half_shift hs1).2 z hz)
  have hsub : Ioo (y - s') (y + s') ⊆ Ioo (y - s) (y + s) := Ioo_subset_Ioo (by linarith [hs'.2]) (by linarith [hs'.2])
  refine ⟨s', hs'.1, hsub.trans hs2, fun x hx hxy => ?_⟩
  have hx' : x - y ∈ Ioo (-s') s' := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : (0 : ℝ) ∈ Ioo (-s') s' := ⟨by linarith [hs'.1], hs'.1⟩
  have h2 := hv s' hs'.1 (hsub.trans hs2)
  have e1 : ((y : ℂ) + ((x - y : ℝ) : ℂ)) = (x : ℂ) := by push_cast; ring
  have e2 : y + (x - y) = x := by ring
  have hne : (x : ℂ) ≠ (y : ℂ) := fun e => hxy (by exact_mod_cast e)
  have hsym := (hT.pair.2 _ (seg_base (hJ (hsub hx))) _ (seg_base (hJ (hsub ⟨by linarith [hs'.1], by linarith [hs'.1]⟩))) hne).2
  have key : ∀ q, boundaryValue (coordField (hCap s') (fun z => Ψ (y + z)) (fun z => α (y + z)) (chi k) h) (Ioo (-s') s') q → q = v := fun q hq =>
    N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨0, h0⟩ hq h2
  unfold turn
  rcases lt_or_gt_of_ne hxy with hl | hl
  · have h3 := key _ (h1 (x - y) hx' 0 h0 (by linarith))
    unfold bankHeight at h3
    dsimp only at h3
    rw [e1, e2, Complex.ofReal_zero, add_zero, add_zero] at h3
    field_simp; linarith
  · have h3 := key _ (h1 0 h0 (x - y) hx' (by linarith))
    unfold bankHeight at h3
    dsimp only at h3
    rw [e1, e2, Complex.ofReal_zero, add_zero, add_zero, min_comm, max_comm, ← hsym] at h3
    field_simp; linarith

/-- **The secants from the end `0`.** -/
theorem flank_end (hk : flowing k) (hT : Cht U r Ψ L α) (hω : ContinuousOn ω (seg ς r))
    (hm : StrictMonoOn (fun y => σ.opp.sign * ω y) (seg ς r)) (hP : ∀ y ∈ seg ς r, ω y ∈ P.I ∧ Ψ (y : ℝ) = P.pos (ω y))
    (hS : liftedSecants S P.pos P.arg) (hωS : MapsTo ω (seg ς r) S) (hB : ∀ y, ς.sign * y ∈ Ioo 0 r → Banked k h P (ω y))
    (hv : ∀ y, ς.sign * y ∈ Ioo 0 r → ∀ s > 0, Ioo (y - s) (y + s) ⊆ {x | ς.sign * x ∈ Ioo 0 r} →
      boundaryValue (coordField (hCap s) (fun z => Ψ (y + z)) (fun z => α (y + z)) (chi k) h) (Ioo (-s) s) v)
    {y : ℝ} (hy : ς.sign * y ∈ Ioo 0 r) : P.arg (min (ω 0) (ω y)) (max (ω 0) (ω y)) = L 0 (y : ℝ) + turn k σ v P.offset := by
  obtain ⟨s, hs, h1, h2⟩ := flank_near hk hT hω hm hP hy (hB y hy) (hv y hy)
  have hsq : ς.sign * ς.sign = 1 := by cases ς <;> norm_num [Side.sign]
  have hsy : ∀ x, ς.sign * (ς.sign * x) = x := fun x => by rw [← mul_assoc, hsq, one_mul]
  set t := ς.sign * y with ht
  have hyJ : y ∈ seg ς r := ⟨hy.1.le, hy.2⟩
  -- the points between `0` and `y`
  let w : ℝ → ℝ := fun x => ς.sign * x
  have hw : ∀ x ∈ Ico 0 t, w x ∈ seg ς r ∧ w x ≠ y := fun x hx => by
    have : ς.sign * w x = x := hsy x
    refine ⟨show ς.sign * w x ∈ Ico 0 r from by rw [this]; exact ⟨hx.1, hx.2.trans hy.2⟩, fun e => hx.2.ne ?_⟩
    rw [← this, e]
  have hne : ∀ x ∈ Ico 0 t, ω (w x) ≠ ω y := fun x hx e => (hw x hx).2 (by
    refine hm.injOn (hw x hx).1 hyJ ?_
    show σ.opp.sign * ω (w x) = σ.opp.sign * ω y
    rw [e])
  let D : ℝ → ℝ := fun x => P.arg (min (ω (w x)) (ω y)) (max (ω (w x)) (ω y)) - L (w x : ℝ) (y : ℝ)
  have hwc : ContinuousOn (fun x => ω (w x)) (Ico 0 t) := hω.comp (by fun_prop) fun x hx => (hw x hx).1
  have hpr : ∀ x ∈ Ico 0 t, (min (ω (w x)) (ω y), max (ω (w x)) (ω y)) ∈ secantDomain S := fun x hx => by
    have a1 := hωS (hw x hx).1
    have a2 := hωS hyJ
    refine ⟨?_, ?_, min_lt_max.2 (hne x hx)⟩
    · rcases min_choice (ω (w x)) (ω y) with e | e <;> simp only [e] <;> assumption
    · rcases max_choice (ω (w x)) (ω y) with e | e <;> simp only [e] <;> assumption
  have hDc : ContinuousOn D (Ico 0 t) := by
    refine ContinuousOn.sub (hS.1.comp (f := fun x => (min (ω (w x)) (ω y), max (ω (w x)) (ω y)))
      ((ContinuousOn.inf hwc continuousOn_const).prodMk (ContinuousOn.sup hwc continuousOn_const)) hpr) ?_
    exact hT.pair.1.comp (f := fun x : ℝ => (((w x : ℝ) : ℂ), (y : ℂ))) (by fun_prop) fun x hx =>
      ⟨seg_base (hw x hx).1, seg_base hyJ, fun e => (hw x hx).2 (Complex.ofReal_injective e)⟩
  -- the difference of the arguments is the argument of a real number of constant sign
  let e : ℝ := σ.opp.sign * ς.sign
  have hord : ∀ x ∈ Ico 0 t, 0 < σ.opp.sign * ς.sign * (ω y - ω (w x)) := fun x hx => by
    have hx1 : ς.sign * w x = x := hsy x
    have hx2 := hx.2
    have hx3 := (hw x hx).1
    have el : Side.left.sign = -1 := rfl
    have er : Side.right.sign = 1 := rfl
    cases hς : ς <;> rw [hς] at hx1 ht hx3 <;> simp only [el, er] at hx1 ht ⊢
    · have h9 : σ.opp.sign * ω y < σ.opp.sign * ω (w x) := hm hyJ (by rw [hς]; exact hx3) (show y < w x by rw [ht] at hx2; linarith)
      rw [show σ.opp.sign * -1 * (ω y - ω (w x)) = σ.opp.sign * ω (w x) - σ.opp.sign * ω y by ring]; exact sub_pos.2 h9
    · have h9 : σ.opp.sign * ω (w x) < σ.opp.sign * ω y := hm (by rw [hς]; exact hx3) hyJ (show w x < y by rw [ht] at hx2; linarith)
      rw [show σ.opp.sign * 1 * (ω y - ω (w x)) = σ.opp.sign * ω y - σ.opp.sign * ω (w x) by ring]; exact sub_pos.2 h9
  have hDa : ∀ x ∈ Ico 0 t, ArgOf (D x) (((e * (y - w x) : ℝ)) : ℂ) := fun x hx => by
    have a1 := hS.2 _ (hpr x hx)
    have a2 := (hT.pair.2 _ (seg_base (hw x hx).1) _ (seg_base hyJ) fun e => (hw x hx).2 (by exact_mod_cast e)).1
    have hP1 := (hP _ (hw x hx).1).2
    have hP2 := (hP _ hyJ).2
    have hd : ((y : ℂ) - (w x : ℝ)) ≠ 0 := sub_ne_zero.2 fun e => (hw x hx).2 (by exact_mod_cast e.symm)
    have hΨ : Ψ (y : ℝ) - Ψ (w x : ℝ) ≠ 0 := fun e => a2.1 (by rw [e, zero_div])
    have a3 := N27_1Fin.argOf_div' a1 a2
    have hq := hord x hx
    have : (P.pos (max (ω (w x)) (ω y)) - P.pos (min (ω (w x)) (ω y))) / ((Ψ (y : ℝ) - Ψ (w x : ℝ)) / ((y : ℂ) - (w x : ℝ))) =
        ((e * (y - w x) : ℝ) : ℂ) := by
      rcases lt_or_gt_of_ne (hne x hx) with hl | hl
      · have he : e = 1 := by
          simp only [e]
          cases σ <;> cases ς <;> simp only [Side.opp, Side.sign] at hq ⊢ <;> first | (norm_num; done) | (exfalso; linarith)
        rw [min_eq_left hl.le, max_eq_right hl.le, ← hP1, ← hP2, he]
        push_cast; field_simp
      · have he : e = -1 := by
          simp only [e]
          cases σ <;> cases ς <;> simp only [Side.opp, Side.sign] at hq ⊢ <;> first | (norm_num; done) | (exfalso; linarith)
        rw [min_eq_right hl.le, max_eq_left hl.le, ← hP1, ← hP2, he]
        push_cast; field_simp; ring
    dsimp only at a3
    rwa [this] at a3
  obtain ⟨x₁, hx₁, hx₁'⟩ : ∃ x₁ ∈ Ico 0 t, w x₁ ∈ Ioo (y - s) (y + s) := by
    refine ⟨max 0 (t - s / 2), ⟨le_max_left _ _, max_lt hy.1 (by linarith)⟩, ?_⟩
    have a1 := le_max_right 0 (t - s / 2)
    have a2 : max 0 (t - s / 2) < t := max_lt hy.1 (by linarith)
    have a3 : ς.sign * t = y := hsy y
    simp only [w]
    generalize max 0 (t - s / 2) = m at a1 a2
    cases ς <;> simp only [Side.sign] at a3 ⊢ <;> constructor <;> linarith
  have h0t : (0 : ℝ) ∈ Ico 0 t := ⟨le_rfl, hy.1⟩
  have hc := N27_4Fin.half_const (e := .right) isPreconnected_Ico hDc hDa (fun x _ => by simp) h0t hx₁
  have harg : ∀ x ∈ Ico 0 t, (((e * (y - w x) : ℝ)) : ℂ).arg = (((e * (y - w 0) : ℝ)) : ℂ).arg := fun x hx => by
    have a1 : ∀ x ∈ Ico 0 t, 0 < ς.sign * (y - w x) := fun x hx => by
      have : ς.sign * (y - w x) = t - x := by rw [mul_sub, hsy]
      rw [this]; linarith [hx.2]
    have b1 := a1 x hx
    have b2 := a1 0 h0t
    generalize y - w x = p at b1
    generalize y - w 0 = p' at b2
    have hee : e = ς.sign ∨ e = -ς.sign := by simp only [e]; cases σ <;> simp [Side.opp, Side.sign]
    rcases hee with h | h <;> rw [h]
    · rw [Complex.arg_ofReal_of_nonneg b1.le, Complex.arg_ofReal_of_nonneg b2.le]
    · rw [Complex.arg_ofReal_of_neg (by linarith), Complex.arg_ofReal_of_neg (by linarith)]
  have hD : D 0 = D x₁ := by
    have : (((e * (y - w 0) : ℝ)) : ℂ).arg = (((e * (y - w x₁) : ℝ)) : ℂ).arg := (harg x₁ hx₁).symm
    have h3 : D 0 - (((e * (y - w 0) : ℝ)) : ℂ).arg = D x₁ - (((e * (y - w x₁) : ℝ)) : ℂ).arg := hc
    linarith
  have h4 := h2 _ hx₁' (hw x₁ hx₁).2
  have h5 : w 0 = 0 := mul_zero _
  simp only [D, h5, Complex.ofReal_zero] at hD
  linarith

end IGBlueprint.Lib.N65_3Fin
