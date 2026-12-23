import IGBlueprint.Lib.N65_1FinBas
import IGBlueprint.Lib.N65_1FinMrk

/-!
# Node 65.1: charts and windows for the shore line

`sub_sym`: a symmetric chart seen in a smaller half-disk around a real point. `late_zip`, `over_later`: points over later times, seen from the rest of the
line. `hull_in`: the hull of a path in a window lies in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate trace_eta pt_zip)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later)
open IGBlueprint.Lib.N63_6Fin (Sym)
open QuantumZipper (Hbar fwdHull)

/-! ### Smaller half-disks -/

section Sub

variable {L θ : ℂ → ℂ} {c m : ℝ}

theorem sub_maps (hm : 0 < m) (h : |c| + m ≤ 1) : MapsTo (fun z : ℂ => (c:ℂ) + (m:ℂ)*z) (ball 0 1) (ball 0 1) := fun z hz => by
  rw [mem_ball_zero_iff] at hz ⊢
  calc ‖(c:ℂ) + (m:ℂ)*z‖ ≤ ‖(c:ℂ)‖ + ‖(m:ℂ)*z‖ := norm_add_le _ _
    _ = |c| + m*‖z‖ := by rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm]
    _ < |c| + m*1 := by have := mul_lt_mul_of_pos_left hz hm; linarith
    _ ≤ 1 := by linarith

theorem sub_up (hm : 0 < m) {z : ℂ} (hz : 0 < z.im) : 0 < ((c:ℂ) + (m:ℂ)*z).im := by
  rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_pos hm hz

theorem sub_diff : Differentiable ℂ (fun z : ℂ => (c:ℂ) + (m:ℂ)*z) := by fun_prop

theorem sub_inj (hm : 0 < m) : Function.Injective (fun z : ℂ => (c:ℂ) + (m:ℂ)*z) := fun _ _ h =>
  mul_left_cancel₀ (ofReal_ne_zero.2 hm.ne') (add_left_cancel h)

/-- **A chart in a smaller half-disk.** -/
theorem sub_sym (S : Sym L θ) (hm : 0 < m) (h : |c| + m ≤ 1) :
    Sym (fun z => L ((c:ℂ) + (m:ℂ)*z) - L c) (fun z => θ ((c:ℂ) + (m:ℂ)*z) + (Real.log m : ℝ)) where
  hol := (S.hol.comp sub_diff.differentiableOn (sub_maps hm h)).sub_const _
  inj := fun z hz w hw e => sub_inj hm (S.inj (sub_maps hm h hz) (sub_maps hm h hw) (sub_left_injective e))
  zero := by simp
  maps := fun z hz => by
    have h1 := S.maps (x := (c:ℂ) + (m:ℂ)*z) ⟨sub_up hm hz.1, sub_maps hm h hz.2⟩
    have h2 : (L (c:ℂ)).im = 0 := by rw [S.real (abs_lt.1 (by linarith))]; exact ofReal_im _
    show 0 < (L _ - L c).im
    rw [sub_im, h2, sub_zero]; exact h1
  thol := (S.thol.comp sub_diff.differentiableOn (sub_maps hm h)).add_const _
  texp := fun z hz => by
    have h1 := (S.deriv_at (sub_maps hm h hz)).comp z (((hasDerivAt_id z).const_mul (m:ℂ)).const_add (c:ℂ))
    have h2 : HasDerivAt (fun z => L ((c:ℂ) + (m:ℂ)*z) - L c) (exp (θ ((c:ℂ) + (m:ℂ)*z)) * ((m:ℂ)*1)) z := h1.sub_const _
    rw [h2.deriv, mul_one, exp_add, ← ofReal_exp, Real.exp_log hm]
  treal := N62_8Fin.real_jets ((S.thol.comp sub_diff.differentiableOn (sub_maps hm h)).add_const _) fun x hx => by
    have e : (c:ℂ) + (m:ℂ)*(x:ℂ) = ((c + m*x : ℝ):ℂ) := by push_cast; ring
    have h1 : c + m*x ∈ Ioo (-1:ℝ) 1 := by
      have := sub_maps hm h (N63_6Fin.real_ball (abs_lt.1 hx))
      dsimp only at this
      rw [e, mem_ball_zero_iff, norm_real, Real.norm_eq_abs] at this
      exact abs_lt.1 this
    show (θ ((c:ℂ) + (m:ℂ)*(x:ℂ)) + ((Real.log m : ℝ):ℂ)).im = 0
    rw [e, add_im, S.realT h1, ofReal_im, add_zero]

end Sub

/-! ### Later times -/

variable {w v : Word} {a : Stage} {σ : Side} {t₀ t₁ : ℝ≥0}

/-- **Points over later times come from the later line.** -/
theorem late_zip (h : Reg w a) (R : Rst a (later a w t₀) t₀) (hb : Reg v (later a w t₀)) (ht : t₀ < t₁) (hl : (t₁ : ℝ≥0∞) ≤ a.life) {y : ℝ}
    (hy : y ∈ σ.ray) {r : ℝ≥0} (hr : t₀ < r) (hr1 : r ≤ t₁) (he : zipMap a t₁ y = a.η r) : zipMap (later a w t₀) (t₁ - t₀) y = (later a w t₀).η (r - t₀) := by
  have ht0 := R.pos
  have hin : ∀ {s s' : ℝ≥0}, s ≤ t₁ → s' ≤ t₁ → a.η s = a.η s' → s = s' := fun hs hs' e =>
    h.inj ((ENNReal.coe_le_coe.2 hs).trans hl) ((ENNReal.coe_le_coe.2 hs').trans hl) e
  set b := later a w t₀ with hbd
  have hu : 0 < t₁ - t₀ := tsub_pos_of_lt ht
  have hadd : t₀ + (t₁ - t₀) = t₁ := add_tsub_cancel_of_le ht.le
  have hbl : ((t₁ - t₀ : ℝ≥0) : ℝ≥0∞) ≤ b.life := N59_1Fin.later_le R (by rw [hadd]; exact hl)
  have hcomp : zipMap a t₁ y = zipMap a t₀ (zipMap b (t₁ - t₀) y) := by
    have := N59_1Fin.zip_comp h R hb hu hbl _ (N59_1Fin.real_mem y)
    rwa [hadd] at this
  have g := hb.geo hu hbl
  have g' := h.geo ht0 R.lt.le
  have hbtip := fun s => N59_1Fin.later_tip R s
  have hsa : t₀ + (r - t₀) = r := add_tsub_cancel_of_le hr.le
  rcases g.bd σ y hy with h3 | ⟨v₀, hv, h3⟩
  · rw [show realPt y = pt (y:ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem y)] at h3
    obtain ⟨s, hs, h4⟩ := (trace_eta hb hu).1 h3
    have h5 : r = t₀ + s := by
      refine hin hr1 (by rw [← hadd]; exact add_le_add_right hs.2 _) ?_
      rw [← he, hcomp, ← h4, hbtip]
    rw [h5, add_tsub_cancel_left]; exact h4.symm
  · rw [show realPt y = pt (y:ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem y)] at h3
    have h4 : zipMap b (t₁ - t₀) y = v₀ := OnePoint.coe_injective h3
    have e1 : zipMap a t₀ v₀ = a.η r := by rw [← h4, ← hcomp, he]
    have ho1 : a.η r ∉ a.η '' Icc 0 t₀ := by
      rintro ⟨s', hs', e⟩
      exact absurd (hin (hs'.2.trans ht.le) hr1 e ▸ hs'.2) (not_le.2 hr)
    obtain ⟨y', hy', h5⟩ : ∃ y' ∈ σ.ray, a.η r = (y' : ℝ) := by
      rcases g'.bd σ v₀ hv with h5 | ⟨z, hz, h5⟩
      · rw [show realPt v₀ = pt (v₀:ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem v₀), e1] at h5
        exact absurd ((trace_eta h ht0).1 h5) ho1
      · rw [show realPt v₀ = pt (v₀:ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem v₀), e1] at h5
        exact ⟨z, hz, OnePoint.coe_injective h5⟩
    obtain ⟨v₁, hv1, h6⟩ := tip_real (v := v) h R hb (tsub_pos_of_lt hr) (by rw [hsa]; exact (ENNReal.coe_le_coe.2 hr1).trans hl) hy' (by rw [hsa]; exact h5)
    rw [h4, h6]
    congr 1
    have hfin' : (a.segment t₀).finish ∈ (a.segment t₀).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have e2 : zipMap a t₀ v₁ = a.η r := by rw [← h6, hbtip, hsa]
    refine real_unique g' hfin' ?_ ?_
    · rw [show realPt v₀ = pt (v₀:ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem v₀), e1,
        show realPt v₁ = pt (v₁ : ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem _), e2]
    · rw [show realPt v₀ = pt (v₀:ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem v₀), e1]
      exact fun h5 => ho1 ((trace_eta h ht0).1 h5)

/-- **The interval over the trace, seen from a later time.** Near `p₀` the points lie over times after any given time before `T`. -/
theorem over_later (h : Reg w a) {T : ℝ≥0} (hT : T < t₁) (hl : (t₁ : ℝ≥0∞) ≤ a.life) {p₀ r : ℝ} (hr : 0 < r) (hσ : p₀ ∈ σ.ray)
    (hO : Over a t₁ (Ioo (p₀-r) (p₀+r))) (he₀ : zipMap a t₁ p₀ = a.η T) {t₂ : ℝ≥0} (ht2 : t₂ < T) :
    ∃ r' > 0, ∀ x : ℝ, |x - p₀| < r' → x ∈ σ.ray ∧ ∃ s, t₂ < s ∧ s ≤ t₁ ∧ zipMap a t₁ x = a.η s := by
  have ht0 : 0 < t₁ := pos_of_gt hT
  obtain ⟨τ, hτ, hτc, -⟩ := over_time h ht0 hl hO
  have hp₀ : p₀ ∈ Ioo (p₀-r) (p₀+r) := by constructor <;> linarith
  have eT : τ p₀ = T := h.inj ((ENNReal.coe_le_coe.2 (hτ _ hp₀).1).trans hl) ((ENNReal.coe_le_coe.2 hT.le).trans hl) ((hτ _ hp₀).2.symm.trans he₀)
  have h1 : ∀ᶠ x in 𝓝 p₀, x ∈ Ioo (p₀-r) (p₀+r) ∧ t₂ < τ x ∧ 0 < σ.sign * x :=
    Filter.Eventually.and (show ∀ᶠ x in 𝓝 p₀, x ∈ Ioo (p₀-r) (p₀+r) from isOpen_Ioo.mem_nhds hp₀)
      (Filter.Eventually.and ((hτc.continuousAt (isOpen_Ioo.mem_nhds hp₀)).eventually (lt_mem_nhds (by rw [eT]; exact ht2)))
        ((continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hσ)))
  obtain ⟨r', hr', h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨r', hr', fun x hx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h2 (by rw [Real.dist_eq]; exact hx)
  exact ⟨a3, τ x, a2, (hτ x a1).1, (hτ x a1).2⟩

/-! ### Hulls -/

/-- **The hull of a path in a window lies in the window.** -/
theorem hull_in (h : Reg w a) {t : ℝ≥0} (hl : (t : ℝ≥0∞) < a.life) {A β : ℝ} (hA : 0 < A) (hβ : |β| < 2) {n : ℕ} (hin : a.η '' Icc 0 t ⊆ Vb A β n) :
    fwdHull a.toDrive.realDriver t ⊆ Vb A β n := by
  rw [hull_eq h hl]
  intro z hz
  obtain ⟨hzH, hz⟩ := hz
  by_contra hn
  have hcl : closure (a.η '' Icc 0 t) = a.η '' Icc 0 t := (isCompact_Icc.image h.cont).isClosed.closure_eq
  rw [hcl] at hz
  rcases hz with hz | hz
  · exact hn (hin hz)
  · have h1 : QuantumZipper.H \ Vb A β n ⊆ connectedComponentIn (QuantumZipper.H \ a.η '' Icc 0 t) z :=
      (Vb_rest hA hβ n).subset_connectedComponentIn ⟨hzH, hn⟩ fun y hy => ⟨hy.1, fun hy' => hy.2 (hin hy')⟩
    have h2 : Bornology.IsBounded (QuantumZipper.H \ Vb A β n) := hz.subset h1
    have h3 : Bornology.IsBounded (Vb A β n) := (Vb_closure hA hβ n).1.isBounded.subset subset_closure
    obtain ⟨M, hM⟩ := (h2.union h3).exists_norm_le
    have h4 : ((|M| + 1 : ℝ) : ℂ) * I ∈ QuantumZipper.H := by
      show 0 < (((|M| + 1 : ℝ) : ℂ) * I).im
      rw [im_ofReal_mul, I_im, mul_one]; positivity
    have h5 := hM _ (by by_cases h6 : ((|M| + 1 : ℝ) : ℂ) * I ∈ Vb A β n; exacts [.inr h6, .inl ⟨h4, h6⟩])
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h5
    linarith [le_abs_self M]

end IGBlueprint.Lib.N65_1Fin
