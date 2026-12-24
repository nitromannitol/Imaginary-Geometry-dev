import IGBlueprint.Lib.N78_MzoLif
import IGBlueprint.Lib.N78_MvrSec

/-!
# Node 78.1, `PoleFarStep`: a run seen from a wall

A chart `f` has a wall around `w₀` with the argument `2 π m`, and at `x₁` a point `f x₁` inside the half-plane. `sec_wall`: the argument of the secants
from `x₁` to the points near `w₀`. `wall_view`: let a path `p` go from `f x₁` inside the half-plane, off the image of `f`, to a point `p q` far away. The
argument of `p t - f u` which starts as the argument of the secants of the chart ends as the principal one plus `m` turns (`m - 1` if `x₁ < w₀`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N78_Mvr IGBlueprint.Lib.N62_2Fin
local notation "QH" => QuantumZipper.H

/-- An arc in the half-plane from the real point `w` to the real point `x`. -/
def arcPt (w x τ : ℝ) : ℂ := ((w + τ * (x - w) : ℝ) : ℂ) + ((τ * (1 - τ) : ℝ) : ℂ) * I

theorem arcPt_im (w x τ : ℝ) : (arcPt w x τ).im = τ * (1 - τ) := by simp [arcPt]
theorem arcPt_zero (w x : ℝ) : arcPt w x 0 = w := by simp [arcPt]
theorem arcPt_one (w x : ℝ) : arcPt w x 1 = x := by simp [arcPt]
theorem arcPt_cont (w x : ℝ) : Continuous (arcPt w x) := by unfold arcPt; fun_prop
theorem arcPt_mem (w x : ℝ) {τ : ℝ} (h : τ ∈ Ioo (0:ℝ) 1) : arcPt w x τ ∈ QH := by
  show 0 < (arcPt w x τ).im
  rw [arcPt_im]; exact mul_pos h.1 (by linarith [h.2])

variable {z : ℂ} {γ : Ray} {f : ℂ → ℂ} {s t s' t' x₁ w₀ : ℝ} {A : ℂ → ℝ} {Λ : ℂ × ℂ → ℝ} {m : ℤ}

theorem arg_up {w : ℂ} (h : 0 < w.im) : w.arg ∈ Ioo 0 π :=
  ⟨(Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun e => h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2,
    (Complex.arg_le_pi w).lt_of_ne fun e => h.ne' (Complex.arg_eq_pi_iff.1 e).2⟩

theorem insert_sub {x : ℝ} (hx : x ∈ Ioo s t) : insert (x : ℂ) QH ⊆ cl s t := insert_subset (cl_real hx) subset_union_left

/-- The chart along the arc is continuous. -/
theorem arc_cont (h : Cht z γ f s t) (h' : Cht z γ f s' t') (hx : x₁ ∈ Ioo s t) (hw : w₀ ∈ Ioo s' t') :
    ContinuousOn (fun τ => f (arcPt w₀ x₁ τ)) (Icc 0 1) := by
  have hc := arcPt_cont w₀ x₁
  intro τ hτ
  rcases hτ.2.eq_or_lt with h1 | h1
  · subst h1
    have h2 : ContinuousWithinAt f (cl s t) (arcPt w₀ x₁ 1) := by rw [arcPt_one]; exact h.cont _ (cl_real hx)
    have h3 : ContinuousWithinAt (fun τ => f (arcPt w₀ x₁ τ)) (Ioc 0 1) 1 := h2.comp hc.continuousWithinAt fun τ hτ => by
      rcases hτ.2.eq_or_lt with h4 | h4
      · rw [h4, arcPt_one]; exact cl_real hx
      · exact Or.inl (arcPt_mem _ _ ⟨hτ.1, h4⟩)
    exact h3.mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)] with τ a1 a2 using ⟨a2, a1.2⟩)
  · have h2 : ContinuousWithinAt f (cl s' t') (arcPt w₀ x₁ τ) := h'.cont _ (by
      rcases hτ.1.eq_or_lt with h4 | h4
      · rw [← h4, arcPt_zero]; exact cl_real hw
      · exact Or.inl (arcPt_mem _ _ ⟨h4, h1⟩))
    have h3 : ContinuousWithinAt (fun τ => f (arcPt w₀ x₁ τ)) (Ico 0 1) τ := h2.comp hc.continuousWithinAt fun τ hτ => by
      rcases hτ.1.eq_or_lt with h4 | h4
      · rw [← h4, arcPt_zero]; exact cl_real hw
      · exact Or.inl (arcPt_mem _ _ ⟨h4, hτ.2⟩)
    exact h3.mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h1)] with τ a1 a2 using ⟨a1.1, a2⟩)

/-- **The secants from the run to the wall.** -/
theorem sec_wall (h : Cht z γ f s t) (h' : Cht z γ f s' t') (hm : MapsTo f QH QH) (hA : Lift QH f A) (hL : Sec f s t A Λ) (hx : x₁ ∈ Ioo s t)
    (hw : w₀ ∈ Ioo s' t') (hW : ∀ x ∈ Ioo s' t', (f x).im = 0 ∧ Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * m))) (hne : x₁ ≠ w₀)
    (hi : 0 < (f x₁).im) (hf : ∀ u ∈ QH, f u ≠ f x₁) :
    Tendsto (fun u => Λ ((x₁ : ℂ), u)) (𝓝[QH] (w₀ : ℂ)) (𝓝 ((f x₁ - f w₀).arg - ((x₁ : ℂ) - w₀).arg + m * (2 * π))) := by
  have hwi := (hW w₀ hw).1
  have hwx : f w₀ ≠ f x₁ := fun e => by rw [← e, hwi] at hi; exact lt_irrefl _ hi
  have hne' : (w₀ : ℂ) ≠ x₁ := fun e => hne (Complex.ofReal_injective e).symm
  have hwu : ∀ u ∈ QH, f w₀ ≠ f u := fun u hu e => by
    have h1 : 0 < (f u).im := hm hu
    rw [← e, hwi] at h1; exact lt_irrefl _ h1
  have hrQ : ∀ x : ℝ, (x : ℂ) ∉ QH := fun x hx => by have h1 : 0 < (x : ℂ).im := hx; simp at h1
  have hQcl : ∀ x : ℝ, (x : ℂ) ∈ closure QH := fun x => H_mem_closure (by simp)
  set S : Set (ℂ × ℂ) := insert (w₀ : ℂ) QH ×ˢ insert (x₁ : ℂ) QH with hS
  have hcase : ∀ p ∈ S, p ∈ QH ×ˢ QH ∨ (p.1 ≠ p.2 ∧ f p.1 ≠ f p.2) := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only [mem_insert_iff] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact Or.inr ⟨hne', hwx⟩
    · exact Or.inr ⟨fun e => hrQ w₀ (by have e : (w₀ : ℂ) = v := e; rw [e]; exact hv), hwu v hv⟩
    · exact Or.inr ⟨fun e => hrQ x₁ (by have e : u = x₁ := e; rw [← e]; exact hu), hf u hu⟩
    · exact Or.inl ⟨hu, hv⟩
  have c1 : ContinuousOn f (insert (w₀ : ℂ) QH) := h'.cont.mono (insert_sub hw)
  have c2 : ContinuousOn f (insert (x₁ : ℂ) QH) := h.cont.mono (insert_sub hx)
  have hdc : ContinuousOn (fun p : ℂ × ℂ => dslope f p.1 p.2) S := by
    intro p hp
    rcases hcase p hp with hp' | ⟨hp', -⟩
    · exact ((N29_5Fin.continuousOn_dslope H_open h.diff).continuousAt ((H_open.prod H_open).mem_nhds hp')).continuousWithinAt
    · have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => (f q.2 - f q.1) / (q.2 - q.1)) S p := by
        refine ContinuousWithinAt.div ?_ ?_ (sub_ne_zero.2 hp'.symm)
        · exact ((c2 p.2 hp.2).comp continuousWithinAt_snd fun q hq => hq.2).sub ((c1 p.1 hp.1).comp continuousWithinAt_fst fun q hq => hq.1)
        · exact (continuous_snd.sub continuous_fst).continuousWithinAt
      refine h1.congr_of_eventuallyEq ?_ (by rw [dslope_of_ne _ hp'.symm, slope_def_field])
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hp')] with q hq
      rw [dslope_of_ne _ (Ne.symm hq), slope_def_field]
  have hd0 : ∀ p ∈ S, dslope f p.1 p.2 ≠ 0 := by
    intro p hp
    rcases hcase p hp with hp' | ⟨hp', h2⟩
    · exact N29_5Fin.dslope_ne_zero H_open h.diff h.inj hp'.1 hp'.2
    · rw [dslope_of_ne _ hp'.symm, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 (Ne.symm h2)) (sub_ne_zero.2 hp'.symm)
  have hSQ : QH ×ˢ QH ⊆ S := prod_mono (subset_insert _ _) (subset_insert _ _)
  obtain ⟨L, hLc, hLa⟩ := exists_lift (N29_7Fin.convex_H.prod N29_7Fin.convex_H) (H_open.prod H_open) (N29_7Fin.H_nonempty.prod N29_7Fin.H_nonempty)
    hSQ (by rw [closure_prod_eq]; exact prod_mono (insert_subset (hQcl _) subset_closure) (insert_subset (hQcl _) subset_closure)) hdc hd0
  have hpre : IsPreconnected (QH ×ˢ QH) := (N29_7Fin.convex_H.prod N29_7Fin.convex_H).isPreconnected
  obtain ⟨c, hc⟩ := arg_const hpre (hLc.mono hSQ) (hL.cont.mono fun p hp => Or.inl hp) (fun p hp => hLa p (hSQ hp)) fun p hp => hL.arg p (Or.inl hp)
  obtain ⟨Λ₂, hL₂⟩ := exists_sec h' hA
  obtain ⟨c', hc'⟩ := arg_const hpre (hLc.mono hSQ) (hL₂.cont.mono fun p hp => Or.inl hp) (fun p hp => hLa p (hSQ hp)) fun p hp => hL₂.arg p (Or.inl hp)
  have hcc : c = c' := key_int (by
    have hI : (I, I) ∈ QH ×ˢ QH := ⟨by show 0 < I.im; simp, by show 0 < I.im; simp⟩
    have a1 := hc _ hI; have a2 := hc' _ hI
    rw [hL.diag I hI.1] at a1; rw [hL₂.diag I hI.1] at a2; linarith)
  subst hcc
  have nb : ∀ x : ℝ, (𝓝[QH] (x : ℂ)).NeBot := fun x => nhds_H_neBot (by simp)
  have sl1 : ∀ x : ℝ, ∀ v : ℂ, Tendsto (fun u : ℂ => (u, v)) (𝓝[QH] (x : ℂ)) (𝓝 ((x : ℂ), v)) := fun x v =>
    ((by fun_prop : Continuous fun u : ℂ => (u, v)).tendsto _).mono_left nhdsWithin_le_nhds
  have sl2 : ∀ x : ℝ, ∀ v : ℂ, Tendsto (fun u : ℂ => (v, u)) (𝓝[QH] (x : ℂ)) (𝓝 (v, (x : ℂ))) := fun x v =>
    ((by fun_prop : Continuous fun u : ℂ => (v, u)).tendsto _).mono_left nhdsWithin_le_nhds
  -- the wall seen from inside
  have e1 : ∀ v ∈ QH, L ((w₀ : ℂ), v) = (f v - f w₀).arg - (v - w₀).arg + m * (2 * π) + c * (2 * π) := fun v hv => by
    have h1 : Tendsto (fun u => L (u, v)) (𝓝[QH] (w₀ : ℂ)) (𝓝 (L ((w₀ : ℂ), v))) :=
      (hLc _ ⟨mem_insert _ _, mem_insert_of_mem _ hv⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨sl1 _ _, by
        filter_upwards [self_mem_nhdsWithin] with u hu using ⟨mem_insert_of_mem _ hu, mem_insert_of_mem _ hv⟩⟩)
    have hD : ((w₀ : ℂ), v) ∈ Dm f s' t' := Or.inr ⟨cl_real hw, Or.inl hv, hwu v hv⟩
    have h2 : Tendsto (fun u => Λ₂ (u, v)) (𝓝[QH] (w₀ : ℂ)) (𝓝 (Λ₂ ((w₀ : ℂ), v))) :=
      (hL₂.cont _ hD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨sl1 _ _, by
        filter_upwards [self_mem_nhdsWithin] with u hu using Or.inl ⟨hu, hv⟩⟩)
    rw [← wall_int h' hm hL₂ hw (u := w₀) (w := t') (Ioo_subset_Ioo_left hw.1.le) hw.2 (Or.inl rfl) hwi
      (fun x hx => hW x ⟨hw.1.trans hx.1, hx.2⟩) (Or.inl hv) (hm hv)]
    refine tendsto_nhds_unique h1 ((h2.add_const (c * (2 * π))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu using (hc' (u, v) ⟨hu, hv⟩).symm
  -- the point of the run
  have e2 : L ((w₀ : ℂ), (x₁ : ℂ)) = (f x₁ - f w₀).arg - ((x₁ : ℂ) - w₀).arg + m * (2 * π) + c * (2 * π) := by
    have h1 : Tendsto (fun v => L ((w₀ : ℂ), v)) (𝓝[QH] (x₁ : ℂ)) (𝓝 (L ((w₀ : ℂ), (x₁ : ℂ)))) :=
      (hLc _ ⟨mem_insert _ _, mem_insert _ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨sl2 _ _, by
        filter_upwards [self_mem_nhdsWithin] with u hu using ⟨mem_insert _ _, mem_insert_of_mem _ hu⟩⟩)
    have h2 : Tendsto (fun v => (f v - f w₀).arg) (𝓝[QH] (x₁ : ℂ)) (𝓝 (f x₁ - f w₀).arg) :=
      (Complex.continuousAt_arg (Or.inr (by rw [Complex.sub_im, hwi, sub_zero]; exact hi.ne'))).tendsto.comp ((h.lim hx).sub_const _)
    have h3 : Tendsto (fun v : ℂ => (v - w₀).arg) (𝓝[QH] (x₁ : ℂ)) (𝓝 ((x₁ : ℂ) - w₀).arg) := by
      have h4 : Tendsto (fun v : ℂ => v - w₀) (𝓝[QH] (x₁ : ℂ)) (𝓝 ((x₁ : ℂ) - w₀)) :=
        ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      rcases lt_or_gt_of_ne hne with h5 | h5
      · have h6 : ((x₁ : ℂ) - w₀).re < 0 := by simp; linarith
        rw [show ((x₁ : ℂ) - w₀).arg = π by rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_neg (by linarith)]
        refine (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero h6 (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨h4, ?_⟩)
        filter_upwards [self_mem_nhdsWithin] with v hv
        have : 0 < v.im := hv
        show 0 ≤ (v - w₀).im
        simpa using this.le
      · exact (Complex.continuousAt_arg (Or.inl (by simp; linarith))).tendsto.comp h4
    refine tendsto_nhds_unique h1 ((((h2.sub h3).add_const (m * (2 * π))).add_const (c * (2 * π))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv using (e1 v hv).symm
  -- the secants from the point of the run
  have e3 : ∀ u ∈ QH, Λ ((x₁ : ℂ), u) = L (u, (x₁ : ℂ)) - c * (2 * π) := fun u hu => by
    have hD : (u, (x₁ : ℂ)) ∈ Dm f s t := Or.inr ⟨Or.inl hu, cl_real hx, hf u hu⟩
    have h1 : Tendsto (fun v => L (u, v)) (𝓝[QH] (x₁ : ℂ)) (𝓝 (L (u, (x₁ : ℂ)))) :=
      (hLc _ ⟨mem_insert_of_mem _ hu, mem_insert _ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨sl2 _ _, by
        filter_upwards [self_mem_nhdsWithin] with v hv using ⟨mem_insert_of_mem _ hu, mem_insert_of_mem _ hv⟩⟩)
    have h2 : Tendsto (fun v => Λ (u, v)) (𝓝[QH] (x₁ : ℂ)) (𝓝 (Λ (u, (x₁ : ℂ)))) :=
      (hL.cont _ hD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨sl2 _ _, by filter_upwards [self_mem_nhdsWithin] with v hv using Or.inl ⟨hu, hv⟩⟩)
    rw [hL.symm (cl_real hx) (Or.inl hu) (hf u hu).symm]
    refine tendsto_nhds_unique h2 ((h1.sub_const (c * (2 * π))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv
    have : L (u, v) = Λ (u, v) + c * (2 * π) := hc (u, v) ⟨hu, hv⟩
    rw [this]; ring
  have h1 : Tendsto (fun u => L (u, (x₁ : ℂ))) (𝓝[QH] (w₀ : ℂ)) (𝓝 (L ((w₀ : ℂ), (x₁ : ℂ)))) :=
    (hLc _ ⟨mem_insert _ _, mem_insert _ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨sl1 _ _, by
      filter_upwards [self_mem_nhdsWithin] with u hu using ⟨mem_insert_of_mem _ hu, mem_insert _ _⟩⟩)
  have h2 := h1.sub_const (c * (2 * π))
  rw [e2, add_sub_cancel_right] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using (e3 u hu).symm

/-- **The run seen from the wall.** -/
theorem wall_view (h : Cht z γ f s t) (h' : Cht z γ f s' t') (hm : MapsTo f QH QH) (hA : Lift QH f A) (hL : Sec f s t A Λ) (hx : x₁ ∈ Ioo s t)
    (hw : w₀ ∈ Ioo s' t') (hW : ∀ x ∈ Ioo s' t', (f x).im = 0 ∧ Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * m))) (hne : x₁ ≠ w₀)
    {p : ℝ → ℂ} {t₁ q : ℝ} (hq : t₁ < q) (hp : ContinuousOn p (Icc t₁ q)) (pH : ∀ v ∈ Icc t₁ q, 0 < (p v).im)
    (pf : ∀ u ∈ QH, ∀ v ∈ Icc t₁ q, f u ≠ p v) (p0 : p t₁ = f x₁) (far : ∀ τ ∈ Icc (0:ℝ) 1, ‖f (arcPt w₀ x₁ τ)‖ < ‖p q‖) :
    ∃ g : ℝ × ℝ → ℝ, ContinuousOn g (Icc t₁ q ×ˢ Ioo 0 1) ∧ (∀ x ∈ Icc t₁ q ×ˢ Ioo (0:ℝ) 1, ArgOf (g x) (p x.1 - f (arcPt w₀ x₁ x.2))) ∧
      (∀ τ ∈ Ioo (0:ℝ) 1, g (t₁, τ) = Λ ((x₁ : ℂ), arcPt w₀ x₁ τ) + ((x₁ : ℂ) - arcPt w₀ x₁ τ).arg) ∧
      ∀ τ ∈ Ioo (0:ℝ) 1, g (q, τ) = (p q).arg + (1 - f (arcPt w₀ x₁ τ) / p q).arg + ((m : ℝ) - if x₁ < w₀ then 1 else 0) * (2 * π) := by
  have hwi := (hW w₀ hw).1
  have m1 : t₁ ∈ Icc t₁ q := ⟨le_rfl, hq.le⟩
  have m2 : q ∈ Icc t₁ q := ⟨hq.le, le_rfl⟩
  have hi : 0 < (f x₁).im := p0 ▸ pH _ m1
  have hf : ∀ u ∈ QH, f u ≠ f x₁ := fun u hu => p0 ▸ pf u hu _ m1
  have hac := arc_cont h h' hx hw
  have hc := arcPt_cont w₀ x₁
  have i1 : Ioo (0:ℝ) 1 ⊆ Ico 0 1 := Ioo_subset_Ico_self
  have i2 : Ico (0:ℝ) 1 ⊆ Icc 0 1 := Ico_subset_Icc_self
  have z0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, one_pos⟩
  obtain ⟨g, hg, hga⟩ := exists_lift (O := Ioo t₁ q ×ˢ Ioo (0:ℝ) 1) (S := Icc t₁ q ×ˢ Ico (0:ℝ) 1) (g := fun x => p x.1 - f (arcPt w₀ x₁ x.2))
    ((convex_Ioo _ _).prod (convex_Ioo _ _)) (isOpen_Ioo.prod isOpen_Ioo) ((nonempty_Ioo.2 hq).prod (nonempty_Ioo.2 one_pos))
    (prod_mono Ioo_subset_Icc_self i1) (by rw [closure_prod_eq, closure_Ioo hq.ne, closure_Ioo one_ne_zero.symm]; exact prod_mono le_rfl i2)
    ((hp.comp continuousOn_fst fun x hx => hx.1).sub (hac.comp continuousOn_snd fun x hx => i2 hx.2)) (by
      rintro ⟨v, τ⟩ ⟨hv, hτ⟩ e
      have e := sub_eq_zero.1 e
      simp only at e hv hτ
      rcases hτ.1.eq_or_lt with h4 | h4
      · rw [← h4, arcPt_zero] at e
        have := pH v hv
        rw [e, hwi] at this; exact lt_irrefl _ this
      · exact pf _ (arcPt_mem _ _ ⟨h4, hτ.2⟩) v hv e.symm)
  have sl1 : ∀ v ∈ Icc t₁ q, ContinuousOn (fun τ => g (v, τ)) (Ico 0 1) := fun v hv => hg.comp (f := fun τ : ℝ => (v, τ)) (by fun_prop) fun τ hτ => ⟨hv, hτ⟩
  have him : ∀ τ ∈ Ioo (0:ℝ) 1, ((x₁ : ℂ) - arcPt w₀ x₁ τ).im < 0 := fun τ hτ => by
    have : 0 < (arcPt w₀ x₁ τ).im := arcPt_mem w₀ x₁ hτ
    rw [Complex.sub_im, Complex.ofReal_im]; linarith
  -- the start
  obtain ⟨c, hcc⟩ := arg_const (S := Ioo (0:ℝ) 1) isPreconnected_Ioo ((sl1 _ m1).mono i1)
    (y := fun τ => Λ ((x₁ : ℂ), arcPt w₀ x₁ τ) + ((x₁ : ℂ) - arcPt w₀ x₁ τ).arg) (z := fun τ => p t₁ - f (arcPt w₀ x₁ τ))
    (by
      refine ContinuousOn.add (hL.cont.comp (f := fun τ : ℝ => ((x₁ : ℂ), arcPt w₀ x₁ τ)) (by fun_prop) fun τ hτ =>
        Or.inr ⟨cl_real hx, Or.inl (arcPt_mem _ _ hτ), (hf _ (arcPt_mem _ _ hτ)).symm⟩) fun τ hτ => ?_
      exact ContinuousAt.comp_continuousWithinAt (f := fun τ => (x₁ : ℂ) - arcPt w₀ x₁ τ) (Complex.continuousAt_arg (Or.inr (him τ hτ).ne)) (by fun_prop))
    (fun τ hτ => hga (t₁, τ) ⟨m1, i1 hτ⟩) fun τ hτ => by
      have hu := arcPt_mem w₀ x₁ hτ
      have h1 := hL.arg ((x₁ : ℂ), arcPt w₀ x₁ τ) (Or.inr ⟨cl_real hx, Or.inl hu, (hf _ hu).symm⟩)
      have hn : (x₁ : ℂ) - arcPt w₀ x₁ τ ≠ 0 := fun e => by have := him τ hτ; rw [e] at this; simp at this
      have h2 := N29_1.argOf_product h1 (argOf_principal hn)
      convert h2 using 1
      have hn' : arcPt w₀ x₁ τ - x₁ ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hn
      show p t₁ - _ = dslope f (x₁ : ℂ) (arcPt w₀ x₁ τ) * _
      rw [dslope_of_ne _ (sub_ne_zero.1 hn'), slope_def_field, p0, ← neg_sub (arcPt w₀ x₁ τ), mul_neg, div_mul_cancel₀ _ hn', neg_sub]
  have hcc : ∀ τ ∈ Ioo (0:ℝ) 1, g (t₁, τ) = Λ ((x₁ : ℂ), arcPt w₀ x₁ τ) + ((x₁ : ℂ) - arcPt w₀ x₁ τ).arg + c * (2 * π) := hcc
  -- the end
  obtain ⟨i, hfar⟩ := far_arg (S := Ico (0:ℝ) 1) isPreconnected_Ico (hac.mono i2) (fun τ hτ => far τ (i2 hτ)) (sl1 _ m2) fun τ hτ => hga (q, τ) ⟨m2, hτ⟩
  -- along the wall point
  have hsl : ∀ v ∈ Icc t₁ q, 0 < (p v - f w₀).im := fun v hv => by rw [Complex.sub_im, hwi, sub_zero]; exact pH v hv
  obtain ⟨j, hj⟩ := arg_const (S := Icc t₁ q) isPreconnected_Icc (x := fun v => g (v, 0)) (y := fun v => (p v - f w₀).arg) (z := fun v => p v - f w₀)
    (hg.comp (f := fun v : ℝ => (v, (0:ℝ))) (by fun_prop) fun v hv => ⟨hv, z0⟩)
    (fun v hv => ContinuousAt.comp_continuousWithinAt (f := fun v => p v - f w₀) (Complex.continuousAt_arg (Or.inr (hsl v hv).ne')) ((hp v hv).sub continuousWithinAt_const))
    (fun v hv => by have := hga (v, 0) ⟨hv, z0⟩; simpa only [arcPt_zero] using this)
    fun v hv => argOf_principal fun e => by have := hsl v hv; rw [e] at this; simp at this
  have hj : ∀ v ∈ Icc t₁ q, g (v, 0) = (p v - f w₀).arg + j * (2 * π) := hj
  set n : ℤ := m - if x₁ < w₀ then 1 else 0 with hn
  have hncast : (n : ℝ) = (m : ℝ) - if x₁ < w₀ then 1 else 0 := by rw [hn]; split_ifs <;> simp
  -- the value at the start of the arc
  have hjn : j = n + c := by
    have hnb : (𝓝[Ioo (0:ℝ) 1] (0:ℝ)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]; infer_instance
    have l1 : Tendsto (fun τ => g (t₁, τ)) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (g (t₁, 0))) := (sl1 _ m1 0 z0).tendsto.mono_left (nhdsWithin_mono _ i1)
    have l0 : Tendsto (arcPt w₀ x₁) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝[QH] (w₀ : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioo (0:ℝ) 1)); rwa [arcPt_zero] at this, by
      filter_upwards [self_mem_nhdsWithin] with τ hτ using arcPt_mem _ _ hτ⟩
    have l2 := (sec_wall h h' hm hA hL hx hw hW hne hi hf).comp l0
    have l3 : Tendsto (fun τ => ((x₁ : ℂ) - arcPt w₀ x₁ τ).arg) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (((x₁ : ℂ) - w₀).arg - if x₁ < w₀ then 2 * π else 0)) := by
      have l4 : Tendsto (fun τ => (x₁ : ℂ) - arcPt w₀ x₁ τ) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 ((x₁ : ℂ) - w₀)) :=
        tendsto_const_nhds.sub (l0.mono_right nhdsWithin_le_nhds)
      rcases lt_or_gt_of_ne hne with h5 | h5
      · rw [ite_eq_left h5, show ((x₁ : ℂ) - w₀).arg = π by rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_neg (by linarith),
          show π - 2 * π = -π by ring]
        have h6 : ((x₁ : ℂ) - w₀).re < 0 := by simp; linarith
        refine (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero h6 (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨l4, ?_⟩)
        filter_upwards [self_mem_nhdsWithin] with τ hτ using him τ hτ
      · rw [ite_eq_right (not_lt.2 h5.le), sub_zero]
        exact (Complex.continuousAt_arg (Or.inl (by simp; linarith))).tendsto.comp l4
    have l5 := tendsto_nhds_unique l1 (((l2.add l3).add_const (c * (2 * π))).congr' (by
      filter_upwards [self_mem_nhdsWithin] with τ hτ using (hcc τ hτ).symm))
    rw [hj _ m1, p0] at l5
    refine key_int ?_
    push_cast
    rw [hncast]
    split_ifs at l5 ⊢ <;> linarith
  have hin : i = n + c := by
    have h1 : g (q, 0) = _ := hfar 0 z0
    rw [hj _ m2, arcPt_zero, hjn] at h1
    have a0 : ‖f w₀‖ < ‖p q‖ := by have := far 0 ⟨le_rfl, zero_le_one⟩; rwa [arcPt_zero] at this
    have a1 := abs_lt.1 (arg_small a0)
    have a2 : (p q).arg ∈ Ioo 0 π := arg_up (pH _ m2)
    have a3 : (p q - f w₀).arg ∈ Ioo 0 π := arg_up (hsl _ m2)
    have hpi := Real.pi_pos
    have b1 : ((i : ℝ) - ((n + c : ℤ) : ℝ)) * (2 * π) < 1 * (2 * π) := by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    have b2 : (-1) * (2 * π) < ((i : ℝ) - ((n + c : ℤ) : ℝ)) * (2 * π) := by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    have b3 := lt_of_mul_lt_mul_right b1 (by positivity)
    have b4 := lt_of_mul_lt_mul_right b2 (by positivity)
    have b5 : i - (n + c) < 1 := by exact_mod_cast b3
    have b6 : -1 < i - (n + c) := by exact_mod_cast b4
    omega
  refine ⟨fun x => g x - c * (2 * π), (hg.mono (prod_mono le_rfl i1)).sub continuousOn_const, fun x hx => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have := N27_3Fin.argOf_add_turn (hga x ⟨hx.1, i1 hx.2⟩) (-c)
    convert this using 1
    unfold fullTurn; push_cast; ring
  · show g (t₁, τ) - _ = _
    rw [hcc τ hτ]; ring
  · show g (q, τ) - _ = _
    have h1 : g (q, τ) = _ := hfar τ (i1 hτ)
    rw [h1, hin, ← hncast]; push_cast; ring

end IGBlueprint.Lib.N78_Mzo
