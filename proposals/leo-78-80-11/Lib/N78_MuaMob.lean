import IGBlueprint.Lib.N78_2WordTurn
import IGBlueprint.Lib.N78_2WordAbs
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N43_5FinVan
import IGBlueprint.Lib.N18_1FinEnds
import IGBlueprint.Lib.N42_1FinCum

/-!
# Node 78.1, `heldValue_unique`: the mean under a Moebius change of the chart

`mob_ne`, `mob_mem`: the map `z ↦ α z / (β z + 1)` of the half plane. `arg_den_harm`, `arg_den_lim`: the turn of its derivative. `mean_change`: two words whose
heights differ by the change of the turn have means which differ by the turn of the derivative.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint

variable {α β : ℝ} {z : ℂ}

theorem den_im (β : ℝ) (z : ℂ) : ((β : ℂ) * z + 1).im = β * z.im := by simp

theorem den_re (β : ℝ) (z : ℂ) : ((β : ℂ) * z + 1).re = β * z.re + 1 := by simp

theorem den_slit (hz : z ∈ H) : (β : ℂ) * z + 1 ∈ Complex.slitPlane := by
  have hz : 0 < z.im := hz
  rcases eq_or_ne β 0 with rfl | h
  · simp
  · exact Complex.mem_slitPlane_iff.2 (.inr (by rw [den_im]; exact mul_ne_zero h hz.ne'))

theorem den_ne (hz : z ∈ H) : (β : ℂ) * z + 1 ≠ 0 := Complex.slitPlane_ne_zero (den_slit hz)

/-- The change of the chart. -/
def mob (α β : ℝ) (z : ℂ) : ℂ := (α : ℂ) * z / ((β : ℂ) * z + 1)

theorem mob_mem (hα : 0 < α) (hz : z ∈ H) : mob α β z ∈ H := by
  have hz' : 0 < z.im := hz
  show 0 < (mob α β z).im
  unfold mob
  rw [QAbs.mob_im]
  exact div_pos (mul_pos hα hz') (Complex.normSq_pos.2 (den_ne hz))

theorem mob_real (x : ℝ) : mob α β (x : ℂ) = ((α * x / (β * x + 1) : ℝ) : ℂ) := by unfold mob; push_cast; rfl

theorem mob_diff (hz : (β : ℂ) * z + 1 ≠ 0) : HasDerivAt (mob α β) ((α : ℂ) / ((β : ℂ) * z + 1) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => (α : ℂ) * w) α z := by simpa using (hasDerivAt_id z).const_mul (α : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (β : ℂ) * w + 1) β z := by simpa using ((hasDerivAt_id z).const_mul (β : ℂ)).add_const 1
  refine (h1.div h2 hz).congr_deriv ?_
  congr 1; ring

theorem mob_tendsto (hα : 0 < α) {x : ℝ} (hx : β * x + 1 ≠ 0) :
    Tendsto (mob α β) (𝓝[H] (x : ℂ)) (𝓝[H] ((α * x / (β * x + 1) : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => mob_mem hα hz⟩
  rw [← mob_real]
  exact (mob_diff (by exact_mod_cast hx)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- The argument of the denominator. -/
def dag (β : ℝ) (z : ℂ) : ℝ := ((β : ℂ) * z + 1).arg

theorem dag_cont : ContinuousOn (dag β) H := fun _ hz =>
  ((Complex.continuousAt_arg (den_slit hz)).comp (f := fun z : ℂ => (β : ℂ) * z + 1) (by fun_prop)).continuousWithinAt

theorem dag_harm : Harmonic H (dag β) := fun z hz => by
  have hz : z ∈ H := hz
  have h1 : AnalyticAt ℂ (fun w : ℂ => Complex.log ((β : ℂ) * w + 1)) z := by
    refine AnalyticAt.clog ?_ (den_slit hz)
    fun_prop
  have h2 := h1.harmonicAt_im
  have e : (fun w : ℂ => (Complex.log ((β : ℂ) * w + 1)).im) = dag β := funext fun w => Complex.log_im _
  rwa [e] at h2

theorem dag_bound (z : ℂ) : |dag β z| ≤ π := Complex.abs_arg_le_pi _

/-- The limit of the argument at a real point. -/
theorem dag_lim (hα : 0 < α) {x : ℝ} (h0 : x ≠ 0) (hx : β * x + 1 ≠ 0) :
    Tendsto (dag β) (𝓝[H] (x : ℂ)) (𝓝 ((QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x) / 2)) := by
  have hc : Tendsto (fun z : ℂ => (β : ℂ) * z + 1) (𝓝[H] (x : ℂ)) (𝓝 ((β : ℂ) * x + 1)) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  have e : ((β : ℂ) * x + 1) = ((β * x + 1 : ℝ) : ℂ) := by push_cast; rfl
  rcases lt_or_gt_of_ne hx with h | h
  · have hy : (0 < α * x / (β * x + 1)) ↔ x < 0 := by
      rw [div_pos_iff]
      constructor
      · rintro (⟨-, h1⟩ | ⟨h1, -⟩)
        · linarith
        · exact (mul_neg_iff.1 h1).elim (fun h => h.2) fun h => absurd hα (not_lt.2 h.1.le)
      · exact fun h1 => .inr ⟨mul_neg_of_pos_of_neg hα h1, h⟩
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · have hβ : 0 < β := by by_contra hn; nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) h1.le]
      have : (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x) / 2 = π := by
        unfold QAbs.τ; rw [ite_eq_left (hy.2 h1), ite_eq_right (not_lt.2 h1.le)]; ring
      rw [this]
      refine (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (β : ℂ) * x + 1) (by rw [e]; exact h) (by rw [e]; simp)).comp
        (tendsto_nhdsWithin_iff.2 ⟨hc, eventually_nhdsWithin_of_forall fun z hz => ?_⟩)
      show 0 ≤ ((β : ℂ) * z + 1).im
      rw [den_im]; exact mul_nonneg hβ.le (le_of_lt hz)
    · have hβ : β < 0 := by by_contra hn; nlinarith [mul_nonneg (not_lt.1 hn) h1.le]
      have : (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x) / 2 = -π := by
        unfold QAbs.τ; rw [ite_eq_right (fun h2 => absurd (hy.1 h2) (not_lt.2 h1.le)), ite_eq_left h1]; ring
      rw [this]
      refine (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := (β : ℂ) * x + 1) (by rw [e]; exact h) (by rw [e]; simp)).comp
        (tendsto_nhdsWithin_iff.2 ⟨hc, eventually_nhdsWithin_of_forall fun z hz => ?_⟩)
      show ((β : ℂ) * z + 1).im < 0
      rw [den_im]; exact mul_neg_of_neg_of_pos hβ hz
  · have hy : (0 < α * x / (β * x + 1)) ↔ 0 < x := by
      rw [div_pos_iff_of_pos_right h, mul_pos_iff_of_pos_left hα]
    have : (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x) / 2 = 0 := by
      unfold QAbs.τ; simp only [hy]; ring
    rw [this]
    have hs : ((β : ℂ) * x + 1) ∈ Complex.slitPlane := by rw [e]; exact Complex.mem_slitPlane_iff.2 (.inl h)
    have h2 := (Complex.continuousAt_arg hs).tendsto.comp hc
    have h3 : Complex.arg ((β : ℂ) * x + 1) = 0 := by rw [e]; exact Complex.arg_ofReal_of_nonneg h.le
    rwa [h3] at h2

/-- **The change of the mean.** -/
theorem mean_change (hα : 0 < α) {w w' : Word} {k : ℝ} {B : Set ℝ} (hB : B.Countable)
    (h : ∀ x ∉ B, β * x + 1 ≠ 0 ∧ w'.heights k x = w.heights k (α * x / (β * x + 1)) + chi k * (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x))
    (hz : z ∈ H) : w'.mean k z = w.mean k (mob α β z) + 2 * chi k * dag β z := by
  set S : Set ℝ := {0} ∪ {x | β * x + 1 = 0} ∪ w'.marks ∪ {x | β * x + 1 ≠ 0 ∧ α * x / (β * x + 1) ∈ w.marks} with hS
  have fin1 : {x : ℝ | β * x + 1 = 0}.Finite := Set.Subsingleton.finite fun a ha b hb => by
    have ha : β * a + 1 = 0 := ha
    have hb : β * b + 1 = 0 := hb
    have hβ : β ≠ 0 := by rintro rfl; simp at ha
    exact mul_left_cancel₀ hβ (by linarith)
  have fin2 : {x : ℝ | β * x + 1 ≠ 0 ∧ α * x / (β * x + 1) ∈ w.marks}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x => α * x / (β * x + 1)) ((N7_1H.finite_marks w).subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · intro a ha b hb hab
      have h1 := (div_eq_div_iff ha.1 hb.1).1 hab
      exact mul_left_cancel₀ hα.ne' (by linear_combination h1)
  have hSf : S.Finite := (((finite_singleton _).union fin1).union (N7_1H.finite_marks w')).union fin2
  -- the equality of the heights holds at every point off `S`
  have heq : ∀ x ∉ S, β * x + 1 ≠ 0 ∧ x ≠ 0 ∧ α * x / (β * x + 1) ∉ w.marks ∧ x ∉ w'.marks ∧
      w'.heights k x = w.heights k (α * x / (β * x + 1)) + chi k * (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x) := by
    intro x hx
    simp only [hS, mem_union, mem_singleton_iff, mem_ofPred_eq, not_or, not_and] at hx
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hx
    have h3 := h3 h1
    refine ⟨h1, h0, h3, h2, ?_⟩
    have hy0 : α * x / (β * x + 1) ≠ 0 := div_ne_zero (mul_ne_zero hα.ne' h0) h1
    have hc : ContinuousAt (fun x : ℝ => α * x / (β * x + 1)) x := ContinuousAt.div (by fun_prop) (by fun_prop) h1
    have hτ : ∀ {y : ℝ}, y ≠ 0 → ∀ᶠ u in 𝓝 y, QAbs.τ u = QAbs.τ y := fun {y} hy => by
      rcases lt_or_gt_of_ne hy with h | h
      · filter_upwards [Iio_mem_nhds h] with u hu
        unfold QAbs.τ; rw [ite_eq_right (not_lt.2 (le_of_lt hu)), ite_eq_right (not_lt.2 h.le)]
      · filter_upwards [Ioi_mem_nhds h] with u hu
        unfold QAbs.τ; rw [ite_eq_left (show 0 < u from hu), ite_eq_left h]
    have ev := (N42_1Fin.heights_near k w' h2).and ((hc.eventually (N42_1Fin.heights_near k w h3)).and ((hτ h0).and (hc.eventually (hτ hy0))))
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 ev
    obtain ⟨u, huV, hu⟩ := hB.dense_compl ℝ |>.inter_open_nonempty V hVo ⟨x, hxV⟩
    obtain ⟨a1, a2, a3, a4⟩ := hV u huV
    have := (h u hu).2
    rw [a1, a2, a3, a4] at this
    exact this
  have h1 : InteractingSLE.IsBoundedHarmonicExtension (w'.heights k) S (fun z => w.mean k (mob α β z) + 2 * chi k * dag β z) := by
    obtain ⟨hh, ⟨C, hC⟩, hl⟩ := N37_3.mean_spec k w
    refine ⟨fun z hz => ?_, ⟨C + |2 * chi k| * π, fun z hz => ?_⟩, fun x hx => ?_⟩
    · have a1 : Harmonic H (w.mean k ∘ mob α β) :=
        N43_5Fin.harmonic_comp hh QuantumZipper.isOpen_H (fun z hz => (mob_diff (den_ne hz)).differentiableAt.differentiableWithinAt)
          fun z hz => mob_mem hα hz
      exact (a1 z hz).add ((dag_harm z hz).const_smul (c := 2 * chi k))
    · refine (abs_add_le _ _).trans (add_le_add (hC _ (mob_mem hα hz)) ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (dag_bound z) (abs_nonneg _)
    · obtain ⟨b1, b0, b2, -, b3⟩ := heq x hx
      have c1 := (hl _ b2).comp (mob_tendsto hα b1)
      have c2 := (dag_lim hα b0 b1).const_mul (2 * chi k)
      rw [b3]
      refine (c1.add c2).trans_eq ?_
      congr 1; ring
  have h2 : InteractingSLE.IsBoundedHarmonicExtension (w'.heights k) S (w'.mean k) := by
    obtain ⟨hh, hC, hl⟩ := N37_3.mean_spec k w'
    exact ⟨hh, hC, fun x hx => hl x (heq x hx).2.2.2.1⟩
  exact InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hSf h1 h2 hz

end IGBlueprint.Lib.N78_Mua
