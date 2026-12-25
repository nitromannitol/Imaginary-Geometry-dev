import MoT.S09FA
import MoT.S09D2J

/-!
# Piece 9f, part E: the ray in another scale

* `consecutive_view`, `lensChart_view`: contacts and charts for the lift `t ↦ l (t + T) - d`.
* `slit_view`: the lists of the ray `a.viewedAt T` with the field `h - b` are those of `a` with the field `rescale γ e^T (-b) h`.
* `vw`, `measurable_vw`: `a.viewedAt T` as a Borel function of `T` and `a` together (up to rays which are not continuous).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09F

open Anc Anc6 Anc7 Anc8 Sk09 S08C S08D S09D2

variable {γ : ℝ} {a : PlaneRay} {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ}

theorem consecutive_view (c : Consecutive l s₀ u₀ s₁ u₁) (T : ℝ) (d : ℂ) :
    Consecutive (fun t => l (t + T) - d) (s₀ - T) (u₀ - T) (s₁ - T) (u₁ - T) := by
  have key : ∀ x y : ℝ, (x, y) ∈ contactPairs (fun t => l (t + T) - d) ↔ (x + T, y + T) ∈ contactPairs l := fun x y => by
    show l (x + T) - d = l (y + T) - d + 2 * π * Complex.I ↔ l (x + T) = l (y + T) + 2 * π * Complex.I
    constructor <;> intro h <;> linear_combination h
  refine ⟨?_, ?_, by linarith [c.lt], fun ⟨x, y⟩ hx hy => c.none _ ((key x y).1 hx) ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  · rw [key, sub_add_cancel, sub_add_cancel]; exact c.first
  · rw [key, sub_add_cancel, sub_add_cancel]; exact c.second

theorem runs_view {x : ℝ → ℝ} {s s' : ℝ} (r : Runs x s s') (T : ℝ) : Runs (fun t => x (t + T)) (s - T) (s' - T) := by
  have hm : MapsTo (fun t : ℝ => t + T) (Ioo (s - T) (s' - T)) (Ioo s s') := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t ht t' ht' h => r.anti (hm ht) (hm ht') (by linarith), r.cont.comp (continuous_id.add continuous_const).continuousOn hm,
    eq_univ_of_forall fun y => ?_⟩
  obtain ⟨t, ht, rfl⟩ := (r.onto ▸ mem_univ y : y ∈ x '' Ioo s s')
  exact ⟨t - T, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩

theorem lensChart_view {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (ch : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) (T : ℝ) (d : ℂ) :
    LensChart (fun t => l (t + T) - d) (s₀ - T) (u₀ - T) (s₁ - T) (u₁ - T) (fun z => Ψ z + d) (fun t => x₁ (t + T)) fun t => x₂ (t + T) := by
  have key : ∀ {F : Filter ℂ} {p q : ℂ}, Tendsto Ψ F (𝓝 p) → p + d = q → Tendsto (fun z => Ψ z + d) F (𝓝 q) := fun h e => e ▸ h.add_const _
  refine ⟨ch.diff.add_const _, fun z hz w hw e => ch.inj hz hw ?_, runs_view ch.run₁ T, runs_view ch.run₂ T, fun s hs => ?_, fun u hu => ?_, ?_, ?_⟩
  · simpa only [Complex.exp_add, mul_left_inj' (Complex.exp_ne_zero d)] using e
  · exact key (ch.low (s + T) ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by ring)
  · exact key (ch.up (u + T) ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by ring)
  · exact key ch.neg (by rw [sub_add_cancel]; ring)
  · exact key ch.pos (by rw [sub_add_cancel]; ring)

/-- The gap in the new scale. -/
def viewGap (T : ℝ) (g : SlitGap a) : SlitGap (a.viewedAt T) :=
  ⟨(g.1.1 - T, g.1.2 - T), by linarith [g.2.lt], by
    show a.X (g.1.1 - T + T) = 0 ∨ a.X (g.1.1 - T + T) = 2 * π
    rw [sub_add_cancel]; exact g.2.left, by
    show a.X (g.1.2 - T + T) = 0 ∨ a.X (g.1.2 - T + T) = 2 * π
    rw [sub_add_cancel]; exact g.2.right, fun v hv => g.2.free (v + T) ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩

theorem viewGap_inj (T : ℝ) : Function.Injective (viewGap (a := a) T) := fun g g' h => by
  have e : (g.1.1 - T, g.1.2 - T) = (g'.1.1 - T, g'.1.2 - T) := congrArg Subtype.val h
  obtain ⟨h1, h2⟩ := Prod.mk.inj e
  exact Subtype.ext (Prod.ext (by linarith) (by linarith))

theorem viewGap_surj (T : ℝ) (g : SlitGap (a.viewedAt T)) : g ∈ range (viewGap (a := a) T) := by
  refine ⟨⟨(g.1.1 + T, g.1.2 + T), by linarith [g.2.lt], g.2.left, g.2.right, fun v hv h => ?_⟩, ?_⟩
  · refine g.2.free (v - T) ⟨by linarith [hv.1], by linarith [hv.2]⟩ ?_
    show a.X (v - T + T) = 0 ∨ a.X (v - T + T) = 2 * π
    rw [sub_add_cancel]; exact h
  · exact Subtype.ext (Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _))

/-- The field of a component in the new scale. -/
theorem field_view (T b : ℝ) (h : PlaneField) (g : SlitGap a) (f : HField) :
    (viewGap T g).IsField γ (shift h (-b)) f ↔ g.IsField γ (rescale γ (Real.exp T) (-b) h) f := by
  constructor
  · rintro ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩
    have c := lensChart_view h7 (-T) (-(T : ℂ))
    refine ⟨_, (h1.comp (continuous_id.add continuous_const)).sub continuous_const, fun x y e => ?_, fun t => ?_, _, _, _, _,
      consecutive_view h4 (-T) (-(T : ℂ)), ?_, ?_, _, _, _, c, ?_⟩
    · exact add_right_cancel (h2 (sub_left_injective e))
    · show Complex.exp (l (t + -T) - -(T : ℂ)) = _
      rw [Complex.exp_sub, h3]
      show ((Real.exp (-T) : ℝ) : ℂ) * a.η (t + -T + T) / Complex.exp (-(T : ℂ)) = _
      rw [neg_add_cancel_right, Complex.ofReal_exp, Complex.ofReal_neg, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    · rw [max_sub_sub_right, h5]; show g.1.1 - T - -T = _; ring
    · rw [max_sub_sub_right, h6]; show g.1.2 - T - -T = _; ring
    · have c1 : Conf (fun z => Complex.exp (Ψ z + -(T : ℂ))) quantumStrip ⊤ := ⟨c.diff.cexp, c.inj, fun _ _ => trivial⟩
      rw [chg_rescale c1]
      congr 2; funext z
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
  · rintro ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩
    have c := lensChart_view h7 T (T : ℂ)
    refine ⟨_, (h1.comp (continuous_id.add continuous_const)).sub continuous_const, fun x y e => ?_, fun t => ?_, _, _, _, _,
      consecutive_view h4 T (T : ℂ), ?_, ?_, _, _, _, c, ?_⟩
    · exact add_right_cancel (h2 (sub_left_injective e))
    · show Complex.exp (l (t + T) - (T : ℂ)) = _
      rw [Complex.exp_sub, h3]
      show _ = ((Real.exp (-T) : ℝ) : ℂ) * a.η (t + T)
      rw [Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_exp, div_eq_inv_mul]
    · rw [max_sub_sub_right, h5]; rfl
    · rw [max_sub_sub_right, h6]; rfl
    · have c1 : Conf (fun z => Complex.exp (Ψ z)) quantumStrip ⊤ := ⟨h7.diff.cexp, h7.inj, fun _ _ => trivial⟩
      rw [chg_rescale c1]
      congr 2; funext z
      rw [Complex.ofReal_exp, ← Complex.exp_add, add_comm]

/-- **The lists in the new scale.** -/
theorem slit_view (ε T b : ℝ) (h : PlaneField) :
    slitBig γ ε (a.viewedAt T) (shift h (-b)) = slitBig γ ε a (rescale γ (Real.exp T) (-b) h) := by
  have e : ∀ g : SlitGap a, gapField γ (rescale γ (Real.exp T) (-b) h) g = gapField γ (shift h (-b)) (viewGap T g) := fun g =>
    congrArg Classical.epsilon (funext fun f => propext (field_view T b h g f).symm)
  have O : Ord (SlitGap.before (a := a.viewedAt T)) := ord_gap _
  exact (nthB_part (T := fun h : HField => qArea γ h univ) (N := halfChart γ) (T' := fun h : HField => qArea γ h univ) (N' := halfChart γ) (ε := ε)
    (mark := gapField γ (shift h (-b))) (before' := SlitGap.before) (mark' := gapField γ (rescale γ (Real.exp T) (-b) h)) O (viewGap T) (viewGap_inj T)
    (fun g g' => (sub_lt_sub_iff_right T).symm) (fun g => by rw [e]) (fun g => by rw [e]) fun g _ => viewGap_surj T g).symm

/-! ## Joint measurability of the change of scale -/

/-- A continuous ray. -/
def Cts (a : PlaneRay) : Prop := (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X

/-- The ray, replaced by a constant if it is not continuous. -/
def clean (a : PlaneRay) : PlaneRay := if Cts a then a else ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem clean_cts (a : PlaneRay) : Cts (clean a) := by
  unfold clean
  split_ifs with h
  exacts [h, ⟨⟨continuous_const, continuous_const⟩, continuous_const⟩]

theorem measurable_all : Measurable fun a : PlaneRay => (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
  Measurable.of_comap_le le_rfl

theorem measurable_clean : Measurable clean := by
  have h1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_all)))
  have h2 : Measurable fun a : PlaneRay => decide (Continuous a.X) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_all)))
  refine Measurable.ite ?_ measurable_id measurable_const
  convert (h1 (measurableSet_singleton true)).inter (h2 (measurableSet_singleton true)) using 1
  ext a; simp [Cts]

/-- `a.viewedAt T`, for continuous rays. -/
def vw (T : ℝ) (a : PlaneRay) : PlaneRay := (clean a).viewedAt T

theorem vw_eq (h : Cts a) (T : ℝ) : vw T a = a.viewedAt T := by
  unfold vw clean; rw [ite_eq_left h]

theorem measurable_vw : Measurable fun q : ℝ × PlaneRay => vw q.1 q.2 := by
  have mU : Measurable fun a : PlaneRay => (clean a).U := (measurable_fst.comp measurable_all).comp measurable_clean
  have mX : Measurable fun a : PlaneRay => (clean a).X := (measurable_fst.comp (measurable_snd.comp measurable_all)).comp measurable_clean
  have mη : Measurable fun a : PlaneRay => (clean a).η :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_all))).comp measurable_clean
  have jU : Measurable fun q : ℝ × PlaneRay => (clean q.2).U q.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t a => (clean a).U t) (fun a => (clean_cts a).1.1) fun t => (measurable_pi_apply t).comp mU
  have jX : Measurable fun q : ℝ × PlaneRay => (clean q.2).X q.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t a => (clean a).X t) (fun a => (clean_cts a).2) fun t => (measurable_pi_apply t).comp mX
  have jη : Measurable fun q : ℝ × PlaneRay => (clean q.2).η q.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t a => (clean a).η t) (fun a => (clean_cts a).1.2) fun t => (measurable_pi_apply t).comp mη
  have ms : ∀ s : ℝ, Measurable fun q : ℝ × PlaneRay => (s + q.1, q.2) := fun s => (measurable_const.add measurable_fst).prodMk measurable_snd
  have hfr : Measurable fracTurn := Complex.measurable_arg.comp Lib.N21_2.continuous_cis.measurable
  have cts : ∀ q : ℝ × PlaneRay, Cts (vw q.1 q.2) := fun q => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := clean_cts q.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show Continuous fun s => fracTurn ((clean q.2).U q.1) + ((clean q.2).U (s + q.1) - (clean q.2).U q.1); fun_prop
    · show Continuous fun s => ((Real.exp (-q.1) : ℝ) : ℂ) * (clean q.2).η (s + q.1); fun_prop
    · show Continuous fun s => (clean q.2).X (s + q.1); fun_prop
  refine measurable_comap_iff.2 ?_
  refine Measurable.prodMk (measurable_pi_iff.2 fun s => ?_) (Measurable.prodMk (measurable_pi_iff.2 fun s => ?_)
    (Measurable.prodMk (measurable_pi_iff.2 fun s => ?_) (Measurable.prodMk ?_ ?_)))
  · exact (hfr.comp jU).add ((jU.comp (ms s)).sub jU)
  · exact jX.comp (ms s)
  · exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_fst.neg)).mul (jη.comp (ms s))
  · simp only [(cts _).1.1, (cts _).1.2, and_self, decide_true]; exact measurable_const
  · simp only [(cts _).2, decide_true]; exact measurable_const

end MoT.S09F
