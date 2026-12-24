import IGBlueprint.Lib.N78_MyhKap
import IGBlueprint.Lib.N79_1RulPstValSid

/-!
# Node 78.1, `MoveSideStep`: the two heights of a run in the half plane

`half_level`: `ψ` is a chart of a half disc on one side of the path of a stage, forward on the left side, backward on the right side. If the argument of its divided
differences fits the secants of the path (`PSec`, principal from the start on), the limit of the means has the height `-λ` on the left and `λ` on the right, with no
further whole turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N78_Myg IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N78_Mva (bar)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_eq zip_plate zip_lift)
open IGBlueprint.Lib.N78_Kmv (drv)
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq)
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)

variable {k : ℝ} {w : Word} {a : Stage} {G : ℂ → ℝ} {r : ℝ} {ψ : ℂ → ℂ} {θ : ℝ → ℝ≥0}

/-- A chart of a half disc at the path of the stage `a`: the point over `x` is the point at the time `θ x`. -/
structure Shr (a : Stage) (r : ℝ) (ψ : ℂ → ℂ) (θ : ℝ → ℝ≥0) (e : Side) : Prop where
  pos : 0 < r
  cont : ContinuousOn ψ (closure (halfDisk r))
  inj : InjOn ψ (closure (halfDisk r))
  diff : DifferentiableOn ℂ ψ (halfDisk r)
  off : ∀ z ∈ halfDisk r, ψ z ∈ offTr a.path
  time : Tme a ψ θ (-r) r
  mono : e.select (StrictMonoOn θ (Ioo (-r) r)) (StrictAntiOn θ (Ioo (-r) r))

/-- The map of the half plane onto the half disc. -/
def kap (r : ℝ) (z : ℂ) : ℂ := r * hm z

theorem cl_mem {r : ℝ} {z : ℂ} (h1 : 0 ≤ z.im) (h2 : ‖z‖ < r) : z ∈ closure (halfDisk r) := N27_6Fin.mem_clHalf h1 h2

theorem kap_maps (hr : 0 < r) : MapsTo (kap r) H (halfDisk r) := fun z hz => by
  have h1 := hm_maps hz
  have h2 : ‖hm z‖ < 1 := mem_ball_zero_iff.1 h1.2
  refine ⟨?_, ?_⟩
  · show 0 < ((r : ℂ) * hm z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hr h1.1
  · rw [mem_ball_zero_iff]
    show ‖(r : ℂ) * hm z‖ < r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; nlinarith

theorem kap_real {x : ℝ} (hx : -1 < x) : kap r x = ((r * hR x : ℝ) : ℂ) := by unfold kap; rw [hm_real hx]; push_cast; rfl

theorem kap_mem (hr : 0 < r) {x : ℝ} (hx : -1 < x) : r * hR x ∈ Ioo (-r) r := by
  obtain ⟨h1, h2⟩ := hR_mem hx
  constructor <;> nlinarith

theorem kap_mono (hr : 0 < r) {x y : ℝ} (hx : -1 < x) (h : x < y) : r * hR x < r * hR y :=
  mul_lt_mul_of_pos_left (hR_mono hx (hx.trans h) h) hr

theorem kap_cont : ContinuousOn (kap r) (H ∪ bar (-1) 1) := continuousOn_const.mul hm_cont

variable {e : Side}

theorem Shr.chart (X : Shr a r ψ θ e) : ∃ A, Ch a (ψ ∘ kap r) A (-1) 1 := by
  have hr := X.pos
  have hd : DifferentiableOn ℂ (ψ ∘ kap r) H := X.diff.comp ((differentiableOn_const _).mul hm_diff) (kap_maps hr)
  have hi : InjOn (ψ ∘ kap r) H := (X.inj.mono subset_closure).comp (fun z hz v hv h => hm_inj hz hv
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)) (kap_maps hr)
  obtain ⟨A, hA⟩ := N78_Mva.lift_H hd hi
  refine ⟨A, hd, hi, fun u hu => X.off _ (kap_maps hr hu), N29_7Fin.convex_H.isPreconnected.image _ hd.continuousOn, hA, X.cont.comp kap_cont ?_⟩
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact subset_closure (kap_maps hr hz)
  · show kap r x ∈ _
    rw [kap_real hx.1]
    refine cl_mem (by simp) ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 (kap_mem hr hx.1)

theorem Shr.tme (X : Shr a r ψ θ e) : Tme a (ψ ∘ kap r) (fun x => θ (r * hR x)) (-1) 1 := by
  have hr := X.pos
  refine ⟨fun x hx => X.time.lt _ (kap_mem hr hx.1), fun x hx => ?_, fun u v h1 h2 h3 => ?_⟩
  · show ψ (kap r x) = _
    rw [kap_real hx.1]; exact X.time.val _ (kap_mem hr hx.1)
  · obtain ⟨u', c1, c2⟩ := exists_between h2
    obtain ⟨v', c3, c4⟩ := exists_between c2
    have m1 := kap_mem hr (h1.trans_lt c1)
    have m2 := kap_mem hr (h1.trans_lt (c1.trans c3))
    obtain ⟨y, hy, hH⟩ := X.time.dense _ _ m1.1.le (kap_mono hr (h1.trans_lt c1) c3) m2.2.le
    have hc : ContinuousOn (fun x => r * hR x) (Icc u' v') := continuousOn_const.mul (hR_cont.mono fun x hx =>
      ⟨(h1.trans_lt c1).trans_le hx.1, hx.2.trans_lt (c4.trans_le h3)⟩)
    obtain ⟨x, hx, e1⟩ := intermediate_value_Icc c3.le hc (Ioo_subset_Icc_self hy)
    exact ⟨x, ⟨c1.trans_le hx.1, hx.2.trans_lt c4⟩, by show a.η (θ (r * hR x)) ∈ H; have e1 : r * hR x = y := e1; rw [e1]; exact hH⟩

theorem Shr.mono' (X : Shr a r ψ θ e) : e.select (StrictMonoOn (fun x => θ (r * hR x)) (Ioo (-1) 1)) (StrictAntiOn (fun x => θ (r * hR x)) (Ioo (-1) 1)) := by
  have h := X.mono
  cases e
  · exact fun x hx y hy hxy => h (kap_mem X.pos hx.1) (kap_mem X.pos hy.1) (kap_mono X.pos hx.1 hxy)
  · exact fun x hx y hy hxy => h (kap_mem X.pos hx.1) (kap_mem X.pos hy.1) (kap_mono X.pos hx.1 hxy)

/-- What is seen of the chart at a time `T` after (before) all the times near 0. -/
theorem Shr.view (X : Shr a r ψ θ e) (E : Env k w a G) {A : ℂ → ℝ} (C : Ch a (ψ ∘ kap r) A (-1) 1) : ∃ (T : ℝ≥0) (m : ℝ → ℝ) (n : ℤ) (u v : ℝ), (T : ℝ≥0∞) < a.life ∧ 0 < T ∧
    (∀ z ∈ halfDisk r, ψ z ∉ fwdHull (drv a) T) ∧ Fr a T (ψ ∘ kap r) A u v m n ∧ u ≤ -(1 / 2) ∧ 1 / 2 ≤ v ∧
    (∀ x : ℝ, |x| ≤ r * (1 / 20) → θ x ≤ T) ∧ (∃ x ∈ Ioo (-r) r, T = θ x) ∧
    Tendsto (fun y => G (ψ (kap r y)) - chi k * A y) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (e.select (-lam k) (lam k) - 2 * π * chi k * (n : ℝ))) := by
  have hr := X.pos
  -- every point of the half disc is seen
  have hall : ∀ {T : ℝ≥0}, (T : ℝ≥0∞) < a.life → (∀ u ∈ H, (ψ ∘ kap r) u ∉ fwdHull (drv a) T) → ∀ z ∈ halfDisk r, ψ z ∉ fwdHull (drv a) T := by
    intro T hT h z hz
    have hc : IsPreconnected (ψ '' halfDisk r) :=
      (((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) r)).isPreconnected).image _ X.diff.continuousOn
    have hI : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp
    exact N78_Kmv.conn_open E.facts hT hc
      (N4_5CompactMeanLimit.subset_offAt E.facts.gen (by rintro _ ⟨v, hv, rfl⟩; exact X.off v hv) _) (mem_image_of_mem ψ (kap_maps hr hI)) (h _ hI)
      (mem_image_of_mem ψ hz)
  have small : ∀ x : ℝ, |x| ≤ r * (1 / 20) → ∃ y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), x = r * hR y := fun x hx => by
    have h1 : |x / r| ≤ 1 / 20 := by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
    obtain ⟨h2, h3⟩ := gR_facts h1
    exact ⟨_, h2, by rw [h3]; field_simp⟩
  have hm := X.mono'
  have hθ := X.tme
  cases e
  · have hx₀ : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
    obtain ⟨m, n, V⟩ := fwd_frame E C hθ hm hx₀
    refine ⟨_, m, n, -1, 1 / 2, V.lt, ?_, hall V.lt V.alive, V.fr, by norm_num, le_rfl, fun x hx => ?_, ⟨_, kap_mem hr hx₀.1, rfl⟩, ?_⟩
    · exact bot_le.trans_lt (hm (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by constructor <;> norm_num) hx₀ (by norm_num))
    · obtain ⟨y, hy, rfl⟩ := small x hx
      exact (hm ⟨by linarith [hy.1], by linarith [hy.2]⟩ hx₀ hy.2).le
    · exact V.left E C 0 (by constructor <;> norm_num)
  · have hx₀ : (-(1 / 2) : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
    obtain ⟨m, n, V⟩ := bwd_frame E C hθ hm hx₀
    refine ⟨_, m, n, -(1 / 2), 1, V.lt, ?_, hall V.lt V.alive, V.fr, le_rfl, by norm_num, fun x hx => ?_, ⟨_, kap_mem hr hx₀.1, rfl⟩, ?_⟩
    · exact bot_le.trans_lt (hm hx₀ (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by constructor <;> norm_num) (by norm_num))
    · obtain ⟨y, hy, rfl⟩ := small x hx
      exact (hm hx₀ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy.1).le
    · exact V.right E C 0 (by constructor <;> norm_num)

/-- Near 0 the inverse of the map onto the half disc. -/
theorem kap_inv (hr : 0 < r) {z : ℂ} (h0 : 0 < z.im) (h1 : ‖z‖ < r * (1 / 20)) : gm (z / r) ∈ H ∧ kap r (gm (z / r)) = z := by
  have h2 : 0 < (z / (r : ℂ)).im := by rw [Complex.div_ofReal_im]; positivity
  have h3 : ‖z / (r : ℂ)‖ < 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]; linarith
  obtain ⟨a1, -, a2⟩ := gm_facts h2 h3
  refine ⟨a1, ?_⟩
  unfold kap
  rw [a2]; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')

end IGBlueprint.Lib.N78_Myh
