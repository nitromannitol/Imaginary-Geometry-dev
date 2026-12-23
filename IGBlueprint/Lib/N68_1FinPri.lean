import IGBlueprint.Lib.N67_2FinShr
import IGBlueprint.Lib.N67_1FinNum
import IGBlueprint.Lib.N68_1FinDefs
import IGBlueprint.Lib.N68_1FinPul

/-!
# Node 68.1: the principal lift of the shore

`ps u y` is the place in the cover of `u`, over the shore point `y`, which is reached from the opening along the shore. A visit of a bank on the sheet of its
stop over the shore of its stop is a visit of the principal lift (`ps_uniq`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp)
open IGBlueprint.Lib.N67_2Fin (sh sh_mono sh_zero sh_surj sh_in two_arg toH_cis cover_real lap_wp)
open IGBlueprint.Lib.N56_9Fin (stopSet)

variable {u : ℂ} {s : Side} {α y : ℝ}

/-- The principal place over `y`. -/
def ps (u : ℂ) (y : ℝ) : ℝ := if h : ∃ θ ∈ Ioo 0 (2 * π), sh u θ = y then h.choose - 2 * u.arg else 0

theorem ps_spec (hu : u ∈ H) (y : ℝ) : 2 * u.arg + ps u y ∈ Ioo 0 (2 * π) ∧ sh u (2 * u.arg + ps u y) = y := by
  have h : ∃ θ ∈ Ioo 0 (2 * π), sh u θ = y := sh_surj hu y
  unfold ps
  rw [dite_eq_left h, add_sub_cancel]
  exact h.choose_spec

theorem ps_eq (hu : u ∈ H) (h : 2 * u.arg + α ∈ Ioo 0 (2 * π)) (e : sh u (2 * u.arg + α) = y) : α = ps u y := by
  obtain ⟨h1, h2⟩ := ps_spec hu y
  have := (sh_mono hu).injOn h h1 (e.trans h2.symm)
  linarith

theorem ps_zero (hu : u ∈ H) : ps u 0 = 0 := (ps_eq hu (by rw [add_zero]; exact two_arg hu) (by rw [add_zero]; exact sh_zero hu)).symm

theorem ps_mono (hu : u ∈ H) : StrictMono (ps u) := fun a b hab => by
  obtain ⟨h1, h2⟩ := ps_spec hu a
  obtain ⟨h3, h4⟩ := ps_spec hu b
  by_contra hn
  have := (sh_mono hu).monotoneOn h3 h1 (by linarith [not_lt.1 hn])
  rw [h2, h4] at this; linarith

theorem ps_cont (hu : u ∈ H) : Continuous (ps u) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (s := univ) ((ps_mono hu).monotone.monotoneOn _) univ_mem ?_
  obtain ⟨h1, -⟩ := ps_spec hu y
  filter_upwards [isOpen_Ioo.mem_nhds (show ps u y ∈ Ioo (-(2 * u.arg)) (2 * π - 2 * u.arg) from ⟨by linarith [h1.1], by linarith [h1.2]⟩)] with a ha
  exact ⟨_, mem_univ _, (ps_eq hu ⟨by linarith [ha.1], by linarith [ha.2]⟩ rfl).symm⟩

theorem ps_cover (hu : u ∈ H) (y : ℝ) : coverIn u (wp (ps u y)) = realPt y := by
  obtain ⟨h1, h2⟩ := ps_spec hu y
  rw [cover_real, toH_cis h1, h2]

theorem ps_des (hu : u ∈ H) (hy : y ∈ s.opp.ray) : Des s (ps u y) := by
  obtain ⟨h1, -⟩ := ps_spec hu y
  have h2 := two_arg hu
  have h3 := ps_zero hu
  have hm := ps_mono hu
  unfold Des Side.ray at *
  cases s <;> simp only [Side.opp, Side.sign, mem_ofPred_eq] at hy ⊢
  · have := hm (show 0 < y by linarith)
    exact ⟨by linarith, by linarith [h1.2, h2.1]⟩
  · have := hm (show y < 0 by linarith)
    exact ⟨by linarith, by linarith [h1.1, h2.2]⟩

/-- **A visit on the sheet and over the shore of the stop is a visit of the principal place.** -/
theorem ps_uniq (hu : u ∈ H) (hα : Des s α) (hy : y ∈ s.opp.ray) (e : coverIn u (wp α) = realPt y) : α = ps u y := by
  rw [cover_real] at e
  obtain ⟨h1, h2⟩ := sh_in hu hα hy e
  exact ps_eq hu h1 h2

/-- The places over a shore point differ by full turns. -/
theorem ps_turn (hu : u ∈ H) (e : coverIn u (wp α) = realPt y) : ∃ k : ℤ, α = ps u y + k * (2 * π) := by
  rw [← ps_cover hu y, cover_real, cover_real] at e
  have h1 : ∀ θ : ℝ, cis θ ∈ closure D := fun θ => by
    rw [show D = Metric.ball (0:ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have h2 : cis (2 * u.arg + α) = cis (2 * u.arg + ps u y) := by
    have key : ∀ z ∈ closure D, roundIn u (N49_3Fin.toH u z) = pt z := fun z hz => N47_2Fin.roundIn_dth hu (N47_2Fin.mem_cdisc.2 (by
      rwa [show D = Metric.ball (0:ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz))
    exact OnePoint.coe_injective ((key _ (h1 _)).symm.trans ((congrArg _ e).trans (key _ (h1 _))))
  unfold cis at h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨k, ?_⟩
  have h3 := congrArg Complex.im hk
  simp at h3
  linarith

theorem stop_iff (hu : u ∈ H) {w : Word} {v : Sph} (hv : v ∈ closure half) :
    v ∈ stopSet w s.opp (s.select 0 (-1)) u ↔ ∃ y ∈ s.opp.ray, y ∉ w.breaks ∧ v = wp (ps u y) := by
  have hpi := Real.pi_pos
  have hl : ∀ α : ℝ, lapOf (wp α) ∈ Ioo ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1) ↔ Des s α := fun α => by
    rw [lap_wp]
    unfold Des Side.select
    cases s <;> simp only [Side.opp, Side.sign, mem_Ioo] <;> [skip; skip]
    · rw [ite_eq_left trivial, Int.cast_zero, zero_add, div_lt_one (by positivity), one_mul, lt_div_iff₀ (by positivity), zero_mul]
    · rw [ite_eq_right (by simp)]
      push_cast
      rw [lt_div_iff₀ (by positivity), neg_add_cancel, div_lt_iff₀ (by positivity)]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨⟨y, ⟨hy, hb⟩, e⟩, hlap⟩
    have h0 : v ≠ pt 0 := fun h => by
      rw [h, N56_9Fin.coverIn_zero] at e
      have h1 := OnePoint.coe_injective e
      have h2 : 0 < u.im := hu
      rw [← h1] at h2; simp at h2
    have hn : v ∉ half := fun h1 => N59_1Fin.real_not_half y (e ▸ cin_half hu h1)
    have h1 := N57_2Fin.real_of hv hn h0
    have h2 : v = wp ((N59_2Fin.wc v).re : ℝ) := by
      rw [show (((N59_2Fin.wc v).re : ℝ) : ℂ) = N59_2Fin.wc v from Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h1]), N57_2Fin.wp_wc h0]
    rw [h2] at hlap e
    exact ⟨y, hy, hb, by rw [← ps_uniq hu ((hl _).1 hlap) hy e.symm]; exact h2⟩
  · rintro ⟨y, hy, hb, rfl⟩
    exact ⟨⟨y, ⟨hy, hb⟩, (ps_cover hu y).symm⟩, (hl _).2 (ps_des hu hy)⟩

end IGBlueprint.Lib.N68_1Fin
