import IGBlueprint.Lib.N50_2FinNct
import IGBlueprint.Lib.N50_2FinRad
import IGBlueprint.Lib.N50_2FinTyp
import IGBlueprint.Lib.N63_3FinACut
import IGBlueprint.Lib.N35_4FinRad

/-!
# Node 50.2, `InnerStep` and `LaterStep`: the path does not run along the real line

`rmis_ae`: the radial path of a clean host meets no point of the circle with a rational angle, except its first point. `no_seg`: hence the lifted path covers no
interval of the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (RT RTm)
open IGBlueprint.Lib.N35_4FinRad (Fine Far measurable_far)
open IGBlueprint.Lib.N47_2Fin (Whole)

variable {d : Host}

/-- The path is at no point of the circle with a rational angle, except its first point. -/
def Mis (r : Radial) : Prop := ∀ (θ : ℚ) (t : ℝ≥0), r.tip t = cis θ → cis θ = r.tip 0

theorem fine_of {r : Radial} (h : Whole r) : Fine r := ⟨h.life, h.valid, h.lim, h.cont⟩

/-- The set of paths. -/
def mset : Set Radial := {r | ∀ (θ : ℚ) (n : ℕ), cis θ = N20_1T.tipM 0 r.W ∨ Far n (cis θ) r}

theorem meas_mset : MeasurableSet mset := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun θ => Measurable.forall fun n => Measurable.or ?_ ?_)
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun measurable_const (N24_1Fin.measurable_tipW _))
  · have h : Measurable fun r : Radial => ((cis (θ : ℝ), r) : ℂ × Radial) := measurable_const.prodMk measurable_id
    have h' : Measurable ((fun p : ℂ × Radial => Far n p.1 p.2) ∘ fun r : Radial => ((cis (θ : ℝ), r) : ℂ × Radial)) := (measurable_far n).comp h
    exact h'

theorem mis_of {r : Radial} (hr : Rgd (0 : ℂ) r ∨ Whole r ∧ N23_1Fin.AllGen r.W) : r ∈ mset ↔ Mis r := by
  obtain ⟨hw, hA⟩ : Whole r ∧ N23_1Fin.AllGen r.W := hr.elim (fun h => ⟨h.whole, h.gen⟩) id
  have h0 : N20_1T.tipM 0 r.W = r.tip 0 := N20_1T.tipM_eq hA.cont (hA.gen0 0)
  constructor
  · intro h θ t e
    obtain ⟨n, hn⟩ := exists_nat_ge t
    rcases h θ n with h1 | h1
    · exact h1.trans h0
    · exact absurd e (((fine_of hw).far_iff n _).1 h1 t hn)
  · intro h θ n
    by_cases h1 : cis θ = r.tip 0
    · exact .inl (h1.trans h0.symm)
    · exact .inr (((fine_of hw).far_iff n _).2 fun t _ e => h1 (h θ t e))

/-- **The path of a clean host meets no rational angle.** -/
theorem rmis_ae (I : Inp) : Every fun d => Mis (RT d.K d.q d.g) := by
  intro K z L R hK hR
  have hK0 : 0 < K := by linarith [hK.1]
  have hE : MeasurableSet {p : ℂ × HField | RTm K p ∈ mset} := (N49_1Fin.meas_RTm hK0) meas_mset
  have hv : ∀ v ∈ H, ∀ᵐ g ∂Word.bare.field K, (v, g) ∈ {p : ℂ × HField | RTm K p ∈ mset} := fun v hv => by
    filter_upwards [N63_3Fin.vis_ae I.h353 hK hv, rset_ae I.h353 hK hv] with g h1 h2
    have h3 := rgd_of h2
    rw [N49_1Fin.RTm_eq hv] at h3
    show RTm K (v, g) ∈ mset
    rw [N49_1Fin.RTm_eq hv]
    refine (mis_of (.inr ⟨h3.whole, h3.gen⟩)).2 fun θ t e => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · exact e.symm
    · exact absurd e (h1.mis θ t (pos_iff_ne_zero.2 ht))
  filter_upwards [tgt_ae I hK hE hv hR, siteStep I K z L R hK hR, rad_ae I K z L R hK hR] with h h1 h2 h3 i j hc
  have h4 : RTm K (_, _) ∈ mset := h1 i j hc
  rw [N49_1Fin.RTm_eq (h2 i j hc).q_mem _] at h4
  exact (mis_of (.inr ⟨(h3 i j hc).whole, (h3 i j hc).gen⟩)).1 h4

/-- A set of the line without gaps and with two points has two rational points at distance less than one. -/
theorem two_rat {S : Set ℝ} (hS : IsPreconnected S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (h : a < b) :
    ∃ p q : ℚ, (p : ℝ) ∈ S ∧ (q : ℝ) ∈ S ∧ (p : ℝ) < q ∧ (q : ℝ) - p < 1 := by
  obtain ⟨p, h1, h2⟩ := exists_rat_btwn h
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn (lt_min h2 (lt_add_one (p : ℝ)))
  have h5 := hS.Icc_subset ha hb
  exact ⟨p, q, h5 ⟨h1.le, h2.le⟩, h5 ⟨(h1.trans h3).le, (h4.trans_le (min_le_left _ _)).le⟩, h3, by
    linarith [h4.trans_le (min_le_right _ _)]⟩

theorem cis_near {p q : ℝ} (h1 : p < q) (h2 : q - p < 1) (e : cis p = cis q) : False := by
  have e' : Complex.exp (p * Complex.I) = Complex.exp (q * Complex.I) := e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e'
  have h3 : p = q + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpi := Real.pi_gt_three
  have a1 : (-1 : ℝ) < n := by by_contra h; nlinarith [not_lt.1 h]
  have a2 : (n : ℝ) < 0 := by by_contra h; nlinarith [not_lt.1 h]
  have a3 : -1 < n := by exact_mod_cast a1
  have a4 : n < 0 := by exact_mod_cast a2
  omega

/-- A real point on the lifted path. -/
theorem real_tip (Rr : Rgd d.q (RT d.K d.q d.g)) {y : ℝ} (hy : y ≠ 0) (h : pt (y : ℂ) ∈ (pth d).trace) :
    ∃ t, (RT d.K d.q d.g).tip t = cis (2 * d.q.arg - y⁻¹) := by
  have ep : pth d = N57_2Fin.liftC (RT d.K d.q d.g) := N57_2Fin.trace_eq Rr.whole Rr.gen _ Rr.start
  obtain ⟨-, -, -, -, h1, h2⟩ := (N57_2Fin.lift_ok Rr.whole Rr.gen d.q Rr.start).1
  rw [← ep] at h1 h2
  have h3 : coverDisk d.q (pt (y : ℂ)) ∈ (RT d.K d.q d.g).path.trace := by
    rw [← h2, N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl h1]; exact ⟨_, h, rfl⟩
  have h4 : coverDisk d.q (pt (y : ℂ)) = pt (cis (2 * d.q.arg - y⁻¹)) := by
    have h5 : pt (y : ℂ) = exchange (pt ((-y⁻¹ : ℝ) : ℂ)) := by
      rw [N59_2Fin.exchange_of_ne (by exact_mod_cast neg_ne_zero.2 (inv_ne_zero hy))]
      congr 1; push_cast; rw [inv_neg, neg_neg, inv_inv]
    rw [h5, N59_2Fin.coverDisk_exchange]
    congr 1
    show Complex.exp _ * _ = Complex.exp _
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h4] at h3
  rcases (fine_of Rr.whole).trace_subset h3 with ⟨t, ht⟩ | h5
  · exact ⟨t, ht⟩
  · exact absurd h5 (Complex.exp_ne_zero _)

/-- **The lifted path covers no interval of the real line.** -/
theorem no_seg (Rr : Rgd d.q (RT d.K d.q d.g)) (hm : Mis (RT d.K d.q d.g)) {v : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn v (Icc a b))
    (hi : InjOn v (Icc a b)) (h0 : ∀ x ∈ Icc a b, v x ≠ 0) (ht : ∀ x ∈ Icc a b, pt (v x : ℂ) ∈ (pth d).trace) : False := by
  set A : ℝ → ℝ := fun x => 2 * d.q.arg - (v x)⁻¹ with hA
  have hAc : ContinuousOn A (Icc a b) := continuousOn_const.sub (hc.inv₀ h0)
  have hS : IsPreconnected (A '' Icc a b) := isPreconnected_Icc.image _ hAc
  have ma : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have mb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hne : A a ≠ A b := fun e => hab.ne (hi ma mb (inv_injective (sub_right_injective e)))
  obtain ⟨p, q, ⟨x, hx, ex⟩, ⟨y, hy, ey⟩, h1, h2⟩ : ∃ p q : ℚ, (p : ℝ) ∈ A '' Icc a b ∧ (q : ℝ) ∈ A '' Icc a b ∧ (p : ℝ) < q ∧ (q : ℝ) - p < 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact two_rat hS ⟨a, ma, rfl⟩ ⟨b, mb, rfl⟩ h
    · exact two_rat hS ⟨b, mb, rfl⟩ ⟨a, ma, rfl⟩ h
  have key : ∀ (θ : ℚ) (x : ℝ), x ∈ Icc a b → A x = θ → cis θ = (RT d.K d.q d.g).tip 0 := fun θ x hx e => by
    obtain ⟨t, h3⟩ := real_tip Rr (h0 x hx) (ht x hx)
    exact hm θ t (h3.trans (congrArg cis e))
  exact cis_near h1 h2 ((key p x hx ex).trans (key q y hy ey).symm)

end IGBlueprint.Lib.N50_2Fin
