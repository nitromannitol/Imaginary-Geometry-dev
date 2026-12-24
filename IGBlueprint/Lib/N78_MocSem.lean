import IGBlueprint.Lib.N62_7FinMeaA
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N62_7FinClo
import IGBlueprint.Lib.ExtWangWuLevelContact
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 78.1, the continuation: the seam of a random slit is measurable, for all `q`

In 62.5 the seam is read from the field, which needs a jump of the boundary values there (`q ≠ 2`). Here it is read from the curve: along each bank, away
from the seam, the last visits of the curve are later and later (`later`). Hence `p ≤ t` if and only if the points right of `t` are visited in order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Clk Clocked exists_clocked)
open IGBlueprint.Lib.N59_2Fin (hf)

/-- After some time the curve visits `y` but not `x`. -/
def Later (A : Curve) (x y : Sph) : Prop := ∃ ρ : ℚ, (ρ : ℝ) ∈ Icc (0:ℝ) 1 ∧ y ∈ A.run '' Icc (ρ : ℝ) 1 ∧ x ∉ A.run '' Icc (ρ : ℝ) 1

theorem Later.asymm {A : Curve} {x y : Sph} (h : Later A x y) (h' : Later A y x) : False := by
  obtain ⟨ρ, -, h1, h2⟩ := h
  obtain ⟨σ, -, h3, h4⟩ := h'
  rcases le_total (ρ : ℝ) σ with h | h
  · exact h2 (image_mono (Icc_subset_Icc_left h) h3)
  · exact h4 (image_mono (Icc_subset_Icc_left h) h1)

/-- The last visits of a piece at the end of the curve are in order. -/
theorem later_of {A : Curve} {B : ℝ → Sph} (hB : ContinuousOn B (Icc 0 1)) (hi : InjOn B (Ioo 0 1)) (h1 : ∀ u ∈ Ioo (0:ℝ) 1, B u ≠ B 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (he : Curve.ofFun B = A.part t 1) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) : Later A (B a) (B b) := by
  have hA : ContinuousOn (fun s => A.run (t + (1 - t) * s)) (Icc 0 1) :=
    (N1_2.continuousOn_run A).comp (by fun_prop) fun s hs => ⟨by nlinarith [hs.1, ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) hs.1], by nlinarith [hs.2, ht.2]⟩
  obtain ⟨φ, hφ⟩ := exists_clocked hB
  obtain ⟨ψ, hψ⟩ := exists_clocked hA
  have hs : StrictMonoOn φ (Icc 0 1) := hφ.strict fun x y hx hxy hy => by
    have m1 : (2 * x + y) / 3 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have m2 : (x + 2 * y) / 3 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    by_cases h : B ((2 * x + y) / 3) = B x
    · refine ⟨(x + 2 * y) / 3, ⟨by linarith, by linarith⟩, fun h' => ?_⟩
      have := hi m1 m2 (h.trans h'.symm)
      linarith
    · exact ⟨_, ⟨by linarith, by linarith⟩, h⟩
  have hrun : ∀ s ∈ Icc (0:ℝ) 1, (Curve.ofFun B).run (ψ s) = A.run (t + (1 - t) * s) := fun s hs => by rw [he]; exact hψ.run s hs
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨(ha.trans hab).le, hb.le⟩
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.le, (hab.trans hb).le⟩
  obtain ⟨sb, hsb, hsb'⟩ := hψ.surj (hφ.maps hb')
  have e1 : A.run (t + (1 - t) * sb) = B b := by rw [← hrun sb hsb, hsb', hφ.run b hb']
  have hne : B a ≠ B b := fun h => hab.ne (hi ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ h)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => hne (by
    obtain ⟨sa, hsa, hsa'⟩ := hψ.surj (hφ.maps ha')
    have e2 : A.run (t + (1 - t) * sa) = B a := by rw [← hrun sa hsa, hsa', hφ.run a ha']
    rw [← e1, ← e2, h]; norm_num)
  set ρ := t + (1 - t) * sb with hρ
  have hρ1 : ρ ∈ Icc (0:ℝ) 1 := ⟨by have := mul_nonneg (sub_nonneg.2 ht.2) hsb.1; linarith [ht.1], by nlinarith [hsb.2]⟩
  have key : ∀ r ∈ Icc ρ 1, A.run r ≠ B a := fun r hr h => by
    have hp : 0 < 1 - t := sub_pos.2 ht1
    set s' := (r - t) / (1 - t) with hs'
    have e3 : t + (1 - t) * s' = r := by rw [hs']; field_simp; ring
    have m1 : sb ≤ s' := by
      rw [hs', le_div_iff₀ hp]; have := hr.1; rw [hρ] at this; linarith
    have m2 : s' ∈ Icc (0:ℝ) 1 := ⟨hsb.1.trans m1, by rw [hs', div_le_one hp]; linarith [hr.2]⟩
    obtain ⟨u, hu, hu'⟩ := hφ.surj (hψ.maps m2)
    have e4 : B u = B a := by rw [← hφ.run u hu, hu', hrun s' m2, e3, h]
    have m3 : b ≤ u := by
      by_contra hn
      have h5 := hs hu hb' (not_le.1 hn)
      rw [hu', ← hsb'] at h5
      exact absurd (hψ.mono hsb m2 m1) (not_le.2 h5)
    rcases hu.2.eq_or_lt with h6 | h6
    · exact h1 a ⟨ha, hab.trans hb⟩ (by rw [← e4, h6])
    · have := hi ⟨ha.trans (hab.trans_le m3), h6⟩ ⟨ha, hab.trans hb⟩ e4
      linarith
  -- a rational time a little earlier
  have hcl : IsClosed (Icc (0:ℝ) 1 ∩ A.run ⁻¹' {B a}) := (N1_2.continuousOn_run A).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hρ0 : 0 < ρ := by
    rcases hρ1.1.eq_or_lt with h | h
    · exfalso
      obtain ⟨sa, hsa, hsa'⟩ := hψ.surj (hφ.maps ha')
      refine key (t + (1 - t) * sa) ⟨?_, ?_⟩ (by rw [← hrun sa hsa, hsa', hφ.run a ha'])
      · rw [← h]; have := mul_nonneg (sub_nonneg.2 ht.2) hsa.1; linarith [ht.1]
      · nlinarith [hsa.2]
    · exact h
  obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl ρ fun h => key ρ ⟨le_rfl, hρ1.2⟩ h.2
  obtain ⟨σ, h3, h4⟩ := exists_rat_btwn (show max 0 (ρ - ε) < ρ from max_lt hρ0 (by linarith))
  have h5 : (0:ℝ) < σ := (le_max_left _ _).trans_lt h3
  have h6 : ρ - ε < σ := (le_max_right _ _).trans_lt h3
  refine ⟨σ, ⟨h5.le, h4.le.trans hρ1.2⟩, ⟨ρ, ⟨h4.le, hρ1.2⟩, e1⟩, ?_⟩
  rintro ⟨r, hr, hr'⟩
  rcases le_or_gt ρ r with h7 | h7
  · exact key r ⟨h7, hr.2⟩ hr'
  · have h8 : r ∈ Metric.ball ρ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1]
    exact hε' h8 ⟨⟨h5.le.trans hr.1, hr.2⟩, hr'⟩

/-- **The order of the last visits on a bank.** -/
theorem later_bank {A : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} (S : Slit A z x e p) (s : Side) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Later A (A.hydroChart (realPt (p + a * (e s - p)))) (A.hydroChart (realPt (p + b * (e s - p)))) := by
  have hne : e s - p ≠ 0 := sub_ne_zero.2 (S.corner_ne s)
  have hr : Continuous fun t : ℝ => realPt (p + t * (e s - p)) :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (by fun_prop)
  have hm : ∀ t : ℝ, realPt (p + t * (e s - p)) ∈ closure half := fun t => N4_5.pt_mem_closure_half (by simp)
  have hB : ContinuousOn (fun t : ℝ => A.hydroChart (realPt (p + t * (e s - p)))) (Icc 0 1) :=
    S.contF.comp hr.continuousOn fun t _ => hm t
  have hin : ∀ t ∈ Ioo (0:ℝ) 1, p + t * (e s - p) ∈ uIoo p (e s) := fun t ht => by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [uIoo_of_gt (by linarith)]; constructor <;> nlinarith [ht.1, ht.2]
    · rw [uIoo_of_lt (by linarith)]; constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨t, ht, he⟩ := S.bank s
  have hfun : (linePiece p (e s)).map A.hydroChart = Curve.ofFun fun t : ℝ => A.hydroChart (realPt (p + t * (e s - p))) :=
    N27_5.map_ofFun_on hr.continuousOn isClosed_closure.isCompact S.contF fun t _ => hm t
  refine later_of hB (fun u hu v hv h => ?_) (fun u hu h => ?_) ht (hfun.symm.trans he.symm) ha hab hb
  · have h1 := N43_3Fin.realPt_injective (S.inj s ⟨_, hin u hu, rfl⟩ ⟨_, hin v hv, rfl⟩ h)
    exact mul_right_cancel₀ hne (add_left_cancel h1)
  · have e1 : p + (1:ℝ) * (e s - p) = e s := by ring
    have h2 : A.hydroChart (realPt (e s)) = realPt x := (S.corner _).2 (by cases s; exacts [.inl rfl, .inr rfl])
    simp only [e1, h2] at h
    have h3 := (S.corner _).1 h
    have h4 := hin u hu
    have h5 := S.mid
    cases s
    · rw [uIoo_of_gt h5.1] at h4
      rcases h3 with h3 | h3 <;> linarith [h4.1, h4.2, h5.2]
    · rw [uIoo_of_lt h5.2] at h4
      rcases h3 with h3 | h3 <;> linarith [h4.1, h4.2, h5.1]

/-- **The seam from the order of the last visits.** -/
theorem seam_le_iff {A : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} (S : Slit A z x e p) (t : ℝ) :
    p ≤ t ↔ ∀ u v : ℚ, t < u → e .left < u → (u : ℝ) < v → (v : ℝ) < e .right → Later A (A.hydroChart (realPt u)) (A.hydroChart (realPt v)) := by
  obtain ⟨m1, m2⟩ := S.mid
  constructor
  · intro h u v h1 _ h3 h4
    have hr : 0 < e .right - p := sub_pos.2 m2
    have := later_bank S .right (a := (u - p) / (e .right - p)) (b := (v - p) / (e .right - p)) (div_pos (by linarith) hr)
      (div_lt_div_of_pos_right (by linarith) hr) ((div_lt_one hr).2 (by linarith))
    rwa [div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne', add_sub_cancel, add_sub_cancel] at this
  · intro h
    by_contra hn
    obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (max_lt (not_le.1 hn) m1)
    obtain ⟨v, hv, hv'⟩ := exists_rat_btwn hu'
    have a1 := h u v ((le_max_left _ _).trans_lt hu) ((le_max_right _ _).trans_lt hu) hv (hv'.trans m2)
    have hl : e .left - p < 0 := sub_neg.2 m1
    have h5 : e .left < u := (le_max_right _ _).trans_lt hu
    have a2 := later_bank S .left (a := (v - p) / (e .left - p)) (b := (u - p) / (e .left - p)) (div_pos_of_neg_of_neg (by linarith) hl)
      ((div_lt_div_right_of_neg hl).2 (by linarith)) ((div_lt_one_of_neg hl).2 (by linarith))
    rw [div_mul_cancel₀ _ hl.ne, div_mul_cancel₀ _ hl.ne, add_sub_cancel, add_sub_cancel] at a2
    exact a1.asymm a2

section Meas

variable {Ω : Type} [MeasurableSpace Ω]

theorem meas_later {c : Ω → Curve} {x y : Ω → Sph} (hc : Measurable c) (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {ω | Later (c ω) (x ω) (y ω)} := by
  have h (ρ : ℚ) (hρ : (ρ : ℝ) ∈ Icc (0:ℝ) 1) {w : Ω → Sph} (hw : Measurable w) : MeasurableSet {ω | w ω ∈ (c ω).run '' Icc (ρ : ℝ) 1} := by
    have h2 : Measurable fun ω => (c ω, ((ρ : ℝ), (1 : ℝ))) := hc.prodMk measurable_const
    have h3 : Measurable fun ω => (c ω).part ρ 1 := CurveMeas.measurable_part.comp h2
    have h4 : Measurable fun ω => (w ω, (c ω).part ρ 1) := hw.prodMk h3
    refine (congrArg MeasurableSet (Set.ext fun ω => ?_)).mp (h4 ExtWangWuLevel.measurableSet_mem_trace_pair)
    show w ω ∈ ((c ω).part ρ 1).trace ↔ w ω ∈ (c ω).run '' Icc (ρ : ℝ) 1
    rw [N15_1.trace_part (c ω) hρ.1 hρ.2 le_rfl]
  have e : {ω | Later (c ω) (x ω) (y ω)} = ⋃ ρ : ℚ, ⋃ _ : (ρ : ℝ) ∈ Icc (0:ℝ) 1, {ω | y ω ∈ (c ω).run '' Icc (ρ : ℝ) 1} ∩ {ω | x ω ∈ (c ω).run '' Icc (ρ : ℝ) 1}ᶜ := by
    ext ω; simp only [mem_iUnion]; exact exists_congr fun ρ => ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun ρ => MeasurableSet.iUnion fun hρ => (h ρ hρ hy).inter (h ρ hρ hx).compl

/-- **The seam of a random slit is measurable.** -/
theorem seam_meas {G : Set Ω} (hG : MeasurableSet G) {c : Ω → Curve} (hc : Measurable c) {R : Ω × ℝ → ℂ} (hR : Measurable R) {l r : Ω → ℝ}
    (hl : Measurable l) (hr : Measurable r) {z : ℂ} {x p : Ω → ℝ} {e : Ω → Side → ℝ} (hS : ∀ ω ∈ G, Slit (c ω) z (x ω) (e ω) (p ω))
    (hRe : ∀ ω ∈ G, ∀ v : ℝ, R (ω, v) = hf (c ω) v) (hlr : ∀ ω ∈ G, l ω = e ω .left ∧ r ω = e ω .right) :
    ∃ s : Ω → ℝ, Measurable s ∧ ∀ ω ∈ G, p ω = s ω := by
  classical
  refine ⟨fun ω => if ω ∈ G then p ω else 0, measurable_of_Iic fun t => ?_, fun ω hω => (ite_eq_left hω).symm⟩
  have hpt : ∀ u : ℚ, Measurable fun ω => pt (R (ω, (u : ℝ))) := fun u =>
    OnePoint.continuous_coe.measurable.comp (hR.comp (measurable_id.prodMk measurable_const))
  let E : Set Ω := ⋂ u : ℚ, ⋂ v : ℚ, {ω | t < (u : ℝ) → l ω < u → (u : ℝ) < v → (v : ℝ) < r ω → Later (c ω) (pt (R (ω, (u : ℝ)))) (pt (R (ω, (v : ℝ))))}
  have hE : MeasurableSet E := MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
    (MeasurableSet.const _).imp ((measurableSet_lt hl measurable_const).imp ((MeasurableSet.const _).imp ((measurableSet_lt measurable_const hr).imp
      (meas_later hc (hpt u) (hpt v)))))
  have e1 : (fun ω => if ω ∈ G then p ω else 0) ⁻¹' Iic t = (G ∩ E) ∪ (Gᶜ ∩ {ω | (0:ℝ) ≤ t}) := by
    ext ω
    by_cases hω : ω ∈ G
    · have h1 : (if ω ∈ G then p ω else 0) = p ω := ite_eq_left hω
      show (if ω ∈ G then p ω else 0) ≤ t ↔ _
      rw [h1, seam_le_iff (hS ω hω) t]
      simp only [mem_union, mem_inter_iff, mem_compl_iff, hω, not_true, false_and, or_false, true_and, E, mem_iInter, mem_ofPred_eq, hRe ω hω, (hlr ω hω).1, (hlr ω hω).2,
        ← (hS ω hω).f_real]
    · have h1 : (if ω ∈ G then p ω else 0) = 0 := ite_eq_right hω
      show (if ω ∈ G then p ω else 0) ≤ t ↔ _
      rw [h1]; simp [hω]
  rw [e1]
  exact (hG.inter hE).union (hG.compl.inter (MeasurableSet.const _))

end Meas

end IGBlueprint.Lib.N78_Moc
