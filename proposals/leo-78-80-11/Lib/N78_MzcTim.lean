import IGBlueprint.Lib.N78_Bon
import IGBlueprint.Lib.N78_FlfFinLog
import IGBlueprint.Lib.N77_5FinFstLenLft

/-!
# Node 78.1, `cx_mass`, the lens step: a line is at a point of the paths finitely often

`line_times`: on `Base` each observed line passes a given point of the two paths at finitely many times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzc

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N77_5FinFst.Len (Clk ex exists_clk inner)

attribute [-instance] IGBlueprint.curveTopology

/-- A path with a lift passes each point finitely often. -/
theorem lift_times {b : Passage} {X : Curve} (h : b.lifts X) {q : Sph} (h0 : q ≠ pt 0) (h1 : q ≠ pole) : {t ∈ Icc (0 : ℝ) 1 | X.run t = q}.Finite := by
  obtain ⟨φ, ψ, hc⟩ := exists_clk h
  have hp : N29_1.ProperLine b.pos := (N77_2Fin.proper_of_line h.1).1
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
  have hz : z ≠ 0 := fun e => h0 (by rw [e]; rfl)
  -- the heights are bounded
  have hS : {r : ℝ | Complex.exp (b.pos r) = z}.Finite := by
    obtain ⟨M, hM⟩ := hp.exists_im_bound (Complex.log z).re (Complex.log z).re
    have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    obtain ⟨K, hK⟩ := exists_nat_gt ((M + |(Complex.log z).im|) / fullTurn)
    rw [div_lt_iff₀ hT] at hK
    refine Set.Finite.of_finite_image (f := b.pos) (((Set.finite_Icc (-(K : ℤ)) K).image fun n => deck n (Complex.log z)).subset ?_) hp.inj.injOn
    rintro _ ⟨r, hr, rfl⟩
    have hr : Complex.exp (b.pos r) = z := hr
    obtain ⟨n, hn⟩ := N78_FlfFin.deck_of_exp (hr.trans (Complex.exp_log hz).symm)
    refine ⟨n, ?_, hn.symm⟩
    have e1 : (b.pos r).re = (Complex.log z).re := by rw [hn]; simp [deck]
    have e2 : (b.pos r).im = (Complex.log z).im + fullTurn * n := by rw [hn]; simp [deck]
    have h2 := hM r (by rw [e1]; exact ⟨le_rfl, le_rfl⟩)
    have h3 : |fullTurn * (n : ℝ)| ≤ M + |(Complex.log z).im| := by
      have : fullTurn * (n : ℝ) = (b.pos r).im - (Complex.log z).im := by rw [e2]; ring
      rw [this]; exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos hT] at h3
    have h4 : |(n : ℝ)| < K := by nlinarith
    have h5 := abs_lt.1 h4
    constructor
    · have : (-(K : ℤ) : ℝ) < n := by exact_mod_cast h5.1
      exact_mod_cast this.le
    · have : (n : ℝ) < ((K : ℤ) : ℝ) := by exact_mod_cast h5.2
      exact_mod_cast this.le
  have hS' : {s ∈ Ioo (0 : ℝ) 1 | Complex.exp (b.pos (N29_5Fin.lt s)) = z}.Finite := by
    refine Set.Finite.of_finite_image (f := N29_5Fin.lt) (hS.subset ?_) fun s hs s' hs' e => N29_5Fin.lt_strictMono.injOn hs.1 hs'.1 e
    rintro _ ⟨s, hs, rfl⟩; exact hs.2
  refine (hS'.image φ).subset ?_
  rintro t ⟨ht, he⟩
  have h2 : ex b (ψ t) = pt z := by rw [← hc.run _ (hc.mψ ht), hc.φψ t ht]; exact he
  exact ⟨ψ t, inner (hc.mψ ht) hz h2, hc.φψ t ht⟩

/-- The times of a curve given by a function. -/
theorem fun_times {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) {q : Sph} (h : {t ∈ Icc (0 : ℝ) 1 | F t = q}.Finite) :
    {t ∈ Icc (0 : ℝ) 1 | (Curve.ofFun F).run t = q}.Finite := by
  obtain ⟨κ, K⟩ := N62_7Fin.exists_clocked hF
  refine (h.image κ).subset ?_
  rintro t ⟨ht, he⟩
  obtain ⟨s, hs, rfl⟩ := K.surj ht
  exact ⟨s, ⟨hs, (K.run s hs).symm.trans he⟩, rfl⟩

theorem line_times {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) (i : Bool) {q : Sph} (hq : q ∈ x.1.trace ∪ x.2.trace) (h0 : q ≠ pt 0) :
    {t ∈ Icc (0 : ℝ) 1 | (line e x γ i).run t = q}.Finite := by
  obtain ⟨hp1, hp2, ho, -, -, -, hj, -⟩ := hB
  obtain ⟨-, -, -, ⟨σ, hσ, hinj, hdis⟩, -, -, -, hon, hoff, -, hpole, -⟩ := hj i
  by_cases h1 : q = pole
  · refine (Set.finite_singleton (1 : ℝ)).subset fun t ht => ?_
    rw [← hpole]; exact ⟨ht.1, ht.2.trans h1⟩
  have hq0 : ∀ q : Sph, q ≠ pt 0 → q ≠ pole → {t ∈ Icc (0 : ℝ) 1 | (pr x i).run t = q}.Finite := fun q h0 h1 => by
    cases i
    · exact lift_times ho.1 h0 h1
    · exact lift_times ho.2.1 h0 h1
  -- the auxiliary is on the paths at its end only
  have hA : {t ∈ Icc (0 : ℝ) 1 | (aux e x γ i).run t = q}.Finite := by
    refine (Set.finite_singleton (1 : ℝ)).subset ?_
    rintro t ⟨ht, he⟩
    have h1 : (aux e x γ i).run t = (aux e x γ i).finish := by
      by_contra hne
      exact disjoint_left.1 hoff ⟨⟨t, ht, rfl⟩, hne⟩ (he ▸ hq)
    have h1 : (aux e x γ i).run t = (aux e x γ i).run 1 := h1
    rcases lt_or_ge t σ with h | h
    · exact absurd ⟨1, ⟨hσ.2.le, le_rfl⟩, h1.symm⟩ (disjoint_left.1 hdis ⟨t, ⟨ht.1, h⟩, rfl⟩)
    · exact hinj ⟨h, ht.2⟩ ⟨hσ.2.le, le_rfl⟩ h1
  set v := arrive e x γ i with hv
  obtain ⟨hvI, hve⟩ : v ∈ Icc (0 : ℝ) 1 ∧ (pr x i).run v = (aux e x γ i).finish := N17_2Step.firstTime_spec hon
  have hB : {t ∈ Icc (0 : ℝ) 1 | ((pr x i).part v 1).run t = q}.Finite := by
    refine fun_times (F := fun s => (pr x i).run (v + (1 - v) * s)) ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn ?_
    rcases hvI.2.eq_or_lt with h | h
    · refine Set.finite_empty.subset fun s hs => h1 ?_
      have h2 : (pr x i).run (v + (1 - v) * s) = q := hs.2
      rw [h, sub_self, zero_mul, add_zero] at h2
      rw [← h2]
      cases i
      · exact hp1.2.1
      · exact hp2.2.1
    · refine Set.Finite.of_finite_image (f := fun s => v + (1 - v) * s) ((hq0 q h0 h1).subset ?_) fun a _ b _ hab => ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨⟨by nlinarith [hvI.1, hs.1.1], by nlinarith [hs.1.2]⟩, hs.2⟩
      · have hab : v + (1 - v) * a = v + (1 - v) * b := hab
        exact mul_left_cancel₀ (sub_pos.2 h).ne' (add_left_cancel hab)
  have hst : (aux e x γ i).finish = ((pr x i).part v 1).start := by rw [N1_1J.part_start]; exact hve.symm
  show {t ∈ Icc (0 : ℝ) 1 | ((aux e x γ i).join ((pr x i).part v 1)).run t = q}.Finite
  rw [N1_1J.join_eq]
  refine fun_times (N1_1J.continuous_joinF hst).continuousOn ?_
  refine ((hA.image fun t => t / 2).union (hB.image fun t => (t + 1) / 2)).subset ?_
  rintro s ⟨hs, he⟩
  unfold N1_1J.joinF at he
  split_ifs at he with h
  · exact Or.inl ⟨2 * s, ⟨⟨by linarith [hs.1], by linarith⟩, he⟩, by ring⟩
  · exact Or.inr ⟨2 * s - 1, ⟨⟨by linarith [not_le.1 h], by linarith [hs.2]⟩, he⟩, by ring⟩

end IGBlueprint.Lib.N78_Mzc
