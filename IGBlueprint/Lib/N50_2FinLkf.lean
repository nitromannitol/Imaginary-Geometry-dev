import IGBlueprint.Lib.N50_2FinLke
import IGBlueprint.Lib.N43_3FinSliCrv

/-!
# Node 50.2, `KerStep`: the word of a cell of the closing chord

`real_val`: an interval of the line which is in the side `s` of the closing chord is in the old shore, where the outward data have the critical value.
`code_val`, `code_crit`: hence the word of a code between the two sides has the law of the critical pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin (outerSteps_valid)
open IGBlueprint.Lib.N47_2FinLaw (Cod Rel tipB)
open IGBlueprint.Lib.N57_2Fin (Jc Gc)
open IGBlueprint.Lib.N63_1Fin (wd Dep ft olS pos arc outC outer chd wd_legal old_facts through_pole ft_eq ft_pole pos_eq pos_ray olS_fin val_old)

variable {K : ℝ} {e : Side → ℝ} {g : HField}

theorem old_sub (he : Dep e) {s : Side} {y : ℝ} (hy : 0 ≤ s.sign * y) (h : ft e s ≠ pole → s.sign * y ≤ s.sign * pos e s) :
    realPt y ∈ (olS e s).trace := by
  by_cases hs : ft e s = pole
  · unfold olS; rw [hs, through_pole, N7_3Fin.alongRay_trace]; exact Or.inr ⟨y, hy, rfl⟩
  · unfold olS; rw [ft_eq hs, (old_facts (pos_ray he hs)).2.2.2]; exact ⟨y, ⟨hy, h hs⟩, rfl⟩

theorem old_bank (h : N63_1Fin.Pre K e g) (s : Side) : (olS e s).trace ⊆ (outC K (e, g) s).trace := by
  rw [N63_1Fin.outC_eq h.dep (h.start s)]
  unfold outer
  rw [N7_3Fin.trace_join ((olS_fin h.dep s).trans (h.start s).symm)]
  exact subset_union_left

theorem exch_neg_inv {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  show exchange (pt (x : ℂ)) = _
  rw [N59_2Fin.exchange_of_ne (by exact_mod_cast hx)]
  show pt _ = pt _
  push_cast; rfl

/-- The sides are in the reversed chord. -/
theorem bank_chd (h : N63_1Fin.Pre K e g) (s : Side) {x : ℝ} (hx : x ≠ 0) (hm : realPt (-x⁻¹) ∈ (outC K (e, g) s).trace) :
    realPt x ∈ (chd K e g).trace := by
  have h1 : (outC K (e, g) s).trace ⊆ ((chd K e g).map exchange).trace := by
    cases s
    · exact h.tri.backL.1
    · exact h.tri.backR.1
  have hTs : ((chd K e g).map exchange).trace = exchange '' (chd K e g).trace := by
    obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (c := chd K e g) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn
    exact hσ.trace
  obtain ⟨p, hp, e1⟩ := hTs ▸ h1 hm
  rw [← exch_neg_inv hx] at e1
  exact N7_1C.exchange_injective e1 ▸ hp

/-- **An interval in a side of the closing chord is in the old shore.** -/
theorem real_val (hK : narrow K) (F : Fct K e g) {s : Side} {a b : ℝ} (hab : a < b) (h : ∀ y ∈ Ioo a b, realPt y ∈ (outC K (e, g) s).trace)
    {S : Set ℝ} (hS : S.Finite) : ∃ y ∈ Ioo a b, y ∉ S ∧ y ≠ 0 ∧ (outS K (wd K e)).value y = -(s.sign * lam K) := by
  have he := F.pre.dep
  have dense : ∀ {J T : Set ℝ}, IsOpen J → J.Nonempty → T.Finite → ∃ y ∈ J, y ∉ T := fun {J T} hJ hJn hT => by
    have h1 := (hT.countable.dense_compl ℝ).inter_open_nonempty J hJ hJn
    obtain ⟨y, h2, h3⟩ := h1
    exact ⟨y, h2, h3⟩
  obtain ⟨y₀, hy₀, hy0⟩ := dense isOpen_Ioo (nonempty_Ioo.2 hab) (finite_singleton (0 : ℝ))
  obtain ⟨s', hs'⟩ := N5_3Fin.ray_cases (x := y₀) hy0
  have hsr : IsOpen s'.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  set J := Ioo a b ∩ s'.ray with hJd
  have hJ : IsOpen J := isOpen_Ioo.inter hsr
  have hJn : J.Nonempty := ⟨y₀, hy₀, hs'⟩
  -- no fresh points
  have c1 : ∀ y ∈ J, ft e s' ≠ pole → s'.sign * y ≤ s'.sign * pos e s' := by
    intro y hy hf
    by_contra hlt
    push Not at hlt
    have hy1 : y ≠ 0 := by
      rintro rfl
      have : 0 < s'.sign * (0 : ℝ) := hy.2
      simp at this
    set O : Set ℝ := {x | x ≠ 0 ∧ -x⁻¹ ∈ J ∧ s'.sign * pos e s' < s'.sign * (-x⁻¹)} with hO
    have hOo : IsOpen O := by
      have hc : ContinuousOn (fun x : ℝ => -x⁻¹) {x | x ≠ 0} := (continuousOn_inv₀.mono fun x hx => hx).neg
      have hG : IsOpen {t : ℝ | s'.sign * pos e s' < s'.sign * t} := isOpen_lt continuous_const (continuous_const.mul continuous_id)
      exact hc.isOpen_inter_preimage isOpen_ne (hJ.inter hG)
    have hOn : O.Nonempty := ⟨-y⁻¹, neg_ne_zero.2 (inv_ne_zero hy1), by rwa [inv_neg, inv_inv, neg_neg], by rwa [inv_neg, inv_inv, neg_neg]⟩
    obtain ⟨x, ⟨hx0, hxJ, hxf⟩, q, rfl⟩ := Rat.isDenseEmbedding_coe_real.dense.inter_open_nonempty O hOo hOn
    have hxr : 0 < s'.sign * (-(q:ℝ)⁻¹) := hxJ.2
    refine F.mis s'.opp q ?_ ?_ (bank_chd F.pre s hx0 (h _ hxJ.1))
    · cases s'
      · have h2 : 0 < (-1 : ℝ) * (-(q:ℝ)⁻¹) := hxr
        show 0 < (1 : ℝ) * (q:ℝ)
        have : 0 < (q:ℝ)⁻¹ := by linarith
        have := inv_pos.1 this; linarith
      · have h2 : 0 < (1 : ℝ) * (-(q:ℝ)⁻¹) := hxr
        show 0 < (-1 : ℝ) * (q:ℝ)
        have : (q:ℝ)⁻¹ < 0 := by linarith
        have := inv_lt_zero.1 this; linarith
    · rw [pos_eq] at hxf
      have hp := pos_ray he hf
      rw [pos_eq] at hp
      cases s'
      · have h2 : 0 < (-1 : ℝ) * (-(q:ℝ)⁻¹) := hxr
        have h3 : (-1 : ℝ) * -(e .right)⁻¹ < (-1 : ℝ) * (-(q:ℝ)⁻¹) := hxf
        have h4 : 0 < (-1 : ℝ) * -(e .right)⁻¹ := hp
        have h5 := inv_strictAnti₀ (by linarith : 0 < (e .right)⁻¹) (by linarith : (e .right)⁻¹ < (q:ℝ)⁻¹)
        rw [inv_inv, inv_inv] at h5
        show (1 : ℝ) * (q:ℝ) < |e .right|
        rw [abs_of_nonneg he.right]; linarith
      · have h2 : 0 < (1 : ℝ) * (-(q:ℝ)⁻¹) := hxr
        have h3 : (1 : ℝ) * -(e .left)⁻¹ < (1 : ℝ) * (-(q:ℝ)⁻¹) := hxf
        have h4 : 0 < (1 : ℝ) * -(e .left)⁻¹ := hp
        have h5 := inv_strictAnti₀ (by linarith : 0 < -(e .left)⁻¹) (by linarith : -(e .left)⁻¹ < -(q:ℝ)⁻¹)
        rw [← inv_neg, ← inv_neg, inv_inv, inv_inv] at h5
        show (-1 : ℝ) * (q:ℝ) < |e .left|
        rw [abs_of_nonpos he.left]; linarith
  -- the side is the side of the interval
  have c2 : s' = s := by
    by_contra hne
    obtain ⟨u, v, huv, hsub⟩ : ∃ u v : ℝ, u < v ∧ Icc u v ⊆ J := by
      obtain ⟨y, hy⟩ := hJn
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJ y hy
      refine ⟨y - ε / 2, y + ε / 2, by linarith, fun z hz => hb ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
    have h1 : ∀ t : Side, (linePiece u v).trace ⊆ (outC K (e, g) t).trace := by
      rw [(N43_3Fin.line_facts huv).2.2.2]
      rintro t _ ⟨y, hy, rfl⟩
      have hyJ := hsub hy
      by_cases ht : t = s
      · rw [ht]; exact h y hyJ.1
      · have : t = s' := by cases t <;> cases s <;> cases s' <;> simp_all
        rw [this]; exact old_bank F.pre s' (old_sub he (le_of_lt hyJ.2) (c1 y hyJ))
    exact F.pre.tri.noArc _ (N43_3Fin.line_facts huv).1 (subset_inter (h1 .left) (h1 .right))
  subst c2
  obtain ⟨y, hy, hyT⟩ := dense hJ hJn (hS.union (finite_singleton (pos e s')))
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : 0 < s'.sign * (0 : ℝ) := hy.2
    simp at this
  refine ⟨y, hy.1, fun h1 => hyT (Or.inl h1), hy0, val_old hK he hy.2 fun hf => lt_of_le_of_ne (c1 y hy hf) fun h2 => hyT (Or.inr ?_)⟩
  exact mul_left_cancel₀ (N7_3Fin.sign_ne s') h2

theorem cod_cont (c : Cod) : ContinuousOn c.f (closure H) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine c.1.2.continuous.congr fun z => ?_
  show c.1.2 z = c.f z
  rw [Cod.f, dite_eq_left z.2]

/-- **The outward data of the word of a code.** -/
theorem code_val (hK : narrow K) (F : Fct K e g) {n : ℕ} {c : Cod}
    (hc : Rel K (N64_2Fin.base K (wd K e)) (outC K (e, g) .left) (outC K (e, g) .right) n c) {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hxc : x ∉ (c.v.outerSteps K).changes) : (c.v.outerSteps K).value x = -(s.sign * lam K) := by
  have hsr : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hsr.inter (Finset.finite_toSet (c.v.outerSteps K).changes).isClosed.isOpen_compl) x ⟨hx, hxc⟩
  have hsub : Icc (x - ε / 2) (x + ε / 2) ⊆ s.ray ∩ ((c.v.outerSteps K).changes : Set ℝ)ᶜ := fun z hz => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
  have hxI : x ∈ Icc (x - ε / 2) (x + ε / 2) := ⟨by linarith, by linarith⟩
  have hd : Disjoint (Icc (x - ε / 2) (x + ε / 2)) ((c.v.outerSteps K).changes : Set ℝ) := disjoint_left.2 fun z hz h1 => (hsub hz).2 h1
  rcases hc.wrd s (x - ε / 2) (x + ε / 2) (by linarith) (fun z hz => (hsub hz).1) hd with h1 | ⟨-, h1⟩
  · set φ : ℝ → ℝ := fun t => (c.f t).re with hφ
    have hcl : ∀ t : ℝ, (t : ℂ) ∈ closure H := fun t => N47_2FinLaw.real_cl t
    have hfc : ContinuousOn φ (Icc (x - ε / 2) (x + ε / 2)) :=
      Complex.continuous_re.comp_continuousOn ((cod_cont c).comp Complex.continuous_ofReal.continuousOn fun t _ => hcl t)
    have hne : φ (x - ε / 2) ≠ φ (x + ε / 2) := fun h2 => by
      have i1 := h1 (x - ε / 2) ⟨le_rfl, by linarith⟩
      have i2 := h1 (x + ε / 2) ⟨by linarith, le_rfl⟩
      have h3 : c.f ((x - ε / 2 : ℝ) : ℂ) = c.f ((x + ε / 2 : ℝ) : ℂ) := Complex.ext h2 (i1.1.trans i2.1.symm)
      have h4 := hc.inj (N47_2Fin.real_cl _) (N47_2Fin.real_cl _) ((hc.val _ (hcl _)).trans ((congrArg pt h3).trans (hc.val _ (hcl _)).symm))
      have h5 := N7_3Fin.realPt_inj h4
      linarith
    have hlt : min (φ (x - ε / 2)) (φ (x + ε / 2)) < max (φ (x - ε / 2)) (φ (x + ε / 2)) := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hiv : ∀ y ∈ Ioo (min (φ (x - ε / 2)) (φ (x + ε / 2))) (max (φ (x - ε / 2)) (φ (x + ε / 2))), ∃ t ∈ Icc (x - ε / 2) (x + ε / 2), φ t = y :=
      fun y hy => by
        have h2 := intermediate_value_uIcc (f := φ) (a := x - ε / 2) (b := x + ε / 2) (by rwa [uIcc_of_le (by linarith)])
        rw [uIcc_of_le (show x - ε / 2 ≤ x + ε / 2 by linarith)] at h2
        exact h2 ⟨hy.1.le, hy.2.le⟩
    obtain ⟨y, hy, hyc, hy0, hv⟩ := real_val hK F (s := s) hlt (fun y hy => by
      obtain ⟨t, ht, rfl⟩ := hiv y hy
      have h2 : realPt (φ t) = pt (c.f t) := congrArg pt (Complex.ext rfl (h1 t ht).1.symm)
      rw [h2]
      have h3 : 0 < s.sign * t := (hsub ht).1
      cases s
      · exact hc.lft t (by have : 0 < (-1 : ℝ) * t := h3; linarith)
      · exact hc.rgt t (by have : 0 < (1 : ℝ) * t := h3; linarith)) (Finset.finite_toSet ((wd K e).outerSteps K).changes)
    obtain ⟨t, ht, rfl⟩ := hiv y hy
    rw [N47_2FinLaw.valid_const (outerSteps_valid K c.v) isPreconnected_Icc hd x hxI t ht, (h1 t ht).2.2]
    rw [N64_2Fin.base_value hK.1 hy0 hyc, ← N47_2Fin.outS_eq]; exact hv
  · rw [h1 x hxI]; ring

/-- The outward data of the critical pair. -/
theorem crit_val (hK : narrow K) {s : Side} {x : ℝ} (hx : x ∈ s.ray) : ((criticalPair K).outerSteps K).value x = -(s.sign * lam K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hχ := N17_1Fin.chi_crit hK0
  have ho := (N57_2Fin.crit_legal hK).1
  rw [← N47_2Fin.outS_eq]
  have hcum : ∀ (t : Side) {r : ℝ}, 0 ≤ r → (criticalPair K).cum t r = crit K := fun t r hr => by
    unfold criticalPair; rw [N5_3Fin.cum_adjacent _ _ _ hr]; cases t <;> rfl
  cases s
  · have hx' : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
    have h0 : 0 < -x⁻¹ := by have := inv_lt_zero.2 hx'; linarith
    rw [N19_1Cor.outS_neg hx', N19_1Cor.heights_right ho h0.le, hcum .right h0.le, hχ]
    show _ = -((-1 : ℝ) * _); ring
  · have hx' : 0 < x := by have : 0 < (1 : ℝ) * x := hx; linarith
    have h0 : 0 < x⁻¹ := inv_pos.2 hx'
    have hm : -x⁻¹ ∉ (criticalPair K).marks := by
      unfold criticalPair
      rintro (h2 | ⟨i, h2⟩ | ⟨i, h2⟩)
      · linarith
      · have h3 : (0 : ℝ) = -x⁻¹ := by
          have : i = ⟨0, by simp [Word.adjacent]⟩ := Fin.ext (by have := i.2; simp [Word.adjacent] at this; omega)
          subst this; exact h2
        linarith
      · have h3 : (0 : ℝ) = -x⁻¹ := by
          have : i = ⟨0, by simp [Word.adjacent]⟩ := Fin.ext (by have := i.2; simp [Word.adjacent] at this; omega)
          subst this; exact h2
        linarith
    rw [N19_1Cor.outS_pos hx', N19_1Cor.heights_left ho (by linarith) hm, hcum .left (by linarith), hχ]
    show _ = -((1 : ℝ) * _); ring

/-- **The word of a code of the closing chord is critical.** -/
theorem code_crit (hK : narrow K) (F : Fct K e g) {n : ℕ} {c : Cod}
    (hc : Rel K (N64_2Fin.base K (wd K e)) (outC K (e, g) .left) (outC K (e, g) .right) n c) :
    c.v.field K = Jc K ∧ ∀ᵐ h ∂Jc K, jointGraph ((K, c.v), h) = Gc K h := by
  have hK0 : 0 < K := by linarith [hK.1]
  have ho := (N57_2Fin.crit_legal hK).1
  have hinj : Function.Injective fun y : ℝ => -y⁻¹ := fun a b h => inv_injective (neg_injective h)
  have hp : paired K c.v = paired K (criticalPair K) := by
    refine N33_1FinBd.paired_eq_of_heights hK0 hc.leg.1 ho (S := {0} ∪ (fun y : ℝ => -y⁻¹) ⁻¹' ((c.v.outerSteps K).changes : Set ℝ))
      ((finite_singleton _).union ((Finset.finite_toSet _).preimage hinj.injOn)) fun y hy => ?_
    simp only [mem_union, not_or, mem_singleton_iff, mem_preimage, Finset.mem_coe] at hy
    obtain ⟨y0, y1⟩ := hy
    have hx0 : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero y0)
    obtain ⟨s, hs⟩ := N5_3Fin.ray_cases hx0
    have h1 := (code_val hK F hc hs y1).trans (crit_val hK hs).symm
    have e1 : -(-y⁻¹)⁻¹ = y := by rw [inv_neg, inv_inv, neg_neg]
    rw [← N47_2Fin.outS_eq, ← N47_2Fin.outS_eq] at h1
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [N19_1Cor.outS_neg h, N19_1Cor.outS_neg h, e1] at h1; linarith
    · rw [N19_1Cor.outS_pos h, N19_1Cor.outS_pos h, e1] at h1; linarith
  have e1 := N37_3.paired_snd hK0 hc.leg.1
  have e2 := N37_3.paired_snd hK0 ho
  refine ⟨by rw [← e1, hp, e2], ?_⟩
  have h1 := N57_2Fin.graph_ae hK0 hc.leg.1
  rw [hp] at h1
  rw [Jc, ← e2]
  refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun (N47_2FinLaw.meas_joint _) (N57_2Fin.meas_Gc K))).2 ?_
  filter_upwards [h1, N57_2Fin.graph_ae hK0 ho] with p a1 a2
  exact a1.trans a2.symm

end IGBlueprint.Lib.N50_2Fin
