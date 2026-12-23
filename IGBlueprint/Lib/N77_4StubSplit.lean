import IGBlueprint.Lib.N77_4StubStep
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.SphereTopology

/-!
Clause (b) of the deformation of the first half of 77.4: a pair of level zero splits into
the two stubs, a model arc for the first path, and a model arc with two tails for the second.
The model arc of the second path is a cross-cut of the cell of the two walls of the first path
which the model arc of the first path lies on.
-/

noncomputable section

open Set Filter Topology Complex Metric
open InteractingSLE InteractingSLE.WangWu IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N34_4 IGBlueprint.Lib.N77_4
open IGBlueprint.Lib.N62_7Fin (Clk Clocked)
open scoped Real

namespace IGBlueprint.Lib.N77_4S

/-! ### A path in packed coordinates is a proper line -/

theorem line_of_arc {ω : ℝ → ℂ} (hc : ContinuousOn ω (Icc 0 1)) (hi : InjOn ω (Icc 0 1))
    (h0 : ω 0 = -1) (h1 : ω 1 = 1) (hD : ∀ t ∈ Ioo (0 : ℝ) 1, ω t ∈ N29_5Fin.Diam) :
    ∃ g : ℝ → ℂ, ProperLine g ∧ (∀ t ∈ Icc (0 : ℝ) 1, N29_5Fin.lineArc g t = ω t) ∧
      ∀ x, g x = N29_5Fin.unpk (ω (logistic x)) := by
  set g : ℝ → ℂ := fun x => N29_5Fin.unpk (ω (logistic x)) with hg
  have lI : ∀ x, logistic x ∈ Icc (0 : ℝ) 1 := fun x => Ioo_subset_Icc_self (logistic_mem x)
  have hpk : ∀ x, N29_5Fin.pk (g x) = ω (logistic x) := fun x =>
    N29_5Fin.pk_unpk (hD _ (logistic_mem x))
  have hre : ∀ x, IGBlueprint.squeeze (g x).re = (ω (logistic x)).re := fun x => by
    rw [← hpk x]; simp [N29_5Fin.pk]
  have gc : Continuous g :=
    N29_5Fin.continuousOn_unpk.comp_continuous (hc.comp_continuous continuous_logistic lI)
      fun x => hD _ (logistic_mem x)
  have gi : Function.Injective g := by
    intro x y e
    have h : ω (logistic x) = ω (logistic y) := by rw [← hpk x, ← hpk y, e]
    have h' := congrArg logit (hi (lI x) (lI y) h)
    rwa [logit_logistic, logit_logistic] at h'
  have lo : Tendsto (Complex.re ∘ g) atBot atBot := by
    refine tendsto_atBot.2 fun M => ?_
    have h1' : Tendsto logistic atBot (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_logistic_atBot, Eventually.of_forall lI⟩
    have h2 := ((Complex.continuous_re.tendsto _).comp
      ((hc 0 (left_mem_Icc.2 zero_le_one)).tendsto.comp h1'))
    rw [h0] at h2
    have h3 : (-1 : ℂ).re < IGBlueprint.squeeze M := by
      have := (abs_lt.1 (N29_5Fin.abs_squeeze_lt M)).1
      simpa using this
    filter_upwards [h2.eventually_lt_const h3] with x hx
    have : IGBlueprint.squeeze (g x).re < IGBlueprint.squeeze M := by rw [hre x]; exact hx
    exact (N29_5Fin.strictMono_squeeze.lt_iff_lt.1 this).le
  have hi' : Tendsto (Complex.re ∘ g) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have h1' : Tendsto logistic atTop (𝓝[Icc 0 1] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_logistic_atTop, Eventually.of_forall lI⟩
    have h2 := ((Complex.continuous_re.tendsto _).comp
      ((hc 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp h1'))
    rw [h1] at h2
    have h3 : IGBlueprint.squeeze M < (1 : ℂ).re := by
      have := (abs_lt.1 (N29_5Fin.abs_squeeze_lt M)).2
      simpa using this
    filter_upwards [h2.eventually_const_lt h3] with x hx
    have : IGBlueprint.squeeze M < IGBlueprint.squeeze (g x).re := by rw [hre x]; exact hx
    exact (N29_5Fin.strictMono_squeeze.lt_iff_lt.1 this).le
  refine ⟨g, ⟨gc, gi, lo, hi'⟩, fun t ht => ?_, fun _ => rfl⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, N29_5Fin.lineArc_zero, h0]
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h', N29_5Fin.lineArc_one, h1]
  rw [N29_5Fin.lineArc_mid ⟨h, h'⟩, hpk]
  exact congrArg ω (logistic_logit ⟨h, h'⟩)

/-! ### The path of a line, in packed coordinates -/

theorem expPacked_pk (w : ℂ) : expPacked (pt (N29_5Fin.pk w)) = pt (cexp w) := by
  have h1 : (pt (N29_5Fin.pk w) : Sph) ≠ pt (-1) := fun h =>
    N29_5Fin.neg_one_notMem_Diam (OnePoint.coe_injective h ▸ N29_5Fin.pk_mem w)
  have h2 : (pt (N29_5Fin.pk w) : Sph) ≠ pt 1 := fun h =>
    N29_5Fin.one_notMem_Diam (OnePoint.coe_injective h ▸ N29_5Fin.pk_mem w)
  unfold expPacked
  rw [if_neg h1, if_neg h2, N29_5Fin.unpack_pk]

theorem proj_arc (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    proj f t = expPacked (pt (N29_5Fin.lineArc f t)) := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, proj_zero, N29_5Fin.lineArc_zero, expPacked_neg]
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h', proj_one, N29_5Fin.lineArc_one, expPacked_pos]
  rw [proj_mem f ⟨h, h'⟩, N29_5Fin.lineArc_mid ⟨h, h'⟩, expPacked_pk]
  rfl

/-- Join of two curves given by paths (copied to keep the import list small). -/
theorem ofFun_join_st {f g : ℝ → Sph} (hf : ContinuousOn f unitInterval) (hg : ContinuousOn g unitInterval)
    (h : f 1 = g 0) : (Curve.ofFun f).join (Curve.ofFun g) =
      Curve.ofFun fun t => if t ≤ 1/2 then f (2*t) else g (2*t-1) := by
  obtain ⟨φ, hφm, hφs, hφ⟩ := N5_2Fin.exists_clock hf
  obtain ⟨ψ, hψm, hψs, hψ⟩ := N5_2Fin.exists_clock hg
  have hφc : Continuous φ := hφm.continuous_of_surjective hφs
  have hψc : Continuous ψ := hψm.continuous_of_surjective hψs
  have end0 : ∀ {χ : unitInterval → unitInterval}, Monotone χ → Function.Surjective χ → χ 0 = 0 := by
    intro χ hm hs
    obtain ⟨x, hx⟩ := hs 0
    exact le_antisymm ((hm (unitInterval.nonneg' : 0 ≤ x)).trans_eq hx) unitInterval.nonneg'
  have end1 : ∀ {χ : unitInterval → unitInterval}, Monotone χ → Function.Surjective χ → χ 1 = 1 := by
    intro χ hm hs
    obtain ⟨x, hx⟩ := hs 1
    exact le_antisymm unitInterval.le_one' (hx.symm.trans_le (hm (unitInterval.le_one' : x ≤ 1)))
  set a := Curve.ofFun f
  set b := Curve.ofFun g
  have ha1 : a.run 1 = f 1 := by
    have h1 := hφ 1
    rwa [end1 hφm hφs] at h1
  have hb0 : b.run 0 = g 0 := by
    have h1 := hψ 0
    rwa [end0 hψm hψs] at h1
  have hab : a.finish = b.start := ha1.trans (h.trans hb0.symm)
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  have hPm : Monotone P := monotone_projIcc _
  let χ : ℝ → ℝ := fun t => ((φ (P (2*t)) : ℝ) + (ψ (P (2*t-1)) : ℝ))/2
  have hχc : Continuous χ :=
    ((continuous_subtype_val.comp (hφc.comp (hP.comp (continuous_const.mul continuous_id)))).add
      (continuous_subtype_val.comp (hψc.comp (hP.comp ((continuous_const.mul continuous_id).sub
        continuous_const))))).div_const 2
  have hχm : Monotone χ := fun x y hxy => by
    have h1 : (φ (P (2*x)) : ℝ) ≤ φ (P (2*y)) := hφm (hPm (by linarith))
    have h2 : (ψ (P (2*x-1)) : ℝ) ≤ ψ (P (2*y-1)) := hψm (hPm (by linarith))
    show (_+_)/2 ≤ (_+_)/2
    linarith
  have hχI : ∀ x ∈ unitInterval, χ x ∈ unitInterval := fun x _ => by
    have h1 := (φ (P (2*x))).2
    have h2 := (ψ (P (2*x-1))).2
    exact ⟨div_nonneg (add_nonneg h1.1 h2.1) zero_le_two, by
      show (_+_)/2 ≤ (1:ℝ)
      linarith [h1.2, h2.2]⟩
  have hP0 : ∀ x : ℝ, x ≤ 0 → P x = 0 := fun x hx => projIcc_of_le_left _ hx
  have hP1 : ∀ x : ℝ, 1 ≤ x → P x = 1 := fun x hx => projIcc_of_right_le _ hx
  have h0 : χ 0 = 0 := by
    show ((φ (P (2*0)) : ℝ) + (ψ (P (2*0-1)) : ℝ))/2 = 0
    rw [hP0 _ (by norm_num), hP0 _ (by norm_num), end0 hφm hφs, end0 hψm hψs]; simp
  have h1 : χ 1 = 1 := by
    show ((φ (P (2*1)) : ℝ) + (ψ (P (2*1-1)) : ℝ))/2 = 1
    rw [hP1 _ (by norm_num), hP1 _ (by norm_num), end1 hφm hφs, end1 hψm hψs]; norm_num
  rw [N1_1J.join_eq, ← N5_2.ofFun_comp (N1_1J.continuous_joinF hab).continuousOn hχI hχc.continuousOn
    (hχm.monotoneOn _) h0 h1]
  refine N5_2.ofFun_congr fun x hx => ?_
  show (if χ x ≤ 1/2 then a.run (2*χ x) else b.run (2*χ x-1)) = _
  by_cases hx2 : x ≤ 1/2
  · have e1 : χ x = (φ (P (2*x)) : ℝ)/2 := by
      show ((φ (P (2*x)) : ℝ) + (ψ (P (2*x-1)) : ℝ))/2 = _
      rw [hP0 (2*x-1) (by linarith), end0 hψm hψs]; simp
    have h2 := (φ (P (2*x))).2.2
    have e2 : ((P (2*x) : unitInterval) : ℝ) = 2*x :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (⟨by linarith [hx.1], by linarith⟩ : 2*x ∈ Icc (0:ℝ) 1))
    rw [ite_eq_left hx2, ite_eq_left (by rw [e1]; linarith), e1,
      show 2*((φ (P (2*x)) : ℝ)/2) = φ (P (2*x)) by ring, hφ, e2]
  · rw [not_le] at hx2
    have e1 : χ x = (1+(ψ (P (2*x-1)) : ℝ))/2 := by
      show ((φ (P (2*x)) : ℝ) + (ψ (P (2*x-1)) : ℝ))/2 = _
      rw [hP1 (2*x) (by linarith), end1 hφm hφs]; simp
    have h2 := (ψ (P (2*x-1))).2.1
    have e2 : ((P (2*x-1) : unitInterval) : ℝ) = 2*x-1 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one
        (⟨by linarith, by linarith [hx.2]⟩ : 2*x-1 ∈ Icc (0:ℝ) 1))
    have e3 : b.run (ψ (P (2*x-1))) = g (2*x-1) := by rw [hψ, e2]
    rw [ite_eq_right (not_le.2 hx2)]
    split_ifs with h3
    · have h4 : (ψ (P (2*x-1)) : ℝ) = 0 := le_antisymm (by rw [e1] at h3; linarith) h2
      rw [e1, h4, show 2*((1+(0:ℝ))/2) = 1 by norm_num, ha1, h, ← hb0, ← e3, h4]
    · rw [e1, show 2*((1+(ψ (P (2*x-1)) : ℝ))/2)-1 = ψ (P (2*x-1)) by ring, e3]

/-! ### Cutting a path in three -/

theorem join_three {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) {a b : ℝ} (h0 : 0 ≤ a)
    (hab : a ≤ b) (h1 : b ≤ 1) :
    ((Curve.ofFun fun r => F (a * r)).join (Curve.ofFun fun r => F (a + (b - a) * r))).join
      (Curve.ofFun fun r => F (b + (1 - b) * r)) = Curve.ofFun F := by
  have m : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
      ContinuousOn (fun r => F (c + (d - c) * r)) (Icc (0 : ℝ) 1) := by
    intro c d c0 cd d1
    refine hF.comp (by fun_prop) fun r hr => ?_
    have e0 : 0 ≤ (d - c) * r := mul_nonneg (by linarith) hr.1
    have e1 : (d - c) * r ≤ d - c := mul_le_of_le_one_right (by linarith) hr.2
    exact ⟨by linarith, by linarith⟩
  have c1 : ContinuousOn (fun r => F (a * r)) (Icc (0 : ℝ) 1) := by
    simpa using m 0 a le_rfl h0 (hab.trans h1)
  have c2 := m a b h0 hab h1
  have c3 := m b 1 (h0.trans hab) h1 le_rfl
  set G : ℝ → Sph := fun t => if t ≤ 1 / 2 then F (a * (2 * t)) else F (a + (b - a) * (2 * t - 1))
    with hG
  have j1 : (Curve.ofFun fun r => F (a * r)).join (Curve.ofFun fun r => F (a + (b - a) * r))
      = Curve.ofFun G :=
    ofFun_join_st c1 c2 (by simp)
  have gc : ContinuousOn G (Icc (0 : ℝ) 1) := by
    have h : ContinuousOn (fun t : ℝ => F (if t ≤ 1 / 2 then a * (2 * t)
        else a + (b - a) * (2 * t - 1))) (Icc (0 : ℝ) 1) := by
      refine hF.comp (Continuous.continuousOn ?_) fun t ht => ?_
      · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
          fun t ht => ?_
        have : t = 1 / 2 := ht
        subst this; ring
      · show (if t ≤ 1 / 2 then a * (2 * t) else a + (b - a) * (2 * t - 1)) ∈ Icc (0 : ℝ) 1
        split_ifs with h
        · have e0 : 0 ≤ a * (2 * t) := mul_nonneg h0 (by linarith [ht.1])
          have e1 : a * (2 * t) ≤ a := mul_le_of_le_one_right h0 (by linarith)
          exact ⟨e0, by linarith⟩
        · have e0 : 0 ≤ (b - a) * (2 * t - 1) :=
            mul_nonneg (by linarith) (by linarith [not_le.1 h])
          have e1 : (b - a) * (2 * t - 1) ≤ b - a :=
            mul_le_of_le_one_right (by linarith) (by linarith [ht.2])
          exact ⟨by linarith, by linarith⟩
    refine h.congr fun t _ => ?_
    simp only [hG, apply_ite F]
  have G1 : G 1 = F b := by
    have : ¬(1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hG, if_neg this]
    congr 1; ring
  rw [j1, ofFun_join_st gc c3 (by rw [G1]; simp)]
  set φ : ℝ → ℝ := fun t => if t ≤ 1 / 2 then
      (if t ≤ 1 / 4 then a * (4 * t) else a + (b - a) * (4 * t - 1))
    else b + (1 - b) * (2 * t - 1) with hφ
  have φc : Continuous φ := by
    have i : Continuous fun t : ℝ => if t ≤ 1 / 4 then a * (4 * t)
        else a + (b - a) * (4 * t - 1) := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun t ht => ?_
      have : t = 1 / 4 := ht
      subst this; ring
    refine Continuous.if_le i (by fun_prop) continuous_id continuous_const fun t ht => ?_
    have : t = 1 / 2 := ht
    subst this; norm_num
  have φ0 : φ 0 = 0 := by norm_num [hφ]
  have φ1 : φ 1 = 1 := by norm_num [hφ]
  have φm : Monotone φ := by
    intro s t hst
    have k1 : ∀ x y : ℝ, x ≤ y → a * x ≤ a * y := fun x y h => mul_le_mul_of_nonneg_left h h0
    have k2 : ∀ x y : ℝ, x ≤ y → (b - a) * x ≤ (b - a) * y := fun x y h =>
      mul_le_mul_of_nonneg_left h (by linarith)
    have k3 : ∀ x y : ℝ, x ≤ y → (1 - b) * x ≤ (1 - b) * y := fun x y h =>
      mul_le_mul_of_nonneg_left h (by linarith)
    have low : ∀ t : ℝ, t ≤ 1 / 4 → φ t = a * (4 * t) := fun t h => by
      have h' : t ≤ 1 / 2 := by linarith
      simp only [hφ, if_pos h', if_pos h]
    have mid : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 1 / 2 → φ t = a + (b - a) * (4 * t - 1) := fun t h h' => by
      rcases eq_or_lt_of_le h with e | e
      · rw [low t e.symm.le, ← e]; ring
      · simp only [hφ, if_pos h', if_neg (not_le.2 e)]
    have high : ∀ t : ℝ, 1 / 2 ≤ t → φ t = b + (1 - b) * (2 * t - 1) := fun t h => by
      rcases eq_or_lt_of_le h with e | e
      · rw [mid t (by linarith) e.symm.le, ← e]; ring
      · simp only [hφ, if_neg (not_le.2 e)]
    have A : MonotoneOn φ (Iic (1 / 4)) := fun x hx y hy h => by
      rw [low x hx, low y hy]; exact k1 _ _ (by linarith)
    have B : MonotoneOn φ (Icc (1 / 4) (1 / 2)) := fun x hx y hy h => by
      rw [mid x hx.1 hx.2, mid y hy.1 hy.2]
      linarith [k2 (4 * x - 1) (4 * y - 1) (by linarith)]
    have C : MonotoneOn φ (Ici (1 / 2)) := fun x hx y hy h => by
      rw [high x hx, high y hy]
      linarith [k3 (2 * x - 1) (2 * y - 1) (by linarith)]
    have AB : MonotoneOn φ (Iic (1 / 2)) := by
      have := A.union_right B isGreatest_Iic (isLeast_Icc (by norm_num))
      rwa [Iic_union_Icc_eq_Iic (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)] at this
    exact (AB.Iic_union_Ici C) hst
  have clk : Clk φ := by
    refine ⟨φm.monotoneOn _, fun t ht => ?_, ?_⟩
    · exact ⟨φ0 ▸ φm ht.1, φ1 ▸ φm ht.2⟩
    · have := intermediate_value_Icc (zero_le_one' ℝ) φc.continuousOn
      rwa [φ0, φ1] at this
  refine N62_7Fin.ofFun_reparam hF clk fun t ht => ?_
  by_cases h : t ≤ 1 / 2
  · rw [if_pos h]
    by_cases h' : t ≤ 1 / 4
    · have e : 2 * t ≤ 1 / 2 := by linarith
      have v : φ t = a * (4 * t) := by simp only [hφ, if_pos h, if_pos h']
      rw [v]
      simp only [hG, if_pos e]
      congr 1; ring
    · have e : ¬2 * t ≤ 1 / 2 := fun c => h' (by linarith)
      have v : φ t = a + (b - a) * (4 * t - 1) := by simp only [hφ, if_pos h, if_neg h']
      rw [v]
      simp only [hG, if_neg e]
      congr 1; ring
  · rw [if_neg h]
    have v : φ t = b + (1 - b) * (2 * t - 1) := by simp only [hφ, if_neg h]
    rw [v]

/-! ### A cell whose boundary stays on a stub is not met from outside -/

/-- The cell of packed coordinates, seen in the sphere, is not met by the component of `x` in the
complement of a set which holds its boundary. -/
theorem cell_hidden {J : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve J)
    (hA : closure (jordanIn J) ⊆ N29_5Fin.Diam ∪ {1, -1})
    (hin : jordanIn J ⊆ N29_5Fin.Diam)
    (hE : ContinuousOn (fun w : ℂ => expPacked (pt w)) (closure (jordanIn J)))
    (ho : IsOpen ((fun w : ℂ => expPacked (pt w)) '' jordanIn J))
    {T : Set Sph} (hT : IsClosed T) (hJT : (fun w : ℂ => expPacked (pt w)) '' J ⊆ T)
    (hdis : Disjoint ((fun w : ℂ => expPacked (pt w)) '' jordanIn J) T)
    {x : Sph} (hx : x ∉ T) (hxV : x ∉ (fun w : ℂ => expPacked (pt w)) '' jordanIn J) :
    Disjoint ((fun w : ℂ => expPacked (pt w)) '' jordanIn J) (connectedComponentIn Tᶜ x) := by
  set E : ℂ → Sph := fun w => expPacked (pt w) with hEd
  set C := connectedComponentIn Tᶜ x with hC
  refine Set.disjoint_left.2 fun y hy hyC => hxV ?_
  have hcl : closure (E '' jordanIn J) ⊆ E '' jordanIn J ∪ T := by
    have hcomp : IsCompact (closure (jordanIn J)) := (isBounded_jordanIn hJ).isCompact_closure
    have h1 : closure (E '' jordanIn J) ⊆ E '' closure (jordanIn J) :=
      closure_minimal (image_mono subset_closure) (hcomp.image_of_continuousOn hE).isClosed
    refine h1.trans ?_
    rw [closure_jordanIn hJ, image_union]
    exact union_subset_union_right _ hJT
  have hsub : C ⊆ E '' jordanIn J := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
      ⟨y, hyC, hy⟩ fun z hz => ?_
    rcases hcl hz.1 with h | h
    · exact h
    · exact absurd h (connectedComponentIn_subset _ _ hz.2)
  exact hsub (mem_connectedComponentIn hx)

end IGBlueprint.Lib.N77_4S
