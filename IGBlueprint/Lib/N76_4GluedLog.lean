import IGBlueprint.Lib.N76_4GluedSide

/-!
Node 76.4: logarithms along the seam of one wedge chart take equal values at identified points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Rigid IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric

/-! ## Logarithms along one seam -/

/-- The point of the closed disc which the Cayley transform sends to `y`. -/
def cayI (y : ℝ) : ℂ := ((y:ℂ) - Complex.I) / ((y:ℂ) + Complex.I)

def cay (w : ℂ) : Sph := if w = 1 then pole else pt (Complex.I * (1+w) / (1-w))

def retr (w : ℂ) : ℂ := w / (max 1 ‖w‖ : ℝ)

lemma retr_norm (w : ℂ) : ‖retr w‖ ≤ 1 := by
  have h1 : (0:ℝ) < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold retr
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1.le, div_le_one h1]
  exact le_max_right _ _

lemma retr_of_le {w : ℂ} (h : ‖w‖ ≤ 1) : retr w = w := by
  unfold retr
  rw [max_eq_left h]; simp

lemma retr_cont : Continuous retr := by
  refine continuous_id.div (Complex.continuous_ofReal.comp
    (continuous_const.max continuous_norm)) fun w => ?_
  have h1 : (0:ℝ) < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact Complex.ofReal_ne_zero.2 h1.ne'

lemma add_I_ne (y : ℝ) : (y:ℂ) + Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this

lemma cayI_norm (y : ℝ) : ‖cayI y‖ = 1 := by
  have h : ‖(y:ℂ) - Complex.I‖ = ‖(y:ℂ) + Complex.I‖ := by
    rw [← Complex.norm_conj ((y:ℂ) + Complex.I)]
    simp [sub_eq_add_neg]
  unfold cayI
  rw [norm_div, h, div_self (norm_ne_zero_iff.2 (add_I_ne y))]

lemma cayI_ne_one (y : ℝ) : cayI y ≠ 1 := by
  intro h
  unfold cayI at h
  rw [div_eq_one_iff_eq (add_I_ne y)] at h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma cay_cayI (y : ℝ) : cay (cayI y) = pt y := by
  unfold cay
  rw [if_neg (cayI_ne_one y)]
  congr 1
  have h1 := add_I_ne y
  have h3 : (1:ℂ) - cayI y = 2 * Complex.I / ((y:ℂ) + Complex.I) := by
    unfold cayI; field_simp; ring
  have h4 : (1:ℂ) + cayI y = 2 * (y:ℂ) / ((y:ℂ) + Complex.I) := by
    unfold cayI; field_simp; ring
  rw [h3, h4]
  field_simp

lemma cay_mem (w : ℂ) (h : ‖w‖ ≤ 1) : cay w ∈ closure half := by
  unfold cay
  split_ifs with h1
  · have := pole_mem univ 0 (subset_univ _)
    refine closure_minimal ?_ isClosed_closure this
    rintro _ ⟨y, -, rfl⟩; exact pt_real_mem y
  · refine pt_closure_half ?_
    have hn : 0 < Complex.normSq (1-w) := Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm h1))
    have h2 : Complex.normSq w ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) h
    have e : (Complex.I * (1+w) / (1-w)).im = (1 - Complex.normSq w) / Complex.normSq (1-w) := by
      rw [Complex.div_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.normSq_apply]
      ring
    rw [e]
    exact div_nonneg (by linarith) hn.le

lemma cay_cont : Continuous cay := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 1 with rfl | hw
  swap
  · have h1 : ContinuousAt (fun w : ℂ => pt (Complex.I * (1+w) / (1-w))) w := by
      refine pt_continuous.continuousAt.comp ?_
      exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (Ne.symm hw))
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    simp [cay, hz]
  have h2 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 (OnePoint.infty : Sph)) := by
    rw [← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  have h3 : Tendsto (fun w : ℂ => Complex.I * (1+w) / (1-w)) (𝓝[≠] 1) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hn : Tendsto (fun w : ℂ => ‖Complex.I * (1+w)‖) (𝓝[≠] 1) (𝓝 2) := by
      have : ContinuousAt (fun w : ℂ => ‖Complex.I * (1+w)‖) 1 := by fun_prop
      have e : ‖Complex.I * (1+1)‖ = 2 := by
        rw [norm_mul, Complex.norm_I, one_mul, one_add_one_eq_two]; norm_num
      exact e ▸ this.tendsto.mono_left nhdsWithin_le_nhds
    have hd : Tendsto (fun w : ℂ => ‖1-w‖⁻¹) (𝓝[≠] 1) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : ContinuousAt (fun w : ℂ => ‖1-w‖) 1 := by fun_prop
        have e : ‖(1:ℂ)-1‖ = 0 := by simp
        exact e ▸ this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz))
    refine (hn.pos_mul_atTop two_pos hd).congr fun w => ?_
    rw [norm_div, div_eq_mul_inv]
  have h4 : ContinuousWithinAt cay {1}ᶜ 1 := by
    have : cay 1 = OnePoint.infty := by simp [cay, pole]
    unfold ContinuousWithinAt
    rw [this]
    refine (h2.comp h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [cay, show z ≠ 1 from hz]
  exact continuousWithinAt_compl_self.1 h4

lemma cayI_tendsto_one {X : Type*} {l : Filter X} {f : X → ℝ}
    (hf : Tendsto (fun x => |f x|) l atTop) : Tendsto (fun x => cayI (f x)) l (𝓝 1) := by
  suffices Tendsto cayI (comap (fun y : ℝ => |y|) atTop) (𝓝 1) from
    this.comp (tendsto_comap_iff.2 hf)
  set l := comap (fun y : ℝ => |y|) atTop with hl
  have h : Tendsto (fun y : ℝ => |y|) l atTop := tendsto_comap
  have h1 : Tendsto (fun y : ℝ => ‖(y:ℂ) + Complex.I‖) l atTop := by
    refine tendsto_atTop_mono (fun y => ?_) h
    have := Complex.abs_re_le_norm ((y:ℂ) + Complex.I)
    simpa using this
  have h2 : Tendsto (fun y : ℝ => 2 * Complex.I / ((y:ℂ) + Complex.I)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (h1.inv_tendsto_atTop.const_mul ‖2 * Complex.I‖).congr' ?_ |>.trans (by simp)
    exact Eventually.of_forall fun y => by simp [div_eq_mul_inv]
  have h3 := h2.const_sub 1
  rw [sub_zero] at h3
  refine h3.congr fun y => ?_
  have := add_I_ne y
  unfold cayI; field_simp; ring

lemma cayI_zero : cayI 0 = -1 := by
  unfold cayI
  rw [Complex.ofReal_zero, zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]

lemma cayI_cont : Continuous cayI :=
  (Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.add continuous_const) add_I_ne

/-- The real total over a set of times is the sum of the real lengths. -/
lemma sum_lenR {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (s : Side) (B : Set ℝ)
    [DecidablePred fun t => t ∈ B] (hB : sideMass γ D s B ≠ ⊤) :
    Summable (fun j => if (D j).1 ∈ B then lenR γ D s j else 0) ∧
      (sideMass γ D s B).toReal = ∑' j, if (D j).1 ∈ B then lenR γ D s j else 0 := by
  have hfin : ∀ j, (D j).2.length γ s univ ≠ ⊤ := fun j => len_ne_top (hd.marks j) s
  have e : (fun j => ((if (D j).1 ∈ B then (D j).2.length γ s univ else 0 : ℝ≥0∞)).toReal) =
      fun j => if (D j).1 ∈ B then lenR γ D s j else 0 := by
    funext j; split_ifs <;> simp [lenR]
  have hB' : (∑' j, if (D j).1 ∈ B then (D j).2.length γ s univ else 0) ≠ ⊤ := by
    unfold sideMass at hB; convert hB
  refine ⟨e ▸ ENNReal.summable_toReal hB', ?_⟩
  unfold sideMass
  rw [ENNReal.tsum_toReal_eq fun j => by split_ifs; exacts [hfin j, ENNReal.zero_ne_top]]
  exact tsum_congr fun j => by split_ifs <;> simp [lenR]

namespace Cut

variable {γ : ℝ} {D : BeadSequence} {α : unitInterval → Sph} {c : ℝ → ℝ} {G : ℕ → Sph → Sph}
  {m : ℕ} {x : Side → ℝ} {u0 : ℝ} {v0 : unitInterval}

/-- The increment of a logarithm along one bead does not depend on the shore. -/
lemma bead_log (h : Cut γ D α c G m x u0 v0) (β : ℝ → Sph) (k : Sph → ℂ) (Λ : ℝ → ℂ)
    (hβ : ∀ v ≤ v0, β (c v) = α v) (hΛc : Continuous Λ)
    (hΛ : ∀ y, Complex.exp (Λ y) = k (β y)) (P : Set Sph) (hk : ContinuousOn k P)
    (hk0 : ∀ y ∈ P, k y ≠ 0) (j : ℕ) (hj : (D j).1 < (D m).1)
    (hP : ∀ q ∈ closure half, G j q ∈ P) :
    Λ (befR γ D .right (D j).1) - Λ (befR γ D .left (D j).1) =
      Λ (uptR γ D .right (D j).1) - Λ (uptR γ D .left (D j).1) := by
  have hmem : ∀ w, cay (retr w) ∈ closure half := fun w => cay_mem _ (retr_norm w)
  have hHc : Continuous fun w : ℂ => k (G j (cay (retr w))) :=
    hk.comp_continuous ((h.cont j).comp_continuous (cay_cont.comp retr_cont) hmem)
      fun w => hP _ (hmem w)
  obtain ⟨μ, hμ⟩ := exists_log ⟨_, hHc⟩ fun w => hk0 _ (hP _ (hmem w))
  have key : ∀ s : Side, Λ (uptR γ D s (D j).1) - Λ (befR γ D s (D j).1) =
      μ 1 - μ (-1) := by
    intro s
    set ψ : ℝ → ℂ := fun t => μ (cayI (edge s t)) - Λ (clk γ D j s t) with hψ
    have hedge : Continuous fun t : ℝ => edge s t :=
      (sgn_continuous s).comp Real.continuous_exp
    have hψc : Continuous ψ := (μ.continuous.comp (cayI_cont.comp hedge)).sub
      (hΛc.comp (clk_cont h.data j s))
    have hψ1 : ∀ t, Complex.exp (ψ t - ψ 0) = 1 := by
      have h1 : ∀ t, Complex.exp (μ (cayI (edge s t))) = Complex.exp (Λ (clk γ D j s t)) := by
        intro t
        have h2 := hμ (cayI (edge s t))
        simp only [ContinuousMap.coe_mk] at h2
        rw [h2, retr_of_le (cayI_norm _).le, cay_cayI, hΛ]
        obtain ⟨v, hv, e, ec⟩ := h.chart.bdry j s t
        rw [clk_Ioi h.data] at ec
        have hvv : v ≤ v0 := (h.clock_le hv).1 (by
          rw [ec]
          exact ((clk_between h.data _ _ _).2.le.trans (uptR_le_befR h.data _ hj)).trans
            (h.mid _).1.le)
        rw [e, ← ec, hβ v hvv]
      intro t
      simp [hψ, Complex.exp_sub, h1]
    have hψ0 : ∀ t, ψ t = ψ 0 := by
      intro t
      have := const_of_exp_eq_one (hψc.sub continuous_const) hψ1 t 0
      simpa [sub_eq_zero] using this
    have habs : ∀ t, |edge s t| = Real.exp t := by
      intro t
      unfold edge sgn
      split_ifs <;> simp
    have htop : μ 1 - Λ (uptR γ D s (D j).1) = ψ 0 := by
      have h1 : Tendsto ψ atTop (𝓝 (μ 1 - Λ (uptR γ D s (D j).1))) := by
        refine Tendsto.sub ((μ.continuous.tendsto 1).comp (cayI_tendsto_one ?_))
          ((hΛc.tendsto _).comp (clk_atTop h.data j s))
        simp only [habs]
        exact Real.tendsto_exp_atTop
      refine tendsto_nhds_unique h1 ?_
      exact tendsto_const_nhds.congr fun t => (hψ0 t).symm
    have hbot : μ (-1) - Λ (befR γ D s (D j).1) = ψ 0 := by
      have h0 : Tendsto (fun t => edge s t) atBot (𝓝 0) := by
        have := ((sgn_continuous s).tendsto 0).comp Real.tendsto_exp_atBot
        have e : sgn s 0 = 0 := by unfold sgn; split_ifs <;> simp
        rw [e] at this
        exact this
      have h1 : Tendsto ψ atBot (𝓝 (μ (-1) - Λ (befR γ D s (D j).1))) := by
        have h2 := (cayI_cont.tendsto 0).comp h0
        rw [cayI_zero] at h2
        exact ((μ.continuous.tendsto _).comp h2).sub
          ((hΛc.tendsto _).comp (clk_atBot h.data j s))
      refine tendsto_nhds_unique h1 ?_
      exact tendsto_const_nhds.congr fun t => (hψ0 t).symm
    linear_combination hbot - htop
  linear_combination (key .left) - (key .right)

lemma tendsto_bef (h : Cut γ D α c G m x u0 v0) (s : Side) (t : ℝ) {l : Filter ℝ}
    (ht : Tendsto id l (𝓝 t)) (A : Set ℝ) (hA : ∀ j, ∀ᶠ t' in l, ((D j).1 ∈ Ioo 0 t' ↔
      (D j).1 ∈ A)) (hAs : sideMass γ D s A ≠ ⊤) :
    Tendsto (befR γ D s) l (𝓝 (sideMass γ D s A).toReal) := by
  have e : befR γ D s = fun t' => ∑' j, if (D j).1 ∈ Ioo 0 t' then lenR γ D s j else 0 :=
    funext fun t' => (sum_lenR h.data s _ (Ioo_fin h.data s t')).2
  rw [e, (sum_lenR h.data s A hAs).2]
  have hsum := (sum_lenR h.data s _ (Ioo_fin h.data s (t+1))).1
  refine tendsto_tsum_of_dominated_convergence hsum (fun j => ?_) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hA j] with t' ht'
    simp only [ht']
  · filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one t))] with t' ht' j
    have h0 : 0 ≤ lenR γ D s j := ENNReal.toReal_nonneg
    by_cases hj : (D j).1 ∈ Ioo 0 t'
    · have : (D j).1 ∈ Ioo 0 (t+1) := ⟨hj.1, hj.2.trans ht'⟩
      simp [hj, this, abs_of_nonneg h0]
    · simp only [hj, if_false, norm_zero]
      split_ifs
      exacts [h0, le_rfl]

/-- The totals before a time are a limit of totals up to a bead. -/
lemma bef_pair_mem (h : Cut γ D α c G m x u0 v0) (t : ℝ) (ht : ∃ j, (D j).1 ∈ Ioo 0 t) :
    (befR γ D .left t, befR γ D .right t) ∈ closure {z : ℝ × ℝ | ∃ j, (D j).1 ∈ Ioo 0 t ∧
      z = (uptR γ D .left (D j).1, uptR γ D .right (D j).1)} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have happ : ∀ s, ∃ F : Finset ℕ, befR γ D s t - ε < ∑ j ∈ F,
      (if (D j).1 ∈ Ioo 0 t then lenR γ D s j else 0) := by
    intro s
    have h1 := sum_lenR h.data s _ (Ioo_fin h.data s t)
    have h2 := h1.1.hasSum.eventually (lt_mem_nhds
      (show (∑' j, if (D j).1 ∈ Ioo 0 t then lenR γ D s j else 0) - ε < _ by linarith))
    obtain ⟨F, hF⟩ := h2.exists
    exact ⟨F, lt_of_eq_of_lt (congrArg (· - ε) h1.2) hF⟩
  obtain ⟨F1, h1⟩ := happ .left
  obtain ⟨F2, h2⟩ := happ .right
  obtain ⟨j0, hj0⟩ := ht
  set F := (insert j0 (F1 ∪ F2)).filter (fun j => (D j).1 ∈ Ioo 0 t) with hF
  have hne : F.Nonempty := ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hj0⟩⟩
  obtain ⟨J, hJF, hJ⟩ := F.exists_max_image (fun j => (D j).1) hne
  have hJt := (Finset.mem_filter.1 hJF).2
  refine ⟨_, ⟨J, hJt, rfl⟩, ?_⟩
  have hb : ∀ s (F' : Finset ℕ), F' ⊆ F1 ∪ F2 →
      befR γ D s t - ε < ∑ j ∈ F', (if (D j).1 ∈ Ioo 0 t then lenR γ D s j else 0) →
      befR γ D s t - ε < uptR γ D s (D J).1 ∧ uptR γ D s (D J).1 ≤ befR γ D s t := by
    intro s F' hF' hlt
    refine ⟨lt_of_lt_of_le hlt ?_, uptR_le_befR h.data s hJt.2⟩
    have h3 := sum_lenR h.data s _ (Ioc_fin h.data s (D J).1)
    have hsum := h3.1
    rw [show uptR γ D s (D J).1 = _ from h3.2, ← Finset.sum_filter]
    have hsub : F'.filter (fun j => (D j).1 ∈ Ioo 0 t) ⊆
        F'.filter (fun j => (D j).1 ∈ Ioc 0 (D J).1) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, hj.2.1, hJ j (Finset.mem_filter.2 ⟨?_, hj.2⟩)⟩
      exact Finset.mem_insert_of_mem (hF' hj.1)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun j _ _ => ENNReal.toReal_nonneg) ?_
    rw [Finset.sum_filter]
    refine hsum.sum_le_tsum F' fun j _ => ?_
    split_ifs
    exacts [ENNReal.toReal_nonneg, le_rfl]
  have a1 := hb .left F1 Finset.subset_union_left h1
  have a2 := hb .right F2 Finset.subset_union_right h2
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith [a1.2], by linarith [a1.1]⟩, by linarith [a2.2], by linarith [a2.1]⟩

/-- A logarithm along the first arc takes equal values at identified clock values. -/
lemma log_glue (h : Cut γ D α c G m x u0 v0) (β : ℝ → Sph) (k : Sph → ℂ) (Λ : ℝ → ℂ)
    (hβ : ∀ v ≤ v0, β (c v) = α v) (hΛc : Continuous Λ)
    (hΛ : ∀ y, Complex.exp (Λ y) = k (β y))
    (hβc : Continuous β)
    (hββ : ∀ y ∈ Icc 0 u0, ∀ z ∈ Icc 0 u0, Relation.EqvGen (seamRelation γ D (Ioi 0)) y z →
      β y = β z)
    (P : Set Sph) (hk : ContinuousOn k P)
    (hk0 : ∀ y ∈ P, k y ≠ 0)
    (hP : ∀ j, (D j).1 < (D m).1 → ∀ q ∈ closure half, G j q ∈ P) :
    ∀ a b, seamRelation γ D (Ioi 0) a b → a ≤ u0 → Λ a = Λ b := by
  have htm : 0 < (D m).1 := h.data.pos m
  have hbm : ∀ t ≤ (D m).1, ∀ s, befR γ D s t ∈ Icc 0 u0 := by
    intro t ht s
    refine ⟨ENNReal.toReal_nonneg, le_trans ?_ (h.mid s).1.le⟩
    exact ENNReal.toReal_mono (Ioo_fin h.data s _)
      (sideMass_mono γ D s fun y hy => ⟨hy.1, hy.2.trans_le ht⟩)
  set I := Icc (0:ℝ) (D m).1
  have hcont : ∀ s, ∀ t ∈ I, ContinuousWithinAt (befR γ D s) (Iio t) t := by
    intro s t _
    refine h.tendsto_bef s t (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (Ioo 0 t)
      (fun j => ?_) (Ioo_fin h.data s t)
    by_cases hj : (D j).1 < t
    · filter_upwards [Ioo_mem_nhdsLT hj] with t' ht'
      exact ⟨fun h1 => ⟨h1.1, hj⟩, fun h1 => ⟨h1.1, ht'.1⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with t' ht'
      exact ⟨fun h1 => absurd (h1.2.trans ht') hj, fun h1 => absurd h1.2 hj⟩
  have hright : ∀ s t, Tendsto (befR γ D s) (𝓝[>] t) (𝓝 (uptR γ D s t)) := by
    intro s t
    refine h.tendsto_bef s t (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (Ioc 0 t)
      (fun j => ?_) (Ioc_fin h.data s t)
    by_cases hj : (D j).1 ≤ t
    · filter_upwards [self_mem_nhdsWithin] with t' ht'
      exact ⟨fun h1 => ⟨h1.1, hj⟩, fun h1 => ⟨h1.1, lt_of_le_of_lt hj ht'⟩⟩
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 hj)] with t' ht'
      exact ⟨fun h1 => absurd (h1.2.trans ht'.2) (lt_irrefl _), fun h1 => absurd h1.2 hj⟩
  set δ : ℝ → ℂ := fun t => Λ (befR γ D .right t) - Λ (befR γ D .left t) with hδ
  have hjump : ∀ t < (D m).1, Λ (uptR γ D .right t) - Λ (uptR γ D .left t) = δ t := by
    intro t ht
    by_cases hj : ∃ j, (D j).1 = t ∧ 0 < t
    · obtain ⟨j, rfl, -⟩ := hj
      exact (h.bead_log β k Λ hβ hΛc hΛ P hk hk0 j ht (hP j ht)).symm
    · have e : ∀ s, uptR γ D s t = befR γ D s t := by
        intro s
        unfold uptR befR sideMass
        refine congrArg _ (tsum_congr fun j => ?_)
        have : (D j).1 ∈ Ioc 0 t ↔ (D j).1 ∈ Ioo 0 t := by
          refine ⟨fun h1 => ⟨h1.1, lt_of_le_of_ne h1.2 fun e => hj ⟨j, e, e ▸ h1.1⟩⟩,
            fun h1 => Ioo_subset_Ioc_self h1⟩
        by_cases h1 : (D j).1 ∈ Ioo 0 t
        · simp [this, h1]
        · simp [this, h1]
      simp only [hδ, e]
  have hδc : ContinuousOn δ I := by
    intro t ht
    have hl : ContinuousWithinAt δ (Iio t) t :=
      ((hΛc.tendsto _).comp (hcont .right t ht)).sub ((hΛc.tendsto _).comp (hcont .left t ht))
    rcases eq_or_lt_of_le ht.2 with e | hlt
    · have : ContinuousWithinAt δ (Iic t) t := continuousWithinAt_Iio_iff_Iic.1 hl
      exact this.mono fun y hy => e ▸ hy.2
    · have hr : ContinuousWithinAt δ (Ioi t) t := by
        unfold ContinuousWithinAt
        rw [← hjump t hlt]
        exact ((hΛc.tendsto _).comp (hright .right t)).sub
          ((hΛc.tendsto _).comp (hright .left t))
      exact (continuousAt_iff_continuous_left'_right'.2 ⟨hl, hr⟩).continuousWithinAt
  have hrel : ∀ j, (D j).1 < (D m).1 → β (uptR γ D .left (D j).1) =
      β (uptR γ D .right (D j).1) ∧ ∀ s, uptR γ D s (D j).1 ∈ Icc 0 u0 := by
    intro j hj
    have hu : ∀ s, uptR γ D s (D j).1 ∈ Icc 0 u0 := fun s =>
      ⟨ENNReal.toReal_nonneg, (uptR_le_befR h.data s hj).trans (h.mid s).1.le⟩
    refine ⟨hββ _ (hu _) _ (hu _) (Relation.EqvGen.rel _ _ ?_), hu⟩
    exact subset_closure (s := {z : ℝ × ℝ | ∃ n, (D n).1 ∈ Ioi (0:ℝ) ∧
      (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))})
      ⟨j, h.data.pos j, Or.inr rfl⟩
  have hbrel : ∀ t ≤ (D m).1, β (befR γ D .left t) = β (befR γ D .right t) := by
    intro t ht
    by_cases hj : ∃ j, (D j).1 ∈ Ioo 0 t
    swap
    · have e : ∀ s, befR γ D s t = 0 := by
        intro s
        have : sideMass γ D s (Ioo 0 t) = 0 := by
          unfold sideMass
          rw [ENNReal.tsum_eq_zero]
          exact fun j => if_neg fun h1 => hj ⟨j, h1⟩
        simp [befR, this]
      rw [e, e]
    set S := {z : ℝ × ℝ | z.1 ∈ Icc 0 u0 ∧ z.2 ∈ Icc 0 u0 ∧ β z.1 = β z.2} with hS
    have hScl : IsClosed S :=
      (isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
        (isClosed_eq (hβc.comp continuous_fst) (hβc.comp continuous_snd)))
    have := closure_minimal (s := {z : ℝ × ℝ | ∃ j, (D j).1 ∈ Ioo 0 t ∧
      z = (uptR γ D .left (D j).1, uptR γ D .right (D j).1)}) (t := S) (by
        rintro z ⟨j, hj', rfl⟩
        have h1 := hrel j (hj'.2.trans_le ht)
        exact ⟨h1.2 _, h1.2 _, h1.1⟩) hScl (h.bef_pair_mem t hj)
    exact this.2.2
  have hexp : ∀ t ∈ I, Complex.exp (δ t) = 1 := by
    intro t ht
    change Complex.exp (Λ (befR γ D .right t) - Λ (befR γ D .left t)) = 1
    rw [Complex.exp_sub, hΛ, hΛ, ← hbrel t ht.2, ← hΛ]
    exact div_self (Complex.exp_ne_zero _)
  have hzero : ∀ t ∈ I, δ t = 0 := by
    intro t ht
    have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have h1 := const_of_exp_eq_one (X := I) (d := fun t => δ t) hδc.restrict
      (fun t => hexp t t.2) ⟨t, ht⟩ ⟨0, left_mem_Icc.2 htm.le⟩
    simpa [hδ, befR_zero] using h1
  intro a b hab ha
  obtain ⟨M1, M2, hM1, hM2, hs⟩ := rel_split h.data h.mid
  set S := {z : ℝ × ℝ | z.1 ≤ u0 → Λ z.1 = Λ z.2} with hS
  have hScl : IsClosed (S ∩ {z : ℝ × ℝ | (z.1 ≤ M1 ∧ z.2 ≤ M1) ∨ (M2 ≤ z.1 ∧ M2 ≤ z.2)}) := by
    have e : S ∩ {z : ℝ × ℝ | (z.1 ≤ M1 ∧ z.2 ≤ M1) ∨ (M2 ≤ z.1 ∧ M2 ≤ z.2)} =
        ({z : ℝ × ℝ | Λ z.1 = Λ z.2} ∩ {z | z.1 ≤ M1 ∧ z.2 ≤ M1}) ∪
          {z | M2 ≤ z.1 ∧ M2 ≤ z.2} := by
      ext z
      simp only [hS, mem_inter_iff, mem_setOf_eq, mem_union]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1 (h2.1.trans hM1.le), h2⟩
        · exact Or.inr h2
      · rintro (⟨h1, h2⟩ | h2)
        · exact ⟨fun _ => h1, Or.inl h2⟩
        · refine ⟨fun h3 => ?_, Or.inr h2⟩
          exact absurd (h2.1.trans h3) (not_le.2 hM2)
    rw [e]
    exact ((isClosed_eq (hΛc.comp continuous_fst) (hΛc.comp continuous_snd)).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_snd continuous_const))).union
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_const continuous_snd))
  have hgen : ∀ j, (D j).1 ≤ (D m).1 →
      Λ (befR γ D .left (D j).1) = Λ (befR γ D .right (D j).1) := by
    intro j hj
    have := hzero _ ⟨(h.data.pos j).le, hj⟩
    simp only [hδ, sub_eq_zero] at this
    exact this.symm
  refine (closure_minimal (s := {z : ℝ × ℝ | ∃ n, (D n).1 ∈ Ioi (0:ℝ) ∧
    (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))})
    (t := S ∩ {z : ℝ × ℝ | (z.1 ≤ M1 ∧ z.2 ≤ M1) ∨ (M2 ≤ z.1 ∧ M2 ≤ z.2)}) ?_ hScl hab).1 ha
  intro z hz
  refine ⟨?_, hs z.1 z.2 (subset_closure hz)⟩
  intro hz1
  obtain ⟨j, -, e | e⟩ := hz
  · have h1 : z.1 = befR γ D .left (D j).1 := by rw [e]; rfl
    have h2 : z.2 = befR γ D .right (D j).1 := by rw [e]; rfl
    rcases le_or_gt (D j).1 (D m).1 with hj | hj
    · rw [h1, h2]; exact hgen j hj
    · have := (h.mid .left).2.trans_le (uptR_le_befR h.data .left hj)
      exact absurd (h1 ▸ hz1) (not_le.2 this)
  · have h1 : z.1 = uptR γ D .left (D j).1 := by rw [e]; rfl
    have h2 : z.2 = uptR γ D .right (D j).1 := by rw [e]; rfl
    rcases lt_trichotomy (D j).1 (D m).1 with hj | hj | hj
    · have h3 := hjump _ hj
      have h4 := hzero _ ⟨(h.data.pos j).le, hj.le⟩
      rw [h4, sub_eq_zero] at h3
      rw [h1, h2]; exact h3.symm
    · refine absurd (h1 ▸ hz1) (not_le.2 ?_)
      rw [hj]; exact (h.mid _).2
    · have := ((h.mid .left).2.trans_le (uptR_le_befR h.data .left hj)).trans_le
        (befR_le_uptR h.data .left _)
      exact absurd (h1 ▸ hz1) (not_le.2 this)

end Cut

end IGBlueprint.Lib.N76_4
