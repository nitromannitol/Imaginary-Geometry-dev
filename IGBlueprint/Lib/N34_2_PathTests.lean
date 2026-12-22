import IGBlueprint.S34InwardData
import IGBlueprint.S34Arc
import IGBlueprint.DiskMean
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N21_1PairCode

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2
open IGBlueprint.Lib.N21_1Pair (RadialCode encodeRadial decodeRadial measurable_encodeRadial measurable_decodeRadial decodeRadial_encode decodeRadial_continuous measurable_decodeRadial_W measurable_decodeRadial_V)

/-- The variation of `g` along the dyadic partition of `[0,n]` of mesh `2 ^ (-N)`. -/
def dyVar (g : ℝ → ℝ) (n N : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n * 2^N), edist (g (((k+1 : ℕ) : ℝ) / 2^N)) (g ((k : ℝ) / 2^N))

theorem dyVar_le_eVariationOn (g : ℝ → ℝ) (n N : ℕ) : dyVar g n N ≤ eVariationOn g (Icc 0 (n:ℝ)) := by
  have h2 : (0:ℝ) < 2^N := by positivity
  set u : ℕ → ℝ := fun k => ((min k (n * 2^N) : ℕ) : ℝ) / 2^N with hu
  have hmono : Monotone u := fun a b h => by
    refine div_le_div_of_nonneg_right ?_ h2.le
    exact_mod_cast min_le_min_right _ h
  have hmem : ∀ k, u k ∈ Icc (0:ℝ) n := by
    intro k
    refine ⟨div_nonneg (Nat.cast_nonneg _) h2.le, (div_le_iff₀ h2).2 ?_⟩
    exact_mod_cast min_le_right k (n * 2^N)
  refine le_of_eq_of_le ?_ (eVariationOn.sum_le (f := g) (n := n * 2^N) hmono hmem)
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [hu, min_eq_left hk'.le, min_eq_left (Nat.succ_le_of_lt hk'), Nat.succ_eq_add_one]

theorem eVariationOn_le_of_dyVar {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) {M : ℝ≥0∞}
    (h : ∀ N, dyVar g n N ≤ M) : eVariationOn g (Icc 0 (n:ℝ)) ≤ M := by
  refine iSup_le fun q => ?_
  obtain ⟨m, u, hu, hmem⟩ := q
  show ∑ i ∈ Finset.range m, edist (g (u (i+1))) (g (u i)) ≤ M
  set a : ℕ → ℕ → ℕ := fun N i => ⌊u i * 2^N⌋₊ with ha
  set y : ℕ → ℕ → ℝ := fun N i => (a N i : ℝ) / 2^N with hy
  have hlim : ∀ i, Tendsto (fun N => y N i) atTop (𝓝 (u i)) := by
    intro i
    have h0 := tendsto_nat_floor_mul_div_atTop (R := ℝ) (hmem i).1
    exact h0.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))
  have hsum : Tendsto (fun N => ∑ i ∈ Finset.range m, edist (g (y N (i+1))) (g (y N i))) atTop
      (𝓝 (∑ i ∈ Finset.range m, edist (g (u (i+1))) (g (u i)))) :=
    tendsto_finsetSum _ fun i _ =>
      ((hg.tendsto _).comp (hlim (i+1))).edist ((hg.tendsto _).comp (hlim i))
  refine le_of_tendsto' hsum fun N => le_trans ?_ (h N)
  have h2 : (0:ℝ) ≤ 2^N := by positivity
  have hmono : Monotone (a N) := fun i j hij => Nat.floor_mono (mul_le_mul_of_nonneg_right (hu hij) h2)
  set d : ℕ → ℝ≥0∞ := fun k => edist (g (((k+1 : ℕ) : ℝ) / 2^N)) (g ((k : ℝ) / 2^N)) with hd
  have hstep : ∀ i, edist (g (y N (i+1))) (g (y N i)) ≤ ∑ k ∈ Finset.Ico (a N i) (a N (i+1)), d k := by
    intro i
    have h1 := edist_le_Ico_sum_edist (fun k : ℕ => g ((k:ℝ) / 2^N)) (hmono (Nat.le_succ i))
    rw [edist_comm]
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    exact edist_comm _ _
  have htel : ∀ m, ∑ i ∈ Finset.range m, ∑ k ∈ Finset.Ico (a N i) (a N (i+1)), d k =
      ∑ k ∈ Finset.Ico (a N 0) (a N m), d k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih,
        Finset.sum_Ico_consecutive _ (hmono (Nat.zero_le _)) (hmono (Nat.le_succ _))]
  refine (Finset.sum_le_sum fun i _ => hstep i).trans ?_
  rw [htel]
  refine Finset.sum_le_sum_of_subset fun k hk => Finset.mem_range.2 ?_
  have hk' := (Finset.mem_Ico.1 hk).2
  have hb : a N m ≤ n * 2^N := by
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (hmem m).2 h2
  exact lt_of_lt_of_le hk' hb

theorem mem_of_rat {f : ℝ → ℝ} (hf : Continuous f) {C : Set ℝ} (hC : IsClosed C) {l u : ℝ}
    (hlu : l < u) (h : ∀ q : ℚ, l < q → (q:ℝ) < u → f q ∈ C) {x : ℝ} (hx : x ∈ Icc l u) :
    f x ∈ C := by
  have h1 : Ioo l u ∩ range ((↑) : ℚ → ℝ) ⊆ f ⁻¹' C := by
    rintro y ⟨hy, q, rfl⟩; exact h q hy.1 hy.2
  have h2 : Ioo l u ⊆ closure (Ioo l u ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
  have h3 : closure (Ioo l u) ⊆ f ⁻¹' C :=
    closure_minimal (h2.trans (closure_minimal h1 (hC.preimage hf))) (hC.preimage hf)
  rw [closure_Ioo hlu.ne] at h3
  exact h3 hx

/-- The gap of the decoded pair, at real times. -/
def gapC (c : RadialCode) (u : ℝ) : ℝ :=
  (decodeRadial c).W u.toNNReal - (decodeRadial c).V 0 u.toNNReal

def vC (c : RadialCode) (u : ℝ) : ℝ := (decodeRadial c).V 0 u.toNNReal

theorem continuous_vC (c : RadialCode) : Continuous (vC c) :=
  ((decodeRadial_continuous c).2 0).comp continuous_real_toNNReal

theorem continuous_gapC (c : RadialCode) : Continuous (gapC c) :=
  ((decodeRadial_continuous c).1.comp continuous_real_toNNReal).sub (continuous_vC c)

theorem measurable_vC_uncurry : Measurable (fun q : RadialCode × ℝ => vC q.1 q.2) :=
  (measurable_decodeRadial_V 0).comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))

theorem measurable_gapC_uncurry : Measurable (fun q : RadialCode × ℝ => gapC q.1 q.2) :=
  (measurable_decodeRadial_W.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))).sub measurable_vC_uncurry

theorem measurable_vC (u : ℝ) : Measurable (fun c => vC c u) :=
  measurable_vC_uncurry.comp (measurable_id.prodMk measurable_const)

theorem measurable_gapC (u : ℝ) : Measurable (fun c => gapC c u) :=
  measurable_gapC_uncurry.comp (measurable_id.prodMk measurable_const)

def margin (m : ℕ) : Set ℝ := Icc (1/((m:ℝ)+1)) (fullTurn - 1/((m:ℝ)+1))

/-- A Borel test on codes which holds exactly for separator pairs of locally bounded variation. -/
structure Tests (c : RadialCode) : Prop where
  gap : ∀ q : ℚ, (0:ℝ) ≤ q → gapC c q ∈ Icc 0 fullTurn
  ode : ∀ a b : ℚ, (0:ℝ) ≤ a → a < b → (∃ m : ℕ, ∀ q : ℚ, a ≤ q → q ≤ b → gapC c q ∈ margin m) →
    vC c b - vC c a = ∫ u in Ioc (a:ℝ) b, -Real.cot (gapC c u / 2)
  bv : ∀ n : ℕ, ∃ M : ℕ, ∀ N, dyVar (vC c) n N ≤ M
  rest : ∀ i, 1 ≤ i → ∀ q : ℚ, (0:ℝ) ≤ q → (decodeRadial c).V i (q:ℝ).toNNReal = 0

theorem measurableSet_tests : MeasurableSet {c | Tests c} := by
  have e : {c | Tests c} =
      {c | ∀ q : ℚ, (0:ℝ) ≤ q → gapC c q ∈ Icc 0 fullTurn} ∩
      {c | ∀ a b : ℚ, (0:ℝ) ≤ a → a < b →
        (∃ m : ℕ, ∀ q : ℚ, a ≤ q → q ≤ b → gapC c q ∈ margin m) →
        vC c b - vC c a = ∫ u in Ioc (a:ℝ) b, -Real.cot (gapC c u / 2)} ∩
      {c | ∀ n : ℕ, ∃ M : ℕ, ∀ N, dyVar (vC c) n N ≤ M} ∩
      {c | ∀ i, 1 ≤ i → ∀ q : ℚ, (0:ℝ) ≤ q → (decodeRadial c).V i (q:ℝ).toNNReal = 0} := by
    ext c; exact ⟨fun h => ⟨⟨⟨h.gap, h.ode⟩, h.bv⟩, h.rest⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  have hg : ∀ q : ℚ, Measurable (fun c => gapC c q ∈ Icc 0 fullTurn) :=
    fun q => measurableSet_setOf.1 (measurable_gapC q measurableSet_Icc)
  have hmg : ∀ (q : ℚ) (m : ℕ), Measurable (fun c => gapC c q ∈ margin m) :=
    fun q m => measurableSet_setOf.1 (measurable_gapC q measurableSet_Icc)
  have hint : ∀ a b : ℚ, Measurable (fun c => ∫ u in Ioc (a:ℝ) b, -Real.cot (gapC c u / 2)) := by
    intro a b
    have hF : Measurable (fun q : RadialCode × ℝ => -Real.cot (gapC q.1 q.2 / 2)) := by
      have h := measurable_gapC_uncurry.div_const 2
      have e : (fun q : RadialCode × ℝ => -Real.cot (gapC q.1 q.2 / 2)) =
          fun q => -(Real.cos (gapC q.1 q.2 / 2) / Real.sin (gapC q.1 q.2 / 2)) := by
        funext q; rw [Real.cot_eq_cos_div_sin]
      rw [e]
      exact ((Real.measurable_cos.comp h).div (Real.measurable_sin.comp h)).neg
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (a:ℝ) b))).measurable
  have hv : ∀ n N, Measurable (fun c => dyVar (vC c) n N) := fun n N =>
    Finset.measurable_sum _ fun k _ => (measurable_vC _).edist (measurable_vC _)
  refine ((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_
  · exact measurableSet_setOf.2 (Measurable.forall fun q => measurable_const.imp (hg q))
  · refine measurableSet_setOf.2 (Measurable.forall fun a => Measurable.forall fun b =>
      measurable_const.imp (measurable_const.imp (Measurable.imp ?_ ?_)))
    · exact Measurable.exists fun m => Measurable.forall fun q =>
        measurable_const.imp (measurable_const.imp (hmg q m))
    · exact measurableSet_setOf.1
        (measurableSet_eq_fun ((measurable_vC _).sub (measurable_vC _)) (hint a b))
  · refine measurableSet_setOf.2 (Measurable.forall fun n => Measurable.exists fun M =>
      Measurable.forall fun N => ?_)
    exact measurableSet_setOf.1 (measurableSet_le (hv n N) measurable_const)
  · refine measurableSet_setOf.2 (Measurable.forall fun i => measurable_const.imp
      (Measurable.forall fun q => measurable_const.imp ?_))
    exact measurableSet_setOf.1 (measurableSet_eq_fun
      ((measurable_decodeRadial_V i).comp (measurable_id.prodMk measurable_const)) measurable_const)

theorem separatorODE_of_tests {c : RadialCode} (h : Tests c) :
    separatorODE (Ici 0) (fun t : ℝ => (decodeRadial c).W t.toNNReal) (vC c) := by
  have hgc := continuous_gapC c
  have hvc := continuous_vC c
  refine ⟨((decodeRadial_continuous c).1.comp continuous_real_toNNReal).continuousOn,
    hvc.continuousOn, fun t (ht : (0:ℝ) ≤ t) => ⟨?_, fun hgt => ?_⟩⟩
  · exact mem_of_rat hgc isClosed_Icc (by linarith : (0:ℝ) < t+1)
      (fun q h1 _ => h.gap q h1.le) ⟨ht, by linarith⟩
  change gapC c t ∈ Ioo 0 fullTurn at hgt
  change HasDerivWithinAt (vC c) (-Real.cot (gapC c t / 2)) (Ici 0) t
  obtain ⟨m, hm⟩ : ∃ m : ℕ, gapC c t ∈ Ioo (1/((m:ℝ)+1)) (fullTurn - 1/((m:ℝ)+1)) := by
    have h0 : 0 < min (gapC c t) (fullTurn - gapC c t) := lt_min hgt.1 (by linarith [hgt.2])
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt h0
    have h1 := lt_of_lt_of_le hm (min_le_left _ _)
    have h2 := lt_of_lt_of_le hm (min_le_right _ _)
    exact ⟨m, h1, by linarith⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hgc.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hm))
  set l := max 0 (t - δ/2) with hl
  set r := t + δ/2 with hr
  have hlt : l ≤ t := max_le ht (by linarith)
  have htr : t < r := by linarith
  have hlr : l < r := lt_of_le_of_lt hlt htr
  have hl0 : (0:ℝ) ≤ l := le_max_left _ _
  have hmarg : ∀ u ∈ Icc l r, gapC c u ∈ margin m := by
    intro u hu
    have : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : t - δ/2 ≤ u := le_trans (le_max_right _ _) hu.1
      have h2 : u ≤ t + δ/2 := hu.2
      constructor <;> linarith
    exact Ioo_subset_Icc_self (hball this)
  have hm0 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
  have hsin : ∀ u ∈ Icc l r, Real.sin (gapC c u / 2) ≠ 0 := by
    intro u hu
    have h1 := hmarg u hu
    have h2 : fullTurn = 2 * π := rfl
    refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · linarith [h1.1]
    · linarith [h1.2]
  set f : ℝ → ℝ := fun u => -Real.cot (gapC c u / 2) with hf
  have hfc : ContinuousOn f (Icc l r) := by
    have e : f = fun u => -(Real.cos (gapC c u / 2) / Real.sin (gapC c u / 2)) := by
      funext u; rw [hf]; simp only [Real.cot_eq_cos_div_sin]
    rw [e]
    exact ((Real.continuous_cos.comp (hgc.div_const 2)).continuousOn.div
      (Real.continuous_sin.comp (hgc.div_const 2)).continuousOn hsin).neg
  set g : ℝ → ℝ := IccExtend hlr.le ((Icc l r).domRestrict f) with hg
  have hgcont : Continuous g := hfc.domRestrict.Icc_extend'
  have hgf : ∀ u ∈ Icc l r, g u = f u := fun u hu => by
    rw [hg, IccExtend_of_mem hlr.le _ hu]; rfl
  set F : ℝ → ℝ := fun x => vC c x - ∫ u in l..x, g u with hF
  have hFc : Continuous F :=
    hvc.sub (intervalIntegral.continuous_primitive (fun a b => hgcont.intervalIntegrable a b) l)
  have hrat : ∀ a b : ℚ, l < a → (b:ℝ) < r → a < b → F b = F a := by
    intro a b ha hb hab
    have hab' : (a:ℝ) < b := by exact_mod_cast hab
    have h0 := h.ode a b (hl0.trans ha.le) hab ⟨m, fun q h1 h2 => hmarg q
      ⟨ha.le.trans (by exact_mod_cast h1), (show (q:ℝ) ≤ b by exact_mod_cast h2).trans hb.le⟩⟩
    have h1 : (∫ u in Ioc (a:ℝ) b, -Real.cot (gapC c u / 2)) = ∫ u in (a:ℝ)..b, g u := by
      rw [intervalIntegral.integral_of_le hab'.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      exact (hgf u ⟨ha.le.trans hu.1.le, hu.2.trans hb.le⟩).symm
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hgcont.intervalIntegrable (μ := volume) l a) (hgcont.intervalIntegrable (μ := volume) a b)
    simp only [hF]
    linarith
  have hconst : ∀ x ∈ Icc l r, F x = F t := by
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlr
    have h1 : ∀ x ∈ Icc l r, F x ∈ ({F a} : Set ℝ) := by
      intro x hx
      refine mem_of_rat hFc isClosed_singleton hlr (fun q h1 h2 => ?_) hx
      rcases lt_trichotomy a q with h | h | h
      · exact hrat a q ha1 h2 h
      · rw [h]; rfl
      · exact (hrat q a h1 ha2 h).symm
    intro x hx
    exact (h1 x hx).trans (h1 t ⟨hlt, htr.le⟩).symm
  have hderiv : HasDerivWithinAt (vC c) (f t) (Icc l r) t := by
    have h1 : HasDerivAt (fun x => F t + ∫ u in l..x, g u) (g t) t :=
      ((hgcont.integral_hasStrictDerivAt l t).hasDerivAt).const_add _
    rw [hgf t ⟨hlt, htr.le⟩] at h1
    refine h1.hasDerivWithinAt.congr (fun x hx => ?_) ?_
    · have := hconst x hx; simp only [hF] at this ⊢; linarith
    · simp only [hF]; ring
  refine hderiv.mono_of_mem_nhdsWithin ?_
  have h1 : Ioo (t - δ/2) r ∈ 𝓝 t := Ioo_mem_nhds (by linarith) htr
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with x hx hx0
  exact ⟨max_le hx0 hx.1.le, hx.2.le⟩

theorem boundedVariation_of_tests {c : RadialCode} (h : Tests c) :
    LocallyBoundedVariationOn (vC c) (Ici 0) := by
  intro a b _ _
  obtain ⟨n, hn⟩ := exists_nat_ge b
  obtain ⟨M, hM⟩ := h.bv n
  have h1 := eVariationOn_le_of_dyVar (continuous_vC c) n hM
  have h2 : Ici 0 ∩ Icc a b ⊆ Icc (0:ℝ) n := fun x hx => ⟨hx.1, hx.2.2.trans hn⟩
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) ((eVariationOn.mono _ h2).trans h1)

end IGBlueprint.Lib.N34_2
