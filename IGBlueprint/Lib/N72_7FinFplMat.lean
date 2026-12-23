import IGBlueprint.Lib.N72_7FinFplTip
import IGBlueprint.Lib.N72_7FinFtuDefs
import IGBlueprint.Lib.N11_1FinStpBase
import IGBlueprint.Lib.N72_7FinFotTgt

/-!
# Node 72.7, `PairStep` and `LiftStep`: the matching of two strands

`Sub e κ a a'`: each point of the new strand `a'`, up to its first visit to the line beyond `-e/κ`, is a point of the old strand `a`. `exists_mat`: then the old strand up
to a time `T` at which it has not been beyond `e` is matched with the new one, if the new one cannot end earlier.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fpl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N72_7Fin.Fot.Tu

variable {e κ : ℝ} {a a' : Stage} {v v' : Word}

/-- The map of the charts, in the plane. -/
def M (e κ : ℝ) (z : ℂ) : ℂ := e * (κ * z) / (e + κ * z)

/-- The points off the line beyond `-e/κ`. -/
def Gd (e κ : ℝ) (z : ℂ) : Prop := 0 < max |z.im| (e + κ * z.re)

theorem gd_open : IsOpen {z | Gd e κ z} := isOpen_lt continuous_const (by fun_prop)

theorem Gd.ne (hκ : 0 < κ) {z : ℂ} (h : Gd e κ z) : (e : ℂ) + κ * z ≠ 0 := fun h0 => by
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp [hκ.ne'] at h1 h2
  unfold Gd at h
  rw [h2, h1] at h; simp at h

theorem not_gd {z : ℂ} (h : ¬ Gd e κ z) : ∃ y : ℝ, z = y ∧ e + κ * y ≤ 0 := by
  unfold Gd at h
  rw [not_lt, max_le_iff] at h
  have h1 : z.im = 0 := abs_nonpos_iff.1 h.1
  exact ⟨z.re, Complex.ext (by simp) (by simp [h1]), h.2⟩

theorem mv_pt {z : ℂ} (h : (e : ℂ) + κ * z ≠ 0) : mv e κ (pt z) = pt (M e κ z) := by
  show targetMap e (pt (κ * z)) = _
  exact N44_2Fin.target_pt fun h' => h (by rw [h']; ring)

theorem M_inj (he : e ≠ 0) (hκ : κ ≠ 0) {z w : ℂ} (hz : (e : ℂ) + κ * z ≠ 0) (hw : (e : ℂ) + κ * w ≠ 0) (h : M e κ z = M e κ w) : z = w := by
  unfold M at h
  rw [div_eq_div_iff hz hw] at h
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ
  have h1 : (e : ℂ) * e * κ * (z - w) = 0 := by linear_combination h
  simpa [he', hκ', sub_eq_zero] using h1

theorem M_sub {z : ℂ} (hz : (e : ℂ) + κ * z ≠ 0) : M e κ z - e = -(e : ℂ) ^ 2 / (e + κ * z) := by
  unfold M; field_simp; ring

/-- Each point of the new strand before the line beyond `-e/κ` is a point of the old strand. -/
def Sub (e κ : ℝ) (a a' : Stage) : Prop := ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a'.life → (∀ s ≤ t, Gd e κ (a'.η s)) → ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ a.life ∧ a.η r = M e κ (a'.η t)

/-- A choice of the old times is a clock. -/
theorem mat_of (he : 0 < e) (hκ : 0 < κ) (h : Reg v a) (h' : Reg v' a') {T T' N : ℝ≥0} (hT' : (T' : ℝ≥0∞) ≤ a'.life) {r : ℝ≥0 → ℝ≥0}
    (hr : ∀ t ∈ Icc 0 T', r t ∈ {u : ℝ≥0 | (u : ℝ≥0∞) ≤ a.life} ∩ Icc 0 N) (hn : ∀ t ∈ Icc 0 T', (e : ℂ) + κ * a'.η t ≠ 0)
    (hM : ∀ t ∈ Icc 0 T', a.η (r t) = M e κ (a'.η t)) (hT : r T' = T) : Mat e κ a a' T T' := by
  have hK : IsCompact ({u : ℝ≥0 | (u : ℝ≥0∞) ≤ a.life} ∩ Icc 0 N) :=
    isCompact_Icc.inter_left (isClosed_le ENNReal.continuous_coe continuous_const)
  have hc : ContinuousOn r (Icc 0 T') := by
    refine N11_1FinStpBase.cont_lift hK h.cont.continuousOn (h.inj.mono inter_subset_left) hr ?_
    refine ContinuousOn.congr (f := fun t => M e κ (a'.η t)) ?_ hM
    have := h'.cont
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hn
  have hl : ∀ t ∈ Icc 0 T', (t : ℝ≥0∞) ≤ a'.life := fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans hT'
  have hi : InjOn r (Icc 0 T') := fun t ht s hs hts =>
    h'.inj (hl t ht) (hl s hs) (M_inj he.ne' hκ.ne' (hn t ht) (hn s hs) (by rw [← hM t ht, ← hM s hs, hts]))
  have h0 : r 0 = 0 := by
    have hz : (0 : ℝ≥0) ∈ Icc 0 T' := ⟨le_rfl, zero_le⟩
    refine h.inj (hr 0 hz).1 (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ a.life by simp) ?_
    rw [hM 0 hz, h.gen.1.1, h'.gen.1.1]; simp [M]
  exact ⟨r, hc, hc.strictMonoOn_of_injOn_Icc zero_le (by rw [h0]; exact zero_le) hi, h0, hT, fun t ht => by rw [hM t ht, mv_pt (hn t ht)]⟩

theorem bdd_times (h : Reg v a) (R : ℝ) : ∃ N : ℝ≥0, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ‖a.η t‖ ≤ R → t ≤ N := by
  by_cases hl : a.life = ⊤
  · have h1 := h.gen.2.2.2 hl
    have hC : IsCompact (pt '' Metric.closedBall (0 : ℂ) R) := (isCompact_closedBall 0 R).image OnePoint.continuous_coe
    have h2 : (pt '' Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole := hC.isClosed.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually h2)
    refine ⟨N, fun t _ ht => not_lt.1 fun hlt => hN t hlt.le ⟨_, by simpa using ht, rfl⟩⟩
  · exact ⟨a.life.toNNReal, fun t ht _ => by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl]; exact ht⟩

/-- **The matching up to the time `T`.** -/
theorem exists_mat (he : 0 < e) (hκ : 0 < κ) (h : Reg v a) (h' : Reg v' a') (hs : Sub e κ a a') {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ a.life)
    (hav : ∀ t < T, ∀ y : ℝ, e ≤ y → a.η t ≠ (y : ℂ)) (hTe : a.η T ≠ (e : ℂ))
    (hend : ∀ t t' : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → (t' : ℝ≥0∞) = a'.life → Gd e κ (a'.η t') → a.η t = M e κ (a'.η t') → (t : ℝ≥0∞) = a.life) :
    ∃ T' : ℝ≥0, (T' : ℝ≥0∞) ≤ a'.life ∧ Mat e κ a a' T T' := by
  classical
  let A : ℝ≥0 → Prop := fun t => (t : ℝ≥0∞) ≤ a'.life ∧ ∀ s ≤ t, Gd e κ (a'.η s)
  have hA : ∀ t, A t → ∀ s ≤ t, A s := fun t ht s hst => ⟨(ENNReal.coe_le_coe.2 hst).trans ht.1, fun u hu => ht.2 u (hu.trans hst)⟩
  have hex : ∀ t, ∃ r : ℝ≥0, A t → (r : ℝ≥0∞) ≤ a.life ∧ a.η r = M e κ (a'.η t) := fun t => by
    by_cases ht : A t
    · obtain ⟨r, hr⟩ := hs t ht.1 ht.2; exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose r hr using hex
  have h00 : a'.η 0 = 0 := h'.gen.1.1
  have hg0 : Gd e κ (a'.η 0) := by rw [h00]; unfold Gd; simp [he]
  -- the case of a new time with a late old time
  have key : ∀ t', A t' → T ≤ r t' → ∃ T' : ℝ≥0, (T' : ℝ≥0∞) ≤ a'.life ∧ Mat e κ a a' T T' := by
    intro t' ht' hle
    have hcM : ContinuousOn (fun t => M e κ (a'.η t)) (Icc 0 t') := by
      have := h'.cont
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => (ht'.2 t ht.2).ne hκ
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hcM).isBounded.exists_norm_le
    obtain ⟨N, hN⟩ := bdd_times h R
    have hm := mat_of he hκ h h' ht'.1 (r := r) (N := N) (T := r t') (fun t ht => ⟨(hr t (hA t' ht' t ht.2)).1, zero_le,
      hN _ (hr t (hA t' ht' t ht.2)).1 (by rw [(hr t (hA t' ht' t ht.2)).2]; exact hR _ ⟨t, ht, rfl⟩)⟩)
      (fun t ht => (ht'.2 t ht.2).ne hκ) (fun t ht => (hr t (hA t' ht' t ht.2)).2) rfl
    obtain ⟨σ, h1, h2, h3, h4, h5⟩ := hm
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (zero_le (a := t')) h1 (show T ∈ Icc (σ 0) (σ t') by rw [h3, h4]; exact ⟨zero_le, hle⟩)
    have hsub : Icc 0 u ⊆ Icc 0 t' := Icc_subset_Icc_right hu.2
    exact ⟨u, (hA t' ht' u hu.2).1, σ, h1.mono hsub, h2.mono hsub, h3, hu', fun t ht => h5 t (hsub ht)⟩
  by_cases hc : ∃ t', A t' ∧ T ≤ r t'
  · obtain ⟨t', h1, h2⟩ := hc; exact key t' h1 h2
  push Not at hc
  have hC : IsCompact (a.η '' Icc 0 T) := isCompact_Icc.image h.cont
  have hin : ∀ t, A t → M e κ (a'.η t) ∈ a.η '' Icc 0 T := fun t ht => ⟨r t, ⟨zero_le, (hc t ht).le⟩, (hr t ht).2⟩
  -- some time of the new strand is bad
  obtain ⟨t₀, ht₀, hb₀⟩ : ∃ t₀ : ℝ≥0, (t₀ : ℝ≥0∞) ≤ a'.life ∧ ¬ Gd e κ (a'.η t₀) := by
    by_contra hno
    push Not at hno
    have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a'.life → A t := fun t ht => ⟨ht, fun s hst => hno s ((ENNReal.coe_le_coe.2 hst).trans ht)⟩
    by_cases hl : a'.life = ⊤
    · have h1 : Tendsto (fun t => M e κ (a'.η t)) atTop (𝓝 (e : ℂ)) := by
        have h2 := h'.gen.2.2.2 hl
        have h3 : Tendsto (fun t => ‖a'.η t‖) atTop atTop := by
          refine tendsto_atTop.2 fun R => ?_
          have hC : IsCompact (pt '' Metric.closedBall (0 : ℂ) R) := (isCompact_closedBall 0 R).image OnePoint.continuous_coe
          have h4 : (pt '' Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole := hC.isClosed.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
          filter_upwards [h2.eventually h4] with t ht
          exact not_lt.1 fun hlt => ht ⟨_, by simpa using hlt.le, rfl⟩
        have h5 : Tendsto (fun t => ‖(e : ℂ) + κ * a'.η t‖) atTop atTop := by
          refine tendsto_atTop_mono (f := fun t => κ * ‖a'.η t‖ - e) (fun t => ?_) (tendsto_atTop_add_const_right _ _ (h3.const_mul_atTop hκ))
          have := norm_sub_le ((e : ℂ) + κ * a'.η t) e
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hκ.le, Real.norm_of_nonneg he.le] at this
          linarith
        refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
        refine Tendsto.congr (f₁ := fun t => e ^ 2 / ‖(e : ℂ) + κ * a'.η t‖) (fun t => ?_) (h5.const_div_atTop _)
        rw [M_sub ((hno t (by rw [hl]; exact le_top)).ne hκ), norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg he.le]
      obtain ⟨u, hu, hu'⟩ := hC.isClosed.mem_of_tendsto h1 (Eventually.of_forall fun t => hin t (hall t (by rw [hl]; exact le_top)))
      rcases hu.2.eq_or_lt with h6 | h6
      · exact hTe (h6 ▸ hu')
      · exact hav u h6 e le_rfl hu'
    · have h1 : ((a'.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a'.life := ENNReal.coe_toNNReal hl
      have h2 := hall _ h1.le
      have h3 := hend _ _ (hr _ h2).1 h1 (h2.2 _ le_rfl) (hr _ h2).2
      exact absurd (ENNReal.coe_le_coe.1 (hT.trans h3.ge)) (not_le.2 (hc _ h2))
  -- the first bad time
  set B : Set ℝ≥0 := {t | t ≤ t₀ ∧ ¬ Gd e κ (a'.η t)} with hB
  have hBc : IsClosed B := (isClosed_le continuous_id continuous_const).inter (gd_open.isClosed_compl.preimage h'.cont)
  have hBm : sInf B ∈ B := hBc.csInf_mem ⟨t₀, le_rfl, hb₀⟩ (OrderBot.bddBelow _)
  set T' := sInf B with hTd
  have hTl : (T' : ℝ≥0∞) ≤ a'.life := (ENNReal.coe_le_coe.2 hBm.1).trans ht₀
  have hlt : ∀ t < T', A t := fun t ht => ⟨(ENNReal.coe_le_coe.2 ht.le).trans hTl, fun s hst => by
    by_contra hbad
    exact not_lt.2 (csInf_le (OrderBot.bddBelow _) ⟨(hst.trans ht.le).trans hBm.1, hbad⟩ : T' ≤ s) (hst.trans_lt ht)⟩
  have hT0 : 0 < T' := pos_iff_ne_zero.2 fun h0 => hBm.2 (by rw [h0]; exact hg0)
  obtain ⟨y, hy, hy'⟩ := not_gd hBm.2
  have hne : (𝓝[<] T').NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
  have hη : Tendsto a'.η (𝓝[<] T') (𝓝 (a'.η T')) := (h'.cont.tendsto T').mono_left nhdsWithin_le_nhds
  have hy1 : (e : ℂ) + κ * a'.η T' ≠ 0 := by
    intro h0
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    have h1 : ∀ᶠ t in 𝓝[<] T', ‖(e : ℂ) * (κ * a'.η t)‖ ≤ R * ‖(e : ℂ) + κ * a'.η t‖ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h2 := hR _ (hin t (hlt t ht))
      have h3 := norm_pos_iff.2 (((hlt t ht).2 t le_rfl).ne hκ)
      unfold M at h2
      rwa [norm_div, div_le_iff₀ h3] at h2
    have h2 := le_of_tendsto_of_tendsto (((hη.const_mul (κ : ℂ)).const_mul (e : ℂ)).norm) (((hη.const_mul (κ : ℂ)).const_add (e : ℂ)).norm.const_mul R) h1
    rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at h2
    have h3 : (κ : ℂ) * a'.η T' = 0 := (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 he.ne')
    rw [h3, add_zero] at h0
    exact he.ne' (Complex.ofReal_eq_zero.1 h0)
  have hy2 : e + κ * y < 0 := lt_of_le_of_ne hy' fun h0 => hy1 (by rw [hy]; exact_mod_cast h0)
  have hMT : Tendsto (fun t => M e κ (a'.η t)) (𝓝[<] T') (𝓝 (M e κ (a'.η T'))) :=
    ((hη.const_mul (κ : ℂ)).const_mul (e : ℂ)).div ((hη.const_mul (κ : ℂ)).const_add (e : ℂ)) hy1
  obtain ⟨u, hu, hu'⟩ := hC.isClosed.mem_of_tendsto hMT (by filter_upwards [self_mem_nhdsWithin] with t ht using hin t (hlt t ht))
  have hMy : M e κ (a'.η T') = ((e * (κ * y) / (e + κ * y) : ℝ) : ℂ) := by rw [hy]; unfold M; push_cast; rfl
  have hey : e ≤ e * (κ * y) / (e + κ * y) := by
    rw [le_div_iff_of_neg hy2]; nlinarith [mul_pos he he]
  have huT : u = T := by
    rcases hu.2.eq_or_lt with h6 | h6
    · exact h6
    · exact absurd (hu'.trans hMy) (hav u h6 _ hey)
  rw [huT] at hu'
  refine ⟨T', hTl, mat_of he hκ h h' hTl (r := fun t => if t < T' then r t else T) (N := T) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (by simp)⟩
  · by_cases h7 : t < T'
    · simp only [h7, ite_true]; exact ⟨(hr t (hlt t h7)).1, zero_le, (hc t (hlt t h7)).le⟩
    · simp only [h7, ite_false]; exact ⟨hT, zero_le, le_rfl⟩
  · rcases ht.2.eq_or_lt with h7 | h7
    · rw [h7]; exact hy1
    · exact ((hlt t h7).2 t le_rfl).ne hκ
  · rcases ht.2.eq_or_lt with h7 | h7
    · simp only [h7, lt_irrefl, ite_false]; exact hu'
    · simp only [h7, ite_true]; exact (hr t (hlt t h7)).2

end IGBlueprint.Lib.N72_7Fin.Fpl
