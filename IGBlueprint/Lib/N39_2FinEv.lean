import IGBlueprint.Lib.N39_2FinOne
import IGBlueprint.Lib.N28_4FinJoint
import IGBlueprint.Lib.N28_2P2cComp
import IGBlueprint.Lib.N74_1Cross

/-!
# Node 39.2: the event of a pocket

`Ev z c ρ M T T' L`: the two paths `L i` from `z` up to `T'` stay between the distances `ρ` and `M` of `c`, and the point `c`
is in a bounded component of the complement of the paths up to `T`. `Ev.affine`: transport by `v ↦ λ v + b` with a shift of
the time. `nullMeas_ev`: for the two rays in the plane the event is measurable up to a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

/-- The two paths up to `T` with their seed. -/
def KL (z : ℂ) (L : Fin 2 → ℝ → ℂ) (T : ℝ) : Set ℂ := insert z (L 0 '' Iic T) ∪ insert z (L 1 '' Iic T)

structure Ev (z c : ℂ) (ρ M T T' : ℝ) (L : Fin 2 → ℝ → ℂ) : Prop where
  free : ∀ v ∈ KL z L T', ρ < ‖v - c‖ ∧ ‖v - c‖ < M
  bd : IsBounded (connectedComponentIn (KL z L T)ᶜ c)

theorem mem_KL {z : ℂ} {L : Fin 2 → ℝ → ℂ} {T : ℝ} {v : ℂ} : v ∈ KL z L T ↔ v = z ∨ ∃ i, ∃ s ≤ T, L i s = v := by
  rw [Fin.exists_fin_two]
  constructor
  · rintro ((h | ⟨s, hs, h⟩) | (h | ⟨s, hs, h⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨s, hs, h⟩)
  · rintro (h | ⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨s, hs, h⟩)
    · exact Or.inr (Or.inr ⟨s, hs, h⟩)

theorem KL_mono {z : ℂ} {L : Fin 2 → ℝ → ℂ} {T T' : ℝ} (h : T ≤ T') : KL z L T ⊆ KL z L T' := fun v hv => by
  rw [mem_KL] at hv ⊢
  exact hv.imp_right fun ⟨i, s, hs, e⟩ => ⟨i, s, hs.trans h, e⟩

/-- **Transport of the event.** -/
theorem Ev.affine {z c : ℂ} {ρ M T T' : ℝ} {L L' : Fin 2 → ℝ → ℂ} (h : Ev z c ρ M T T' L) {l : ℝ} (hl : 0 < l) (b : ℂ)
    {d : ℝ} (hL : ∀ i t, L' i t = (l : ℂ) * L i (t + d) + b) :
    Ev (l * z + b) (l * c + b) (l * ρ) (l * M) (T - d) (T' - d) L' := by
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  set A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (l : ℂ) hl0).trans (Homeomorph.addRight b) with hA
  have hAv : ∀ v, A v = l * v + b := fun v => rfl
  have hK : ∀ S, KL (l * z + b) L' (S - d) = A '' KL z L S := by
    intro S
    ext v
    rw [mem_KL]
    constructor
    · rintro (h | ⟨i, s, hs, h⟩)
      · exact ⟨z, mem_KL.2 (Or.inl rfl), h.symm⟩
      · exact ⟨L i (s + d), mem_KL.2 (Or.inr ⟨i, s + d, by linarith, rfl⟩), by rw [hAv, ← hL, h]⟩
    · rintro ⟨u, hu, rfl⟩
      rcases mem_KL.1 hu with h | ⟨i, s, hs, h⟩
      · exact Or.inl (by rw [h, hAv])
      · exact Or.inr ⟨i, s - d, by linarith, by rw [hL, sub_add_cancel, h, hAv]⟩
  have hn : ∀ u, ‖A u - (l * c + b)‖ = l * ‖u - c‖ := fun u => by
    rw [hAv, show (l : ℂ) * u + b - (l * c + b) = l * (u - c) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hl.le]
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [hK] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [hn]
    exact ⟨mul_lt_mul_of_pos_left (h.free u hu).1 hl, mul_lt_mul_of_pos_left (h.free u hu).2 hl⟩
  · rw [hK, ← image_compl_eq A.bijective]
    by_cases hc : c ∈ (KL z L T)ᶜ
    · rw [← hAv c, ← A.image_connectedComponentIn hc]
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h.bd
      refine isBounded_iff_forall_norm_le.2 ⟨l * R + ‖b‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      rw [hAv]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
      exact mul_le_mul_of_nonneg_left (hR u hu) hl.le
    · rw [connectedComponentIn_eq_empty]
      · exact isBounded_empty
      · rintro ⟨u, hu, he⟩
        rw [← hAv c] at he
        exact hc (A.injective he ▸ hu)

/-- A component of the complement of a bounded set is bounded if and only if it misses a far point. -/
theorem bounded_iff {K : Set ℂ} {c : ℂ} {M : ℝ} (hM : 0 ≤ M) (hK : ∀ v ∈ K, ‖v - c‖ ≤ M) :
    IsBounded (connectedComponentIn Kᶜ c) ↔ c + ((M + 1 : ℝ) : ℂ) ∉ connectedComponentIn Kᶜ c := by
  have hfar := IGBlueprint.Lib.N74_1Cross.isPreconnected_compl_closedBall c hM
  have hsub : (closedBall c M)ᶜ ⊆ Kᶜ := compl_subset_compl.2 fun v hv => by
    rw [mem_closedBall, dist_eq_norm]; exact hK v hv
  have hn : ∀ r : ℝ, M < r → c + (r : ℂ) ∈ (closedBall c M)ᶜ := fun r hr h => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (hM.trans hr.le)] at h
    linarith
  constructor
  · intro hb h
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    have h1 := hfar.subset_connectedComponentIn (hn (M + 1) (by linarith)) hsub
    rw [← connectedComponentIn_eq h] at h1
    set r := max (M + 1) (|R| + ‖c‖ + 1) with hr
    have h2 := hR _ (h1 (hn r (by linarith [le_max_left (M + 1) (|R| + ‖c‖ + 1)])))
    have h3 : r ≤ ‖c + (r : ℂ)‖ + ‖c‖ := by
      calc r = ‖(r : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_left (M + 1) (|R| + ‖c‖ + 1)])]
        _ = ‖c + (r : ℂ) - c‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    linarith [le_max_right (M + 1) (|R| + ‖c‖ + 1), le_abs_self R]
  · intro h
    by_contra hb
    have h1 : ¬ connectedComponentIn Kᶜ c ⊆ closedBall c M := fun h1 => hb (isBounded_closedBall.subset h1)
    obtain ⟨v, hv, hv'⟩ := not_subset.1 h1
    have h2 := hfar.subset_connectedComponentIn (show v ∈ (closedBall c M)ᶜ from hv') hsub
    rw [← connectedComponentIn_eq hv] at h2
    exact h (h2 (hn _ (by linarith)))

/-! ### Measurability -/

/-- A family of paths which start at the seed. -/
structure Paths (z : ℂ) (L : Fin 2 → ℝ → ℂ) : Prop where
  cont : ∀ i, Continuous (L i)
  lim : ∀ i, Tendsto (L i) atBot (𝓝 z)

/-- The closure of the rational times. -/
def KQ (L : Fin 2 → ℝ → ℂ) (T : ℝ) : Set ℂ := closure {v | ∃ i, ∃ q : ℚ, (q : ℝ) < T ∧ L i q = v}

theorem Paths.compact {z : ℂ} {L : Fin 2 → ℝ → ℂ} (h : Paths z L) (T : ℝ) : IsCompact (KL z L T) := by
  have key : ∀ i, IsCompact (insert z (L i '' Iic T)) := by
    intro i
    refine isCompact_of_finite_subcover fun {ι} U hU hsub => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub (mem_insert z _))
    obtain ⟨S, hS⟩ := eventually_atBot.1 (h.lim i ((hU j).mem_nhds hj))
    have h1 : IsCompact (L i '' Icc S T) := isCompact_Icc.image (h.cont i)
    obtain ⟨t, ht⟩ := h1.elim_finite_subcover U hU fun v ⟨s, hs, e⟩ => hsub (Or.inr ⟨s, hs.2, e⟩)
    classical
    refine ⟨insert j t, ?_⟩
    rintro v (rfl | ⟨s, hs, rfl⟩)
    · exact mem_iUnion₂.2 ⟨j, Finset.mem_insert_self _ _, hj⟩
    · rcases le_total s S with h2 | h2
      · exact mem_iUnion₂.2 ⟨j, Finset.mem_insert_self _ _, hS s h2⟩
      · obtain ⟨j', hj', h3⟩ := mem_iUnion₂.1 (ht ⟨s, ⟨h2, hs⟩, rfl⟩)
        exact mem_iUnion₂.2 ⟨j', Finset.mem_insert_of_mem hj', h3⟩
  exact (key 0).union (key 1)

theorem Paths.KQ_eq {z : ℂ} {L : Fin 2 → ℝ → ℂ} (h : Paths z L) (T : ℝ) : KQ L T = KL z L T := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (h.compact T).isClosed
    rintro v ⟨i, q, hq, rfl⟩
    exact mem_KL.2 (Or.inr ⟨i, q, hq.le, rfl⟩)
  · have hd : ∀ i, L i '' Iic T ⊆ KQ L T := by
      intro i
      have h1 : Iic T ⊆ closure ((↑) '' {q : ℚ | (q : ℝ) < T}) := by
        have h2 : ((↑) '' {q : ℚ | (q : ℝ) < T}) = Iio T ∩ range ((↑) : ℚ → ℝ) := by
          ext x; constructor
          · rintro ⟨q, hq, rfl⟩; exact ⟨hq, q, rfl⟩
          · rintro ⟨hx, q, rfl⟩; exact ⟨q, hx, rfl⟩
        have h3 : Iio T ⊆ closure (Iio T ∩ range ((↑) : ℚ → ℝ)) :=
          Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
        rw [h2, ← closure_Iio]
        exact closure_minimal h3 isClosed_closure
      rintro _ ⟨s, hs, rfl⟩
      refine closure_mono ?_ (image_closure_subset_closure_image (h.cont i) ⟨s, h1 hs, rfl⟩)
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨i, q, hq, rfl⟩
    have hz : z ∈ KQ L T := by
      refine isClosed_closure.mem_of_tendsto (h.lim 0) ?_
      filter_upwards [eventually_le_atBot T] with s hs
      exact hd 0 ⟨s, hs, rfl⟩
    intro v hv
    rcases mem_KL.1 hv with rfl | ⟨i, s, hs, rfl⟩
    · exact hz
    · exact hd i ⟨s, hs, rfl⟩

/-- The two rays of the plane from `z`. -/
def Lp (F : WPField (sd 2).r → PlaneRay) (a : Fin 2 → ℝ) (z : ℂ) (g : PlaneField) : Fin 2 → ℝ → ℂ := fun i => ln F (a i) z g

variable {F : WPField (sd 2).r → PlaneRay} {a : Fin 2 → ℝ} {z : ℂ}

theorem meas_Lp (hF : PlaneVersion (sd 2) F) (i : Fin 2) (t : ℝ) : Measurable fun g => Lp F a z g i t :=
  ((measurable_pi_apply t).comp (N28_4Fin.measurable_eta.comp (hF.1.comp (measurable_nf _ _ _)))).add_const z

theorem ae_paths (hF : PlaneVersion (sd 2) F) (a : Fin 2 → ℝ) (z : ℂ) : ∀ᵐ g ∂plaw (sd 2), Paths z (Lp F a z g) := by
  filter_upwards [ae_ray hk2 hF (a 0) z, ae_ray hk2 hF (a 1) z] with g h0 h1
  have key : ∀ e : PlaneRay, Nice e → Continuous (pos e z) ∧ Tendsto (pos e z) atBot (𝓝 z) := fun e he =>
    ⟨he.cont.add continuous_const, by have := (((he.full.can.2 0).1.1).add_const z); rwa [zero_add] at this⟩
  exact ⟨fun i => by fin_cases i; exacts [(key _ h0).1, (key _ h1).1],
    fun i => by fin_cases i; exacts [(key _ h0).2, (key _ h1).2]⟩

/-- **The event is measurable up to a null set.** -/
theorem nullMeas_ev (hF : PlaneVersion (sd 2) F) (a : Fin 2 → ℝ) (z c : ℂ) (ρ : ℝ) {M T T' : ℝ} (hM : 0 ≤ M) (hTT : T ≤ T') :
    NullMeasurableSet {g | Ev z c ρ M T T' (Lp F a z g)} (plaw (sd 2)) := by
  set A : Set PlaneField := ⋃ n : ℕ, ⋂ i : Fin 2, ⋂ q : ℚ, {g | (q : ℝ) < T' →
    ρ + 1 / (n + 1 : ℝ) ≤ ‖Lp F a z g i q - c‖ ∧ ‖Lp F a z g i q - c‖ ≤ M - 1 / (n + 1 : ℝ)} with hA
  have hAm : MeasurableSet A := by
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => ?_
    have hm := ((meas_Lp (a := a) (z := z) hF i q).sub_const c).norm
    by_cases hq : (q : ℝ) < T'
    · simp only [hq, true_implies]
      exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
    · simp [hq]
  set W : PlaneField → Set ℂ := fun g => (KQ (Lp F a z g) T)ᶜ with hW
  have hWm : ∀ p r, MeasurableSet {g | closedBall p r ⊆ W g} := by
    intro p r
    rcases lt_or_ge r 0 with hr | hr
    · simp [closedBall_eq_empty.2 hr]
    have e : {g | closedBall p r ⊆ W g} = ⋃ n : ℕ, ⋂ i : Fin 2, ⋂ q : ℚ, {g | (q : ℝ) < T →
        r + 1 / (n + 1 : ℝ) ≤ ‖Lp F a z g i q - p‖} := by
      ext g
      simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        have hd : Disjoint (closedBall p r) (KQ (Lp F a z g) T) := Set.disjoint_left.2 fun v hv => h hv
        obtain ⟨δ, hδ, h2⟩ := (hd.exists_thickenings (isCompact_closedBall p r) isClosed_closure)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
        refine ⟨n, fun i q hq => ?_⟩
        by_contra hlt
        rw [not_le] at hlt
        have h3 : Lp F a z g i q ∈ thickening δ (closedBall p r) := by
          rw [thickening_closedBall hδ hr, mem_ball, dist_eq_norm]; linarith
        exact Set.disjoint_left.1 h2 h3 (self_subset_thickening hδ _ (subset_closure ⟨i, q, hq, rfl⟩))
      · rintro ⟨n, hn⟩ v hv hv'
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have h3 : KQ (Lp F a z g) T ⊆ {v | r + 1 / (n + 1 : ℝ) ≤ ‖v - p‖} := by
          refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
          rintro _ ⟨i, q, hq, rfl⟩; exact hn i q hq
        have h4 : r + 1 / (n + 1 : ℝ) ≤ ‖v - p‖ := h3 hv'
        rw [mem_closedBall, dist_eq_norm] at hv
        linarith
    rw [e]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => ?_
    by_cases hq : (q : ℝ) < T
    · simp only [hq, true_implies]
      exact measurableSet_le measurable_const ((meas_Lp (a := a) (z := z) hF i q).sub_const p).norm
    · simp [hq]
  have hB : MeasurableSet {g | c + ((M + 1 : ℝ) : ℂ) ∈ connectedComponentIn (W g) c} :=
    IGBlueprint.Lib.N28_2P2c.meas_comp (fun g => isClosed_closure.isOpen_compl) hWm measurable_const _
  refine (hAm.inter hB.compl).nullMeasurableSet.congr ?_
  filter_upwards [ae_paths hF a z] with g hg
  apply propext
  have hK := hg.KQ_eq T
  have hK' := hg.KQ_eq T'
  have hfree : g ∈ A ↔ ∀ v ∈ KL z (Lp F a z g) T', ρ < ‖v - c‖ ∧ ‖v - c‖ < M := by
    simp only [hA, mem_iUnion, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩ v hv
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      rw [← hK'] at hv
      have h3 : KQ (Lp F a z g) T' ⊆ {v | ρ + 1 / (n + 1 : ℝ) ≤ ‖v - c‖ ∧ ‖v - c‖ ≤ M - 1 / (n + 1 : ℝ)} := by
        have c1 : Continuous fun v : ℂ => ‖v - c‖ := by fun_prop
        have c2 : IsClosed {v : ℂ | ρ + 1 / (n + 1 : ℝ) ≤ ‖v - c‖ ∧ ‖v - c‖ ≤ M - 1 / (n + 1 : ℝ)} :=
          (isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const)
        refine closure_minimal ?_ c2
        rintro _ ⟨i, q, hq, rfl⟩; exact hn i q hq
      have h4 := h3 hv
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    · intro h
      have hne : (KL z (Lp F a z g) T').Nonempty := ⟨z, mem_KL.2 (Or.inl rfl)⟩
      have hc : ContinuousOn (fun v : ℂ => ‖v - c‖) (KL z (Lp F a z g) T') := by fun_prop
      obtain ⟨u, hu, hu'⟩ := (hg.compact T').exists_isMinOn hne hc
      obtain ⟨w, hw, hw'⟩ := (hg.compact T').exists_isMaxOn hne hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 (h u hu).1) (sub_pos.2 (h w hw).2))
      refine ⟨n, fun i q hq => ?_⟩
      have hm : Lp F a z g i q ∈ KL z (Lp F a z g) T' := mem_KL.2 (Or.inr ⟨i, q, hq.le, rfl⟩)
      have h1 : ‖u - c‖ ≤ ‖Lp F a z g i q - c‖ := hu' hm
      have h2 : ‖Lp F a z g i q - c‖ ≤ ‖w - c‖ := hw' hm
      have h3 := hn.trans_le (min_le_left _ _)
      have h4 := hn.trans_le (min_le_right _ _)
      constructor <;> linarith
  have hbd : (∀ v ∈ KL z (Lp F a z g) T', ρ < ‖v - c‖ ∧ ‖v - c‖ < M) →
      (c + ((M + 1 : ℝ) : ℂ) ∉ connectedComponentIn (W g) c ↔
        IsBounded (connectedComponentIn (KL z (Lp F a z g) T)ᶜ c)) := by
    intro h
    rw [bounded_iff hM fun v hv => (h v (KL_mono hTT hv)).2.le, hW]
    simp only [hK]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hfree.1 h1, (hbd (hfree.1 h1)).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hfree.2 h1, (hbd h1).2 h2⟩

end IGBlueprint.Lib.N39_2Fin
