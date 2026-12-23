import IGBlueprint.Lib.N9_4FinCnjF

/-!
# Node 9.4: the reversal of all direct laws

`dd_all`: the reversal `Dd` holds for every wall. One path is good for all walls with rational positions
and the same increments; seen from its pocket these walls are dense among the walls with these increments,
and the direct laws depend continuously on the positions. `ss_all`: the reversal of a left shield, for every
middle path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical BoundedContinuousFunction

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {v : Wall} {M : Curve}

/-- The wall with the increments of `v` at the positions `q`. -/
def Wq (v : Wall) (q : v.Idx → ℚ) : Wall := ⟨v.bottom, List.ofFn fun i => ((q i : ℝ), v.diff i)⟩

theorem Wq_snd (q : v.Idx → ℚ) : (Wq v q).steps.map Prod.snd = v.steps.map Prod.snd := by
  show (List.ofFn fun i => ((q i : ℝ), v.diff i)).map Prod.snd = _
  rw [List.map_ofFn]
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp [Wall.diff]

theorem Wq_valid {q : v.Idx → ℚ} (h1 : StrictMono q) (h2 : ∀ i, 0 < q i) : (Wq v q).valid := by
  rw [N7_3Fin.valid_iff]
  refine ⟨List.pairwise_ofFn.2 fun i j h => ?_, fun m hm => ?_⟩
  · show ((q i : ℚ) : ℝ) < (q j : ℚ)
    exact_mod_cast h1 h
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hm
    show (0 : ℝ) < (q i : ℚ)
    exact_mod_cast h2 i

theorem Wq_top (q : v.Idx → ℚ) : (Wq v q).top = v.top := by
  rw [top_eq, top_eq, Wq_snd]; rfl

/-- Rational positions close to increasing positions. -/
theorem exists_rat {n : ℕ} {y : Fin n → ℝ} (hy : StrictMono y) (h0 : ∀ i, 0 < y i) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Fin n → ℚ, StrictMono q ∧ (∀ i, 0 < q i) ∧ ∀ i, |(q i : ℝ) - y i| < ε := by
  have key : ∀ i, ∃ q : ℚ, (q : ℝ) < y i ∧ (0 : ℝ) < q ∧ (∀ j, y j < y i → y j < q) ∧ y i - ε < q := fun i => by
    have h1 : ∀ᶠ r in 𝓝[<] (y i), 0 < r ∧ (∀ j, y j < y i → y j < r) ∧ y i - ε < r := by
      have a1 : ∀ᶠ r in 𝓝[<] (y i), 0 < r := nhdsWithin_le_nhds (lt_mem_nhds (h0 i))
      have a2 : ∀ᶠ r in 𝓝[<] (y i), ∀ j, y j < y i → y j < r := eventually_all.2 fun j => by
        by_cases h : y j < y i
        · filter_upwards [nhdsWithin_le_nhds (s := Iio (y i)) (lt_mem_nhds h)] with r hr _ using hr
        · exact Eventually.of_forall fun r h' => absurd h' h
      have a3 : ∀ᶠ r in 𝓝[<] (y i), y i - ε < r := nhdsWithin_le_nhds (lt_mem_nhds (by linarith))
      filter_upwards [a1, a2, a3] with r b1 b2 b3 using ⟨b1, b2, b3⟩
    obtain ⟨l, hl, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < y i from hl)
    exact ⟨q, hq2, h2 ⟨hq1, hq2⟩⟩
  choose q h1 h2 h3 h4 using key
  refine ⟨q, fun i j h => ?_, fun i => by exact_mod_cast h2 i, fun i => ?_⟩
  · have : ((q i : ℚ) : ℝ) < q j := (h1 i).trans (h3 j i (hy h))
    exact_mod_cast this
  · rw [abs_lt]
    constructor <;> linarith [h1 i, h4 i]

/-- Walls with rational positions, seen through `T`, move to `v`. -/
theorem exists_mov (hv : v.valid) (T : ℝ ≃o ℝ) (h0 : T 0 = 0) : ∃ q : ℕ → v.Idx → ℚ,
    (∀ n, StrictMono (q n) ∧ ∀ i, 0 < q n i) ∧ Mov v fun n => mvU T (Wq v (q n)) := by
  have h0' : T.symm 0 = 0 := by rw [← h0, T.symm_apply_apply, h0]
  have hy : StrictMono fun i => T.symm (v.pos i) := T.symm.strictMono.comp hv.1
  have hy0 : ∀ i, 0 < T.symm (v.pos i) := fun i => by rw [← h0']; exact T.symm.lt_iff_lt.2 (hv.2 i)
  choose q h1 h2 h3 using fun n : ℕ => exists_rat hy hy0 (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨q, fun n => ⟨h1 n, h2 n⟩, hv, Eventually.of_forall fun n =>
    ⟨mvU_valid h0 (Wq_valid (h1 n) (h2 n)), rfl, ?_⟩, fun i => ?_⟩
  · rw [← Wq_snd (q n)]
    simp [mvU, mvM, List.map_map, Function.comp_def]
  · rcases lt_or_ge i v.steps.length with hi | hi
    · have e : ∀ n, ((mvU T (Wq v (q n))).steps.getD i (0, 0)).1 = T (q n ⟨i, hi⟩) := fun n => by
        rw [List.getD_eq_getElem _ _ (by simpa [mvU, mvM, Wq] using hi)]
        simp [mvU, mvM, Wq]
      simp only [e]
      rw [List.getD_eq_getElem _ _ hi]
      have h4 : Tendsto (fun n => (q n ⟨i, hi⟩ : ℝ)) atTop (𝓝 (T.symm (v.pos ⟨i, hi⟩))) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Real.dist_eq]; exact (h3 n _).le
      have h5 := (T.continuous.tendsto _).comp h4
      rw [T.apply_symm_apply] at h5
      exact h5
    · have e : ∀ n, ((mvU T (Wq v (q n))).steps.getD i (0, 0)).1 = 0 := fun n => by
        rw [List.getD_eq_default _ _ (by simpa [mvU, mvM, Wq] using hi)]
      simp only [e]
      rw [List.getD_eq_default _ _ hi]
      exact tendsto_const_nhds

/-- **The reversal of the direct laws.** -/
theorem dd_all (h74 : H74) (h65 : H65) (hk : ordinary k) (hv : v.valid) : Dd k v := by
  have hT := hTop hk
  have hF := fam hk
  have hfin : ∀ {u : Wall}, u.valid → (ZL u).weighted k univ < ⊤ := fun hu =>
    (ok h74 hk hT (ZL_valid hu) rfl).fin
  have hQ := Q_mid hk (ZL_valid hv) rfl (hfin hv)
  have := (Q_facts hk (ZL_valid hv) (hfin hv)).1
  -- one path which is good for all rational positions
  have h1 : ∀ᵐ M ∂(ZL v).Q k, ∀ q : v.Idx → ℚ, (Wq v q).valid → Ss k (Wq v q) M := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (Wq v q).valid
    · have h2 := star_ae h74 h65 hk hq
      have h3 : (ZL v).Q k ≪ (ZL (Wq v q)).Q k :=
        Q_ac hk (ZL_valid hq) (ZL_valid hv) rfl rfl (fun s => by cases s <;> rfl)
          (fun s => by cases s; exacts [Wq_top q, rfl]) (hfin hq) (hfin hv)
      filter_upwards [h3.ae_le h2] with M hM _
      have hm := N17_2Rev.measurable_changeEnds
      unfold Ss
      rw [hM, Measure.map_map hm hm, show changeEnds ∘ changeEnds = id from funext N6_5Fin.changeEnds_invol,
        Measure.map_id]
    · exact Eventually.of_forall fun M h => absurd h hq
  obtain ⟨M, hM, h2⟩ := (hQ.and h1).exists
  obtain ⟨T, h0, hT'⟩ := inSide_eq_mv hM .left
  obtain ⟨q, hq, hmov⟩ := exists_mov hv T h0
  have hw : ∀ n, (Wq v (q n)).valid := fun n => Wq_valid (hq n).1 (hq n).2
  have hD : ∀ n, Dd k (mvU T (Wq v (q n))) := fun n => by
    have := (star_iff hk hM (hw n)).1 (h2 _ (hw n))
    rwa [show (Wq v (q n)).inSide (incident M (-1)) = mvU T (Wq v (q n)) from hT' _ (hw n)] at this
  have hvv : ∀ n, (mvU T (Wq v (q n))).valid := fun n => mvU_valid h0 (hw n)
  have p1 := dirLaw_prob (dbl_of (hF.base .left v hv))
  have p2 := dirLaw_prob (dbl_of (hF.base .right v.flip (flip_valid hv)))
  have hm := N17_2Rev.measurable_changeEnds
  have p3 : IsProbabilityMeasure ((dirLaw k .left v).map changeEnds) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 p1
  unfold Dd
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have t1 := dir_tendsto (s := .left) (fun u hu => hF.base .left u hu) hk (aeFit hk) hmov hvv
    (f.continuous.comp continuous_ends) (C := ‖f‖) fun c => bcf_abs f _
  have t2 := dir_tendsto (s := .right) (fun u hu => hF.base .right u hu) hk (aeFit hk) hmov.flip
    (fun n => flip_valid (hvv n)) f.continuous (C := ‖f‖) fun c => bcf_abs f _
  rw [int_ends]
  refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
  rw [← show _ = _ from hD n, int_ends]; rfl

/-- **The reversal of a left shield.** -/
theorem ss_all (h74 : H74) (h65 : H65) (hk : ordinary k) {u : Wall} (hu : u.valid) (hM : Middle M) : Ss k u M :=
  (star_iff hk hM hu).2 (dd_all h74 h65 hk (inSide_valid (s := .left) hM hu))

end IGBlueprint.Lib.N9_4Fin
