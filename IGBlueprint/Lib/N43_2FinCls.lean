import IGBlueprint.Lib.N43_2FinLand

/-!
# Node 43.2: the curve of a ray which lands

`closeStep`: the step `CloseStep`. The curves of the ray up to its levels form a Cauchy sequence (`dist_crv`), because the tail of
the ray is near the landing point; the space of curves is complete.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local notation "I" => unitInterval

/-- The curves of a path up to two times are near if the path is nearly constant between them. -/
theorem dist_crv {β : ℝ → ℂ} {z : ℂ} {T T' ε : ℝ} (h : Trk β z T') (hT : T ≤ T') (hε : 0 ≤ ε)
    (hb : ∀ t ∈ Icc T T', dist (pt (β t)) (pt (β T)) ≤ ε) : dist (h.mono hT).crv h.crv ≤ π / 2 * ε := by
  set a := Trk.ti T' T with ha
  have ha0 : 0 < a := Trk.ti_pos
  have haI : a ∈ I := Trk.ti_mem hT
  have hmI : ∀ u : I, min (u : ℝ) a ∈ I := fun u => ⟨le_min u.2.1 ha0.le, (min_le_left _ _).trans u.2.2⟩
  let g : RawCurve := ⟨fun u => ex h.raw (min (u : ℝ) a),
    (continuous_ex _).comp (continuous_subtype_val.min continuous_const)⟩
  have hψ : ∀ u : I, min ((u : ℝ) / a) 1 ∈ I := fun u => ⟨le_min (div_nonneg u.2.1 ha0.le) zero_le_one, min_le_right _ _⟩
  have e1 : (h.mono hT).crv = Curve.ofRaw g := by
    show Curve.ofRaw (h.mono hT).raw = _
    rw [h.raw_mono hT]
    refine (N6_3.ofRaw_comp_mono (ψ := fun u : I => (⟨min ((u : ℝ) / a) 1, hψ u⟩ : I)) ?_ ?_ ?_ ?_ fun u => ?_).symm
    · exact Continuous.subtype_mk ((continuous_subtype_val.div_const a).min continuous_const) _
    · intro u v huv
      exact min_le_min (div_le_div_of_nonneg_right (show (u : ℝ) ≤ v from huv) ha0.le) le_rfl
    · exact Subtype.ext (by simp)
    · exact Subtype.ext (by
        show min (((1 : I) : ℝ) / a) 1 = 1
        exact min_eq_right ((one_le_div ha0).2 haI.2))
    · show ex h.raw (min (u : ℝ) a) = h.raw (projIcc 0 1 _ (0 + (a - 0) * min ((u : ℝ) / a) 1))
      have : 0 + (a - 0) * min ((u : ℝ) / a) 1 = min (u : ℝ) a := by
        rw [zero_add, sub_zero, mul_min_of_nonneg _ _ ha0.le, mul_one, mul_div_cancel₀ _ ha0.ne']
      rw [this]; rfl
  rw [e1]
  show dist (Curve.ofRaw g) (Curve.ofRaw h.raw) ≤ _
  rw [CurveBorel.dist_ofRaw]
  refine (CurveBorel.matchCost_le_dist g h.raw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (ContinuousMap.dist_le hε).2 fun u => ?_
  show dist (ex h.raw (min (u : ℝ) a)) (h.raw u) ≤ ε
  rw [← ex_coe h.raw u]
  rcases le_total (u : ℝ) a with hu | hu
  · rw [min_eq_left hu, dist_self]; exact hε
  · obtain ⟨t, ht, h3⟩ := Trk.exists_ti (T := T') u.2 (ha0.trans_le hu)
    rw [min_eq_right hu, ← h3, ha, h.at_ti hT, h.at_ti ht, dist_comm]
    exact hb t ⟨Trk.ti_le_iff.1 (h3 ▸ hu), ht⟩

variable {z : ℂ} {γ : Ray}

/-- The level curves of a ray are the curves of its path. -/
theorem trk_fine (hf : N28_2Fin.Fine (around hWin z) γ) (n : ℕ) :
    ∃ h : Trk (N43_1Fin.pos hWin z γ) z (Ray.endTime (around hWin z) γ n), Ray.geometry hWin z γ n = h.crv := by
  have hw := hf.walks
  have hg := hw.geo n
  have h0 : Trk (fun t => (γ n).η t + z) z (Ray.endTime (around hWin z) γ n) :=
    ⟨hg.2.2.1.add continuousOn_const, by simpa using hg.1.add_const z⟩
  have he : EqOn (N43_1Fin.pos hWin z γ) (fun t => (γ n).η t + z) (Iic (Ray.endTime (around hWin z) γ n)) := fun t ht => by
    show posAt _ _ _ + z = _
    rw [(hw.read ht).2]
  have h1 : Trk (N43_1Fin.pos hWin z γ) z (Ray.endTime (around hWin z) γ n) :=
    ⟨h0.cont.congr he, h0.bot.congr' (by filter_upwards [Iic_mem_atBot _] with t ht using (he ht).symm)⟩
  refine ⟨h1, ?_⟩
  show ((γ n).prefixTo (Ray.endTime (around hWin z) γ n)).map (translate z) = _
  rw [N30_1RayPrefix.prefixTo_map_eq_raw hg z]
  show Curve.ofRaw h0.raw = Curve.ofRaw h1.raw
  rw [h1.raw_congr h0 he]

theorem crv_start {β : ℝ → ℂ} {T : ℝ} (h : Trk β z T) : h.crv.start = pt z := by
  show (Curve.ofRaw h.raw).start = _
  rw [N4_3Rep.start_ofRaw, ← h.at_zero, ← ex_coe]; rfl

theorem crv_finish {β : ℝ → ℂ} {T : ℝ} (h : Trk β z T) : h.crv.finish = pt (β T) := by
  show (Curve.ofRaw h.raw).finish = _
  rw [N4_3Rep.finish_ofRaw, ← h.at_ti le_rfl, ← ex_coe]
  congr 1
  unfold Trk.ti
  simp

attribute [-instance] curveTopology in
/-- **The curve of a ray which lands.** -/
theorem closeStep : CloseStep := by
  intro z γ q hz hf hq hl
  have hP := path_of_fine hf
  have hw := hf.walks
  have hq' : Tendsto (fun t => pt (N43_1Fin.pos hWin z γ t)) (late (Alive (around hWin z) γ)) (𝓝 q) :=
    N25_6Fin.tendsto_of_lands hl
  choose h hh using trk_fine hf
  set G := Ray.geometry hWin z γ with hG
  set T := Ray.endTime (around hWin z) γ with hT
  have hTm : StrictMono T := strictMono_nat_of_lt_succ hw.strict
  -- the tail of the path is near `q`
  have hlate : ∀ ε > 0, ∃ N, ∀ t ∈ Alive (around hWin z) γ, T N ≤ t → dist (pt (N43_1Fin.pos hWin z γ t)) q < ε := fun ε hε => by
    obtain ⟨a, ha, h1⟩ := (mem_late hP.ne).1 (hq' (Metric.ball_mem_nhds q hε))
    obtain ⟨N, hN⟩ := hw.level ha
    exact ⟨N, fun t ht hNt => h1 ⟨ht, hN.trans_le hNt⟩⟩
  -- the level curves are a Cauchy sequence
  have hC : CauchySeq G := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hlate (ε / (4 * π)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hle : T N ≤ T n := hTm.monotone hn
    have h1 := dist_crv (h n) hle (ε := ε / (2 * π)) (by positivity) fun t ht => by
      have a1 := hN t ⟨n, ht.2⟩ ht.1
      have a2 := hN (T N) ⟨N, le_rfl⟩ le_rfl
      refine (dist_triangle_right _ _ q).trans ((add_le_add a1.le a2.le).trans (le_of_eq ?_))
      field_simp; ring
    rw [dist_comm, hh N, hh n]
    refine lt_of_le_of_lt h1 ?_
    have : π / 2 * (ε / (2 * π)) = ε / 4 := by field_simp; ring
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hC
  have hcl : ∀ n, (G n).trace ⊆ closure half := fun n => by
    rw [hh n, Trk.trace_crv]
    refine (image_mono (insert_subset hz ?_)).trans subset_closure
    rintro _ ⟨t, ht, rfl⟩
    exact hP.maps ⟨n, ht⟩
  have e : Ray.limitPath hWin z γ = c := by
    have h2 : directedLimit atTop G (Ray.limitPath hWin z γ) :=
      Classical.epsilon_spec (p := fun c => directedLimit atTop G c) ⟨c, (directedLimit_iff _ _).2 hc⟩
    exact tendsto_nhds_unique ((directedLimit_iff _ _).1 h2) hc
  rw [e]
  have hd : Tendsto (fun n => dist (G n) c) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hc
  have hs : c.start = pt z := by
    refine (N1_2.eq_of_sdist_eq_zero (le_antisymm (ge_of_tendsto' hd fun n => ?_) (N17_2Far.sdist_nonneg _ _))).symm
    have := N4_3Start.sdist_start_le (G n) c
    rwa [hh n, crv_start, ← hh n] at this
  have hfin : c.finish = q := by
    have h1 : Tendsto T atTop (late (Alive (around hWin z) γ)) := fun S hS => by
      obtain ⟨a, ha, h1⟩ := (mem_late hP.ne).1 hS
      obtain ⟨N, hN⟩ := hw.level ha
      exact mem_map.2 (mem_atTop_sets.2 ⟨N, fun n hn => h1 ⟨⟨n, le_rfl⟩, hN.trans_le (hTm.monotone hn)⟩⟩)
    have h2 : Tendsto (fun n => sdist (pt (N43_1Fin.pos hWin z γ (T n))) c.finish) atTop (𝓝 (sdist q c.finish)) :=
      ((CurveRepMeasurable.continuous_sdist.comp (continuous_id.prodMk continuous_const)).tendsto q).comp (hq'.comp h1)
    refine (N1_2.eq_of_sdist_eq_zero (le_antisymm (le_of_tendsto_of_tendsto' h2 hd fun n => ?_)
      (N17_2Far.sdist_nonneg _ _))).symm
    have := N17_2Ends.sdist_finish_le (G n) c
    rwa [hh n, crv_finish, ← hh n] at this
  refine ⟨⟨(directedLimit_iff _ _).2 hc, hfin ▸ hl, hs, hfin ▸ hq⟩, hfin, ?_, hcl⟩
  exact (N17_2Chart.isClosed_traceIn isClosed_closure).mem_of_tendsto hc (Eventually.of_forall hcl)

end IGBlueprint.Lib.N43_2Fin
