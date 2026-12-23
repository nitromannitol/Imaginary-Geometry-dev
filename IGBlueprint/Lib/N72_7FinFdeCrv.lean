import IGBlueprint.Lib.CurveMapCongr
import IGBlueprint.Lib.N72_7FinFdeWlk
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N63_6FinOut

/-!
# Node 72.7, `EndStep`: curves

`seg_mat`: matched strands have the same track. `chart_cont`: the chart of the old state is continuous. `past_mat`: the old curve is the new curve seen through
`targetMap m`. `cut_pre`: a prefix of a prefix and the piece in between. `tail_map`: the image of a tail is a tail of the image. `seg_eq`: a simple curve on a segment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin

local notation "I" => unitInterval

variable {k θ m e κ : ℝ}

/-! ### Parts -/

/-- A prefix of a prefix, and the piece in between. -/
theorem cut_pre {R X Y : Curve} {κ₁ : ℝ} (h0 : 0 < κ₁) (hY : R.part 0 κ₁ = Y) (hX : X.Prefix Y) (hne : X.finish ≠ Y.finish) :
    ∃ κ₀, 0 ≤ κ₀ ∧ κ₀ < κ₁ ∧ R.part 0 κ₀ = X ∧ ∃ t ∈ Ico (0 : ℝ) 1, R.part κ₀ κ₁ = Y.part t 1 := by
  obtain ⟨τ, hτ, rfl⟩ := hX
  obtain ⟨g, g0, g1, gs, gm, hg⟩ := N60_4Fin.sub_part R 0 κ₁
  rw [hY] at hg
  obtain ⟨a, ha, rfl⟩ := gs hτ
  have h1 := hg 0 a le_rfl ha.1 ha.2
  have h2 := hg a 1 ha.1 ha.2 le_rfl
  have hn : ∀ u : ℝ, 0 + (κ₁ - 0) * u = κ₁ * u := fun u => by ring
  rw [g0, hn, hn, mul_zero] at h1
  rw [g1, hn, hn, mul_one] at h2
  have hga : g a ≠ 1 := fun h => hne (by rw [h, N60_4Fin.part_all])
  have ha1 : a ≠ 1 := fun h => hga (by rw [h, g1])
  exact ⟨κ₁ * a, mul_nonneg h0.le ha.1, by nlinarith [lt_of_le_of_ne ha.2 ha1], h1.symm, g a, ⟨hτ.1, lt_of_le_of_ne hτ.2 hga⟩, h2.symm⟩

/-- The image of a tail is a tail of the image. -/
theorem tail_map {Y : Curve} {Φ : SphereMap} (hΦ : Continuous Φ) (hi : Function.Injective Φ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ c ∈ Ico (0 : ℝ) 1, (Y.part t 1).map Φ = (Y.map Φ).part c 1 := by
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (c := Y) hΦ.continuousOn hi.injOn
  have h1 : t ∈ I := ⟨ht.1, ht.2.le⟩
  have h2 := hσ.part h1 N60_4Fin.i1 ht.2.le
  have h3 := hσ.mono h1 N60_4Fin.i1 ht.2
  rw [hσ.one] at h2 h3
  exact ⟨σ t, ⟨(hσ.mem h1).1, h3⟩, h2.symm⟩

/-- A simple curve on a segment from one end to the other is the segment. -/
theorem seg_eq {A : Curve} (hA : A.Simple) {x y : ℝ} (hxy : x ≠ y) (h0 : A.start = realPt x) (h1 : A.finish = realPt y) (hs : A.trace ⊆ realPt '' uIcc x y) :
    A = linePiece x y := by
  obtain ⟨l1, l2⟩ := N59_1Fin.line_simple hxy
  have l3 : (linePiece x y).finish = realPt y := N62_6Fin.line_fin x y
  refine N9_4Fin.simple_eq hA l1 ?_ (h0.trans l2.symm) (h1.trans l3.symm)
  refine N7_4Fin.arc_full (N60_4Fin.run_cont _).continuousOn l1 ?_ ?_ ?_ ?_
  · exact (isPreconnected_Icc.image _ (N60_4Fin.run_cont A).continuousOn)
  · rw [← N62_7Fin.Slit.line_trace] at hs; exact hs
  · rw [show (linePiece x y).run 0 = A.run 0 from l2.trans h0.symm]; exact ⟨0, N60_4Fin.i0, rfl⟩
  · rw [show (linePiece x y).run 1 = A.run 1 from l3.trans h1.symm]; exact ⟨1, N60_4Fin.i1, rfl⟩

/-! ### Matched strands -/

theorem seg_mat {a a' : Stage} {T T' : ℝ≥0} (he : 0 < e) (hκ : 0 < κ) (ha : Continuous a.η) (ha' : Continuous a'.η) (hT : 0 < T) (h : Mat e κ a a' T T') :
    (a'.segment T').map (mv e κ) = a.segment T := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := h
  have hT0 : (0 : ℝ) < T := hT
  have hc : ∀ {b : Stage}, Continuous b.η → ∀ S : ℝ≥0, Continuous fun u : ℝ => pt (b.η ((S : ℝ) * u).toNNReal) := fun hb S =>
    OnePoint.continuous_coe.comp (hb.comp (continuous_real_toNNReal.comp (by fun_prop)))
  have hm : ∀ u ∈ I, ((T' : ℝ) * u).toNNReal ∈ Icc (0 : ℝ≥0) T' := fun u hu =>
    ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T'.coe_nonneg hu.2)⟩
  have hmono := h2.monotoneOn
  have hb : ∀ t ∈ Icc (0 : ℝ≥0) T', σ t ≤ T := fun t ht => h4 ▸ hmono ht ⟨bot_le, le_rfl⟩ ht.2
  unfold Stage.segment
  rw [N47_2Fin.map_ofFun (hc ha' T').continuousOn (mv_cont he hκ).continuousOn]
  refine Eq.trans ?_ (StrongMarkov.ofFun_comp' (F := fun u : ℝ => pt (a.η ((T : ℝ) * u).toNNReal)) (φ := fun u : ℝ => (σ ((T' : ℝ) * u).toNNReal : ℝ) / T)
    (hc ha T).continuousOn (fun u hu => ⟨by positivity, (div_le_one hT0).2 (hb _ (hm u hu))⟩) ?_ ?_ ?_ ?_)
  · refine N1_2.ofFun_congr fun u hu => ?_
    show mv e κ (pt (a'.η ((T' : ℝ) * u).toNNReal)) = pt (a.η ((T : ℝ) * ((σ ((T' : ℝ) * u).toNNReal : ℝ) / T)).toNNReal)
    rw [mul_div_cancel₀ _ hT0.ne', Real.toNNReal_coe]
    exact (h5 _ (hm u hu)).symm
  · have h6 : ContinuousOn (fun u : ℝ => σ ((T' : ℝ) * u).toNNReal) I :=
      h1.comp (continuous_real_toNNReal.comp (by fun_prop)).continuousOn hm
    exact (NNReal.continuous_coe.comp_continuousOn h6).div_const _
  · intro u hu v hv huv
    refine div_le_div_of_nonneg_right ?_ hT0.le
    exact_mod_cast hmono (hm u hu) (hm v hv) (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left huv T'.coe_nonneg))
  · simp [h3]
  · simp [h4, hT0.ne']

/-! ### The old chart -/

theorem dil_half (hκ : 0 < κ) : MapsTo (dilation κ) (closure half) (closure half) := by
  refine MapsTo.closure_of_continuousOn ?_ (N61_1.continuous_dilation hκ.ne').continuousOn
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, (N47_2FinLaw.conf_dil hκ).maps hz, rfl⟩

/-- `mv e κ` has an inverse on the closed half-plane. -/
theorem mv_onto (he : 0 < e) (hκ : 0 < κ) {z : Sph} : mv e κ (dilation κ⁻¹ (targetMap (-e) z)) = z := by
  have h1 : ∀ w : Sph, dilation κ (dilation κ⁻¹ w) = w := fun w => by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe u =>
      show pt ((κ : ℂ) * (((κ⁻¹ : ℝ) : ℂ) * u)) = pt u
      have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
      congr 1; push_cast; field_simp
  show targetMap e (dilation κ _) = z
  rw [h1, N33_1Fin.targetMap_inv he.ne']

theorem chart_cont {f f' : SphereMap} (hm : 0 < m) (he : 0 < e) (hκ : 0 < κ) (hf' : ContinuousOn f' (closure half))
    (hc : ∀ z ∈ closure half, targetMap m (f' z) = f (mv e κ z)) : ContinuousOn f (closure half) := by
  have h1 := N63_6Fin.target_cl he
  have h2 := dil_half (inv_pos.2 hκ)
  have h3 : ContinuousOn (fun z => targetMap m (f' (dilation κ⁻¹ (targetMap (-e) z)))) (closure half) :=
    (N33_1Fin.continuous_targetMap hm.ne').comp_continuousOn (hf'.comp
      ((N61_1.continuous_dilation (inv_pos.2 hκ).ne').comp (N33_1Fin.continuous_targetMap (neg_ne_zero.2 he.ne'))).continuousOn fun z hz => h2 (h1 hz))
  refine h3.congr fun z hz => ?_
  show f z = targetMap m _
  rw [hc _ (h2 (h1 hz)), mv_onto he hκ]

/-- **The old curve is the new curve**, seen through `targetMap m`. -/
theorem past_mat {f f' : SphereMap} {q q' : Curve} {a a' : Stage} {v' : Word} {T T' : ℝ≥0} (hm : 0 < m) (he : 0 < e) (hκ : 0 < κ) (hf' : Geo f' q')
    (hc : ∀ z ∈ closure half, targetMap m (f' z) = f (mv e κ z)) (hp : q'.map (targetMap m) = q) (ha : Continuous a.η) (ha' : Reg v' a')
    (hT' : (T' : ℝ≥0∞) ≤ a'.life) (hT : 0 < T) (h : Mat e κ a a' T T') :
    (q'.join ((a'.segment T').map f')).map (targetMap m) = q.join ((a.segment T).map f) := by
  have hTm := N33_1Fin.continuous_targetMap hm.ne'
  have hcp : IsCompact (closure half) := isClosed_closure.isCompact
  have hs := N47_3Fin.seg_sub ha' hT'
  have hj : q'.finish = ((a'.segment T').map f').start := by rw [(N7_3Fin.map_facts hs hf'.cont).1, N47_3Fin.seg_start ha', hf'.tip]
  have hE : EqOn (targetMap m ∘ f') (f ∘ mv e κ) (a'.segment T').trace := fun z hz => hc z (hs hz)
  rw [N63_6Fin.map_joinK isCompact_univ hj (subset_univ _) (subset_univ _) hTm.continuousOn, hp,
    N17_2Chart.map_map hcp isCompact_univ hs hf'.cont (mapsTo_univ _ _) hTm.continuousOn, CurveMapCongr.map_congr hE,
    ← N17_2Chart.map_map hcp hcp hs (mv_cont he hκ).continuousOn (mv_half he hκ) (chart_cont hm he hκ hf'.cont hc), seg_mat he hκ ha ha'.cont hT h]

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
