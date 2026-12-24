import IGBlueprint.Lib.N72_7FinCrtAsm

/-!
# Node 72.7, `CriticalStep` from `CornerStep`: the end

`corner_visit`: a corner whose field passes the moved tests gives the passage. `criticalStep_of : CornerStep → CriticalStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {B : Curve} {t t₀ h k : ℝ} {Φ : SphereMap} {U : Region} {a : ℂ → ℝ} {G : HField}

theorem line_finish (u v : ℝ) : (linePiece u v).finish = realPt v := by
  rw [N63_6Fin.line_raw, N4_3Rep.finish_ofRaw]
  show realPt (u + 1 * (v - u)) = _; rw [one_mul, add_sub_cancel]

theorem run_eta (c : Curve) : Curve.ofFun c.run = c := by
  rw [N1_2.ofFun_eq_ofRaw (q := c.rep) fun u => (N1_2.run_eq_rep c u).symm, N17_2Chart.ofRaw_rep]

theorem part_all (c : Curve) : c.part 0 1 = c := by
  refine Eq.trans ?_ (run_eta c)
  unfold Curve.part
  congr 1; funext s; congr 1; ring

theorem part_nil (c : Curve) : c.part 0 0 = Curve.const (c.run 0) := by
  unfold Curve.part Curve.const
  congr 1; funext s; congr 1; ring

theorem real_inj {u v : ℝ} (e : realPt u = realPt v) : u = v := Complex.ofReal_injective (OnePoint.coe_injective e)

/-- The wall in the moved chart. -/
theorem wall_shift (hΦ : ContinuousOn Φ (closure half)) : (linePiece 0 (-1)).map (Φ ∘ tr1) = (linePiece 1 0).map Φ := by
  have e : (linePiece 0 (-1)).map tr1 = linePiece 1 0 := by
    have h1 : Continuous fun u : ℝ => realPt (0 + u * (-1 - 0)) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    refine (N47_2Fin.map_ofFun (F := fun u : ℝ => realPt (0 + u * (-1 - 0))) (Φ := tr1) h1.continuousOn tr1_cont.continuousOn).trans ?_
    unfold linePiece
    congr 1; funext u
    show tr1 (pt _) = pt _
    rw [tr1_pt]; congr 1; push_cast; ring
  rw [← e]
  exact (N67_1Fin.map_map' tr1_cont.continuousOn (hΦ.mono (by rintro _ ⟨y, hy, rfl⟩; exact tr1_cl (line_sub 0 (-1) hy)))).symm

theorem nil_past (k : ℝ) (b : Steps) (G : HField) : (Outward.result k b [] G).state.past = Curve.const (realPt 0) := by
  have h0 : Outward.count k b [] G = 0 := Nat.le_zero.1 (Nat.sInf_le (show (Outward.atStage k b [] G 0).ended [] from Or.inr (Nat.zero_le _)))
  unfold Outward.result; rw [h0]; rfl

/-- **The passage through a corner.** -/
theorem corner_visit (hk : flowing (dual p.K)) (hC : Corner p (MovedTests S (dual p.K)) x B t t₀ Φ U a h G) (hBs : B.Simple) (hBh : halfChord B) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Visit p S x .left B t := by
  obtain ⟨y0, ysub, G', hG', eG, Rs, Rh, eR⟩ := hC.mem.2 h rfl rfl
  set R := (Outward.result (dual p.K) (edgeSteps (dual p.K) h) edgePlan G').state.past with hR
  set Y := cornerWalk (dual p.K) h G with hY
  set τ : SphereMap := translate ((-1 : ℝ) : ℂ) with hτ
  have τc : Continuous τ := N30_2Trace.continuous_translate _
  have hf : ContinuousOn (Φ ∘ tr1) (closure half) := hC.cont.comp tr1_cont.continuousOn tr1_cl
  have τs : (Y.map τ).start = realPt (-1) := by
    rw [N53_2Fin.start_map_on τc.continuousOn, y0]
    show pt (0 + ((-1 : ℝ) : ℂ)) = pt _; rw [zero_add]
  have hj : (linePiece 0 (-1)).finish = (Y.map τ).start := by rw [τs, line_finish]
  obtain ⟨v₀, hv₀, s1, s2⟩ := N60_4Fin.join_split hj
  rw [← eR] at s1 s2
  have Rv : R.run v₀ = realPt (-1) := by rw [← N60_4Fin.part_finish R 0 v₀, s1, line_finish]
  have hv0 : 0 < v₀ := hv₀.1.lt_of_ne fun e => by
    rw [← e, show R.run 0 = pt 0 from Rh.1] at Rv
    have := real_inj (show realPt 0 = realPt (-1) from Rv); norm_num at this
  have hv1 : v₀ < 1 := hv₀.2.lt_of_ne fun e => by
    rw [e, show R.run 1 = pole from Rh.2.1] at Rv; exact OnePoint.infty_ne_coe _ Rv
  have Yf : (Y.map τ).finish = pole := by rw [← s2, N60_4Fin.part_finish]; exact Rh.2.1
  have hYne : Y.run 1 ≠ Y.run 0 := fun e => by
    have e1 : τ Y.finish = τ Y.start := congrArg τ e
    rw [← N63_6Fin.finish_mapK τc.continuousOn, ← N53_2Fin.start_map_on τc.continuousOn, Yf, τs] at e1
    exact OnePoint.infty_ne_coe _ e1
  obtain ⟨l, hl, hdown⟩ := hC.down
  obtain ⟨σ, hσ, hσO, r, hr, haway⟩ := hC.away
  -- the time of the end of the piece in the walk
  obtain ⟨γ₂, T₂⟩ := N72_5Fin.exists_tl (R := Y) (c := 0) (f := τ) ⟨le_rfl, zero_lt_one⟩ hYne τc.continuousOn (N5_2L.translate_injective _).injOn
  rw [part_all] at T₂
  obtain ⟨γ₁, T₁⟩ := N72_5Fin.exists_tl (R := R) (c := v₀) (f := id) ⟨hv0.le, hv1⟩ (by
    rw [show R.run 1 = pole from Rh.2.1, show R.run 0 = pt 0 from Rh.1]; exact OnePoint.infty_ne_coe _) continuousOn_id (injOn_id _)
  rw [s2, N1_1.map_id] at T₁
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσI : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσ
  have g0 : 0 < γ₂ σ := by rw [← T₂.zero]; exact T₂.mono i0 hσI hσ.1
  have g1 : γ₂ σ < 1 := by rw [← T₂.one]; exact T₂.mono hσI i1 hσ.2
  have j0 : v₀ ∈ Icc v₀ 1 := ⟨le_rfl, hv1.le⟩
  have j1 : (1 : ℝ) ∈ Icc v₀ 1 := ⟨hv1.le, le_rfl⟩
  obtain ⟨w, hw, ew⟩ : ∃ w ∈ Icc v₀ 1, γ₁ w = γ₂ σ := by
    have := intermediate_value_Icc hv1.le T₁.cont
    rw [T₁.zero, T₁.one] at this
    exact this ⟨g0.le, g1.le⟩
  have w0 : v₀ < w := hw.1.lt_of_ne fun e => by rw [← e, T₁.zero] at ew; exact g0.ne ew
  have w1 : w < 1 := hw.2.lt_of_ne fun e => by rw [e, T₁.one] at ew; exact g1.ne ew.symm
  have piece : R.part v₀ w = (Y.part 0 σ).map τ := by
    have h1 := T₁.part v₀ j0 w hw
    have h2 := T₂.part 0 i0 σ hσI
    rw [T₁.zero, ew, N1_1.map_id] at h1
    rw [T₂.zero] at h2
    exact h1.symm.trans h2
  have Ysub : (Y.part 0 σ).trace ⊆ closure half := by
    rw [N15_1.trace_part Y le_rfl hσ.1.le hσ.2.le]
    rintro _ ⟨u, hu, rfl⟩; exact ysub ⟨u, ⟨hu.1, hu.2.trans hσ.2.le⟩, rfl⟩
  have eΦ : (Φ ∘ tr1) ∘ τ = Φ := funext fun y => congrArg Φ (tr1_back y)
  have e2 : (R.part v₀ w).map (Φ ∘ tr1) = B.part t r := by
    rw [piece, N67_1Fin.map_map' τc.continuousOn (hf.mono (by rintro _ ⟨y, hy, rfl⟩; exact N47_2Fin.Pie.tr_cl _ (Ysub hy))), eΦ]
    exact haway
  have e1 : (R.part 0 v₀).map (Φ ∘ tr1) = B.part l t := by rw [s1, wall_shift hC.cont]; exact hdown
  have Rsub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 → (R.part u v).trace ⊆ closure half := fun hu huv hv => by
    rw [N15_1.trace_part R hu huv hv]
    rintro _ ⟨o, ho, rfl⟩; exact Rh.2.2 ⟨o, ⟨hu.trans ho.1, ho.2.trans hv⟩, rfl⟩
  have e3 : (R.part 0 w).map (Φ ∘ tr1) = B.part l r := by
    rw [← N60_4Fin.join_adj R hv0.le w0.le, N8_2Fin.map_join' (by rw [N60_4Fin.part_finish, N60_4Fin.part_start]) (Rsub le_rfl hv0.le hv1.le) (Rsub hv0.le w0.le w1.le) hf, e1, e2,
      N60_4Fin.join_adj B hl.2.le hr.1.le]
  -- the secants
  obtain ⟨α, β, hα, hβ, t', ht', v, hv, hc1, hc2⟩ := corner_secants hC hBs hBh Rs Rh hv0 w0.le w1 ht.1 hr.1 hr.2 Rv (fun y hy => by
    have h1 : realPt y ∈ (linePiece 0 (-1)).trace := by
      rw [N62_7Fin.Slit.line_trace]
      exact ⟨y, by rw [uIcc_of_ge (by norm_num)]; exact hy, rfl⟩
    rw [← s1, N15_1.trace_part R le_rfl hv0.le hv1.le] at h1
    exact h1) e2
  refine ⟨l, hl, r, hr, U, Φ ∘ tr1, fun z => a (z + 1), edgeSteps (dual p.K) h, edgePlan, pt '' Metric.ball (-1) 2, wallWin, G', ⟨shift_ext hC, rfl, rfl⟩, hC.sub, hC.cone, shift_lift hC,
    edge_valid, edgePlan_valid, edge_permits hk hC.permits, fun y hy q e hq => ?_, fun y q e hq => ?_, OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball, ?_, hG', ?_,
    0, by simp [edgePlan], fun i hi => ?_, 0, i0, 0, i0, w, ⟨hv0.le.trans w0.le, w1.le⟩, ?_, ?_, e3, α, β, hα, hβ, t', ⟨hl.2.trans ht'.1, ht'.2⟩, v, ⟨hv0.trans hv.1, hv.2⟩, hc1, hc2⟩
  · have hy1 : y ≠ -1 := fun e => hy (Finset.mem_singleton.2 e)
    have e' : Φ (realPt (y + 1)) = realPt q := by
      rw [← e]; show _ = Φ (tr1 (pt y)); rw [tr1_pt]; show Φ (pt ((y + 1 : ℝ) : ℂ)) = _; push_cast; rfl
    have hy2 : y + 1 < 0 := by
      rcases lt_trichotomy (y + 1) 0 with h1 | h1 | h1
      · exact h1
      · exact absurd (by linarith) hy1
      · exact absurd ⟨q, e'.symm⟩ (hC.wall _ h1)
    obtain ⟨q', e1, -, e2⟩ := hC.arc _ hy2
    obtain ⟨f1, f2⟩ := hC.flat _ hy2
    have f1' : a ((y : ℂ) + 1) = 0 := by rw [← f1]; push_cast; rfl
    dsimp only
    rw [f1', mul_zero, sub_zero, ← real_inj (e1.symm.trans e'), e2]
    refine ⟨?_, ite_eq_left (by linarith)⟩
    refine f2.comp (f := fun z : ℂ => z + 1) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun z : ℂ => z + 1) (𝓝 (y : ℂ)) (𝓝 ((y : ℂ) + 1)) := (continuous_id.add continuous_const).tendsto _
      push_cast
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using up_one hz
  · by_contra hy
    have hy1 : y ≠ -1 := fun e => hy (Finset.mem_singleton.2 e)
    have e' : Φ (realPt (y + 1)) = realPt q := by
      rw [← e]; show _ = Φ (tr1 (pt y)); rw [tr1_pt]; show Φ (pt ((y + 1 : ℝ) : ℂ)) = _; push_cast; rfl
    rcases lt_trichotomy (y + 1) 0 with h1 | h1 | h1
    · obtain ⟨q', e1, e2, -⟩ := hC.arc _ h1
      rw [real_inj (e1.symm.trans e')] at e2; exact e2 hq
    · exact hy1 (by linarith)
    · exact hC.wall _ h1 ⟨q, e'.symm⟩
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.1, rfl⟩, ⟨z, hz.2, rfl⟩⟩
    · rintro ⟨⟨z, hz, rfl⟩, ⟨z', hz', e⟩⟩
      rw [OnePoint.coe_injective e] at hz'
      exact ⟨z, ⟨hz, hz'⟩, rfl⟩
  · rw [eG]; exact shift_field hC
  · rw [edge_angle i hi]; simp [Side.θ, Side.sign]
  · show R.part 0 0 = (Outward.result (dual p.K) (edgeSteps (dual p.K) h) [] G').state.past
    rw [part_nil, nil_past]; congr 1; exact Rh.1
  · rw [← N60_4Fin.join_adj R hv0.le w0.le, N7_3Fin.trace_join (by rw [N60_4Fin.part_finish, N60_4Fin.part_start]), s1, piece]
    rintro y (hy | hy)
    · rw [N62_7Fin.Slit.line_trace] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      rw [uIcc_of_ge (by norm_num)] at hu
      refine ⟨(u : ℂ), ?_, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, show (u : ℂ) - -1 = ((u + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    · rw [map_tr τc.continuousOn] at hy
      obtain ⟨_, hz, rfl⟩ := hy
      obtain ⟨z, hz', rfl⟩ := hσO hz
      clear hz
      have hz := hz'
      refine ⟨z + ((-1 : ℝ) : ℂ), ?_, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      rwa [show z + ((-1 : ℝ) : ℂ) - -1 = z - 0 by push_cast; ring]

/-- **`CriticalStep` from the corner.** -/
theorem criticalStep_of (hc : CornerStep) : CriticalStep := by
  intro p hp hcr S hS
  have hk := N47_2Fin.dual_flowing hp.1.1
  filter_upwards [hc p hp hcr S _ hS (movedTests_full hk hS)] with x hx hf hs d hd t ht e
  obtain ⟨t₀, -, Φ, U, a, h, G, hC⟩ := hx hf hs d hd t ht e
  obtain ⟨b1, b2⟩ := bank_ends hs .left
  exact corner_visit hk hC (hs.2.2.1.1.1 .left).1 ⟨b1, b2, fun y hy => hs.2.2.1.2.2.1 (Or.inr (N57_2Fin.rim_of hy))⟩ ht

end IGBlueprint.Lib.N72_7Fin
