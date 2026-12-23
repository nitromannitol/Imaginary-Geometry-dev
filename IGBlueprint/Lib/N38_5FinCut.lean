import IGBlueprint.Lib.N38_5FinSep

/-!
# Node 38.5: the cut at `-1`

`past_level`, `fut_level`: the two parts of the critical path, in the chart of the path, have one of the two properties of the
level. `cut_one`: a point with three visits is visited three times by one part, because of `Sep` and `Sep'`. `cutStep`:
`CutStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N17_1Fin (PastOk futLaw parts glue tn mob_tn measurable_glue glue_undo fut_ends fut_prob lawA lawB
  crit_facts CritFacts cut_facts gap_half fut_split wallB)
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N19_1Rep (ccl)
open IGBlueprint.Lib.N19_3Fin (Nice nice_cont turnT turnT_zero turnT_pole turnT_mark mob_turnT)
open IGBlueprint.Lib.N38_1Fin (Vis Many Turn turn_of isClosed_vis isClosed_ex vis_trace moves_join)

attribute [-instance] curveTopology

variable {K ε : ℝ} {m : ℕ} {c : Curve} {g G : SphereMap}

local notation "cl" => closure (half : Set Sph)

/-- One more movement count, or no point with three visits, in a chart. -/
def Fine (ε : ℝ) (m : ℕ) (G : SphereMap) (c : Curve) : Prop := Moves (mapK G c) (ε / 32) m ∨ Two ε (mapK G c)

theorem isClosed_three (ε : ℝ) : IsClosed {c : Curve | ∃ z, Vis c ε 3 z} :=
  isClosed_ex (S := {x : Curve × Sph | Vis x.1 ε 3 x.2}) (isClosed_vis ε 3)

theorem measurableSet_fine (hG : ContinuousOn G cl) : MeasurableSet {c | Fine ε m G c} := by
  have h : MeasurableSet {c : Curve | Moves c (ε / 32) m ∨ Two ε c} := by
    refine (N17_2Moves.isClosed_moves (ε / 32) m).measurableSet.union ?_
    have h1 := (isClosed_three ε).measurableSet.compl
    have e : {c : Curve | Two ε c} = {c : Curve | ∃ z, Vis c ε 3 z}ᶜ :=
      Set.ext fun c => ⟨fun h ⟨z, hz⟩ => h z hz, fun h z hz => h ⟨z, hz⟩⟩
    rw [← e] at h1
    exact h1
  exact measurable_mapK hG h

/-- **The past given its arm.** -/
theorem past_level (hS : SideStep) (hK : narrow K) (hε : 0 < ε) (hL : Level K ε m) (hT : Turn g G) {A : Curve}
    {μ : Measure Curve} [IsProbabilityMeasure μ]
    (hI : independentPieces μ (gaps (escaping A)) fun C => inChart C.chart (critical K))
    (hp : ∀ᵐ p ∂μ, PastOk A p ∧ p.trace ⊆ cl) : ∀ᵐ p ∂μ, Fine ε m G p :=
  hS K hK ε hε m hL (escaping A) μ inferInstance hI (hp.mono fun _ h => ⟨h.1.2.2.order, h.2⟩) G hT.cont hT.inj
    fun _ hC => hT.nice (N17_3Fin.chart_spec hC.1) (gap_half hC)

/-- **The future over a fixed arm.** -/
theorem fut_level (hS : SideStep) (hK : narrow K) (hε : 0 < ε) (hL : Level K ε m) (hT : Turn g G) {A : Curve}
    (hA : landed A) : ∀ᵐ f ∂futLaw K, Fine ε m (G ∘ undo (A, A)) f := by
  have := lawB hK
  obtain ⟨u1, u2, u3, u4, u5⟩ := undo_facts (a := (A, A)) hA
  obtain ⟨η, e1, e2, e3, e4⟩ := fut_split hK
  change _ = futLaw K at e2
  have hG : ContinuousOn (G ∘ undo (A, A)) cl := hT.cont.comp u1 u3
  have hGi : InjOn (G ∘ undo (A, A)) cl := hT.inj.comp u2 u3
  have h1 := fut_ends hK
  rw [← e2] at h1
  have hpd : pole ∉ onSphere (incident A (-1)).dom := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hs' : StripChart (undo (A, A)) (onSphere (incident A (-1)).dom) (undo (A, A) (pt 0)) (undo (A, A) pole) := by
    rw [u4, u5]; exact undo_strip (a := (A, A)) hA
  have hdom : undo (A, A) '' half ⊆ half := by
    rw [undo_half (a := (A, A)) hA]
    exact fun z hz => (N6_6Region.dom_in (exists_inc hA).spec.1 hz).1
  rw [← e2]
  refine AeFactor.ae_map_of_ae measurable_snd ?_
  refine Measure.ae_compProd_of_ae_ae (measurable_snd (measurableSet_fine hG)) ?_
  filter_upwards [e3, Measure.ae_ae_of_ae_compProd (e4.and (ae_of_ae_map measurable_snd.aemeasurable h1))] with B b1 b2
  refine hS K hK ε hε m hL (wallB B) (η B) inferInstance b1 (b2.mono fun _ h => ⟨h.1.2.order, h.2.2.2⟩) _ hG hGi
    fun C hC => ?_
  have h2 := N17_2Comp.stripChart_comp hpd hs' (N17_3Fin.chart_spec hC.1) (gap_half hC)
  exact hT.nice h2 ((image_mono (gap_half hC)).trans hdom)

/-- **Both parts of the path.** -/
theorem parts_level (h3 : LawStep) (hS : SideStep) (hK : narrow K) (hε : 0 < ε) (hL : Level K ε m) (hT : Turn g G) :
    ∀ᵐ c ∂critical K, Fine ε m G (parts c).1 ∧ Fine ε m G (parts c).2 := by
  obtain ⟨θ, mθ, t1, t2, t3, t4⟩ := h3 K hK
  have pA := lawA hK
  have pf := fut_prob hK
  set J := chordal (dual K) (outgoing (dual K)) ⊗ₘ θ with hJ
  have hM := measurableSet_fine (ε := ε) (m := m) hT.cont
  have hΨ : Measurable fun x : (Curve × Curve) × Curve => (x.1.2, glue (x.1.1, x.2)) :=
    (measurable_snd.comp measurable_fst).prodMk
      (measurable_glue.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hB : MeasurableSet {x : Curve × Curve | Fine ε m G x.1 ∧ Fine ε m G x.2} :=
    (measurable_fst hM).inter (measurable_snd hM)
  have key : ∀ᵐ x ∂J.prod (futLaw K), Fine ε m G x.1.2 ∧ Fine ε m G (glue (x.1.1, x.2)) := by
    have hN : MeasurableSet {x : (Curve × Curve) × Curve | Fine ε m G x.1.2 ∧ Fine ε m G (glue (x.1.1, x.2))} := hΨ hB
    refine (Measure.ae_prod_iff_ae_ae hN).2 ?_
    have hP : ∀ᵐ y ∂J, Fine ε m G y.2 := by
      refine Measure.ae_compProd_of_ae_ae (measurable_snd hM) ?_
      filter_upwards [t1, Measure.ae_ae_of_ae_compProd t2] with A a1 a2
      exact past_level hS hK hε hL hT a1 (a2.mono fun _ h => ⟨h.1, h.2.2.2.2⟩)
    filter_upwards [hP, t2] with y h1 h2
    have hA := h2.1.1
    obtain ⟨u1, -, u3, -⟩ := undo_facts (a := (y.1, y.1)) hA
    filter_upwards [fut_level hS hK hε hL hT hA, fut_ends hK] with f h4 ⟨_, _, h5⟩
    refine ⟨h1, ?_⟩
    have h6 : (f.map (undo (y.1, y.1))).trace ⊆ cl := by
      rw [N6_4Fin.trace_map_on ccl h5 u1]
      rintro _ ⟨z, hz, rfl⟩; exact u3 (h5 hz)
    have h7 : mapK G (glue (y.1, f)) = mapK (G ∘ undo (y.1, y.1)) f := by
      rw [glue_undo hA h5 y.1, mapK_of h6, mapK_of h5, N17_2Chart.map_map ccl ccl h5 u1 u3 hT.cont]
    show Moves _ _ _ ∨ Two _ _
    rw [h7]; exact h4
  have h5 : ∀ᵐ x ∂(critical K).map parts, Fine ε m G x.1 ∧ Fine ε m G x.2 := by
    rw [t4]
    exact (ae_map_iff hΨ.aemeasurable hB).2 key
  exact ae_of_ae_map t3 h5

/-- **One path.** -/
theorem cut_one (hε : 0 < ε) (hg : Nice g) (h : CritFacts c) (ho : N38_4Fin.Once c) (s1 : Sep c) (s2 : Sep' c)
    (f1 : ε / 32 ≤ sdist (g (realPt (-1))) (g (pt 0))) (f2 : ε / 32 ≤ sdist (g (realPt (-1))) (g pole))
    (hF : Fine ε m (g ∘ turnT) (parts c).1 ∧ Fine ε m (g ∘ turnT) (parts c).2) :
    Moves (c.map g) (ε / 32) (m + 1) ∨ Two ε (c.map g) := by
  have hT := turn_of hg
  have hG := hT.cont
  have hgc := nice_cont hg
  have hgi := N38_1Fin.nice_inj hg
  have hc := h.half.2.2
  obtain ⟨M, hj⟩ := cut_facts h
  obtain ⟨p1, p2⟩ := parts_eq h
  obtain ⟨F1, F2⟩ := hF
  -- a part of the path in the chart
  have hpart : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → ((c.part a b).map tn).map (g ∘ turnT) = (c.part a b).map g := by
    intro a b ha hab hb
    have h1 := part_in hc ha hab hb
    rw [N17_2Chart.map_map ccl ccl h1 mob_tn.cont.continuousOn mob_tn.closed hG]
    exact N17_2Chart.map_congr h1 fun z _ => congrArg g (N17_3Fin.tn_cube z)
  have hcg : c.map g = ((parts c).1.map (g ∘ turnT)).join ((parts c).2.map (g ∘ turnT)) := by
    have h1 : (c.map tn).trace ⊆ cl := by
      rw [N6_3Fin.map_trace_of mob_tn.cont]
      rintro _ ⟨z, hz, rfl⟩; exact mob_tn.closed (hc hz)
    rw [← N8_2Fin.map_join' (M.finish.trans M.start.symm) M.inP M.inQ hG, ← hj,
      N17_2Chart.map_map ccl ccl hc mob_tn.cont.continuousOn mob_tn.closed hG]
    exact N17_2Chart.map_congr hc fun z _ => (congrArg g (N17_3Fin.tn_cube z)).symm
  have mv : Moves ((parts c).1.map (g ∘ turnT)) (ε / 32) m ∨ Moves ((parts c).2.map (g ∘ turnT)) (ε / 32) m →
      Moves (c.map g) (ε / 32) (m + 1) := by
    rw [hcg]
    have e0 : (g ∘ turnT) pole = g (pt 0) := congrArg g turnT_pole
    have e1 : (g ∘ turnT) (pt 0) = g (realPt (-1)) := congrArg g turnT_zero
    have e2 : (g ∘ turnT) (realPt (-1)) = g pole := congrArg g turnT_mark
    refine moves_join ?_ ?_ ?_
    · rw [N6_4Fin.finish_map_on M.inP hG, N6_4Fin.start_map_on M.inQ hG, M.finish, M.start]
    · rw [N6_4Fin.start_map_on M.inP hG, N6_4Fin.finish_map_on M.inP hG, M.first, M.finish, e0, e1, sdist_comm]
      exact f1
    · rw [N6_4Fin.start_map_on M.inQ hG, N6_4Fin.finish_map_on M.inQ hG, M.start, M.last, e1, e2]; exact f2
  unfold Fine at F1 F2
  rw [mapK_of M.inP] at F1
  rw [mapK_of M.inQ] at F2
  rcases F1 with F1 | F1
  · exact Or.inl (mv (Or.inl F1))
  rcases F2 with F2 | F2
  · exact Or.inl (mv (Or.inr F2))
  right
  -- the time of the cut point
  obtain ⟨t₀, ht₀, he₀⟩ := h.real (-1)
  have hτ : c.rep ⟨t₀, ht₀⟩ = realPt (-1) := by rw [← N17_2Chart.run_coe]; exact he₀
  set τ : unitInterval := ⟨t₀, ht₀⟩ with hτd
  obtain ⟨h1, h2, h3⟩ := mark_time h ho hτ
  rw [p1, h1, hpart le_rfl h2.le h3.le] at F1
  rw [p2, h1, hpart h2.le h3.le le_rfl] at F2
  intro z hz
  have hz' := vis_trace hz (by norm_num)
  rw [N6_4Fin.trace_map_on ccl hc hgc] at hz'
  obtain ⟨ζ, hζ, rfl⟩ := hz'
  -- the three visits on the clock of the path
  have hv : ∃ t : ℕ → unitInterval, Monotone t ∧ (∀ i < 3, c.rep (t (2 * i)) = ζ) ∧
      ∀ i, i + 1 < 3 → c.rep (t (2 * i + 1)) ≠ ζ := by
    have h4 := hz
    rw [N17_2Chart.map_eq ccl hc hgc, N38_1Fin.vis_ofRaw] at h4
    obtain ⟨t, k1, k2, k3⟩ := h4
    refine ⟨t, k1, fun i hi => hgi (hc (N17_2Chart.rep_mem_trace c _)) (hc hζ) (k2 i hi), fun i hi he => ?_⟩
    have k4 := k3 i hi
    rw [show N17_2Chart.comp g c.rep hgc (fun u => hc (N17_2Chart.rep_mem_trace c u)) (t (2 * i + 1)) =
      g (c.rep (t (2 * i + 1))) from rfl, he, sdist_self] at k4
    exact absurd k4 (not_le.2 hε)
  obtain ⟨t, k1, k2, k3⟩ := hv
  have a0 : c.rep (t 0) = ζ := k2 0 (by norm_num)
  have a2 : c.rep (t 2) = ζ := k2 1 (by norm_num)
  have a4 : c.rep (t 4) = ζ := k2 2 (by norm_num)
  have b1 : c.rep (t 1) ≠ ζ := k3 0 (by norm_num)
  have b3 : c.rep (t 3) ≠ ζ := k3 1 (by norm_num)
  have l01 : t 0 ≤ t 1 := k1 (by norm_num)
  have l12 : t 1 ≤ t 2 := k1 (by norm_num)
  have l23 : t 2 ≤ t 3 := k1 (by norm_num)
  have l34 : t 3 ≤ t 4 := k1 (by norm_num)
  rcases le_total (t 2) τ with h5 | h5
  · -- two visits before the cut: all of them
    refine F1 _ (part_vis hc hgc hgi h2 (hc hζ) ?_ (by norm_num) hz)
    rintro s ⟨hs, hs'⟩
    refine ⟨hs.1, not_lt.1 fun hlt => ?_⟩
    refine s1 (t 0) (t 1) (t 2) τ ⟨s, hs⟩ l01 l12 h5 hlt.le hτ (a0.trans a2.symm) (a2 ▸ b1) ?_
    rw [a2, ← N17_2Chart.run_coe]; exact hs'
  · refine F2 _ (part_vis hc hgc hgi h3 (hc hζ) ?_ (by norm_num) hz)
    rintro s ⟨hs, hs'⟩
    refine ⟨not_lt.1 fun hlt => ?_, hs.2⟩
    refine s2 ⟨s, hs⟩ τ (t 2) (t 3) (t 4) hlt.le h5 l23 l34 hτ (a4.trans a2.symm) (a2 ▸ b3) ?_
    rw [a2, ← N17_2Chart.run_coe]; exact hs'

/-- **One more movement by the cut.** -/
theorem cutStep : CutStep := by
  intro h3 hS K hK hsep ε hε m hL g hg f1 f2
  have := crit_prob hK
  refine N19_1Cor.frame_ae (crit_map hK (nice_cont hg)) ?_
  filter_upwards [hsep, crit_facts hK, N38_4Fin.onceStep K hK, parts_level h3 hS hK hε hL (turn_of hg)] with c a1 a2 a3 a4
  exact cut_one hε hg a2 a3 a1.1 a1.2 f1 f2 a4

end IGBlueprint.Lib.N38_5Fin
