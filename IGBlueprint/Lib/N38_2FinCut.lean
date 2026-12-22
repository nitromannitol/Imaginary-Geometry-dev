import IGBlueprint.Lib.N38_2FinMeas

/-!
# Node 38.2: the refinement at the cut point `-1`

Given the arc, both parts are filling chords in charts, in which the null set is null. A double visit of the joined path at a
real point of the arc coordinate is a double visit of one part, or a visit of both. In the second case the point is an end of
the arc: the cut point, which is visited once by 38.1, or the landing, which is not in the null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (Vis Many Good Cell Fits Turn turn_of vis_join vis_trace moves_join front_of single_chart
  singleStep prob_in)
open IGBlueprint.Lib.N17_1Fin (parts)
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)
open IGBlueprint.Lib.N19_1Rep (ccl maps_chart inChart_comp ae_inChart)
open IGBlueprint.Lib.N19_3Fin (arcLaw Nice nice_cont turnT turnT_zero turnT_pole turnT_mark law_two)

attribute [-instance] curveTopology

variable {K ε : ℝ} {m : ℕ} {w u : Word} {f g h h' G : SphereMap} {U V V' : Region} {x y : Sph} {p q a : Curve}
  {N : Set ℝ} {y₀ : ℝ} {u' : Word}

local notation "cl" => closure (half : Set Sph)

/-- The null set in the chart `f`. -/
def pull (f : SphereMap) (N : Set ℝ) : Set ℝ := {t | ∃ x ∈ N, f (realPt t) = realPt x}

/-- The level `m` for a part of the path. -/
theorem level_part (hL : Level K ε m) (hK : 0 < K) (hf : StripChart f U x y) (hU : U ⊆ half) (hu : u.filling K)
    (hl : u.nonneg) (hG : ContinuousOn G cl) (hn : Nice (G ∘ f)) (hN : volume N = 0) :
    ∀ᵐ c ∂inChart f (chordal K u), Moves (mapK G c) (ε / 32) m ∨ Free ε (G ∘ f) N (mapK G c) := by
  have ht := N3_2.ae_trace hK hu.1.1
  have hm := maps_chart hf hU
  have h1 := hL u hu hl _ hn N hN
  rw [← inChart_comp ht hf.1.1.2 hm hG, N17_2Layout.inChart_eq (ae_inChart ht hf.1.1.2 hm)] at h1
  exact ae_of_ae_map (measurable_mapK hG).aemeasurable h1

/-- A real point of the closed side is an end of the chart, or it is pulled back. -/
theorem pull_real (hf : StripChart f U x y) (hU : U ⊆ half) {s : ℝ} (hs : s ∈ N) (h1 : realPt s ∈ closure U)
    (h2 : realPt s ≠ y) : ∃ t ∈ pull f N, f (realPt t) = realPt s := by
  obtain ⟨ζ, hζ, he⟩ := front_of hf h1 fun h => N7_3Fin.realPt_not_half s (hU h)
  rcases N17_2Far.frontier_half_cases hζ with rfl | ⟨t, rfl⟩
  · exact absurd (he.symm.trans hf.1.2.2) h2
  · exact ⟨t, ⟨s, hs, he⟩, he⟩

/-- One more movement, or no double visit, for one arc and one pair of paths. -/
theorem pair_free (hT : Turn g G) (hc : Cell K a y₀ h h' V V' u u') (hf : Fits a V V' p q)
    (f0 : ε / 32 ≤ sdist (G pole) (G (pt 0))) (f1 : ε / 32 ≤ sdist (G (pt 0)) (G (realPt (-1))))
    (hN : ∀ s ∈ N, s ≠ 0 ∧ s ≠ -1) (hy : y₀ ∉ N)
    (y5 : Moves (mapK G p) (ε / 32) m ∨ Free ε (G ∘ h) (pull h N) (mapK G p))
    (y6 : Moves (mapK G q) (ε / 32) m ∨ Free ε (G ∘ h') (pull h' N) (mapK G q)) :
    Moves (mapK G (p.join q)) (ε / 32) (m + 1) ∨ Free ε G N (mapK G (p.join q)) := by
  have hG := hT.cont
  have M := hf.meet
  have hab : p.finish = q.start := M.finish.trans M.start.symm
  have k1 : (p.join q).trace ⊆ cl := by rw [N7_3Fin.trace_join hab]; exact union_subset M.inP M.inQ
  rw [mapK_of M.inP] at y5
  rw [mapK_of M.inQ] at y6
  rw [mapK_of k1, N8_2Fin.map_join' hab M.inP M.inQ hG]
  have hab' : (p.map G).finish = (q.map G).start := by
    rw [N6_4Fin.finish_map_on M.inP hG, N6_4Fin.start_map_on M.inQ hG, hab]
  have mv : Moves (p.map G) (ε / 32) m ∨ Moves (q.map G) (ε / 32) m →
      Moves ((p.map G).join (q.map G)) (ε / 32) (m + 1) := by
    refine moves_join hab' ?_ ?_
    · rw [N6_4Fin.start_map_on M.inP hG, N6_4Fin.finish_map_on M.inP hG, M.first, M.finish]; exact f0
    · rw [N6_4Fin.start_map_on M.inQ hG, N6_4Fin.finish_map_on M.inQ hG, M.start, M.last]; exact f1
  rcases y5 with y5 | y5
  · exact Or.inl (mv (Or.inl y5))
  rcases y6 with y6 | y6
  · exact Or.inl (mv (Or.inr y6))
  refine Or.inr fun s hs hv => ?_
  obtain ⟨s0, s1⟩ := hN s hs
  have hsc : realPt s ∈ cl := N9_8.realPt_mem_closure_half s
  -- a visit of the image is a visit of the point
  have tp : ∀ {k}, 0 < k → Vis (p.map G) ε k (G (realPt s)) → realPt s ∈ p.trace := fun hk hv => by
    have h1 := vis_trace hv hk
    rw [N6_4Fin.trace_map_on ccl M.inP hG] at h1
    obtain ⟨ζ, k2, he⟩ := h1
    exact hT.inj (M.inP k2) hsc he ▸ k2
  have tq : ∀ {k}, 0 < k → Vis (q.map G) ε k (G (realPt s)) → realPt s ∈ q.trace := fun hk hv => by
    have h1 := vis_trace hv hk
    rw [N6_4Fin.trace_map_on ccl M.inQ hG] at h1
    obtain ⟨ζ, k2, he⟩ := h1
    exact hT.inj (M.inQ k2) hsc he ▸ k2
  obtain ⟨i, j, hij, vi, vj⟩ := vis_join hab' hv
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain rfl : j = 2 := by omega
    obtain ⟨t, ht, he⟩ := pull_real hc.strip' hc.sub' hs (hf.inQ (tq (by omega) vj)) fun e =>
      s1 (N9_8.realPt_injective e)
    exact y6 t ht (by show Vis _ _ _ (G (h' (realPt t))); rw [he]; exact vj)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain rfl : i = 2 := by omega
    obtain ⟨t, ht, he⟩ := pull_real hc.strip hc.sub hs (hf.inP (tp (by omega) vi)) fun e =>
      s0 (N9_8.realPt_injective (e.trans N17_1Fin.pt_zero_real))
    exact y5 t ht (by show Vis _ _ _ (G (h (realPt t))); rw [he]; exact vi)
  rcases hc.real s (hf.inP (tp hi vi)) (hf.inQ (tq hj vj)) with e | e
  · exact s0 e
  · exact hy (e ▸ hs)

/-- **The refinement for one arc.** -/
theorem arc_free (hP : PullStep) (hK : 8 ≤ K) (hL : Level K ε m) (hT : Turn g G) (hc : Cell K a y₀ h h' V V' u u')
    (c1 : IsComp (half \ a.trace) V) (c2 : IsComp (half \ a.trace) V')
    (f0 : ε / 32 ≤ sdist (G pole) (G (pt 0))) (f1 : ε / 32 ≤ sdist (G (pt 0)) (G (realPt (-1))))
    (hN0 : volume N = 0) (hN : ∀ s ∈ N, s ≠ 0 ∧ s ≠ -1) (hy : y₀ ∉ N)
    (hF : ∀ᵐ z ∂(inChart h (chordal K u)).prod (inChart h' (chordal K u')), Fits a V V' z.1 z.2) :
    ∀ᵐ z ∂(inChart h (chordal K u)).prod (inChart h' (chordal K u')),
      Moves (mapK G (z.1.join z.2)) (ε / 32) (m + 1) ∨ Free ε G N (mapK G (z.1.join z.2)) := by
  have hK0 : 0 < K := by linarith
  have hG := hT.cont
  have i1 := prob_in hK0 hc.fill.1.1 hc.strip.1.1.2
  have i2 := prob_in hK0 hc.fill'.1.1 hc.strip'.1.1.2
  have q1 : Measure.QuasiMeasurePreserving Prod.fst ((inChart h (chordal K u)).prod (inChart h' (chordal K u')))
    (inChart h (chordal K u)) := Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving Prod.snd ((inChart h (chordal K u)).prod (inChart h' (chordal K u')))
    (inChart h' (chordal K u')) := Measure.quasiMeasurePreserving_snd
  filter_upwards [hF, q1.ae (level_part hL hK0 hc.strip hc.sub hc.fill hc.pos hG (hT.nice hc.strip hc.sub)
      (hP a y₀ h V _ _ hc.strip c1 hc.arcReal N hN0)),
    q2.ae (level_part hL hK0 hc.strip' hc.sub' hc.fill' hc.pos' hG (hT.nice hc.strip' hc.sub')
      (hP a y₀ h' V' _ _ hc.strip' c2 hc.arcReal N hN0))] with z hf y5 y6
  exact pair_free hT hc hf f0 f1 hN hy y5 y6

/-- **The refinement for shrinking open sets.** -/
theorem cut_shrink (hL : LandStep) (hP : PullStep) (hQ : PartStep) (hK : 8 ≤ K) (hLev : Level K ε m)
    (hw : w.filling K) (hl : w.nonneg) (hg : Nice g) (f0 : ε / 32 ≤ sdist (g (realPt (-1))) (g (pt 0)))
    (f1 : ε / 32 ≤ sdist (g (realPt (-1))) (g pole)) {U : ℕ → Set ℝ} (hU : ∀ n, IsOpen (U n)) (hA : Antitone U)
    (h0 : (0 : ℝ) ∉ ⋂ n, U n) (h1 : (-1 : ℝ) ∉ ⋂ n, U n) (hN : volume (⋂ n, U n) = 0) :
    ∀ᵐ c ∂inChart g (chordal K w), Moves c (ε / 32) (m + 1) ∨
      (Good ε (g '' frontier half) c → Free ε g (⋂ n, U n) c) := by
  have hgc := nice_cont hg
  have hT := turn_of hg
  have hM : MeasurableSet {c | Moves c (ε / 32) (m + 1) ∨ (Good ε (g '' frontier half) c → Free ε g (⋂ n, U n) c)} :=
    (N17_2Moves.isClosed_moves _ _).measurableSet.union (measurable_free hg hU hA)
  have hΦ : Measurable fun z : Curve × Curve => mapK (g ∘ turnT) (z.1.join z.2) :=
    (measurable_mapK hT.cont).comp CurveMeas.measurable_join
  obtain ⟨t1, t2⟩ := turned_null hN h0 h1
  obtain ⟨κ, hκ, hm, h2, h3⟩ := hQ K hK w hw hl
  rw [law_two (by linarith) hw (N19_1Rep.joint_law hK hw).1 hgc, ← h2]
  refine (ae_map_iff hΦ.aemeasurable hM).2 ((ae_map_iff measurable_snd.aemeasurable (hΦ hM)).2 ?_)
  refine Measure.ae_compProd_of_ae_ae (measurable_snd (hΦ hM)) ?_
  filter_upwards [h3, hL K hK w hw hl _ t1] with a ⟨y, h, h', V, V', u, u', hc, hy, c1, c2, he, hF⟩ h4
  rw [he] at hF ⊢
  filter_upwards [arc_free hP hK hLev hT hc c1 c2 (by
    show _ ≤ sdist (g (turnT pole)) (g (turnT (pt 0)))
    rw [turnT_zero, turnT_pole, CurveBorel.sdist_comm]; exact f0) (by
    show _ ≤ sdist (g (turnT (pt 0))) (g (turnT (realPt (-1))))
    rw [turnT_zero, turnT_mark]; exact f1) t1 t2 (fun hm => h4 y hm hy) hF] with z hz
  refine hz.imp_right fun k _ x hx hv => k _ ⟨x, hx, rfl⟩ ?_
  show Vis _ ε 2 (g (turnT (realPt (-x⁻¹ - 1))))
  rw [turnT_real (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))]
  exact hv

/-- **The refinement at the cut point `-1`.** -/
theorem cutOf : CutOf := by
  intro hL hP hQ K hK ε hε m hLev w hw hl g hg f0 f1 N hN
  have hK0 : 0 < K := by linarith
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := exists_shrink hN 0 (-1)
  have hs : ∀ x : ℝ, ∀ᵐ c ∂inChart g (chordal K w), ¬ Many c 2 (g (realPt x)) := fun x =>
    single_chart hK0 hw.1.1 (nice_cont hg) (N38_1Fin.nice_inj hg) (N9_8.realPt_mem_closure_half x)
      (singleStep K hK w hw hl _ (N17_2Far.pt_real_mem x))
  filter_upwards [cut_shrink hL hP hQ hK hLev hw hl hg f0 f1 u1 u2 (fun h => (u4 0).1 (mem_iInter.1 h 0))
    (fun h => (u4 0).2 (mem_iInter.1 h 0)) u5, good_nice hK hw hl hε hg, hs 0, hs (-1)] with c k1 k2 k3 k4
  refine k1.imp_right fun k x hx hv => ?_
  by_cases e0 : x = 0
  · exact k3 ⟨ε, hε, e0 ▸ hv⟩
  by_cases e1 : x = -1
  · exact k4 ⟨ε, hε, e1 ▸ hv⟩
  exact k k2 x (mem_iInter.2 (u3 x hx e0 e1)) hv

end IGBlueprint.Lib.N38_2Fin
