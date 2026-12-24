import IGBlueprint.Lib.N11_4ShlNxt
import IGBlueprint.Lib.N11_4ShlOff
import IGBlueprint.Lib.N11_4SgdTop
import IGBlueprint.Lib.N11_4SdgKer

/-! # Node 11.4, the middle of a walk, `MarkStep`: the rest of a stroke after a gate

`rest_facts`: **the rest of the stroke after its first point on the gate is the path of a fine stage of the domain `d` of `Under`.** -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sgl
open IGBlueprint.Lib.N11_4Shk (Path)
open IGBlueprint.Lib.N8_1Fin (Reg)
open IGBlueprint.Lib.StrongMarkov (segWord segChart)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {t : Side} {w : Wall} {φ : SphereMap} {c : Cursor} {a : Stage}

/-- The rest of a simple curve after a gate which it does not have at its end is simple. -/
theorem simple_rest {b : Curve} {K : Set Sph} (hs : b.Simple) (hK : IsClosed K) (hf : (b.through K).finish ≠ b.finish) : (b.after (b.through K)).Simple := by
  obtain ⟨x, hx, -, -, e1, e2⟩ := N14_1FinTrc.through_seg b hK
  have cr := N11_3Fin.run_cont b
  have I0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  rw [e2]
  refine N11_4Sdj.simple_part hs cr hx I1 (lt_of_le_of_ne hx.2 fun h => hf ?_)
  rw [e1, (N11_3Fin.seg_ends cr I0 hx).2, h]; rfl

/-- **The rest of a stroke after the gate.** -/
theorem rest_facts (H : Hyp Φ t w φ) (S : Stg Φ t w c a) (ha : a ∈ Reg) (hm : Disjoint (c.past.map φ).trace (gt Φ)) (hh : N11_4Sgl.whole φ c a.path ∈ Hit Φ) :
    (aft Φ (N11_4Sgl.whole φ c a.path)).Simple ∧ (thr Φ (N11_4Sgl.whole φ c a.path)).finish = (aft Φ (N11_4Sgl.whole φ c a.path)).start ∧
      (thr Φ (N11_4Sgl.whole φ c a.path)).join (aft Φ (N11_4Sgl.whole φ c a.path)) = N11_4Sgl.whole φ c a.path ∧
      (aft Φ (N11_4Sgl.whole φ c a.path)).finish = φ (c.chart a.path.finish) ∧
      ∃ z b d, Under t w φ Φ (thr Φ (N11_4Sgl.whole φ c a.path)) c z b d ∧ Path d (aft Φ (N11_4Sgl.whole φ c a.path)) := by
  have hs := S.fit.walk.sub
  have cψ := psi_cont H S.st
  have hZ := H.closed
  obtain ⟨h1, h2, h3⟩ := whole_cut H S.st S.fit.walk.start hs hm hh
  obtain ⟨b, d, U⟩ := under_of H S hm hh
  obtain ⟨h₀, St₀⟩ := id S.st
  have iψ : InjOn (psi φ c) (closure half) := H.cht.inj.comp St₀.trav.emb.inj St₀.trav.emb.maps
  set r := a.path.map (psi φ c) with hr
  have sr : r.Simple := simple_pic S.fit.simple hs cψ iψ
  have fr : r.finish = psi φ c a.path.finish := (map_facts hs cψ).2.1
  have off := fin_off H S hm
  have e3 : aft Φ (N11_4Sgl.whole φ c a.path) = r.after (r.through (gt Φ)) := h3
  have ne : (r.through (gt Φ)).finish ≠ r.finish := fun h => off (by rw [← fr, ← h]; exact h1)
  obtain ⟨j1, j2⟩ := N64_2Fin.join_after (N11_3Fin.through_pre (N11_4Sgl.whole φ c a.path) (gt Φ))
  refine ⟨?_, j2, j1, ?_, _, b, d, U, ?_⟩
  · rw [e3]; exact simple_rest sr hZ ne
  · rw [e3, (after_finish hZ).1, fr]; rfl
  -- the path back is a segment of the stage
  · have bcl := U.back.sub
    have eb : b.map (psi φ c) = r.through (gt Φ) := by
      have e := U.back.img
      rw [N14_4.mapOnTrace_apply bcl] at e
      have e' : b.map (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)).f = zoomEnd Φ.J₁.e (ht Φ) (b.map (psi φ c)) :=
        (N17_2Chart.map_map half_cpt isCompact_univ bcl cψ (mapsTo_univ _ _) (N11_4ProtectedStroke.cont_zoom _ _).continuousOn).symm
      have := congrArg (zoomEnd Φ.J₁.e (-(ht Φ))) (e'.symm.trans e)
      rwa [N11_4ProtectedStroke.zoom_cancel_neg, N11_4ProtectedStroke.zoom_cancel_neg] at this
    have pb : b.Prefix a.path := prefix_unmap cψ iψ bcl hs (by rw [eb]; exact N11_3Fin.through_pre _ _)
    have fb : psi φ c b.finish ∈ gt Φ := by rw [← (map_facts bcl cψ).2.1, eb]; exact h1
    have b0 : b.finish ≠ pt 0 := fun h => by
      refine disjoint_left.1 hm ?_ fb
      rw [h, (map_facts St₀.trav.walk.sub H.cont).2.2]
      exact ⟨_, finish_mem _, by rw [St₀.trav.tip]; rfl⟩
    have b1 : b.finish ≠ a.path.finish := fun h => off (h ▸ fb)
    obtain ⟨τ, v0, vl, es, -⟩ := prefix_seg S.fit.gen pb b0 b1
    obtain ⟨e, he, er⟩ := rest_path S.fit (tidy_ordered St₀.ord) v0 vl
    rw [← es] at he er
    have md : ∀ p ∈ closure half, segChart b p ∈ closure half := fun p hp => seg_maps' U.back hp
    have esub : e.path.trace ⊆ closure half := N4_1.trace_path_subset he.reg.gen
    have cs : ContinuousOn (segChart b) (closure half) := by
      obtain ⟨g, F', eg, -⟩ := word_stage S.fit (tidy c.w) vl
      rw [es, ← eg]
      exact (N11_3Fin.zip_maps F'.good v0).2.congr (StrongMarkov.segChart_spec F'.good v0)
    obtain ⟨k1, k2⟩ := N64_2Fin.join_after pb
    have asub : (a.path.after b).trace ⊆ closure half := by
      rw [er, (map_facts esub cs).2.2]; rintro _ ⟨p, hp, rfl⟩; exact md _ (esub hp)
    -- the rest in the chart
    have eR : aft Φ (N11_4Sgl.whole φ c a.path) = (a.path.after b).map (psi φ c) := by
      have e4 : r = (r.through (gt Φ)).join ((a.path.after b).map (psi φ c)) := by
        rw [← eb, ← N8_2Fin.map_join' k2 bcl asub cψ, k1]
      have e5 : (r.through (gt Φ)).finish = ((a.path.after b).map (psi φ c)).start := by
        rw [← eb, (map_facts bcl cψ).2.1, (map_facts asub cψ).1, k2]
      rw [e3]
      have := N11_4Shb.after_nc e5 (e4 ▸ N11_4Shb.simple_nt sr)
      rwa [← e4] at this
    rw [eR, er, U.stroke.dom]
    refine ⟨e, he, ?_⟩
    rw [N17_2Chart.map_map half_cpt half_cpt esub cs (fun p hp => md p hp) cψ]
    refine N17_2Chart.map_congr esub fun p _ => ?_
    have e6 := N11_4Rgd.zoom_inv Φ.J₁.e (-(ht Φ)) ⟨segWord (tidy c.w) b, psi φ c ∘ segChart b⟩
    rw [neg_neg] at e6
    exact congrFun (congrArg ChordData.f e6) p

/-- `Path` depends on the word and on the chart on the closed half-plane only. -/
theorem path_dom {d d' : ChordData} {R : Curve} (h : Path d R) (e1 : d'.w = d.w) (e2 : EqOn d'.f d.f (closure half)) : Path d' R := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, e1 ▸ he, N17_2Chart.map_congr (N4_1.trace_path_subset he.reg.gen) e2⟩

theorem law_dom {k : ℝ} (hk : ordinary k) {d d' : ChordData} (hd : d.good) (e1 : d'.w = d.w) (e2 : EqOn d'.f d.f (closure half)) : d'.law k = d.law k := by
  show (chordal k d'.w).map _ = (chordal k d.w).map _
  rw [e1]
  exact Measure.map_congr ((N11_3Fin.ae_trace_half hk hd.1).mono fun c hc => N17_2Chart.map_congr hc e2)

end IGBlueprint.Lib.N11_4Shl
