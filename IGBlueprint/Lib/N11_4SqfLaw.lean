import IGBlueprint.Lib.N11_4SqfStr

/-! # Node 11.4, the middle of a walk, `RecStep`: the laws of the strokes are the same

`lawIn_same`: states with the same records have the same law of the stroke in the last domain. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z z' : Pt} {γ γ' : Fin 3 → ℂ → Sph} {d d' : ChordData}

/-- The law of a chord depends on the chart on the closed half plane only. -/
theorem law_same {k : ℝ} (hk : 0 < k) (hd : d.good) (hw : d.w = d'.w) (hf : EqOn d.f d'.f (closure half)) : d.law k = d'.law k := by
  show (chordal k d.w).map _ = (chordal k d'.w).map _
  rw [← hw]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hk hd.1.1] with c hc
  exact N7_3Base.curve_map_congr_trace fun p hp => hf (hc hp)

theorem Two.law (h : Two Φ N₀ B₀ z z' γ γ' d d') (o : Off Φ z γ d) (o' : Off Φ z' γ' d') {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) : lawIn Φ d z = lawIn Φ d' z' := by
  have e : Stroke Φ z = Stroke Φ z' := funext fun σ => propext (h.stroke_iff o o' T σ)
  have e1 : pick Φ z = pick Φ z' := by
    funext c
    unfold pick
    rw [e]
  unfold lawIn
  rw [e1, e, law_same T.hk.1 h.l.cl.good h.word h.chart]

theorem off_of {N : ℕ} {B δ H : ℝ} {g : Fin 3 → Key × Key → ℂ → Sph} {E : Fin 3 → Pt → Comparison 1} {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) (hδ : 0 < δ)
    (hg : Gates Φ N₀ B₀ δ H g) (c : N11_4Scw.Chain Φ N₀ B₀ N B δ g E) (hz : Rdy Φ N₀ B₀ z) : Off Φ z (fun j => g j (key Φ z)) (E 2 z).alt.d :=
  ⟨fun _ hd => row_run T.hk hδ (c.row hz) hd, fun σ s j hj => (hg.fit z hz j hj).off σ (.inl s)⟩

/-- **States with the same records have the same law.** -/
theorem lawIn_same {N : ℕ} {B δ H : ℝ} {g : Fin 3 → Key × Key → ℂ → Sph} {E : Fin 3 → Pt → Comparison 1} {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) (hδ : 0 < δ)
    (hg : Gates Φ N₀ B₀ δ H g) (c : N11_4Scw.Chain Φ N₀ B₀ N B δ g E) (he : EdgeAt Φ N₀ B₀ N B δ H) (ho : OnceAt Φ N₀ B₀ N B δ H) (hz : Rdy Φ N₀ B₀ z) (hi : z.μ ≠ .idle)
    (hz' : Rdy Φ N₀ B₀ z') (hi' : z'.μ ≠ .idle) (h : z.rf Φ = z'.rf Φ) : lawIn Φ (E 2 z).alt.d z = lawIn Φ (E 2 z').alt.d z' :=
  (two_of hg c he ho hz hi hz' hi' h).law (off_of T hδ hg c hz) (off_of T hδ hg c hz') T

end IGBlueprint.Lib.N11_4Sqf
