import IGBlueprint.Lib.N8_2FinFen

/-!
# Node 8.2: the first pass

`up_low`: the values of the double pass from a state whose left total is below `-2` are at most the lower
limit of the values from the same state with one more remote mark that brings the total above `-2`, with one
more piece in each pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts pushed loc)
open IGBlueprint.Lib.N6_3Fin (Miss)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k w₀ : ℝ}

/-- The states `X j` are `x` with one more remote mark at `Y j`. -/
structure Rm (k c : ℝ) (x : St) (X : ℕ → St) (Y : ℕ → ℝ) : Prop where
  past : ∀ j, (X j).1 = x.1
  chart : ∀ j, (X j).2.2 = x.2.2
  word : ∀ j, Rel k .left (X j).2.1 (ext x.2.1 (Y j) c)
  far : Tendsto Y atTop atBot

theorem Rm.sub {c : ℝ} {x : St} {X : ℕ → St} {Y : ℕ → ℝ} (h : Rm k c x X Y) {ns : ℕ → ℕ}
    (hn : Tendsto ns atTop atTop) : Rm k c x (fun i => X (ns i)) fun i => Y (ns i) :=
  ⟨fun _ => h.past _, fun _ => h.chart _, fun _ => h.word _, h.far.comp hn⟩

/-- The remote mark does not change readiness. -/
theorem Rm.ready {c : ℝ} {x : St} {X : ℕ → St} {Y : ℕ → ℝ} (h : Rm k c x X Y) (hx : x.2.1.ordered) {j : ℕ}
    (hY : Y j < 0) : (X j).2.1.ready ↔ x.2.1.ready := by
  rw [(h.word j).ready_iff, N42_1Fin.ready_iff, N42_1Fin.ready_iff]
  refine and_congr ⟨fun _ => hx, fun _ => (h.word j).ord'⟩ (forall_congr' fun σ => ?_)
  cases σ
  · rw [(ext_cum _ _ _ _).1, ite_eq_right (not_le.2 (abs_pos.2 hY.ne)), add_zero]
  · rw [(ext_cum _ _ _ _).2]

/-- The connector to a nearer site. -/
theorem Rm.con (hk : ordinary k) {c : ℝ} (hc : c ≠ 0) {x : St} {X : ℕ → St} {Y : ℕ → ℝ} (h : Rm k c x X Y)
    {u : Wall} (hI : Inv k .left u x) (hr : ¬ x.2.1.ready) (hXr : ∀ j, ¬ (X j).2.1.ready)
    (hE : sit .left x.2.1 ≠ ∅) (hY : ∀ j, ∀ q ∈ x.2.1.sites .left, Y j < q) (hY0 : ∀ j, Y j < 0) :
    (∀ j, sit .left (X j).2.1 ≠ ∅) ∧
      Rm k c (conS k .left x) (fun j => conS k .left (X j)) fun j => Y j - nxt .left x.2.1 := by
  obtain ⟨h1, h2⟩ := inv_con hk hI hr hE
  have hfin : (abs '' sit .left x.2.1).Finite := by
    refine ((List.finite_toSet ((x.2.1.atSide .left).map Prod.fst)).subset fun q hq => ?_).image _
    obtain ⟨⟨b, hb⟩, -⟩ := hq
    exact List.mem_map.2 ⟨_, hb, rfl⟩
  obtain ⟨p, hp, hpe, hmin⟩ : ∃ p ∈ sit .left x.2.1, nxt .left x.2.1 = p ∧ ∀ q ∈ sit .left x.2.1, |p| ≤ |q| := by
    have h3 := ((nonempty_iff_ne_empty.2 hE).image abs).csInf_mem hfin
    obtain ⟨p, hp, he⟩ := h3
    have h4 : ∀ q ∈ sit .left x.2.1, |p| ≤ |q| := fun q hq => by
      rw [he]; exact csInf_le hfin.bddBelow ⟨q, hq, rfl⟩
    exact ⟨p, hp, nxt_eq hp h4, h4⟩
  have hp0 : p < 0 := by
    have : 0 < Side.left.sign * p := hp.2
    simp only [Side.sign] at this
    linarith
  have hs : ∀ j, sit .left (X j).2.1 = insert (Y j) (sit .left x.2.1) := fun j => by
    rw [(h.word j).sit_eq hk (hXr j), sit_ext (hY0 j)]
  have hn : ∀ j, nxt .left (X j).2.1 = p := fun j => by
    refine nxt_eq (by rw [hs j]; exact .inr hp) fun q hq => ?_
    rw [hs j] at hq
    rcases hq with rfl | hq
    · have := hY j p hp.1
      rw [abs_of_neg hp0, abs_of_neg (hY0 j)]
      linarith
    · exact hmin q hq
  refine ⟨fun j => by rw [hs j]; exact (insert_nonempty _ _).ne_empty, ?_⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · show arcOf (X j) (linePiece 0 (nxt .left (X j).2.1)) = arcOf x (linePiece 0 (nxt .left x.2.1))
    unfold arcOf
    rw [hn j, hpe, h.past j, h.chart j]
  · show bk (N3_2.fillChart (X j).2.2 ∘ translate (nxt .left (X j).2.1 : ℂ)) =
      bk (N3_2.fillChart x.2.2 ∘ translate (nxt .left x.2.1 : ℂ))
    rw [hn j, hpe, h.chart j]
  · show Rel k .left ((X j).2.1.atNewRoot k (nxt .left (X j).2.1))
      (ext (x.2.1.atNewRoot k (nxt .left x.2.1)) (Y j - nxt .left x.2.1) c)
    rw [hn j, hpe, atNewRoot_congr hk.1 (h.word j).ord (h.word j).ord' (h.word j).cum]
    refine ext_root hk hI.ord hp0.le (hY j p hp.1) hc (hY j) fun r hr' => ?_
    rw [← hpe]
    exact h2.hgt.cum_opp hk h2.ord hr'
  · exact tendsto_atBot_add_const_right _ (-nxt .left x.2.1) h.far

/-- An active piece that stays in a bounded region. -/
theorem Rm.act (hk : ordinary k) {c : ℝ} {x : St} {X : ℕ → St} {Y : ℕ → ℝ} (h : Rm k c x X Y)
    {u : Wall} (hI : Inv k .left u x) {a : Stage} (ha : Fit .left x.2.1 a) (hfa : Facts x.2.1 a)
    (hl : a.life ≠ ⊤) {b : ℕ → Stage} (hb : ∀ j, Fit .left (X j).2.1 (b j)) (hfb : ∀ j, Facts (X j).2.1 (b j))
    (hp : ∀ j, (b j).path = a.path) :
    (∀ j, (b j).life ≠ ⊤) ∧ ∃ Y' : ℕ → ℝ, Rm k c (actS x a) (fun j => actS (X j) (b j)) Y' := by
  have hS := fun j => N8_3Fin.same_of_path hfa (hfb j) (hp j).symm
  have hl' : ∀ j, (b j).life ≠ ⊤ := fun j => (hS j).1 ▸ hl
  obtain ⟨y, Sa, wa, oa⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  refine ⟨hl', fun j => loc .left a.toDrive.realDriver a.life.toNNReal (Y j), fun j => ?_, fun j => ?_,
    fun j => ?_, far_loc Sa.drv h.far⟩
  · show arcOf (X j) (b j).path = arcOf x a.path
    unfold arcOf
    rw [hp j, h.past j, h.chart j]
  · show bk (N3_2.fillChart (X j).2.2 ∘ (b j).zipChart (b j).life.toNNReal) =
      bk (N3_2.fillChart x.2.2 ∘ a.zipChart a.life.toNNReal)
    rw [h.chart j, ← (hS j).1, zip_congr (hS j)]
  · show Rel k .left ((b j).reword (X j).2.1 (b j).life.toNNReal)
      (ext (a.reword x.2.1 a.life.toNNReal) (loc .left a.toDrive.realDriver a.life.toNNReal (Y j)) c)
    obtain ⟨y', Sb, wb, ob⟩ := (hb j).stop_at (lt_top_iff_ne_top.2 (hl' j))
    have ed : (b j).toDrive.realDriver = a.toDrive.realDriver := by
      unfold Drive.realDriver
      rw [(hS j).2.2]
    rw [wa, wb, ed, ← (hS j).1, ← ext_pushed]
    exact (h.word j).act hk Sa.drv Sa.lnd (pushed_ordered Sa.drv (h.word j).ord)
      (pushed_ordered Sa.drv (h.word j).ord')

end IGBlueprint.Lib.N8_2Fin
