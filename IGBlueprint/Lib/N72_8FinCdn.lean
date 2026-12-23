import IGBlueprint.Lib.N72_8FinCdnTal
import IGBlueprint.Lib.N72_5FinTas
import IGBlueprint.Lib.N72_5FinWlk
import IGBlueprint.Lib.N72_3FinEas
import IGBlueprint.Lib.N72_8FinRebDefs

/-!
# Node 72.8: `CurDown`, from node 42.2

`tail_all`: the old sides of a record are made of tested pieces near their ends, at both collisions (ADAPTED COPIES of `tip_ne`, `emb_zero`, `rec_old` (N72_5FinLap) and
`tailStep` (N72_5FinTas), with `Go` for `Good`). `curDown_of`: only this clause of the current disk contains the tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Cdn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N72_3Fin.Lap IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N72_3Fin.Pair (lapF)
open IGBlueprint.Lib.N60_4Fin (part_start part_finish part_tr)
open IGBlueprint.Lib.N72_7Fin (Cur)

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision}

theorem tip_ne (h : Go p x.1) : x.1.tip (T p x.1) ≠ 0 := by
  have h1 := h.lg_exp 1
  rw [mul_one, Real.toNNReal_coe] at h1
  rw [← h1]; exact Complex.exp_ne_zero _

/-- The values of the embedding at the two ends of the lap lie over the tip. -/
theorem emb_zero (hd : d.record p x) : coneProjection (d.embed (realPt 0)) = pt (x.1.tip (T p x.1)) ∧
    coneProjection (d.embed (realPt (-1))) = pt (x.1.tip (T p x.1)) := by
  have hc := (rec_cut hd).1
  obtain ⟨-, -, -, -, -, -, -, -, h1, -, h2, -, -, -, h3, -⟩ := hd.1
  have key : ∀ y : ℝ, ConeCollision.raw (realPt y) = pt 1 → coneProjection (d.embed (realPt y)) = pt (x.1.tip (T p x.1)) := fun y hy => by
    have h4 := h3 (N9_8.realPt_mem_closure_half y)
    rw [h2] at h4
    refine h4.trans ?_
    show d.chart (ConeCollision.raw (realPt y)) = _
    rw [hy, h1, hc]
  have r0 : ConeCollision.raw (realPt 0) = pt 1 := by
    show ConeCollision.raw (pt ((0 : ℝ) : ℂ)) = _
    rw [raw_pt]; simp
  refine ⟨key 0 r0, key (-1) ?_⟩
  have := raw_int 0 (-1)
  rw [← r0, ← this]; congr 2; push_cast; ring

/-- **The past of a record is the lift of the path.** -/
theorem rec_old (h : Go p x.1) (hd : d.record p x) : d.old.encloses (old p x.1) ∧ (old p x.1).finish = d.embed (realPt 0) := by
  have hc := (rec_cut hd).1
  have he := (emb_zero hd).1
  have hs := h.sound
  obtain ⟨-, -, ⟨t, ht, h1, h2, -⟩, h3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h4, -, -, -, h5, -⟩ := hd.1
  have htI : t ∈ unitInterval := ⟨(N4_1.firstTime_mem _ _).1.trans ht.1.le, ht.2.le.trans (N4_1.firstTime_mem _ _).2⟩
  set X := (p.lift x).through {d.lap.start} with hX
  obtain ⟨⟨-, a1, a2, a3, -⟩, a4, -⟩ := lift_spec (r := x.1) ⟨hs.life, hs.valid, hs.zero, hs.cont⟩ hs.gen hs.seed p x.2
  have hst : d.lap.start = d.embed (realPt 0) := by
    rw [h4]
    have hsub : (linePiece 0 (-1)).trace ⊆ closure half := by rw [lapF.1]; rintro _ ⟨y, -, rfl⟩; exact N9_8.realPt_mem_closure_half y
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h6, -⟩ := hd.1
    exact (N7_4Fin.map_facts' (h6.2.mono hsub)).1.trans (congrArg d.embed lapF.2.1)
  have hXs : X.start = pole := by rw [← h2, part_start]; exact a1
  have hXf : X.finish = d.embed (realPt 0) := by rw [← h2, part_finish, h1, hst]
  have hXt : X.trace = (p.lift x).run '' Icc 0 t := by rw [← h2, part_tr _ le_rfl htI.1 htI.2]
  have hl : LiftAt x.1 (T p x.1) X := by
    refine ⟨hXs, ?_, ?_, by rw [h3, hc]⟩
    · rw [hXt]; rintro _ ⟨u, hu, rfl⟩; exact a2 ⟨u, ⟨hu.1, hu.2.trans htI.2⟩, rfl⟩
    · rw [hXt]; rintro ⟨u, hu, e⟩
      have hu0 : u ≠ 0 := fun h0 => by
        rw [h0] at e; exact OnePoint.infty_ne_coe _ ((show (p.lift x).run 0 = pole from a1).symm.trans e)
      by_cases hu1 : u = 1
      · have ht1 : t = 1 := le_antisymm htI.2 (by rw [← hu1]; exact hu.2)
        have h6 : d.embed (realPt 0) = pt 0 := by rw [← hst, ← h1, ht1]; exact a4
        rw [h6, cone_zero] at he
        exact tip_ne h (OnePoint.coe_injective he).symm
      · exact a3 ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne (hu.2.trans htI.2) hu1⟩, e⟩
  have h7 : X = old p x.1 := by
    rw [(h.lift_at _).2 X hl]
    unfold old
    simp only [div_self h.T_pos.ne', one_mul]
  rw [← h7]; exact ⟨h5, hXf⟩

/-- **The old sides near their ends, at both collisions.** -/
theorem tail_all {S : WalkTests} (h : Go p x.1) (hd : d.record p x) (hL : Late p S x) :
    ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo t 1, Passes p S x (s.θ+π) (d.old s) t v := by
  intro s t ht
  obtain ⟨hZ, hZf⟩ := rec_old h hd
  have hl := h.old_lift
  have hB : DenseB p x.1 := fun a b hab hb => by
    obtain ⟨v, hv, X, W, h1, h2⟩ := hL a b hab hb
    exact ⟨v, hv, X, W, h1, h2.1⟩
  have hθ : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  obtain ⟨t₀, ht₀, h1⟩ := late_tail h hB hZ s hθ
  obtain ⟨v, hv, X, W, hX, hW⟩ := hL t₀ _ ht₀ le_rfl
  obtain ⟨a, ha, e⟩ := h1 v hv X W hX hW.1
  have hc : (d.old s).trace ⊆ closure half := fun y hy => hZ.2.2.1 (Or.inr (by cases s; exacts [Or.inl hy, Or.inr hy]))
  have h0 : (d.old s).start ≠ pt 0 := by
    rw [(hZ.1.1 s).2.1]
    exact fun e1 => hl.zero (e1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  exact passes_tail (hZ.1.1 s).1 (hW.1.1.1 s).1 hc ((hZ.1.1 s).2.2.trans hl.start) h0 ((hW.1.1.1 s).2.2.trans hX.start) ⟨hθ.1.le, hθ.2⟩ ha e.symm
    ⟨by linarith [ht.1], ht.2⟩ (hW.2 s)

/-- **`CurDown`, from node 42.2.** -/
theorem curDown_of (h42 : N72_2Fin.Open42_2L) : CurDown := by
  intro p hp S S₁ _ hS₁ _
  filter_upwards [walkStep h42 p hp S₁ hS₁, N72_3Fin.pairStep p hp _ (ae_go hp)] with x hL hg d hd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, a9⟩ := hd.lap
  exact ⟨hd.rcd, ⟨a1, a2, a3, a4, a5, a6, a7, tail_all hg hd.rcd hL, a9⟩, hd.glu, hd.root⟩

end IGBlueprint.Lib.N72_8Fin.Cdn
