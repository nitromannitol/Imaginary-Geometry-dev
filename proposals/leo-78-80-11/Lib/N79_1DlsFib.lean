import IGBlueprint.Lib.N79_1SndLift
import IGBlueprint.Lib.N79_1SndPinch

/-!
# 79.1, `TailSame`: lifts by the reading of a grown cut

`fibre`: off the translates of the grown piece the reading is one to one on the closed strip. `lifts_agree`: two lifts of one
path agree, if the path is off these translates on a dense set of times. `base_on`: the inner edge is read on the old inner
edge or on a translate of the grown piece.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dls

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open Set Filter Topology IGBlueprint.Lib.N79_1RingEdge
open scoped Real Classical

variable {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

theorem fibre (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {w w' : ℂ} (hw : w ∈ closedStrip J.modulus)
    (hw' : w' ∈ closedStrip J.modulus) (e : Φc w = Φc w')
    (off : ∀ n : ℤ, ∀ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ ≠ Φc w) : w = w' := by
  have RD := read_facts I J Φ g.markI g.markJ g.outer g.reads.1 g.reads.2.1
  have kind : ∀ w ∈ closedStrip J.modulus, (w.re = 0 ∧ (Φc w).re < I.modulus) ∨
      (w ∈ J.openStrip ∧ (Φc w).re < I.modulus) ∨ (w.re = J.modulus ∧ (Φc w).re = I.modulus) := by
    intro w hw
    rcases hw.2.lt_or_eq with h | h
    · have : (Φc w).re < I.modulus :=
        lt_of_le_of_ne (hc.maps w hw).2 fun e => h.ne ((hc.edge w hw).2 e)
      rcases hw.1.lt_or_eq with h0 | h0
      · exact Or.inr (Or.inl ⟨⟨h0, h⟩, this⟩)
      · exact Or.inl ⟨h0.symm, this⟩
    · exact Or.inr (Or.inr ⟨h, (hc.edge w hw).1 h⟩)
  have axis : ∀ w : ℂ, w.re = 0 → ((w.im : ℝ) : ℂ) * Complex.I = w := by
    intro w h
    apply Complex.ext <;> simp [h]
  have mix : ∀ u v : ℂ, u.re = 0 → v ∈ J.openStrip → Φc u = Φc v → False := by
    intro u v hu hv h
    have := base_notimg g hc u.im
    rw [axis u hu, h, hc.eq hv] at this
    exact this ⟨v, hv, rfl⟩
  rcases kind w hw with ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩ <;>
    rcases kind w' hw' with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩
  · have := (base_inj g hc).2 w.im w'.im (by rw [axis w a0, axis w' b0, e])
      fun n u hu => by rw [axis w a0]; exact off n u hu
    rw [← axis w a0, ← axis w' b0, this]
  · exact (mix w w' a0 b0 e).elim
  · rw [e] at a1; exact absurd b1 a1.ne
  · exact (mix w' w b0 a0 e.symm).elim
  · exact RD.injOn a0 b0 (by rw [← hc.eq a0, ← hc.eq b0, e])
  · rw [e] at a1; exact absurd b1 a1.ne
  · rw [← e] at b1; exact absurd a1 b1.ne
  · rw [← e] at b1; exact absurd a1 b1.ne
  · exact edge_inj g hc a0 b0 e

/-- **Lifts agree.** -/
theorem lifts_agree (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {x y : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (xc : ContinuousOn x (Icc a b)) (yc : ContinuousOn y (Icc a b)) (xm : MapsTo x (Icc a b) (closedStrip J.modulus))
    (ym : MapsTo y (Icc a b) (closedStrip J.modulus)) (e : ∀ t ∈ Icc a b, Φc (x t) = Φc (y t))
    (dense : ∀ s u : ℝ, a ≤ s → s < u → u ≤ b → ∃ t ∈ Icc s u, ∀ n : ℤ, ∀ w ∈ Icc (0 : ℝ) 1,
      value ((A.part 0 T).run w) + n * τ ≠ Φc (x t)) : EqOn x y (Icc a b) := by
  intro t ht
  by_contra ne
  have ev : ∀ᶠ s in 𝓝[Icc a b] t, x s ≠ y s := by
    have := ((xc t ht).sub (yc t ht)).eventually_ne (sub_ne_zero.2 ne)
    exact this.mono fun s hs => sub_ne_zero.1 hs
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhdsWithin_iff.1 ev
  obtain ⟨s, hs, off⟩ := dense (max a (t - r/2)) (min b (t + r/2)) (le_max_left _ _)
    (max_lt (lt_min hab (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))) (min_le_left _ _)
  have sI : s ∈ Icc a b := ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  refine hr ⟨?_, sI⟩ (fibre g hc (xm sI) (ym sI) (e s sI) off)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have h1 := (le_max_right _ _).trans hs.1
  have h2 := hs.2.trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- The inner edge of `J` is read on the old inner edge or on a translate of the grown piece. -/
theorem base_on (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) {w : ℂ} (hw : w.re = 0) :
    (Φc w).re = 0 ∨ ∃ u ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, value ((A.part 0 T).run u) + n * τ = Φc w := by
  have hI := hg.markI
  have hJ := hg.markJ
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨-, -, -, -, hre, -, -, htr, -, -⟩ := line_facts I J A T hI hg.line hg.time hg.stub
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  have zmem : w ∈ closedStrip J.modulus := show w.re ∈ Icc 0 J.modulus by rw [hw]; exact ⟨le_rfl, mJ.le⟩
  have logv : J.logPoint w ∈ J.stub.trace := sJ.edge _ hw
  set z := Φc w with hz
  have zc := hc.maps _ zmem
  rw [← hz] at zc
  have zm : z.re ≠ I.modulus := fun e => by
    have := (hc.edge _ zmem).2 (by rw [← hz]; exact e)
    rw [hw] at this
    exact mJ.ne this
  have zlt : z.re < I.modulus := lt_of_le_of_ne zc.2 zm
  rcases zc.1.lt_or_eq with hpos | hzero
  swap
  · exact Or.inl hzero.symm
  have hzJ : I.logPoint z ∈ J.stub.trace := by rw [hz, hc.comm _ zmem]; exact logv
  have hznI : I.logPoint z ∉ I.stub.trace := fun h'' =>
    (sI.mem z ⟨hpos, zlt⟩).2 fun h3 => connectedComponentIn_subset _ _ h3 h''
  rw [htr] at hzJ
  rcases hzJ with h'' | ⟨u, hu, e2⟩
  · exact absurd h'' hznI
  have e3 : I.logPoint (α u) = I.logPoint z := e2
  rcases (hre u hu).1.lt_or_eq with hp | h00
  · obtain ⟨n, hn⟩ := (sI.inj (α u) ⟨hp, (hre u hu).2⟩ z ⟨hpos, zlt⟩).1 (congrArg value e3)
    exact Or.inr ⟨u, hu, n, hn.symm⟩
  · exact absurd (e3 ▸ sI.edge _ h00.symm) hznI

end IGBlueprint.Lib.N79_1Dls
