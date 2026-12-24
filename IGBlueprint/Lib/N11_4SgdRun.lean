import IGBlueprint.Lib.N11_4SdgSt
import IGBlueprint.Lib.N11_4RgdSeg
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N10_7Suffix
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N33_1FinBase

/-! # Node 11.4, the walk side: what is left of a pass, as a relation

`Rest k t w R ζ w' b`: from a cursor with the word `w` the pass draws the path `R` in the chart of this cursor; it ends in the stroke of the word `w'`, whose path
back is `b`, and whose chart is `ζ`. `rest_walk`: `R` is simple. `rest_det`: **the path `R` determines `ζ`, `w'` and `b`**. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.StrongMarkov (segWord segChart)

variable {k : ℝ} {t : Side} {w w₁ w₂ : Word} {q q' R R' P b b₁ b₂ : Curve} {f g ζ ζ₁ ζ₂ : SphereMap}

/-- `q` is the path of a whole stroke of the word `w`. -/
structure Strike (t : Side) (w : Word) (q : Curve) : Prop where
  trav : Trav t (segChart q) q
  simple : q.Simple
  fin : q.finish ∈ dead t w
  first : q.trace ∩ dead t w ⊆ {q.finish}

/-- The rest of a pass. -/
inductive Rest (k : ℝ) (t : Side) : Word → Curve → SphereMap → Word → Curve → Prop
  | stop (w : Word) (b : Curve) : w.ready → Walk t b → b.Simple → Disjoint b.trace (dead t w) → Rest k t w b id w b
  | act (w : Word) (q R : Curve) (ζ : SphereMap) (w' : Word) (b : Curve) : w.ready → Strike t w q → Rest k t (segWord w q) R ζ w' b →
      Rest k t w (q.join (R.map (segChart q))) (segChart q ∘ ζ) w' b
  | conn (w : Word) (R : Curve) (ζ : SphereMap) (w' : Word) (b : Curve) : ¬w.ready → w.sites t ∩ t.ray ≠ ∅ →
      Rest k t (w.atNewRoot k (nextMark w t)) R ζ w' b →
      Rest k t w ((linePiece 0 (nextMark w t)).join (R.map (translate (nextMark w t : ℂ)))) (translate (nextMark w t : ℂ) ∘ ζ) w' b

theorem mark_pos (h : w.sites t ∩ t.ray ≠ ∅) : 0 < t.sign * nextMark w t := (Finset.mem_filter.1 (nextMark_spec h).1).2

/-- **The rest of a pass is a simple walk.** -/
theorem rest_walk (h : Rest k t w R ζ w₁ b) : Walk t R ∧ R.Simple := by
  induction h with
  | stop w b _ h1 h2 _ => exact ⟨h1, h2⟩
  | act w q R ζ w' b _ hq _ ih => have h := hq.trav.ext ih.1 ih.2; exact ⟨h.2.1, h.1⟩
  | conn w R ζ w' b _ hE _ ih => have h := (trav_translate (mark_pos hE)).1.ext ih.1 ih.2; exact ⟨h.2.1, h.1⟩

/-- The end of the first part is the start of the second one. -/
theorem link (h : Trav t f P) (hR : Walk t R) : P.finish = (R.map f).start := by
  rw [(map_facts hR.sub h.emb.cont).1, hR.start, h.tip]

/-- Simple walks are determined by their pictures. -/
theorem map_inj (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (hR : Walk t R) (hR' : Walk t R') (sR : R.Simple) (sR' : R'.Simple)
    (h : R.map f = R'.map f) : R = R' := by
  refine N11_4Gate.eq_of_trace sR sR' (hR.start.trans hR'.start.symm) ?_
  have e : f '' R.trace = f '' R'.trace := by rw [← (map_facts hR.sub hc).2.2, ← (map_facts hR'.sub hc).2.2, h]
  exact (hi.image_eq_image_iff hR.sub hR'.sub).1 e

/-- **A common first part can be dropped.** -/
theorem cancel (h : Trav t f P) (sP : P.Simple) (hR : Walk t R) (hR' : Walk t R') (sR : R.Simple) (sR' : R'.Simple)
    (e : P.join (R.map f) = P.join (R'.map f)) : R = R' := by
  have h1 := N10_7.after_join_simple (link h hR) (Or.inr sP) (Or.inr (h.ext hR sR).1)
  have h2 := N10_7.after_join_simple (link h hR') (Or.inr sP) (Or.inr (h.ext hR' sR').1)
  exact map_inj h.emb.cont h.emb.inj hR hR' sR sR' (h1.symm.trans ((congrArg (fun c => Curve.after c P) e).trans h2))

/-- **A path has only one first stroke.** -/
theorem strike_unique (hq : Strike t w q) (hq' : Strike t w q') (hR : R.Simple) (h : q.Prefix R) (h' : q'.Prefix R) : q = q' := by
  have key : ∀ {q q' : Curve} {s s' : ℝ}, Strike t w q → Strike t w q' → s ∈ unitInterval → s' ∈ unitInterval → R.part 0 s = q → R.part 0 s' = q' →
      s ≤ s' → q = q' := by
    intro q q' s s' hq hq' hs hs' e e' hle
    have fin : ∀ r ∈ unitInterval, (R.part 0 r).finish = R.run r := fun r hr =>
      (N11_3Fin.seg_ends (N11_3Fin.run_cont R) N11_3Fin.I0 hr).2
    have h1 : R.run s ∈ q'.trace := by
      rw [← e', N15_1.trace_part R le_rfl hs'.1 hs'.2]; exact ⟨s, ⟨hs.1, hle⟩, rfl⟩
    have h2 : R.run s ∈ dead t w := by rw [← fin s hs, e]; exact hq.fin
    have h3 : R.run s = R.run s' := by rw [← fin s' hs', e']; exact hq'.first ⟨h1, h2⟩
    rw [← e, ← e', hR hs hs' h3]
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨s', hs', e'⟩ := h'
  rcases le_total s s' with h1 | h1
  · exact key hq hq' hs hs' e e' h1
  · exact (key hq' hq hs' hs e' e h1).symm

/-- A stroke which has struck is not still under way. -/
theorem not_under (hq : Strike t w q) (hR : Walk t R) (hd : Disjoint (q.join (R.map (segChart q))).trace (dead t w)) : False := by
  refine disjoint_left.1 hd ?_ hq.fin
  rw [trace_join (link hq.trav hR)]
  exact Or.inl (finish_mem q)

/-- **The rest of the path determines the last stroke.** -/
theorem rest_det (h : Rest k t w R ζ₁ w₁ b₁) : ∀ {R' : Curve} {ζ₂ : SphereMap} {w₂ : Word} {b₂ : Curve}, Rest k t w R' ζ₂ w₂ b₂ → R = R' →
    ζ₁ = ζ₂ ∧ w₁ = w₂ ∧ b₁ = b₂ := by
  induction h with
  | stop w b hr _ _ hd =>
    intro R' ζ₂ w₂ b₂ h' e
    cases h' with
    | stop => exact ⟨rfl, rfl, e⟩
    | act => rename_i _ hq h2; exact (not_under hq (rest_walk h2).1 (e ▸ hd)).elim
    | conn => rename_i hn _ _; exact absurd hr hn
  | act w q R ζ w' b hr hq h1 ih =>
    intro R' ζ₂ w₂ b₂ h' e
    have W := rest_walk h1
    have S := (hq.trav.ext W.1 W.2).1
    cases h' with
    | stop => rename_i _ _ _ hd; exact (not_under hq W.1 (e ▸ hd)).elim
    | act =>
      rename_i hq' h2
      have W' := rest_walk h2
      have p := N10_9Fin.prefix_join (link hq.trav W.1)
      have p' := N10_9Fin.prefix_join (link hq'.trav W'.1)
      rw [← e] at p'
      have eq := strike_unique hq hq' S p p'
      subst eq
      obtain ⟨e1, e2, e3⟩ := ih h2 (cancel hq.trav hq.simple W.1 W'.1 W.2 W'.2 e)
      exact ⟨by rw [e1], e2, e3⟩
    | conn => rename_i hn _ _; exact absurd hr hn
  | conn w R ζ w' b hn hE h1 ih =>
    intro R' ζ₂ w₂ b₂ h' e
    have W := rest_walk h1
    cases h' with
    | stop => rename_i hr _ _ _; exact absurd hr hn
    | act => rename_i hr _ _; exact absurd hr hn
    | conn =>
      rename_i h2
      have W' := rest_walk h2
      have T := trav_translate (mark_pos hE)
      obtain ⟨e1, e2, e3⟩ := ih h2 (cancel T.1 T.2.1 W.1 W'.1 W.2 W'.2 e)
      exact ⟨by rw [e1], e2, e3⟩

end IGBlueprint.Lib.N11_4Sgd
