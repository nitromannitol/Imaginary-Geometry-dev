import IGBlueprint.Lib.N11_4ShlJoi
import IGBlueprint.Lib.N11_4ShlCov
import IGBlueprint.Lib.N11_4ShlStg
import IGBlueprint.Lib.N11_4ShjDed
import IGBlueprint.Lib.N11_4SchLeg

/-! # Node 11.4, the middle of a walk, `MarkStep`: the strokes with which the walk goes on

`next_of`: **after a state the walk goes on with a stroke iff this is a beginning of the rest of the stroke of the pass which satisfies `Cnd`**; the reason is
that the stroke of the pass is the rest of the walk, or ends at a dead point of the flank. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sgl IGBlueprint.Lib.N11_4Shb
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Ready Stroke strokeLaw Way wal ded)
open IGBlueprint.Lib.N11_4Sdg (sd Cht)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Shk (Cvs Cnd Path)
open IGBlueprint.Lib.N8_1Fin (Reg st)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ} {u : Curve × Curve} {m C R : Curve}

/-- **The strokes with which the walk goes on.** -/
theorem next_of (T : N11_4Sch.Site Φ Dm) (Sp : Spot Φ n B x y w φ) {z : Pt} (L : Live Φ w φ x y u m z) (hμ : z.μ ≠ .idle) (hP : Path z.d R) (hR : R.Simple)
    (hl : (way u m).finish = R.start) (hpre : ((way u m).join R).Prefix C)
    (hend : C = (way u m).join R ∨ ∃ r : ℝ, 0 < r ∧ R.finish = fp (sd Φ) φ r ∧ w.val r ≤ 0) (σ : Curve) :
    (Stroke Φ z σ ∧ ((way u m).join σ).Prefix C) ↔ ∃ t ∈ I, σ = R.part 0 t ∧ Cnd Φ x y u m σ := by
  have Rd := N11_4Sha.live_ready T Sp.mid Sp.bef Sp.dum Sp.bd L
  have tip : z.d.launch = (way u m).finish := (live_tip T Sp.bd.bed L).trans (way_fin T.geo L.way L.link).symm
  obtain ⟨e1, e2, e3, e4⟩ := L.env
  have key : ∀ t ∈ I, Stroke Φ z (R.part 0 t) ↔ Cnd Φ x y u m (R.part 0 t) := fun t ht => by
    have := N11_4Shk.stroke_iff T Rd hμ hP ht
    rwa [e1, e2, e3, e4] at this
  constructor
  · rintro ⟨S, h⟩
    have ls : (way u m).finish = σ.start := tip.symm.trans S.start.symm
    have hp : σ.Prefix R := by
      rcases hend with rfl | ⟨r, hr, e, hv⟩
      · exact cancel_simple ls hl S.simple hR h
      · rcases pre_total h hpre with h1 | h1
        · exact cancel_simple ls hl S.simple hR h1
        · have h2 : R.Prefix σ := cancel_simple hl ls hR S.simple h1
          have m1 : R.finish ∈ wal Φ y := e ▸ wal_mem Sp.mid.1 Sp.bd.bed hr.le
          have m2 : R.finish ∈ ded Φ y := e ▸ (N11_4Shj.ded_fp T.hp Sp.bef Sp.mid.1 Sp.bd hr).2 hv
          have ne : R.finish ≠ σ.start := fun h3 => start_ne hR (h3.trans (ls.symm.trans hl))
          have h4 := S.first ⟨pre_sub h2 (finish_mem _), Or.inr ⟨by rw [e2]; exact m1, by rw [e2]; exact m2, ne⟩⟩
          rw [← pre_last S.simple h2 h4]; exact pre_refl _
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨t, ht, rfl, (key t ht).1 S⟩
  · rintro ⟨t, ht, rfl, h⟩
    have S := (key t ht).2 h
    exact ⟨S, StrongMarkov.prefix_trans (join_pre (tip.symm.trans S.start.symm) ⟨t, ht, rfl⟩) hpre⟩

/-! ### The stroke of a nice pass -/

variable {t : Side} {h : HField}

theorem whole_join (cφ : ContinuousOn φ (closure half)) {k : ℝ} {c : Cursor} (S : St k t w h c) {q : Curve} (hq : q.start = pt 0) (hs : q.trace ⊆ closure half) :
    N11_4Sgl.whole φ c q = (c.past.map φ).join (q.map (φ ∘ c.chart)) ∧ (c.past.map φ).finish = (q.map (φ ∘ c.chart)).start ∧ (q.map c.chart).map φ = q.map (φ ∘ c.chart) ∧
      (q.map c.chart).trace ⊆ closure half := by
  have hT := S.trav
  have m := map_facts hs hT.emb.cont
  have sub : (q.map c.chart).trace ⊆ closure half := by rw [m.2.2]; rintro _ ⟨p, hp, rfl⟩; exact hT.emb.maps (hs hp)
  have e : (q.map c.chart).map φ = q.map (φ ∘ c.chart) := N17_2Chart.map_map half_cpt half_cpt hs hT.emb.cont hT.emb.maps cφ
  have hl : c.past.finish = (q.map c.chart).start := by rw [m.1, hq, hT.tip]
  refine ⟨?_, ?_, e, sub⟩
  · unfold N11_4Sgl.whole
    rw [N8_2Fin.map_join' hl hT.walk.sub sub cφ, e]
  · rw [← e, (map_facts hT.walk.sub cφ).2.1, (map_facts sub cφ).1, hl]

/-- **The stroke of the pass is the rest of the walk, or ends at a dead point of the flank.** -/
theorem whole_end (hk : ordinary Φ.k) (hw : w.valid) (cφ : ContinuousOn φ (closure half)) (hN : Nice Φ.k t w h) {n : ℕ} (hd : (pc Φ.k t w h n).done = false)
    (hr : (pc Φ.k t w h n).w.ready) : (N11_4Sgl.whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path).Prefix (wk Φ t w φ h) ∧
      (wk Φ t w φ h = N11_4Sgl.whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path ∨
        ∃ r : ℝ, 0 < r ∧ φ ((pc Φ.k t w h n).chart (sg Φ.k t w h n).path.finish) = fp t φ r ∧ w.val r ≤ 0) := by
  have e : N11_4Sgl.whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path = (pc Φ.k t w h (n + 1)).past.map φ := by rw [past_next hd hr]; rfl
  refine ⟨?_, ?_⟩
  · rw [e]; exact N11_1Rep.prefix_map (past_arc hN hk hw _) (cφ.mono (arc_sub hN hk hw))
  · by_cases hl : (sg Φ.k t w h n).life = ⊤
    · left; rw [e, ← arc_top hN hk hw hd hr hl]; rfl
    · right
      have S := hN.st hk hw hd
      obtain ⟨r, h1, h2, h3⟩ := dead_val hk S (dead_end hk S (hN.fit n hd hr) (lt_top_iff_ne_top.2 hl))
      exact ⟨r, h1, congrArg φ h2, h3⟩

theorem mt_apply (φ : SphereMap) {q : Curve} (h : q.trace ⊆ closure half) : mt φ q = q.map φ := N14_4.mapOnTrace_apply h

theorem imgB_chart {k : ℝ} {c : Cursor} (S : St k t w h c) {q : Curve} (hs : q.trace ⊆ closure half) : N8_1Fin.imgB (N8_1Fin.bk c.chart, q) = q.map c.chart :=
  (N7_3Fin.imgB_eq hs).trans (N17_2Chart.map_congr hs (N8_1Fin.fill_bk S.trav.emb.cont))

/-- The stage and the state of a live cursor. -/
theorem sn_two {k : ℝ} (hN : Nice k t w h) {n : ℕ} (hd : (pc k t w h n).done = false) (hr : (pc k t w h n).w.ready) :
    sn k t w n h = (st (pc k t w h n), (sg k t w h n).path) := by
  unfold sn
  rw [smp_eq hr, pth_eq (hN.reg n hd hr)]

end IGBlueprint.Lib.N11_4Shl
