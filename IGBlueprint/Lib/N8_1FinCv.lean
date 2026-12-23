import IGBlueprint.Lib.N8_1FinBack
import IGBlueprint.Lib.N8_1FinPw
import IGBlueprint.Lib.N8_1FinVal
import IGBlueprint.Lib.N7_3FinPass
import IGBlueprint.S73ChangesData

/-!
# Node 8.1: convergence of the states of a pass

`Inv k s u x`: the state `x` is one of a pass along the wall `u`. `Cv s X x`: the states `X j` converge
to `x`: the arcs and the charts converge, and the words are moved by homeomorphisms close to the identity
which follow the start of the pass. `cv_con`: the connector keeps the convergence.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N7_3Fin (Stop Drv loc Emb Trav Walk Hgt seen shut nextMark ahead mem_ahead nextMark_spec realPt_mem sign_ne sign_sq sign_opp realPt_inj realPt_zero translate_eq conn_facts trav_translate linePiece_eq lineRaw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The chart of a state. -/
def ch (x : St) : SphereMap := fillChart x.2.2

theorem ch_cont (x : St) : ContinuousOn (ch x) (closure half) := fill_cont _

/-- The state is one of a pass along the wall `u`. -/
structure Inv (k : ℝ) (s : Side) (u : Wall) (x : St) : Prop where
  trav : Trav s (ch x) x.1
  hgt : Hgt k s u (ch x) (x.2.1.heights k)
  ord : x.2.1.ordered

theorem emb_congr {f f' : SphereMap} (h : Emb f) (he : EqOn f' f (closure half)) : Emb f' where
  cont := h.cont.congr he
  inj := h.inj.congr he.symm
  inf := (he N17_2Chart.pole_mem).trans h.inf
  up := h.up.congr (he.mono subset_closure).symm
  diff := h.diff.congr fun z hz => by
    show value (f' (pt z)) = value (f (pt z))
    rw [he (subset_closure ⟨z, hz, rfl⟩)]

theorem shut_sub (s : Side) : shut s ⊆ closure half := by
  rintro _ ⟨x, -, rfl⟩
  exact realPt_mem x

theorem trav_congr {s : Side} {f f' : SphereMap} {P : Curve} (h : Trav s f P)
    (he : EqOn f' f (closure half)) : Trav s f' P where
  walk := h.walk
  simple := h.simple
  emb := emb_congr h.emb he
  real := by
    obtain ⟨g, h1, h2⟩ := h.real
    exact ⟨g, fun x hx => by rw [he (realPt_mem x), h1 x hx], h2⟩
  left := by rw [(he.mono (shut_sub s)).image_eq, h.left]
  tip := by
    have := he (realPt_mem 0)
    rw [realPt_zero] at this
    rw [h.tip, this]

theorem hgt_congr {k : ℝ} {s : Side} {u : Wall} {f f' : SphereMap} {b : ℝ → ℝ} (h : Hgt k s u f b)
    (he : EqOn f' f (closure half)) : Hgt k s u f' b := by
  obtain ⟨S, hS, h1⟩ := h
  refine ⟨S, hS, fun y hy => ?_⟩
  rw [N7_3Fin.seen_congr he y, he (realPt_mem y)]
  exact h1 y hy

/-- Convergence of states. -/
structure Cv (s : Side) (X : ℕ → St) (x : St) : Prop where
  past : Tendsto (fun j => (X j).1) atTop (𝓝 x.1)
  chart : CC (fun j => ch (X j)) (ch x)
  word : ∃ T, Near T ∧ (∀ᶠ j in atTop, (X j).2.1 = mvW (T j) x.2.1) ∧
    ∃ y, 0 ≤ s.opp.sign * y ∧ ch x (realPt y) = pt 0 ∧ ∀ᶠ j in atTop, ch (X j) (realPt (T j y)) = pt 0

theorem Cv.sub {s : Side} {X : ℕ → St} {x : St} (h : Cv s X x) {ns : ℕ → ℕ}
    (hn : Tendsto ns atTop atTop) : Cv s (X ∘ ns) x := by
  obtain ⟨h1, h2, T, h3, h4, y, h5, h6, h7⟩ := h
  exact ⟨h1.comp hn, h2.sub hn, T ∘ ns, h3.comp hn, hn.eventually h4, y, h5, h6, hn.eventually h7⟩

/-- The arcs after one more piece converge. -/
theorem arcOf_tendsto {s : Side} {X : ℕ → St} {x : St} (h : Cv s X x)
    (hX : ∀ j, Trav s (ch (X j)) (X j).1) (hx : Trav s (ch x) x.1) {c : ℕ → Curve} {a : Curve}
    (hc : Tendsto c atTop (𝓝 a)) (hw : ∀ j, Walk s (c j)) (ha : Walk s a) :
    Tendsto (fun j => arcOf (X j) (c j)) atTop (𝓝 (arcOf x a)) := by
  refine tendsto_join h.past (h.chart.map (fun j => ch_cont _) (ch_cont x) hc (fun j => (hw j).sub) ha.sub)
    (fun j => ?_) ?_
  · have h1 := (N7_3Fin.map_facts (hw j).sub (ch_cont (X j))).1
    rw [(hw j).start, ← (hX j).tip] at h1
    exact h1.symm
  · have h1 := (N7_3Fin.map_facts ha.sub (ch_cont x)).1
    rw [ha.start, ← hx.tip] at h1
    exact h1.symm

/-! ### Connectors -/

theorem sites_mv (T : ℝ → ℝ) (w : Word) (s : Side) : (mvW T w).sites s = T '' w.sites s := by
  unfold Word.sites
  rw [mvW_atSide]
  ext x
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨m, hm, e⟩ := List.mem_map.1 hb
    exact ⟨m.1, ⟨m.2, hm⟩, congrArg Prod.fst e⟩
  · rintro ⟨y, ⟨b, hb⟩, rfl⟩
    exact ⟨b, List.mem_map.2 ⟨_, hb, rfl⟩⟩

theorem sign_mv {T : ℝ ≃o ℝ} (s : Side) (x y : ℝ) :
    s.sign * T x ≤ s.sign * T y ↔ s.sign * x ≤ s.sign * y := by
  cases s
  · simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff, T.le_iff_le]
  · simp only [Side.sign, one_mul, T.le_iff_le]

theorem sign_mv0 {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (s : Side) (y : ℝ) :
    0 ≤ s.sign * T y ↔ 0 ≤ s.sign * y := by
  have := sign_mv (T := T) s 0 y
  rwa [h0, mul_zero] at this

theorem ray_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (s : Side) (y : ℝ) : T y ∈ s.ray ↔ y ∈ s.ray := by
  have := (sign_mv (T := T) s y 0).not
  rwa [h0, mul_zero, not_le, not_le] at this

theorem sit_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (s : Side) (w : Word) :
    sit s (mvW T w) = T '' sit s w := by
  unfold sit
  rw [sites_mv]
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    exact ⟨y, ⟨hy, (ray_mv h0 s y).1 h⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, (ray_mv h0 s y).2 h⟩

theorem nxt_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {s : Side} {w : Word} (hE : sit s w ≠ ∅) :
    nxt s (mvW T w) = T (nxt s w) := by
  have hE' : sit s (mvW T w) ≠ ∅ := by
    rw [sit_mv h0]
    exact fun h => hE (image_eq_empty.1 h)
  obtain ⟨h1, h2⟩ := nextMark_spec hE
  obtain ⟨h3, h4⟩ := nextMark_spec hE'
  have h5 : nextMark (mvW T w) s ∈ sit s (mvW T w) := mem_ahead.1 h3
  rw [sit_mv h0] at h5
  obtain ⟨y, hy, e⟩ := h5
  have h6 := h2 y (mem_ahead.2 hy)
  have h7 := h4 (T (nextMark w s)) (mem_ahead.2 (by
    show _ ∈ sit s (mvW T w)
    rw [sit_mv h0]
    exact ⟨_, mem_ahead.1 h1, rfl⟩))
  rw [← e, sign_mv] at h7
  have h8 : nextMark w s = y := mul_left_cancel₀ (sign_ne s) (le_antisymm h6 h7)
  show nextMark (mvW T w) s = T (nextMark w s)
  rw [h8, e]

theorem linePiece_map {d x : ℝ} (hd : 0 < d) :
    linePiece 0 (d * x) = (linePiece 0 x).map (dilation d) := by
  rw [linePiece_eq, linePiece_eq, N17_2Chart.map_ofRaw (K := univ) isCompact_univ
    (fun _ => mem_univ _) (N61_1.continuous_dilation hd.ne').continuousOn]
  congr 1
  refine ContinuousMap.ext fun t => ?_
  show realPt (t * (d * x)) = dilation d (pt ((t * x : ℝ) : ℂ))
  rw [N17_2Chart.dilation_eq, N17_2Chart.aff_pt]
  show pt _ = pt _
  congr 1
  push_cast
  ring

theorem linePiece_tendsto {s : Side} {y : ℕ → ℝ} {x : ℝ} (hx : 0 < s.sign * x)
    (h : Tendsto y atTop (𝓝 x)) : Tendsto (fun j => linePiece 0 (y j)) atTop (𝓝 (linePiece 0 x)) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : Tendsto (fun j => y j / x) atTop (𝓝 1) := by
    have := h.div_const x
    rwa [div_self hx0] at this
  have hT := (trav_translate hx).1.walk
  have hd : ∀ᶠ j in atTop, 0 < y j / x := h1.eventually (lt_mem_nhds one_pos)
  -- positive factors everywhere
  set d : ℕ → ℝ := fun j => if 0 < y j / x then y j / x else 1 with hdef
  have hd0 : ∀ j, 0 < d j := fun j => by
    simp only [hdef]
    split_ifs with h
    · exact h
    · exact one_pos
  have hde : ∀ᶠ j in atTop, y j / x = d j := hd.mono fun j hj => by simp [hdef, hj]
  have h2 : CC (fun j => dilation (d j)) (dilation 1) := by
    simp_rw [N17_2Chart.dilation_eq]
    exact cc_aff (h1.congr' hde) tendsto_const_nhds one_pos
  have h3 := h2.map (fun j => (N61_1.continuous_dilation (hd0 j).ne').continuousOn)
    (N61_1.continuous_dilation one_ne_zero).continuousOn
    (tendsto_const_nhds (x := linePiece 0 x)) (fun _ => hT.sub) hT.sub
  rw [← linePiece_map one_pos, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hde] with j hj
  rw [← linePiece_map (hd0 j), ← hj, div_mul_cancel₀ _ hx0]

theorem ch_bk {g : SphereMap} (h : ContinuousOn g (closure half)) (c : Curve) (w : Word) :
    EqOn (ch (c, w, bk g)) g (closure half) := fill_bk h

theorem comp_cont {f g : SphereMap} (hf : ContinuousOn f (closure half)) (hg : Emb g) :
    ContinuousOn (f ∘ g) (closure half) := hf.comp hg.cont hg.maps

theorem inv_con {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {x : St} (h : Inv k s u x)
    (hr : ¬ x.2.1.ready) (hE : sit s x.2.1 ≠ ∅) :
    0 < s.sign * nxt s x.2.1 ∧ Inv k s u (conS k s x) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := conn_facts hk h.ord h.trav h.hgt (h.hgt.thr hk h.ord hr) hE
  have he := ch_bk h2.emb.cont (arcOf x (linePiece 0 (nxt s x.2.1)))
    (x.2.1.atNewRoot k (nxt s x.2.1))
  exact ⟨h1, trav_congr h2 he, hgt_congr h3 he, h4⟩

/-- **The connector keeps the convergence.** -/
theorem cv_con {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {us : ℕ → Wall} {X : ℕ → St} {x : St}
    (h : Cv s X x) (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x) (hr : ¬ x.2.1.ready)
    (hE : sit s x.2.1 ≠ ∅) : Cv s (fun j => conS k s (X j)) (conS k s x) := by
  obtain ⟨T, hT, hw, y, hy, hy0, hyT⟩ := id h.word
  obtain ⟨hpos, -⟩ := inv_con hk hx hr hE
  have hn : ∀ᶠ j in atTop, nxt s (X j).2.1 = T j (nxt s x.2.1) := by
    filter_upwards [hw, hT.2] with j h1 h2
    rw [h1, nxt_mv h2 hE]
  have hlim : Tendsto (fun j => nxt s (X j).2.1) atTop (𝓝 (nxt s x.2.1)) :=
    (hT.1 _).congr' (hn.mono fun j hj => hj.symm)
  have hall : ∀ᶠ j in atTop, 0 < s.sign * nxt s (X j).2.1 :=
    (hlim.const_mul s.sign).eventually (lt_mem_nhds hpos)
  have htr : ∀ z : ℝ, Emb (translate (z : ℂ)) := fun z => by
    rw [translate_eq]
    exact Emb.aff one_pos z
  have hcT : CC (fun j => translate (nxt s (X j).2.1 : ℂ)) (translate (nxt s x.2.1 : ℂ)) := by
    simp_rw [translate_eq]
    exact cc_aff tendsto_const_nhds hlim one_pos
  have hcomp := h.chart.comp hcT (fun j => (htr _).maps) (htr _).maps
  have hce := hcomp.congr (.of_forall fun j => ch_bk (comp_cont (ch_cont (X j)) (htr (nxt s (X j).2.1)))
      (arcOf (X j) (linePiece 0 (nxt s (X j).2.1))) ((X j).2.1.atNewRoot k (nxt s (X j).2.1)))
    (ch_bk (comp_cont (ch_cont x) (htr (nxt s x.2.1))) (arcOf x (linePiece 0 (nxt s x.2.1)))
      (x.2.1.atNewRoot k (nxt s x.2.1)))
  refine ⟨?_, hce, fun j => seen0 (T j) (nxt s x.2.1), hT.seen _, ?_, y - nxt s x.2.1, ?_, ?_, ?_⟩
  · -- the arcs
    set y' : ℕ → ℝ := fun j => if 0 < s.sign * nxt s (X j).2.1 then nxt s (X j).2.1 else nxt s x.2.1
      with hy'
    have h1 : ∀ᶠ j in atTop, nxt s (X j).2.1 = y' j := hall.mono fun j hj => by simp [hy', hj]
    have h2 : ∀ j, 0 < s.sign * y' j := fun j => by
      simp only [hy']
      split_ifs with h
      · exact h
      · exact hpos
    have h3 := arcOf_tendsto h (fun j => (hX j).trav) hx.trav
      (linePiece_tendsto hpos (hlim.congr' h1)) (fun j => (trav_translate (h2 j)).1.walk)
      (trav_translate hpos).1.walk
    refine h3.congr' ?_
    filter_upwards [h1] with j hj
    show _ = arcOf (X j) (linePiece 0 (nxt s (X j).2.1))
    rw [hj]
  · filter_upwards [hw, hT.2, hn] with j h1 h2 h3
    show (X j).2.1.atNewRoot k (nxt s (X j).2.1) = _
    rw [h3, h1, atNewRoot_seen h2]
    rfl
  · rw [mul_sub, sign_opp s]
    rw [sign_opp] at hy
    linarith
  · rw [show ch (conS k s x) (realPt (y - nxt s x.2.1)) = _ from
      ch_bk (comp_cont (ch_cont x) (htr (nxt s x.2.1))) _ _ (realPt_mem _)]
    show ch x (translate _ (realPt _)) = _
    rw [N7_3Fin.translate_realPt, sub_add_cancel, hy0]
  · filter_upwards [hyT, hn] with j h1 h2
    rw [show ch (conS k s (X j)) (realPt (seen0 (T j) (nxt s x.2.1) (y - nxt s x.2.1))) = _ from
      ch_bk (comp_cont (ch_cont (X j)) (htr (nxt s (X j).2.1))) _ _ (realPt_mem _)]
    show ch (X j) (translate _ (realPt _)) = _
    rw [N7_3Fin.translate_realPt, seen0_apply, sub_add_cancel, h2, sub_add_cancel, h1]

end IGBlueprint.Lib.N8_1Fin
