import IGBlueprint.Lib.N13_2FinSid
import IGBlueprint.Lib.N13_2FinTop
import IGBlueprint.Lib.N8_1FinAct
import IGBlueprint.Lib.N8_2FinJn

/-!
# Node 13.2: two passes linked by an inclusion

`Link s E x' x`: the state `x` of a pass is the image under `E` of the state `x'` of another pass: the
arcs, the charts, up to an inclusion `F`, and the words, up to the boundary homeomorphism of `F`.
`link_act`, `link_con`: one more piece keeps the link.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint
open IGBlueprint.Lib.N6_4Fin (realPt_mem pole_mem)
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Emb Trav Walk Stop pushed atSide_pushed loc sign_opp sign_sq sign_ne
  signs realPt_zero trav_translate translate_realPt map_facts)

variable {k : ℝ} {s : Side} {u v : Wall} {E F : SphereMap} {T : ℝ ≃o ℝ} {a b : ℝ} {x x' : St}

structure Link (s : Side) (E : SphereMap) (x' x : St) : Prop where
  past : x.1 = x'.1.map E
  lift : ∃ (F : SphereMap) (T : ℝ ≃o ℝ) (a b : ℝ), Inc s F T a b ∧
    (∀ z ∈ closure half, E (ch x' z) = ch x (F z)) ∧ x.2.1 = mvW T x'.2.1 ∧
    ∀ σ, ∀ m ∈ x'.2.1.atSide σ, m.1 ∉ Gap s a b

/-- The arcs after one more piece are linked. -/
theorem link_arc (hE : ContinuousOn E (closure half)) (hx' : Inv k s v x') (hp : x.1 = x'.1.map E)
    (hF : Emb F) (hch : ∀ z ∈ closure half, E (ch x' z) = ch x (F z)) {c' : Curve} (hc' : Walk s c') :
    arcOf x (c'.map F) = (arcOf x' c').map E := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h1 := map_facts hc'.sub (ch_cont x')
  have h2 : x'.1.finish = (c'.map (ch x')).start := by rw [h1.1, hc'.start, hx'.trav.tip]
  have h3 : (c'.map (ch x')).trace ⊆ closure half := by
    rw [h1.2.2]
    exact (image_mono hc'.sub).trans hx'.trav.emb.maps.image_subset
  unfold arcOf
  rw [show N3_2.fillChart x.2.2 = ch x from rfl, show N3_2.fillChart x'.2.2 = ch x' from rfl,
    N8_2Fin.map_join' h2 hx'.trav.walk.sub h3 hE, hp,
    N17_2Chart.map_map hK hK hc'.sub (ch_cont x') hx'.trav.emb.maps hE,
    N17_2Chart.map_map hK hK hc'.sub hF.cont hF.maps (ch_cont x)]
  congr 1
  refine N17_2Chart.map_congr hc'.sub fun z hz => ?_
  exact (hch z hz).symm

theorem trace_link (hF : Emb F) {c' : Curve} (hc' : c'.trace ⊆ closure half) :
    (∀ p ∈ closure half, F p ∈ (c'.map F).trace → p ∈ c'.trace) ∧
      ∀ p ∈ c'.trace, F p ∈ (c'.map F).trace := by
  rw [(map_facts hc' hF.cont).2.2]
  refine ⟨fun p hp h => ?_, fun p hp => ⟨p, hp, rfl⟩⟩
  obtain ⟨q, hq, e⟩ := h
  rwa [← hF.inj (hc' hq) hp e]

/-- The lift of an inclusion to the charts beyond a walk. -/
theorem lift_walk (hF : Inc s F T a b) {Z' Z : SphereMap} {c' : Curve} (h' : Trav s Z' c')
    (h : Trav s Z (c'.map F)) : ∃ (F₁ : SphereMap) (T₁ : ℝ ≃o ℝ) (a₁ b₁ : ℝ), Inc s F₁ T₁ a₁ b₁ ∧
      (∀ z ∈ closure half, F (Z' z) = Z (F₁ z)) ∧
      ∀ y, y ∈ Gap s a₁ b₁ ↔ Z' (realPt y) ∈ realPt '' Gap s a b := by
  obtain ⟨h1, h2⟩ := trace_link hF.emb h'.walk.sub
  refine lift_region hF (rgn_trav h') (rgn_trav h) h1 h2 ?_
  rw [← h'.tip, ← h.tip, (map_facts h'.walk.sub hF.emb.cont).2.1]

/-- A point which the charts carry to linked points off the gap. -/
theorem lift_point (hF : Inc s F T a b) {Z' Z F₁ : SphereMap} (hZ : InjOn Z (closure half))
    {T₁ : ℝ ≃o ℝ} {a₁ b₁ : ℝ}
    (hF₁ : Inc s F₁ T₁ a₁ b₁) (hch : ∀ z ∈ closure half, F (Z' z) = Z (F₁ z))
    (hg : ∀ y, y ∈ Gap s a₁ b₁ ↔ Z' (realPt y) ∈ realPt '' Gap s a b) {m l' l : ℝ}
    (hm : m ∉ Gap s a b) (h' : Z' (realPt l') = realPt m) (h : Z (realPt l) = realPt (T m)) :
    l' ∉ Gap s a₁ b₁ ∧ T₁ l' = l := by
  have h1 : l' ∉ Gap s a₁ b₁ := by
    rw [hg, h']
    rintro ⟨y, hy, e⟩
    exact hm (realPt_inj e ▸ hy)
  refine ⟨h1, ?_⟩
  have h2 := hch _ (realPt_mem l')
  rw [h', hF.real m hm, ← h] at h2
  have h3 := hZ (realPt_mem l) (hF₁.emb.maps (realPt_mem l')) h2
  rw [hF₁.real l' h1] at h3
  exact (realPt_inj h3).symm

/-- **An active piece keeps the link.** -/
theorem link_act (hE : Emb E) (hx' : Inv k s v x') (hx : Inv k s u x) (hp : x.1 = x'.1.map E)
    (hF : Inc s F T a b) (hch : ∀ z ∈ closure half, E (ch x' z) = ch x (F z))
    (hw : x.2.1 = mvW T x'.2.1) (hm : ∀ σ, ∀ m ∈ x'.2.1.atSide σ, m.1 ∉ Gap s a b)
    {α' α : Stage} (ha' : Fit s x'.2.1 α') (hl' : α'.life ≠ ⊤) (ha : Fit s x.2.1 α) (hl : α.life ≠ ⊤)
    (hc : α.path = α'.path.map F) : Link s E (actS x' α') (actS x α) := by
  obtain ⟨y', S', w', -⟩ := ha'.stop_at (lt_top_iff_ne_top.2 hl')
  obtain ⟨y, S, w, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  have hS := S.trav
  rw [hc] at hS
  obtain ⟨F₁, T₁, a₁, b₁, hF₁, hch₁, hg₁⟩ := lift_walk hF S'.trav hS
  -- the ends
  have hy' : 0 < s.sign * y' := S'.lnd.pos
  have hyg : y' ∉ Gap s a b := gap_side hF.incl.apos hy'.le
  have hy : y = T y' := by
    have h1 := S.fin
    rw [hc, (map_facts S'.walk.sub hF.emb.cont).2.1, S'.fin, hF.real y' hyg] at h1
    exact (realPt_inj h1).symm
  have key : ∀ σ, ∀ m ∈ x'.2.1.atSide σ,
      loc σ α'.toDrive.realDriver α'.life.toNNReal m.1 ∉ Gap s a₁ b₁ ∧
      T₁ (loc σ α'.toDrive.realDriver α'.life.toNNReal m.1) =
        loc σ α.toDrive.realDriver α.life.toNNReal (T m.1) := by
    intro σ m hms
    have hmg := hm σ m hms
    have h0 := signs hx'.ord σ m hms
    rcases side_cases s σ with rfl | rfl
    · rcases le_or_gt (σ.sign * y') (σ.sign * m.1) with h1 | h1
      · refine lift_point hF S.trav.emb.inj hF₁ hch₁ hg₁ hmg (back_side S' h1) (back_side S ?_)
        rw [hy, sign_mv]
        exact h1
      · rw [(S'.lnd.iff _).2 h1.le, (S.lnd.iff _).2 (by rw [hy, sign_mv]; exact h1.le), hF₁.zero]
        exact ⟨gap_side hF₁.incl.apos (by simp), rfl⟩
    · exact lift_point hF S.trav.emb.inj hF₁ hch₁ hg₁ hmg (back_opp S' h0)
        (back_opp S ((sign_mv0 hF.zero _ _).2 h0))
  have e' := ch_bk (comp_cont (ch_cont x') S'.emb) (arcOf x' α'.path)
    (α'.reword x'.2.1 α'.life.toNNReal)
  have e := ch_bk (comp_cont (ch_cont x) S.emb) (arcOf x α.path) (α.reword x.2.1 α.life.toNNReal)
  refine ⟨?_, F₁, T₁, a₁, b₁, hF₁, fun z hz => ?_, ?_, ?_⟩
  · show arcOf x α.path = (arcOf x' α'.path).map E
    rw [hc]
    exact link_arc hE.cont hx' hp hF.emb hch S'.walk
  · rw [show ch (actS x' α') z = _ from e' hz, show ch (actS x α) (F₁ z) = _ from
      e (hF₁.emb.maps hz)]
    simp only [Function.comp_apply]
    rw [hch _ (S'.emb.maps hz), hch₁ z hz]
  · show α.reword x.2.1 _ = mvW T₁ (α'.reword x'.2.1 _)
    rw [w, w', hw]
    refine word_ext fun σ => ?_
    rw [mvW_atSide, mvM, atSide_pushed, atSide_pushed, mvW_atSide, mvM, List.map_map, List.map_map]
    refine List.map_congr_left fun m hms => ?_
    exact Prod.ext (key σ m hms).2.symm rfl
  · intro σ m hms
    have hms' : m ∈ (pushed x'.2.1 α'.toDrive.realDriver α'.life.toNNReal).atSide σ := by
      rw [← w']; exact hms
    rw [atSide_pushed] at hms'
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hms'
    exact (key σ n hn).1

/-- The marks of the word seen from a new root. -/
theorem newRoot_marks (w : Word) (k y : ℝ) (σ : Side) : ∀ m ∈ (w.atNewRoot k y).atSide σ,
    m.1 = 0 ∨ ∃ z ∈ w.breaks, m.1 = z - y := by
  intro m hm
  unfold Word.atNewRoot at hm
  cases σ
  · change m ∈ (Steps.word ⟨w.heights k, w.breaks⟩ k y 0).left at hm
    rw [word_left] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact Or.inl rfl
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hm)
      have h1 := (Finset.mem_filter.1 ((Finset.mem_sort _).1 hz)).1
      exact Or.inr ⟨z, (Finset.mem_filter.1 h1).1, rfl⟩
  · change m ∈ (Steps.word ⟨w.heights k, w.breaks⟩ k y 0).right at hm
    rw [word_right] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact Or.inl rfl
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
      have h1 := (Finset.mem_filter.1 ((Finset.mem_sort _).1 hz)).1
      exact Or.inr ⟨z, (Finset.mem_filter.1 h1).1, rfl⟩

theorem breaks_mem {w : Word} {z : ℝ} (hz : z ∈ w.breaks) :
    z = 0 ∨ ∃ σ, ∃ m ∈ w.atSide σ, m.1 = z := by
  unfold Word.breaks at hz
  rw [Finset.mem_insert, List.mem_toFinset, List.mem_map] at hz
  rcases hz with h | ⟨m, hm, e⟩
  · exact Or.inl h
  · rcases List.mem_append.1 hm with h | h
    · exact Or.inr ⟨.left, m, h, e⟩
    · exact Or.inr ⟨.right, m, h, e⟩

/-- The inactive piece under an inclusion. -/
theorem line_map (hF : Inc s F T a b) {y : ℝ} (hy : 0 < s.sign * y) :
    (linePiece 0 y).map F = linePiece 0 (T y) := by
  have hy' : 0 < s.sign * T y := (side_T hF s).2 hy
  obtain ⟨h1, h2, h3⟩ := trav_translate hy
  obtain ⟨g1, g2, g3⟩ := trav_translate hy'
  obtain ⟨f1, f2, f3⟩ := map_facts h1.walk.sub hF.emb.cont
  have hfin : ∀ z : ℝ, (linePiece 0 z).finish = realPt z := fun z => by
    rw [N7_3Fin.linePiece_eq, N4_3Rep.finish_ofRaw]
    show realPt (((1 : unitInterval) : ℝ) * z) = _
    simp
  refine eq_of_sub g2 (N7_3Fin.simple_map h2 h1.walk.sub hF.emb.cont hF.emb.inj) ?_ ?_ ?_
  · rw [f3, h3, g3]
    rintro _ ⟨_, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩
    rw [hF.real z (gap_side hF.incl.apos hz1)]
    exact ⟨_, ⟨(sign_mv0 hF.zero s z).2 hz1, (sign_mv s z y).2 hz2⟩, rfl⟩
  · rw [f1, h1.walk.start, hF.fix, g1.walk.start]
  · rw [f2, hfin, hfin, hF.real y (gap_side hF.incl.apos hy.le)]

theorem ray_map (hF : Inc s F T a b) : (alongRay s).map F = alongRay s := by
  have hl := N7_3Fin.last_alongRay s
  obtain ⟨f1, f2, f3⟩ := map_facts hl.walk.sub hF.emb.cont
  refine eq_of_sub hl.simple (N7_3Fin.simple_map hl.simple hl.walk.sub hF.emb.cont hF.emb.inj) ?_ ?_ ?_
  · rw [f3, N7_3Fin.alongRay_trace]
    rintro _ ⟨_, (rfl | ⟨z, hz, rfl⟩), rfl⟩
    · exact Or.inl hF.emb.inf
    · rw [hF.real z (gap_side hF.incl.apos hz)]
      exact Or.inr ⟨_, (sign_mv0 hF.zero s z).2 hz, rfl⟩
  · rw [f1, hl.walk.start, hF.fix]
  · rw [f2, hl.fin, hF.emb.inf]

/-- **A connector keeps the link.** -/
theorem link_con (hk : ordinary k) (hE : Emb E) (hx' : Inv k s v x') (hp : x.1 = x'.1.map E)
    (hF : Inc s F T a b) (hch : ∀ z ∈ closure half, E (ch x' z) = ch x (F z))
    (hw : x.2.1 = mvW T x'.2.1) (hm : ∀ σ, ∀ m ∈ x'.2.1.atSide σ, m.1 ∉ Gap s a b)
    (hr' : ¬ x'.2.1.ready) (hE' : sit s x'.2.1 ≠ ∅) : Link s E (conS k s x') (conS k s x) := by
  obtain ⟨hpos, -⟩ := inv_con hk hx' hr' hE'
  set n := nxt s x'.2.1 with hn
  have hn' : nxt s x.2.1 = T n := by rw [hw, nxt_mv hF.zero hE']
  have hpos' : 0 < s.sign * T n := (side_T hF s).2 hpos
  obtain ⟨h1, -, -⟩ := trav_translate hpos
  obtain ⟨h2, -, -⟩ := trav_translate hpos'
  rw [← line_map hF hpos] at h2
  obtain ⟨F₁, T₁, a₁, b₁, hF₁, hch₁, hg₁⟩ := lift_walk hF h1 h2
  have key : ∀ z ∈ x'.2.1.breaks, z - n ∉ Gap s a₁ b₁ ∧ T₁ (z - n) = T z - T n := by
    intro z hz
    have hzg : z ∉ Gap s a b := by
      rcases breaks_mem hz with rfl | ⟨σ, m, hms, rfl⟩
      · exact gap_side hF.incl.apos (by simp)
      · exact hm σ m hms
    exact lift_point hF h2.emb.inj hF₁ hch₁ hg₁ hzg (by rw [translate_realPt, sub_add_cancel])
      (by rw [translate_realPt, sub_add_cancel])
  have e' := ch_bk (comp_cont (ch_cont x') h1.emb) (arcOf x' (linePiece 0 n)) (x'.2.1.atNewRoot k n)
  have e := ch_bk (comp_cont (ch_cont x) h2.emb) (arcOf x (linePiece 0 (T n)))
    (x.2.1.atNewRoot k (T n))
  have ec : conS k s x = (arcOf x (linePiece 0 (T n)), x.2.1.atNewRoot k (T n),
      bk (ch x ∘ translate (T n : ℂ))) := by
    unfold conS
    rw [hn']
    rfl
  refine ⟨?_, F₁, T₁, a₁, b₁, hF₁, fun z hz => ?_, ?_, ?_⟩
  · rw [ec]
    show arcOf x (linePiece 0 (T n)) = (arcOf x' (linePiece 0 n)).map E
    rw [← line_map hF hpos]
    exact link_arc hE.cont hx' hp hF.emb hch h1.walk
  · rw [ec, show ch (conS k s x') z = _ from e' hz, show ch _ (F₁ z) = _ from e (hF₁.emb.maps hz)]
    simp only [Function.comp_apply]
    rw [hch _ (h1.emb.maps hz), hch₁ z hz]
  · rw [ec]
    show x.2.1.atNewRoot k (T n) = mvW T₁ (x'.2.1.atNewRoot k n)
    rw [hw, atNewRoot_mv hF.zero]
    refine word_ext fun σ => ?_
    rw [mvW_atSide, mvW_atSide, mvM, mvM]
    refine List.map_congr_left fun m hms => ?_
    refine Prod.ext ?_ rfl
    show T (m.1 + n) - T n = T₁ m.1
    rcases newRoot_marks _ _ _ σ m hms with h | ⟨z, hz, h⟩
    · rw [h, zero_add, sub_self, hF₁.zero]
    · rw [h, sub_add_cancel, (key z hz).2]
  · intro σ m hms
    rcases newRoot_marks _ _ _ σ m hms with h | ⟨z, hz, h⟩
    · rw [h]; exact gap_side hF₁.incl.apos (by simp)
    · rw [h]; exact (key z hz).1

end IGBlueprint.Lib.N13_2Fin
