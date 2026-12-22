import IGBlueprint.Lib.N27_3ShoreDefs
import IGBlueprint.Lib.N4_6Restart
import IGBlueprint.Lib.N5_4GraphLaw

/-! The reference graphs of the shore records read the identity charts: on the
field of a ready word which looks like the bare word on a nest, the graph of the
localized field is the segment of the graph curve. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_3

/-- The paired law of a word is carried by the graph of its field. -/
theorem paired_eq_map_graph {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    paired k w = (w.field k).map (fun f => (graphPath k w f, f)) := by
  obtain ⟨hGm, hG⟩ := N5_4.fieldGraph_graphPath hk hw
  have h1 : (paired k w).map (fun x => (graphPath k w x.2, x.2)) = paired k w := by
    conv_rhs => rw [← Measure.map_id (μ := paired k w)]
    refine Measure.map_congr ?_
    filter_upwards [hG] with x hx
    exact Prod.ext hx rfl
  rw [← N4_1.paired_snd' hk hw, Measure.map_map (hGm.prodMk measurable_id') measurable_snd]
  exact h1.symm

theorem localCoord_id : localCoord (id : SphereMap) = fun z => z := rfl

theorem idLaunch_localField {N : Nest} (hN : N.valid) (k : ℝ) (w : Word) (f : HField) :
    (N4_6.idLaunch w).localField N k f = restrictField N.middle.inside f := by
  show pullAdd N.middle.inside (localCoord (id : SphereMap))
    (fun z => -chi k * (fun _ => (0 : ℝ)) z) f = _
  rw [localCoord_id]
  exact N4_6.pullAdd_id (N4_1.inside_le_hWin hN.2.1) _ (fun _ => by simp) f

theorem idLaunch_segment (N : Nest) (w : Word) (c : Curve) :
    (N4_6.idLaunch w).segment N c = idSeg N c := rfl

/-- The graph of the nest reads every identity chart which matches the bare word. -/
theorem refG_ae {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) {B : Launch} (hB : B.valid N)
    (hm : (N4_6.idLaunch Word.bare).matchesOn N k B) :
    Measurable (refG k N) ∧
      ∀ᵐ z ∂paired k B.word, refG k N (B.localField N k z.2) = B.segment N z.1 := by
  have h : 0 < k ∧ N.valid := ⟨hk, hN⟩
  have hs := (N4_6Receiving.reference_graph h.1 (IGBlueprint.n4_1 k h.1).1 h.2
    (N4_6.idLaunch_valid h.2 N4_6.ready_bare)
    (N4_6.idLaunch_matches N k Word.bare)).choose_spec
  unfold refG
  rw [dif_pos h]
  exact ⟨hs.1, hs.2 B hB hm⟩

/-- A one-force word with its force away from the start is ready. -/
theorem ready_one_ray (s : Side) {x : ℝ} (hx : x ∈ s.ray) (m : ℝ) : (Word.one s x m).ready := by
  cases s
  · have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hx
    have e : Word.one Side.left x m = ⟨[(x, m)], []⟩ := rfl
    rw [e]
    have hv : ∀ i, (⟨[(x, m)], []⟩ : Word).xL i = x := by
      intro i
      have : i = ⟨0, by simp⟩ := Fin.ext (by simpa using i.2)
      subst this; rfl
    refine ⟨⟨fun i j _ => by rw [hv, hv], fun i => (hv i).le.trans hx0.le, fun i => i.elim0,
      fun i => i.elim0⟩, ?_⟩
    rintro (h | h)
    · refine absurd h (not_le.2 ?_)
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i hi
        rw [Finset.mem_filter, hv] at hi
        exact absurd hi.2 hx0.ne
    · refine absurd h (not_le.2 ?_)
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i _
        exact (show Fin 0 from i).elim0
  · have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
    have e : Word.one Side.right x m = ⟨[], [(x, m)]⟩ := rfl
    rw [e]
    have hv : ∀ i, (⟨[], [(x, m)]⟩ : Word).xR i = x := by
      intro i
      have : i = ⟨0, by simp⟩ := Fin.ext (by simpa using i.2)
      subst this; rfl
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i j _ => by rw [hv, hv],
      fun i => hx0.le.trans (hv i).ge⟩, ?_⟩
    rintro (h | h)
    · refine absurd h (not_le.2 ?_)
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i _
        exact (show Fin 0 from i).elim0
    · refine absurd h (not_le.2 ?_)
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i hi
        rw [Finset.mem_filter, hv] at hi
        exact absurd hi.2 hx0.ne'

theorem cum_one_zero (s : Side) {x : ℝ} (hx : x ∈ s.ray) (m : ℝ) (s' : Side) :
    (Word.one s x m).cum s' 0 = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Side.ray] at hx
  have h1 : ¬ |x| ≤ 0 := not_le.2 (abs_pos.2 hx0)
  unfold Word.cum
  refine Finset.sum_eq_zero fun i _ => if_neg ?_
  have hmem := List.get_mem ((Word.one s x m).atSide s') i
  have : (((Word.one s x m).atSide s').get i).1 = x := by
    cases s <;> cases s' <;> simp_all [Word.atSide, Side.select, Word.one]
  rwa [this]

theorem one_matches_bare {k : ℝ} (s : Side) {x : ℝ} (hx : x ∈ s.ray) (m : ℝ) {N : Nest}
    (hN : N.valid) (hxN : x ∉ N.outer.flat) :
    (N4_6.idLaunch Word.bare).matchesOn N k (N4_6.idLaunch (Word.one s x m)) := by
  refine N4_6.matches_of_flat hN k N4_6.ready_bare.1 (ready_one_ray s hx m).1
    (N4_6.unobstructed_bare N) ?_ (fun s' => ?_)
  · intro s' y ⟨b, hb⟩ hy
    have : y = x := by
      cases s <;> cases s' <;> simp_all [Word.atSide, Side.select, Word.one]
    exact absurd (this ▸ hy) hxN
  · rw [N4_6.cum_bare, cum_one_zero s hx m s']

/-- The test events of a one-force word have full measure. -/
theorem shore_tests {k : ℝ} (hk : 0 < k) (s : Side) {x : ℝ} (hx : x ∈ s.ray) (m : ℝ)
    (F : Set Nest) (hF : F.Countable) (hv : ∀ N ∈ F, N.valid) :
    ∀ᵐ f ∂(Word.one s x m).field k, ∀ N ∈ F, x ∉ N.outer.flat →
      refG k N (restrictField N.middle.inside f) =
        idSeg N (graphPath k (Word.one s x m) f) := by
  have hw := ready_one_ray s hx m
  refine (ae_ball_iff hF).2 fun N hNF => ?_
  by_cases hxN : x ∈ N.outer.flat
  · exact Eventually.of_forall fun f h => absurd hxN h
  have hN := hv N hNF
  have h1 := (refG_ae hk hN (N4_6.idLaunch_valid hN hw) (one_matches_bare s hx m hN hxN)).2
  rw [show (N4_6.idLaunch (Word.one s x m)).word = Word.one s x m from rfl,
    paired_eq_map_graph hk hw.1] at h1
  have h2 := ae_of_ae_map
    ((N5_4.fieldGraph_graphPath hk hw.1).1.prodMk measurable_id).aemeasurable h1
  filter_upwards [h2] with f hf _
  rw [idLaunch_localField hN, idLaunch_segment] at hf
  exact hf

end IGBlueprint.Lib.N27_3
