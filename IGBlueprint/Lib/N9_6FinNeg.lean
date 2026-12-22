import IGBlueprint.Lib.N9_4FinCrit
import IGBlueprint.Lib.N12_1FinDie
import IGBlueprint.Lib.ExtMillerWuLink

/-!
# Node 9.6: a negative end excludes avoidance of one shore

`low_side`: a chord whose total weight on the side `s` is below `k/2 - 2`, with a mark on this side and a
legal total on the other side, does not reach the pole without visiting the ray `s` (nodes 2.6 and 2.8).
`mass_zero_one`: a profile with one required wall and a negative end has avoidance mass zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_6Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {w : Word}

/-- The curves that reach the pole and miss the ray `s`. -/
theorem measurableSet_one (s : Side) :
    MeasurableSet {c : Curve | c.finish = pole ∧ Disjoint c.trace s.physicalRay} := by
  have h := measurableSet_avS fun d => d = s
  refine (congrArg MeasurableSet ?_).mp h
  ext c
  simp [avS]

theorem low_right (hk : ordinary k) (hw : w.ready) (h1 : w.total .right < avoid k)
    (h2 : -2 < w.total .left) {y : ℝ} (hy : y ∈ w.sites .right) (hy0 : 0 < y) :
    ∀ᵐ c ∂chordal k w, ¬ (c.finish = pole ∧ Disjoint c.trace Side.right.physicalRay) := by
  have hfin : (w.sites .right).Finite := by
    have h3 : w.sites .right ⊆ Prod.fst '' {m | m ∈ w.atSide .right} := fun x ⟨b, hb⟩ => ⟨_, hb, rfl⟩
    exact ((List.finite_toSet _).image _).subset h3
  obtain ⟨x, hx, hmax⟩ := hfin.exists_maximalFor id _ ⟨y, hy⟩
  have hmax' : ∀ z ∈ w.sites .right, z ≤ x := fun z hz => by
    rcases le_total z x with h | h
    · exact h
    · exact hmax hz h
  have hx0 : 0 < x := hy0.trans_le (hmax' y hy)
  unfold chordal
  refine (ae_map_iff (p := fun c => ¬ (c.finish = pole ∧ Disjoint c.trace Side.right.physicalRay))
    (PathMeasurable.aemeasurable_path hk.1 hw.1) (measurableSet_one .right).compl).2 ?_
  filter_upwards [ae_facts hk hw, IGBlueprint.n2_6 k w hk.1 hw h1 h2 x ⟨hx, hmax'⟩] with a ha h3
  obtain ⟨-, hg, hs, -, -, -⟩ := ha
  rintro ⟨hp, hd⟩
  have hl : a.life = ⊤ := by
    rw [N6_3Fin.path_finish_eq hg, Stage.endPoint] at hp
    by_contra h
    rw [ite_eq_right h] at hp
    exact OnePoint.coe_ne_infty _ hp
  rcases h3 with h3 | ⟨t, ht⟩ | h3
  · exact hx0.ne' h3
  · have h4 := (hs.2.2 .right x (by simpa [Side.ray, Side.sign] using hx0) t ht).1
    have h5 : a.η t = (((a.η t).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h4.1)
    exact disjoint_left.1 hd (ExtMillerWu.mem_realTrace hg h5) ⟨_, h4.2.1, rfl⟩
  · exact h3.1.ne hl

/-- **A chord with a small total weight on one side does not avoid this side.** -/
theorem low_side (hk : ordinary k) (hw : w.ready) {s : Side} (h1 : w.total s < avoid k)
    (h2 : -2 < w.total s.opp) {y : ℝ} (hy : y ∈ w.sites s) (hy0 : y ∈ s.ray) :
    ∀ᵐ c ∂chordal k w, ¬ (c.finish = pole ∧ Disjoint c.trace s.physicalRay) := by
  cases s with
  | right => exact low_right hk hw h1 h2 hy (by simpa [Side.ray, Side.sign] using hy0)
  | left =>
    have e : ∀ s : Side, w.swap.total s = w.total s.opp := fun s => by
      rw [N8_3Fin.total_eq_sum, N8_3Fin.total_eq_sum]
      cases s <;> simp [Word.swap, Word.atSide, Side.select, Side.opp, List.map_map, Function.comp_def]
    have h3 := low_right hk (N5_4.swap_ready w hw) (by rw [e]; exact h1) (by rw [e]; exact h2) (y := -y)
      (by
        obtain ⟨b, hb⟩ := hy
        exact ⟨b, List.mem_map.2 ⟨(y, b), hb, rfl⟩⟩)
      (by
        have h4 : 0 < Side.left.sign * y := hy0
        simp only [Side.sign] at h4
        linarith)
    rw [N15_3.chordal_swap hk.1 hw.1] at h3
    have h4 : ∀ᵐ c ∂(chordal k w).map N8_4Fin.mirE,
        ¬ (c.finish = pole ∧ Disjoint c.trace Side.right.physicalRay) := h3
    rw [N8_4Fin.mirE.measurableEmbedding.ae_map_iff] at h4
    filter_upwards [h4] with c hc h
    refine hc ⟨?_, disjoint_left.2 fun p hp hr => ?_⟩
    · have h5 : (N8_4Fin.mir c).finish = mirror c.finish := N15_3.finish_cmap c
      show (N8_4Fin.mir c).finish = pole
      rw [h5, h.1]
      rfl
    · obtain ⟨t, ht, rfl⟩ := hp
      have h5 : (N8_4Fin.mir c).run t = mirror (c.run t) := N1_3.run_cmap N1_1.iso_mirror c t
      have h6 : mirror (c.run t) ∈ Side.left.opp.physicalRay := h5 ▸ hr
      obtain ⟨x, hx, hx'⟩ := h6
      refine disjoint_left.1 h.2 ⟨t, ht, rfl⟩ ⟨-x, ?_, ?_⟩
      · have h7 : 0 < Side.left.opp.sign * x := hx
        show 0 < Side.left.sign * -x
        simp only [Side.sign, Side.opp] at h7 ⊢
        linarith
      · rw [← N1_1.mirror_mirror (c.run t), ← hx', N5_4.mirror_realPt]

/-- **A negative end of the required wall excludes avoidance.** -/
theorem mass_zero_one (hk : ordinary k) {p : Profile} (hp : p.valid) {s : Side} (h1 : p.one = some s)
    (he : ¬ p.endsOK) : p.mass k = 0 := by
  have hq : p.required s := .inr h1
  have hn : ¬ p.required s.opp := by
    unfold Profile.required
    rw [h1]
    cases s <;> simp [Side.opp]
  have hr : -2 < p.r := hp.2 (by rw [h1]; simp)
  have hall : ∀ d, p.required d → d = s := fun d hd => by
    cases d <;> cases s <;> first | rfl | exact absurd hd hn
  have ho : (p.actual k).ordered := by
    unfold Profile.actual; rw [wordFor_eq hp]; exact Shp.ordered _ _
  have hopp : (p.actual k).atSide s.opp = [(0, p.r)] := by
    have h2 : (p.actual k).atSide s.opp = p.wallWeights k id s.opp := by cases s <;> rfl
    rw [h2]
    exact ite_eq_right hn
  have hso : (p.actual k).atSide s = ((p.wall s).change fun x => avoid k + x).marks s := by
    have h2 : (p.actual k).atSide s = p.wallWeights k id s := by cases s <;> rfl
    rw [h2]
    exact ite_eq_left hq
  have key : ∀ᵐ c ∂chordal k (p.actual k), ¬ (c.finish = pole ∧ Disjoint c.trace s.physicalRay) := by
    by_cases hb : (p.wall s).bottom < 0
    · have h2 : (p.actual k).cum s 0 < avoid k := by
        show (p.wordFor k id).cum s 0 < _
        rw [bot_word hp hq]
        simp only [id_eq]
        linarith
      exact bottoms hk ho h2
    · have ht : (p.wall s).top < 0 := by
        by_contra h
        refine he fun d hd => ?_
        obtain rfl := hall d hd
        exact ⟨not_lt.1 hb, not_lt.1 h⟩
      have hcs : (p.actual k).cum s 0 = avoid k + (p.wall s).bottom := bot_word hp hq id
      have hco : (p.actual k).cum s.opp 0 = p.r := by
        rw [N14_1.cum_list', hopp]; simp
      have hav := avoid_gt hk.1
      have hw : (p.actual k).ready := by
        rw [N42_1Fin.ready_iff]
        refine ⟨ho, fun d => ?_⟩
        by_cases hd : d = s
        · rw [hd, hcs]; linarith [not_lt.1 hb]
        · have : d = s.opp := by cases d <;> cases s <;> first | rfl | exact absurd rfl hd
          rw [this, hco]; exact hr
      have hne : (p.wall s).steps ≠ [] := by
        intro h
        have h3 := top_eq (p.wall s)
        rw [h] at h3
        simp at h3
        linarith
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
      refine low_side hk hw ?_ ?_ (y := s.sign * m.1) ?_ ?_
      · rw [N8_3Fin.total_eq_sum]
        have := tot_word (k := k) hp hq id
        unfold tot at this
        rw [show ((p.actual k).atSide s) = (p.wordFor k id).atSide s from rfl, this]
        simp only [id_eq]
        linarith
      · rw [N8_3Fin.total_eq_sum, hopp]; simpa using hr
      · refine ⟨(fun x => avoid k + x) ((p.wall s).val m.1) - (fun x => avoid k + x) ((p.wall s).prior m.1), ?_⟩
        rw [hso]
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, rfl⟩)
      · exact ray_mul (((N7_3Fin.valid_iff _).1 (hp.1 s)).2 m hm)
  show (chordal k (p.actual k)).restrict {c | p.avoids c} univ = 0
  rw [Measure.restrict_apply_univ]
  refine measure_mono_null ?_ (ae_iff.1 key)
  intro c hc h
  exact h ⟨hc.1, hc.2 s hq⟩

end IGBlueprint.Lib.N9_6Fin
