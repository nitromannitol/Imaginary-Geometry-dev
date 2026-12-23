import IGBlueprint.Lib.N12_1FinLeg
import IGBlueprint.Lib.N8_4FinTwo

/-!
# Node 12.1: a chord with a small total does not reach the pole

`dies`: along a wall with positive bottom and nonpositive top the first piece stops at the wall
(node 2.6, as in the proof of `N8_4Fin.die_right`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (valid_iff val_eq)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {l : Marks}

theorem list_total (l : Marks) : (∑ i : Fin l.length, (l.get i).2) = (l.map Prod.snd).sum := by
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem gw_total (s : Side) (l : Marks) (v : Wall) :
    (gw s l v).total s = -2 + v.top ∧ (gw s l v).total s.opp = (l.map Prod.snd).sum := by
  obtain ⟨h1, h2⟩ := gw_side s l v
  constructor
  · rw [N8_3Fin.total_eq_sum, h1, top_list]
    unfold wm
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    ring
  · rw [N8_3Fin.total_eq_sum, h2]

theorem opp_total (hl : Opp k s l) : avoid k ≤ (l.map Prod.snd).sum := by
  obtain ⟨b, hb, h⟩ := cml_far l
  rw [← h b le_rfl]
  exact hl.low b hb.le

theorem dies_right (hk : ordinary k) (hl : Opp k .right l) {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) (ht : v.top ≤ 0) :
    ∀ᵐ c ∂chordal k (gw .right l v), c.finish ≠ pole := by
  set w := gw .right l v with hwd
  have hw : w.ready := (gw_ready hk hl hv).2 hb
  obtain ⟨t1, t2⟩ := gw_total .right l v
  have hal : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have htr : w.total .right < avoid k := by rw [t1]; linarith
  have htl : -2 < w.total .left := (hal.trans_le (opp_total hl)).trans_eq t2.symm
  obtain ⟨p1, -⟩ := gw_side .right l v
  have hsite : ∀ x, x ∈ w.sites .right ↔ x = 0 ∨ ∃ m ∈ v.steps, m.1 = x := fun x => by
    show (∃ b, (x, b) ∈ w.atSide .right) ↔ _
    rw [p1]
    unfold wm
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_map, Side.sign, one_mul]
    constructor
    · rintro ⟨b, ⟨h, -⟩ | ⟨m, hm, h, -⟩⟩
      · exact .inl h
      · exact .inr ⟨m, hm, h⟩
    · rintro (h | ⟨m, hm, h⟩)
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · exact ⟨_, .inr ⟨m, hm, h, rfl⟩⟩
  have hfin : (w.sites .right).Finite := by
    have : w.sites .right ⊆ insert 0 (Prod.fst '' {m | m ∈ v.steps}) := fun x hx => by
      rcases (hsite x).1 hx with h | ⟨m, hm, h⟩
      · exact .inl h
      · exact .inr ⟨m, hm, h⟩
    exact (((List.finite_toSet v.steps).image _).insert 0).subset this
  obtain ⟨x₀, hx₀, hmax⟩ := hfin.exists_maximalFor id _ ⟨0, (hsite 0).2 (.inl rfl)⟩
  have hmax' : ∀ y ∈ w.sites .right, y ≤ x₀ := fun y hy => by
    rcases le_total y x₀ with h | h
    · exact h
    · exact hmax hy h
  have hx0pos : 0 < x₀ := by
    have hne : v.steps ≠ [] := by
      intro h
      have := top_list v
      rw [h] at this
      simp at this
      linarith
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
    exact (((valid_iff v).1 hv).2 m hm).trans_le (hmax' _ ((hsite _).2 (.inr ⟨m, hm, rfl⟩)))
  have hfar : ∀ r, x₀ ≤ r → v.val r = v.top := fun r hr => by
    rw [val_eq, top_list]
    congr 2
    exact List.map_congr_left fun m hm => ite_eq_left ((hmax' _ ((hsite _).2 (.inr ⟨m, hm, rfl⟩))).trans hr)
  have h26 := IGBlueprint.n2_6 k w hk.1 hw htr htl x₀ ⟨hx₀, hmax'⟩
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, -⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have hR : Runs k w e.law X := ⟨hXm, ⟨F, B, hSC.1, hSC.2.1.1⟩, hfg⟩
  have hlaw : e.law.map X = stageLaw k w :=
    (N2_3.isStageLaw_unique hk.1 hw.1 (N2_6.isStageLaw_stageLaw hk.1 hw.1)
      ⟨e, X, hR, hXm.aemeasurable, rfl⟩).symm
  have h28 := IGBlueprint.n2_8 k w hk hw
  rw [← hlaw] at h28 h26
  have key : ∀ᵐ a ∂stageLaw k w, a.life ≠ ⊤ := by
    rw [← hlaw]
    have hm : MeasurableSet {a : Stage | a.life ≠ ⊤} :=
      (N2_5.measurable_stage_obs.2.2 (measurableSet_singleton ⊤)).compl
    rw [ae_map_iff hXm.aemeasurable hm]
    filter_upwards [ae_of_ae_map hXm.aemeasurable h28, ae_of_ae_map hXm.aemeasurable h26,
      hSC.2.1.1.2.2.2.2, hfg] with ω h1 h2 hp hg
    rcases h2 with h2 | ⟨t, ht'⟩ | h2
    · exact absurd h2 hx0pos.ne'
    · intro hl
      have h4 := h1.2.2 .right x₀ (by simpa [Side.ray, Side.sign] using hx0pos) t ht'
      have h5 := N5_2Fin.legal_record hw.1 hg.2 hp (by rw [hl]; exact ENNReal.coe_lt_top) h4.1
      rw [abs_of_pos hx0pos] at h4
      rw [(gw_cum .right l hv (abs_nonneg _)).1, hfar _ h4.2] at h5
      linarith
    · exact h2.1.ne
  obtain ⟨g1, g2, g3, -⟩ := N8_1Fin.rdr_spec hk hw
  rw [← g2] at key
  filter_upwards [g3, ae_of_ae_map g1.aemeasurable key,
    ae_of_ae_map (f := N8_1Fin.rdr k w) (μ := chordal k w) g1.aemeasurable (by
      rw [g2]
      exact N8_1Fin.aeFit hk .right w hw fun r hr =>
        (hl.low r hr).trans_eq (gw_cum .right l hv hr).2.symm)] with c h1 h2 h3
  rw [← h1.1]
  obtain ⟨xa, Sa, -, -⟩ := h3.stop_at (lt_top_iff_ne_top.2 h2)
  rw [Sa.fin]
  exact OnePoint.coe_ne_infty _

/-- **The first piece does not reach the pole.** -/
theorem dies (hk : ordinary k) (hl : Opp k s l) {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) (ht : v.top ≤ 0) :
    ∀ᵐ c ∂chordal k (gw s l v), c.finish ≠ pole := by
  cases s with
  | right => exact dies_right hk hl hv hb ht
  | left =>
    have hl' := opp_neg hl
    set l' := l.map fun p => (-p.1, p.2)
    rw [gw_swap, N15_3.chordal_swap hk.1 (gw_ordered hl' hv)]
    show ∀ᵐ c ∂(chordal k (gw .right l' v)).map N8_4Fin.mirE, _
    rw [N8_4Fin.mirE.measurableEmbedding.ae_map_iff]
    filter_upwards [dies_right hk hl' hv hb ht] with c hc h
    refine hc ?_
    have h1 : (N8_4Fin.mir c).finish = mirror c.finish := N15_3.finish_cmap c
    have h2 : mirror c.finish = pole := h1.symm.trans h
    rw [← N1_1.mirror_mirror c.finish, h2]
    rfl

end IGBlueprint.Lib.N12_1Fin
