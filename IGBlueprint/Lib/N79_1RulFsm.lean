import IGBlueprint.Lib.N79_1RulFst
import IGBlueprint.Lib.N15_5HitTransfer
import IGBlueprint.Lib.N43_4FinTim

/-!
# Node 79.1, step 1b: `MatchStep`, end

`matchStep`: if the pair crosses and the moving line stays in the last disk from its entrance on, then it has the first match there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

theorem simple_tail {c : Curve} (hc : c.Simple) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : (c.part s 1).Simple := by
  rcases h0.eq_or_lt with rfl | h0
  · exact N43_4Fin.part_simple hc one_pos le_rfl
  · exact N15_5.simple_part_one hc ⟨h0, h1⟩

/-- A simple curve which meets the edge only at its end has the end as its first time there. -/
theorem first_one {c : Curve} (hc : c.Simple) {E : Set Sph} (h : ∀ z ∈ c.trace, z ∈ E → z = c.finish) : c.firstTime E = 1 := by
  refine le_antisymm (N15_3G1Cut.firstTime_mem c E).2 (le_csInf ⟨1, mem_insert _ _⟩ ?_)
  rintro t (rfl | ⟨ht, he⟩)
  · exact le_rfl
  · exact (hc ht ⟨zero_le_one, le_rfl⟩ (h _ ⟨t, ht, rfl⟩ he)).ge

theorem matchStep : MatchStep := by
  intro I hI second A B D hc hD hs ht
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hA1, hA2, hrA, hB1, hB3, hB4, hrB⟩ : A.start = I.start (!second) ∧ A.firstTime I.oneEdge = 1 ∧
      A.finish ∈ I.receive (!second) ∧ B.Simple ∧ B.trace ⊆ closure I.strip ∧ B.firstTime I.oneEdge = 1 ∧
      B.finish ∈ I.receive second := by
    cases second
    · have h1 := hc.1.1 true
      have h2 := hc.1.1 false
      exact ⟨h1.2.1, h1.2.2.2.2.1, hc.2.2, h2.1, h2.2.2.2.1, h2.2.2.2.2.1, hc.2.1⟩
    · have h1 := hc.1.1 false
      have h2 := hc.1.1 true
      exact ⟨h1.2.1, h1.2.2.2.2.1, hc.2.1, h2.1, h2.2.2.2.1, h2.2.2.2.2.1, hc.2.2⟩
  set P : Set Sph := (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace with hP
  have hPc : IsClosed P := (isClosed_trace _).union (isClosed_trace _)
  have hxe : B.finish ∈ I.oneEdge := hrB.1
  have hxP : B.finish ∉ P := fun h => by
    obtain ⟨j, hj⟩ := held_edge hI hA1 hA2 h hxe
    exact ends_apart hI hrA hrB j hj
  have hLc : IsClosed (insert pole (pt '' {z : ℂ | z.re = 0})) :=
    N5_2Fin.isClosed_insert_pole (isClosed_eq Complex.continuous_re continuous_const)
  have hxL : B.finish ∉ insert pole (pt '' {z : ℂ | z.re = 0}) := by
    obtain ⟨w, hw, hw'⟩ := hxe
    rw [← hw']
    rintro (h | ⟨v, hv, h⟩)
    · exact OnePoint.coe_ne_infty w h
    · have h1 : v = w := OnePoint.coe_injective h
      have h2 : w.re = I.modulus := hw
      have h3 : v.re = 0 := hv
      rw [h1, h2] at h3
      exact hm.ne' h3
  obtain ⟨hcomp, -, -, hen, -⟩ := hD.1
  have henP : D.enter ∈ P := Or.inl hen.1
  -- the piece in the last disk is the rest of the line
  set s := B.firstTime {D.enter} with hsd
  have hsI := N15_3G1Cut.firstTime_mem B {D.enter}
  have hrest : B.after (B.through {D.enter}) = B.part s 1 := N14_1.after_through_simple hB1 _
  rw [hrest] at hs ht
  rw [N1_1J.part_start] at hs
  have hs1 : s < 1 := lt_of_le_of_ne hsI.2 fun h => hxP (by rw [h] at hs; rw [show B.finish = D.enter from hs]; exact henP)
  have hpiece : D.piece B = B.part s 1 := by
    have h1 : B.firstTime {D.leave} = 1 :=
      first_one hB1 fun z hz he => edge_finish hB4 hz (by rw [show z = D.leave from he]; exact hD.2)
    show B.part (B.firstTime {D.enter}) (B.firstTime {D.leave}) = _
    rw [h1]
  set c := B.part s 1 with hcd
  have hcs : c.Simple := simple_tail hB1 hsI.1 hs1
  have hcf : c.finish = B.finish := N1_1J.part_finish B s 1
  have hct : c.trace ⊆ B.trace := part_sub B hsI ⟨zero_le_one, le_rfl⟩
  have hce : c.firstTime I.oneEdge = 1 := first_one hcs fun z hz he => (edge_finish hB4 (hct hz) he).trans hcf.symm
  rw [AnnularCut.firstMatch, hpiece]
  refine ⟨hcf ▸ hrB, ⟨hcf ▸ hrB, fun z hz => hz.1, hce⟩, ?_⟩
  -- near its end the line is off the held pieces and off the left edge
  have hev : ∀ᶠ t in 𝓝 (1:ℝ), c.run t ∈ (P ∪ insert pole (pt '' {z : ℂ | z.re = 0}))ᶜ :=
    (N17_2Window.continuous_run c).continuousAt.eventually_mem ((hPc.union hLc).isOpen_compl.mem_nhds
      (by rw [show c.run 1 = B.finish from hcf]; exact fun h => h.elim hxP hxL))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  have hu0 : (0:ℝ) < max (1/2) (1 - δ/2) := lt_max_of_lt_left (by norm_num)
  have hu1 : max (1/2) (1 - δ/2) < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨max (1/2) (1 - δ/2), ⟨hu0, hu1⟩, ?_⟩
  set u := max (1/2) (1 - δ/2)
  rintro y ⟨r, hr, rfl⟩
  have h1 : (c.part u 1).run r ∈ (c.part u 1).trace := ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
  rw [N15_1.trace_part c hu0.le hu1.le le_rfl] at h1
  obtain ⟨t, ht1, ht2⟩ := h1
  have ht3 : t < 1 := lt_of_le_of_ne ht1.2 fun h => by
    rw [h] at ht2
    have h2 : (c.part u 1).run r = (c.part u 1).run 1 := ht2.symm.trans (N1_1J.part_finish c u 1).symm
    exact hr.2.ne ((simple_tail hcs hu0.le hu1) ⟨hr.1.le, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ h2)
  rw [← ht2]
  have htI : t ∈ unitInterval := ⟨hu0.le.trans ht1.1, ht3.le⟩
  have h3 := hδ' (y := t) (by
    rw [Real.dist_eq, abs_lt]
    have := (le_max_right (1/2) (1 - δ/2)).trans ht1.1
    constructor <;> linarith)
  have h4 : c.run t ∉ I.oneEdge := fun h => ht3.ne (edge_only hce htI h)
  have h5 : c.run t ∈ I.strip := by
    rcases (N79_1Cross.mem_closure_strip I.modulus _).1 (hB3 (hct ⟨t, htI, rfl⟩)) with ⟨-, h6 | h6⟩
    · exact absurd (Or.inr (Or.inl h6)) h3
    · obtain ⟨w, hw⟩ : ∃ w, c.run t = pt w := by
        rcases hx : c.run t with _ | w
        · exact absurd (Or.inr (Or.inl hx)) h3
        · exact ⟨w, rfl⟩
      rw [hw] at h6 h3 h4 ⊢
      refine ⟨w, ⟨lt_of_le_of_ne h6.1 fun h => h3 (Or.inr (Or.inr ⟨w, h.symm, rfl⟩)), lt_of_le_of_ne h6.2 fun h => h4 ⟨w, h, rfl⟩⟩, rfl⟩
  exact mem_comp hcomp ⟨h5, fun h => h3 (Or.inl h)⟩ (ht ⟨t, htI, rfl⟩)

end IGBlueprint.Lib.N79_1Rul
