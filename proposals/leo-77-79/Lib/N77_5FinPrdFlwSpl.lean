import IGBlueprint.Lib.N77_5FinPrdFlwPts
import IGBlueprint.Lib.N77_5FinPrdCor

/-!
# 77.5, the law given the first path: the first path is the inner stub, the middle and the outer stub

`outer_eq`: the outer stub is the part after its tip. `Held.inner`, `Held.outer`: the rest of the path does not meet the stub.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd

local notation "𝕀" => unitInterval

variable {A D X : Curve} {j : ℤ} {x : DirectedPair}

theorem outer_eq (h : keepsStubs A D j x) : D.trace = x.1.run '' Icc (x.1.firstTime {D.start}) 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := stub_times h
  refine h4.antisymm ?_
  obtain ⟨-, ⟨d, hd, hD⟩, -, v2, -⟩ := h
  have hX : x.1 = Curve.ofRaw (N17_2Rev.revRaw x.1.rev.rep) := by
    rw [← N17_2Rev.rev_ofRaw, N17_2Chart.ofRaw_rep, N14_1.rev_rev_curve]
  have hg : ∀ w : 𝕀, N17_2Rev.revRaw x.1.rev.rep w = x.1.rev.run (1 - w) := fun w => (N17_2Chart.run_coe _ (unitInterval.symm w)).symm
  have hT : D.trace = x.1.rev.run '' Icc 0 d := by
    rw [← N14_1.trace_rev_eq, ← hD]; exact N15_1.trace_part _ le_rfl hd.1 hd.2
  have hs : x.1.rev.run d = D.start := by rw [← N31_6.finish_rev, ← hD]; exact (N31_6.finish_part _ _ _).symm
  have hDt : D.start ∈ D.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hrun : x.1.run (x.1.firstTime {D.start}) = D.start := by
    obtain ⟨t, ht, e⟩ := h4 hDt
    exact (N17_2Step.firstTime_spec ⟨t, ⟨h2.1.trans ht.1, ht.2⟩, e⟩).2
  obtain ⟨τ, hτ⟩ := encard_eq_one.1 v2
  have hon := N77_5Tips.once_of_times hτ
  rintro _ ⟨r, hr, rfl⟩
  have hrI : r ∈ 𝕀 := ⟨h2.1.trans hr.1, hr.2⟩
  obtain ⟨u, v, huv, g1, g2, -, -, g3⟩ := pull hX (le_refl (⟨_, h2⟩ : 𝕀))
  obtain ⟨w, hw, e⟩ := g3 ⟨r, hrI⟩ hr.1
  rw [← N17_2Chart.run_coe] at e g2
  have g2' : N17_2Rev.revRaw x.1.rev.rep v = D.start := g2.trans hrun
  have hd' : N17_2Rev.revRaw x.1.rev.rep (unitInterval.symm ⟨d, hd⟩) = D.start := by
    rw [hg, unitInterval.coe_symm_eq, sub_sub_cancel]; exact hs
  rw [show x.1.run r = _ from e.symm]
  rcases le_total w (unitInterval.symm ⟨d, hd⟩) with h5 | h5
  · rw [hon _ hX _ _ g2' hd' w ((uIcc_of_le (hw.trans h5)).symm ▸ ⟨hw, h5⟩)]; exact hDt
  · rw [hg, hT]
    have h6 : 1 - d ≤ (w : ℝ) := h5
    exact ⟨_, ⟨by linarith [w.2.2], by linarith⟩, rfl⟩

theorem tips_le (hd : Disjoint (innerFill A) (outerFill D)) (h : keepsStubs A D j x) :
    x.1.firstTime {A.finish} ≤ x.1.firstTime {D.start} := by
  obtain ⟨h1, h2, h3, h4⟩ := stub_times h
  by_contra hn
  have hDt : D.start ∈ D.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨t, ht, e⟩ := h4 hDt
  have h6 : D.start ∈ A.trace := by
    rw [h3]; exact ⟨_, ⟨h2.1, (not_le.1 hn).le⟩, (N17_2Step.firstTime_spec ⟨t, ⟨h2.1.trans ht.1, ht.2⟩, e⟩).2⟩
  exact disjoint_left.1 hd (trace_fill A h6) (trace_fill' D hDt)

/-- The middle of the path between the two tips runs in the disk. -/
theorem mid_mem (hd : Disjoint (innerFill A) (outerFill D)) (h : keepsStubs A D j x) {U : Region} (hU : (mid A D x.1).openTrace ⊆ U) {t : ℝ}
    (ht : t ∈ Ioo (x.1.firstTime {A.finish}) (x.1.firstTime {D.start})) : x.1.run t ∈ U := by
  obtain ⟨h1, h2, h3, h4⟩ := stub_times h
  have htI : t ∈ 𝕀 := ⟨h1.1.trans ht.1.le, ht.2.le.trans h2.2⟩
  have h5 : x.1.run t ∈ (mid A D x.1).trace := by
    show _ ∈ (x.1.part _ _).trace
    rw [N15_1.trace_part _ h1.1 (tips_le hd h) h2.2]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  have hA : A.finish ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hD : D.start ∈ D.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hAs : A.finish ∈ x.1.trace := by rw [h3] at hA; exact image_mono (Icc_subset_Icc_right h1.2) hA
  have hDs : D.start ∈ x.1.trace := image_mono (Icc_subset_Icc_left h2.1) (h4 hD)
  obtain ⟨u, hu, e⟩ := h5
  rcases hu.1.eq_or_lt with h6 | h6
  · have e1 : x.1.run t = A.finish := by
      rw [← e, ← h6]
      exact (N31_6.start_part x.1 _ _).trans (N17_2Step.firstTime_spec hAs).2
    exact absurd (one_time h.2.2.1 htI e1) ht.1.ne
  rcases hu.2.eq_or_lt with h7 | h7
  · have e1 : x.1.run t = D.start := by
      rw [← e, h7]
      exact (N31_6.finish_part x.1 _ _).trans (N17_2Step.firstTime_spec hDs).2
    exact absurd (one_time h.2.2.2.1 htI e1) ht.2.ne'
  · exact hU ⟨u, ⟨h6, h7⟩, e⟩

/-- **The path is the inner stub and a connected rest which ends at the pole and does not meet the stub.** -/
theorem Held.inner (hd : Disjoint (innerFill A) (outerFill D)) (h : Held A D X) :
    ∃ R : Set Sph, X.trace = A.trace ∪ R ∧ IsPreconnected R ∧ Disjoint R A.trace ∧ X.finish ∈ R := by
  obtain ⟨⟨U, f, -, hU, hmU⟩, j, Y, hk⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := stub_times hk
  have h5 := outer_eq hk
  have hle := tips_le hd hk
  dsimp only at h1 h2 h3 h5 hle
  have hdis : ∀ t ∈ Ioc (X.firstTime {A.finish}) 1, X.run t ∉ A.trace := by
    intro t ht hA
    rcases lt_or_ge t (X.firstTime {D.start}) with h6 | h6
    · exact disjoint_left.1 hU (mid_mem hd hk hmU ⟨ht.1, h6⟩) (.inl hA)
    · exact disjoint_left.1 hd (trace_fill A hA) (trace_fill' D (h5 ▸ ⟨t, ⟨h6, ht.2⟩, rfl⟩))
  have hlt : X.firstTime {A.finish} < 1 := by
    refine h1.2.lt_of_ne fun e => ?_
    have hD : D.finish ∈ D.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    refine disjoint_left.1 hd (trace_fill A ?_) (trace_fill' D hD)
    rw [h3, e]; rw [h5] at hD; exact image_mono (Icc_subset_Icc_left h2.1) hD
  refine ⟨X.run '' Ioc (X.firstTime {A.finish}) 1, ?_, isPreconnected_Ioc.image _ (N17_2Window.continuous_run X).continuousOn, ?_,
    ⟨1, ⟨hlt, le_rfl⟩, rfl⟩⟩
  · rw [h3, ← image_union, Icc_union_Ioc_eq_Icc h1.1 h1.2]; rfl
  · rw [disjoint_left]; rintro _ ⟨t, ht, rfl⟩; exact hdis t ht

theorem Held.outer (hd : Disjoint (innerFill A) (outerFill D)) (h : Held A D X) :
    ∃ R : Set Sph, X.trace = D.trace ∪ R ∧ IsPreconnected R ∧ Disjoint R D.trace ∧ X.start ∈ R := by
  obtain ⟨⟨U, f, -, hU, hmU⟩, j, Y, hk⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := stub_times hk
  have h5 := outer_eq hk
  have hle := tips_le hd hk
  dsimp only at h1 h2 h3 h5 hle
  have hdis : ∀ t ∈ Ico 0 (X.firstTime {D.start}), X.run t ∉ D.trace := by
    intro t ht hA
    rcases lt_or_ge (X.firstTime {A.finish}) t with h6 | h6
    · exact disjoint_left.1 hU (mid_mem hd hk hmU ⟨h6, ht.2⟩) (.inr hA)
    · exact disjoint_left.1 hd (trace_fill A (h3 ▸ ⟨t, ⟨ht.1, h6⟩, rfl⟩)) (trace_fill' D hA)
  have hlt : 0 < X.firstTime {D.start} := by
    refine h2.1.lt_of_ne fun e => ?_
    have hA : A.start ∈ A.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    refine disjoint_left.1 hd (trace_fill A hA) (trace_fill' D ?_)
    rw [h5, ← e]; rw [h3] at hA; exact image_mono (Icc_subset_Icc_right h1.2) hA
  refine ⟨X.run '' Ico 0 (X.firstTime {D.start}), ?_, isPreconnected_Ico.image _ (N17_2Window.continuous_run X).continuousOn, ?_,
    ⟨0, ⟨le_rfl, hlt⟩, rfl⟩⟩
  · rw [h5, union_comm, ← image_union, Ico_union_Icc_eq_Icc h2.1 h2.2]; rfl
  · rw [disjoint_left]; rintro _ ⟨t, ht, rfl⟩; exact hdis t ht

end IGBlueprint.Lib.N77_5FinPrd.Flw
