import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N6_3Open
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 6.3, final assembly: two paths which agree after every contact

* `rev_stub_tail`: the small terminal stubs of a curve are those of any of its tails;
* `time_of_run`: the times of a completed trace;
* **`tail_of_contact`**: two available paths agree as curves after each contact, and the first one
  reaches the pole. If the first misses `S` from a finite contact on, and the second misses `S` up to
  this contact, then the second misses `S`; if it also ends at the pole, both reversed curves lie in
  the same terminal germ sets (IG.tex 2369-2372, 2404-2408).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- The small stubs of the reversal only see a tail. -/
theorem rev_stub_tail {c : Curve} {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (hne : c.run s ≠ c.finish) : ∃ M₀ : ℕ, ∀ M ≥ M₀,
      (c.part s 1).rev.stub (N6_3.rad M) = c.rev.stub (N6_3.rad M) := by
  have hsI : s ∈ I := ⟨hs, hs1.le⟩
  set p := c.rep with hp
  have hrun : ∀ u : I, c.run u = p u := fun u => N17_2Chart.run_coe c u
  have hF : ContinuousOn (fun u : ℝ => c.run (s + (1 - s) * u)) I :=
    (N1_2.continuousOn_run c).comp (by fun_prop) fun u hu => by
      have h1 := mul_nonneg (sub_nonneg.2 hs1.le) hu.1
      have h2 := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hs1.le)
      exact ⟨by linarith, by linarith⟩
  have e1 : c.part s 1 = Curve.ofRaw (N1_1.rawOf hF) := N1_1.ofFun_eq_rawOf hF
  let σ : I := ⟨1 - s, by linarith, by linarith⟩
  have hσ : (0 : ℝ) < (σ : ℝ) := sub_pos.2 hs1
  have e2 : N17_2Rev.revRaw (N1_1.rawOf hF) = N6_3.cutR (N17_2Rev.revRaw p) σ := by
    refine ContinuousMap.ext fun u => ?_
    rw [N17_2Rev.revRaw_apply, N6_3.cutR_apply, N17_2Rev.revRaw_apply, ← hrun]
    show c.run (s + (1 - s) * (1 - (u : ℝ))) = c.run (1 - (1 - s) * (u : ℝ))
    congr 1
    ring
  have hpos : 0 < sdist (N17_2Rev.revRaw p 0) (N17_2Rev.revRaw p σ) := by
    refine lt_of_le_of_ne (IGBlueprint.Lib.sdist_nonneg _ _) fun h => hne ?_
    have h1 := N1_2.eq_of_sdist_eq_zero h.symm
    rw [N17_2Rev.revRaw_apply, N17_2Rev.revRaw_apply, ← hrun, ← hrun, unitInterval.symm_zero,
      unitInterval.coe_symm_eq] at h1
    have h2 : (1 : ℝ) - (σ : ℝ) = s := by show 1 - (1 - s) = s; ring
    rw [h2] at h1
    exact h1.symm
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hpos
  refine ⟨M₀, fun M hM => ?_⟩
  rw [e1, N17_2Rev.rev_ofRaw, e2, N17_2Rev.rev_eq c]
  refine N6_3.stub_cutR hσ (N6_3.rad_pos M) ?_
  have h2 : N6_3.rad M ≤ N6_3.rad M₀ := N6_3.rad_anti hM
  have h3 : N6_3.rad M₀ < sdist (N17_2Rev.revRaw p 0) (N17_2Rev.revRaw p σ) := hM₀
  linarith

/-- Two curves with a common tail have their reversals in the same terminal germ sets. -/
theorem germ_of_tail {c d : Curve} {s t : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (ht : 0 ≤ t) (ht1 : t < 1)
    (hc : c.run s ≠ c.finish) (hd : d.run t ≠ d.finish) (h : c.part s 1 = d.part t 1)
    {G : Set Curve} (hG : N6_3.Germ N6_3.stubSeq G) : c.rev ∈ G ↔ d.rev ∈ G := by
  obtain ⟨M, hM⟩ := rev_stub_tail hs hs1 hc
  obtain ⟨M', hM'⟩ := rev_stub_tail ht ht1 hd
  refine N6_3.germ_congr hG (max M M') ?_
  rw [← hM _ (le_max_left _ _), ← hM' _ (le_max_right _ _), h]

theorem clock_pos_of_run {F : ℝ → Sph} (hF : ContinuousOn F I) {s : ℝ} (hs : s ∈ I)
    (h : (Curve.ofFun F).run s ≠ (Curve.ofFun F).start) : 0 < Curve.clock (rawOf F) 1 := by
  rcases (clock_nonneg (rawOf F) 1).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    have hz : ∀ t : I, rawOf F t = rawOf F 0 := fun t =>
      (eq_of_clock_eq (rawOf F) t.2.1 (by
        rw [clock_zero]
        exact le_antisymm (clock_nonneg _ _) ((clock_mono _ t.2.2).trans h1.symm.le))).symm
    have hz' : ∀ t ∈ I, F t = F 0 := fun t ht => by
      have := hz ⟨t, ht⟩
      rw [show rawOf F ⟨t, ht⟩ = F t from N1_2.ofFun_spec hF ⟨t, ht⟩,
        show rawOf F 0 = F ((0 : I) : ℝ) from N1_2.ofFun_spec hF 0] at this
      exact this
    have ht := trace_ofFun hF
    have key : ∀ t ∈ I, (Curve.ofFun F).run t = F 0 := fun t htI => by
      have : (Curve.ofFun F).run t ∈ (Curve.ofFun F).trace := ⟨t, htI, rfl⟩
      rw [ht] at this
      obtain ⟨v, hv, he⟩ := this
      rw [← he, hz' v hv]
    exact h ((key s hs).trans (key 0 ⟨le_rfl, zero_le_one⟩).symm)

/-- **The times of a completed trace.** -/
theorem time_of_run {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ)
    (hL : 0 < Curve.clock (rawOf (ctFun η ζ)) 1) {τ : ℝ} (hτ : τ ∈ I)
    (hne : (completedTrace η ζ).run τ ≠ pole) :
    ∃ t₀ : ℝ≥0, (t₀ : ℝ≥0∞) ≤ ζ ∧ (completedTrace η ζ).run τ = pt (η t₀) ∧
      (∀ r ≤ t₀, ∃ τ' ∈ Icc 0 τ, (completedTrace η ζ).run τ' = pt (η r)) ∧
      ∀ r : ℝ≥0, t₀ ≤ r → (r : ℝ≥0∞) ≤ ζ → ∃ τ' ∈ Icc τ 1, (completedTrace η ζ).run τ' = pt (η r) := by
  have hF := continuousOn_ctFun hr
  have hrun : ∀ u : I, (completedTrace η ζ).run (Phi (rawOf (ctFun η ζ)) u) = ctFun η ζ u :=
    fun u => run_Phi hF hL u
  obtain ⟨u, hu⟩ := Phi_surj (rawOf (ctFun η ζ)) hL ⟨τ, hτ⟩
  have hτu : τ = ((Phi (rawOf (ctFun η ζ)) u : I) : ℝ) := by rw [hu]
  have hval : ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤ ζ → (completedTrace η ζ).run
      (Phi (rawOf (ctFun η ζ)) ⟨N1_2.psi r, N1_2.psi_mem r.2⟩) = pt (η r) := fun r hr' => by
    rw [hrun]; exact ctFun_psi_le η hr'
  have hsel : (completedTrace η ζ).run τ = ctFun η ζ u := by rw [hτu, hrun]
  have hleft : ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤ ζ → N1_2.psi r ≤ u →
      ∃ τ' ∈ Icc 0 τ, (completedTrace η ζ).run τ' = pt (η r) := fun r hr' h =>
    ⟨_, ⟨(Phi (rawOf (ctFun η ζ)) ⟨N1_2.psi r, N1_2.psi_mem r.2⟩).2.1, by
      rw [hτu]; exact Phi_mono (rawOf (ctFun η ζ)) (Subtype.coe_le_coe.1 h)⟩, hval r hr'⟩
  have hright : ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤ ζ → (u : ℝ) ≤ N1_2.psi r →
      ∃ τ' ∈ Icc τ 1, (completedTrace η ζ).run τ' = pt (η r) := fun r hr' h =>
    ⟨_, ⟨by rw [hτu]; exact Phi_mono (rawOf (ctFun η ζ)) (Subtype.coe_le_coe.1 h),
      (Phi (rawOf (ctFun η ζ)) ⟨N1_2.psi r, N1_2.psi_mem r.2⟩).2.2⟩, hval r hr'⟩
  by_cases h1 : (u : ℝ) < 1
  · have hq : (0 : ℝ) ≤ (u : ℝ) / (1 - u) := div_nonneg u.2.1 (by linarith)
    set v : ℝ≥0 := ((u : ℝ) / (1 - u)).toNNReal with hv
    have hpsi : N1_2.psi v = u := by
      rw [hv, Real.coe_toNNReal _ hq]; exact N1_2.psi_of_ratio h1
    have hFu : ctFun η ζ u = pt (η (min ζ (v : ℝ≥0∞)).toNNReal) := by
      show (if (u : ℝ) < 1 then _ else _) = _
      rw [ite_eq_left h1]
    rcases le_total ζ (v : ℝ≥0∞) with hζ | hζ
    · have hζt : ζ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hζ
      rw [min_eq_left hζ] at hFu
      refine ⟨ζ.toNNReal, ENNReal.coe_toNNReal_le_self, hsel.trans hFu, fun r hr' => ?_,
        fun r h2 h3 => ?_⟩
      · have h4 : (r : ℝ≥0∞) ≤ ζ := (ENNReal.coe_le_coe.2 hr').trans ENNReal.coe_toNNReal_le_self
        refine hleft r h4 ?_
        rw [← hpsi]
        exact N1_2.psi_le r.2 (NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 (h4.trans hζ)))
      · have h4 : r = ζ.toNNReal := le_antisymm (ENNReal.le_toNNReal_of_coe_le h3 hζt) h2
        exact ⟨τ, ⟨le_rfl, hτ.2⟩, by rw [h4]; exact hsel.trans hFu⟩
    · rw [min_eq_right hζ, ENNReal.toNNReal_coe] at hFu
      refine ⟨v, hζ, hsel.trans hFu, fun r hr' => ?_, fun r h2 h3 => ?_⟩
      · refine hleft r ((ENNReal.coe_le_coe.2 hr').trans hζ) ?_
        rw [← hpsi]
        exact N1_2.psi_le r.2 (NNReal.coe_le_coe.2 hr')
      · refine hright r h3 ?_
        rw [← hpsi]
        exact N1_2.psi_le v.2 (NNReal.coe_le_coe.2 h2)
  · have hu1 : (u : ℝ) = 1 := le_antisymm u.2.2 (not_lt.1 h1)
    have hζt : ζ ≠ ⊤ := fun h => hne (by
      rw [hsel]
      show (if (u : ℝ) < 1 then _ else if ζ = ⊤ then pole else _) = pole
      rw [ite_eq_right h1, ite_eq_left h])
    have hFu : ctFun η ζ u = pt (η ζ.toNNReal) := by
      show (if (u : ℝ) < 1 then _ else if ζ = ⊤ then pole else _) = _
      rw [ite_eq_right h1, ite_eq_right hζt]
    refine ⟨ζ.toNNReal, ENNReal.coe_toNNReal_le_self, hsel.trans hFu, fun r hr' => ?_,
      fun r h2 h3 => ?_⟩
    · refine hleft r ((ENNReal.coe_le_coe.2 hr').trans ENNReal.coe_toNNReal_le_self) ?_
      rw [hu1]
      exact (N1_2.psi_lt_one r.2).le
    · have h4 : r = ζ.toNNReal := le_antisymm (ENNReal.le_toNNReal_of_coe_le h3 hζt) h2
      exact ⟨τ, ⟨le_rfl, hτ.2⟩, by rw [h4]; exact hsel.trans hFu⟩

theorem life_top_of_finish {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ)
    (hL : 0 < Curve.clock (rawOf (ctFun η ζ)) 1) (h : (completedTrace η ζ).finish = pole) :
    ζ = ⊤ := by
  by_contra hζ
  have h1 := run_Phi (continuousOn_ctFun hr) hL 1
  rw [Phi_one _ hL] at h1
  have h2 : (completedTrace η ζ).run 1 = ctFun η ζ 1 := h1
  rw [show (completedTrace η ζ).run 1 = pole from h] at h2
  have h3 : ctFun η ζ 1 = pt (η ζ.toNNReal) := by
    show (if (1 : ℝ) < 1 then _ else if ζ = ⊤ then pole else _) = _
    rw [ite_eq_right (lt_irrefl _), ite_eq_right hζ]
  exact OnePoint.coe_ne_infty _ (h3.symm.trans h2.symm)

/-- The tail of a completed trace from a finite time. -/
theorem part_time {η : ℝ≥0 → ℂ} (hr : Regular η ⊤)
    (hL : 0 < Curve.clock (rawOf (ctFun η ⊤)) 1) (t₀ : ℝ≥0) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (completedTrace η ⊤).run s ≠ (completedTrace η ⊤).finish ∧
      (completedTrace η ⊤).part s 1 =
        Curve.ofFun (fun x => ctFun η ⊤ (N1_2.psi t₀ + (1 - N1_2.psi t₀) * x)) := by
  have hF := continuousOn_ctFun hr
  let U : I := ⟨N1_2.psi t₀, N1_2.psi_mem t₀.2⟩
  have h1 : (completedTrace η ⊤).run (Phi (rawOf (ctFun η ⊤)) U) = pt (η t₀) :=
    (run_Phi hF hL U).trans (ctFun_psi η t₀)
  have h2 : (completedTrace η ⊤).finish = pole := by
    have h := run_Phi hF hL 1
    rw [Phi_one _ hL] at h
    exact h.trans (ctFun_one η)
  have hne : (completedTrace η ⊤).run (Phi (rawOf (ctFun η ⊤)) U) ≠ (completedTrace η ⊤).finish := by
    rw [h1, h2]; exact OnePoint.coe_ne_infty _
  have hlt : ((Phi (rawOf (ctFun η ⊤)) U : I) : ℝ) < 1 :=
    lt_of_le_of_ne (Phi (rawOf (ctFun η ⊤)) U).2.2 fun h => hne (by rw [h]; rfl)
  exact ⟨_, (Phi (rawOf (ctFun η ⊤)) U).2.1, hlt, hne, part_Phi hF hL U hlt⟩

/-- **The common tail after a contact.** -/
theorem tail_of_contact {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} (h₁ : Regular η₁ ζ₁)
    (h₂ : Regular η₂ ζ₂)
    (hag : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ → (t : ℝ≥0∞) ≤ ζ₂ → η₁ s = η₂ t →
      InteractingSLE.AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t)
    (hfin : (completedTrace η₁ ζ₁).finish = pole) {σ τ : ℝ} (hσ : σ ∈ I) (hτ : τ ∈ I)
    (he : (completedTrace η₁ ζ₁).run σ = (completedTrace η₂ ζ₂).run τ)
    (hp : (completedTrace η₁ ζ₁).run σ ≠ pole)
    (hA0 : (completedTrace η₁ ζ₁).run σ ≠ (completedTrace η₁ ζ₁).start)
    (hB0 : (completedTrace η₂ ζ₂).run τ ≠ (completedTrace η₂ ζ₂).start) {S : Set Sph}
    (hS1 : ∀ s ∈ Icc σ 1, (completedTrace η₁ ζ₁).run s ∉ S)
    (hS2 : ∀ s ∈ Icc 0 τ, (completedTrace η₂ ζ₂).run s ∉ S) :
    Disjoint (completedTrace η₂ ζ₂).trace S ∧
      ((completedTrace η₂ ζ₂).finish = pole → ∀ G : Set Curve, N6_3.Germ N6_3.stubSeq G →
        ((completedTrace η₁ ζ₁).rev ∈ G ↔ (completedTrace η₂ ζ₂).rev ∈ G)) := by
  have hL₁ := clock_pos_of_run (continuousOn_ctFun h₁) hσ hA0
  have hL₂ := clock_pos_of_run (continuousOn_ctFun h₂) hτ hB0
  obtain ⟨s₀, hs₀, hs₀e, -, hs₀r⟩ := time_of_run h₁ hL₁ hσ hp
  obtain ⟨t₀, ht₀, ht₀e, ht₀l, -⟩ := time_of_run h₂ hL₂ hτ (he ▸ hp)
  have hst : η₁ s₀ = η₂ t₀ := OnePoint.coe_injective (hs₀e.symm.trans (he.trans ht₀e))
  obtain ⟨a, c, ha₀, haζ, hc₀, hcζ, hac, e, hee⟩ := hag s₀ t₀ hs₀ ht₀ hst
  have hζ₁ := life_top_of_finish h₁ hL₁ hfin
  have hc : c = ζ₂ := by
    rcases hac with h | h
    · have := top_of_iso e (h.trans hζ₁) hc₀
      exact le_antisymm hcζ (this ▸ le_top)
    · exact h
  constructor
  · rw [Set.disjoint_left]
    rintro q ⟨v, hv, rfl⟩ hq
    by_cases hpv : (completedTrace η₂ ζ₂).run v = pole
    · refine hS1 1 ⟨hσ.2, le_rfl⟩ ?_
      rw [show (completedTrace η₁ ζ₁).run 1 = pole from hfin, ← hpv]
      exact hq
    · obtain ⟨r, hr, hre, -, -⟩ := time_of_run h₂ hL₂ hv hpv
      rw [hre] at hq
      rcases le_total r t₀ with h | h
      · obtain ⟨τ', hτ', h'⟩ := ht₀l r h
        exact hS2 τ' hτ' (h' ▸ hq)
      · set s := e.symm ⟨r, h, hc ▸ hr⟩ with hsdef
        have h3 : η₂ r = η₁ s := by
          have := hee s
          rw [hsdef, e.apply_symm_apply] at this
          exact this
        obtain ⟨σ', hσ', h'⟩ := hs₀r s s.2.1 (s.2.2.trans haζ)
        exact hS1 σ' hσ' (h' ▸ h3 ▸ hq)
  · intro hfin₂ G hG
    have hζ₂ := life_top_of_finish h₂ hL₂ hfin₂
    have ha : a = ⊤ := top_of_iso e.symm (hc.trans hζ₂) ha₀
    subst hc
    subst hζ₁
    subst hζ₂
    subst ha
    obtain ⟨s, hs0, hs1, hsne, hsp⟩ := part_time h₁ hL₁ s₀
    obtain ⟨t, ht0, ht1, htne, htp⟩ := part_time h₂ hL₂ t₀
    exact germ_of_tail hs0 hs1 ht0 ht1 hsne htne (hsp.trans ((tails_eq h₁ e hee).trans htp.symm)) hG

end IGBlueprint.Lib.N6_3Fin
