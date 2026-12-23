import IGBlueprint.Lib.N27_3FinFibr

/-!
# Node 27.3: the exit of a line from a region, as a measurable event

`Esc x f D γ`: the curve `γ` from the real point `x` runs through the open half-plane to a point whose value
under `f` is off the closure of `D`. It is jointly measurable in the chart and the curve (`measurable_esc`) and
for simple curves it means what it says (`esc_of`, `Esc.exit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel

/-- The curve from `x` runs through the half-plane to a point with value off the closure of `D`. -/
def Esc (x : ℝ) (f : ℂ → ℂ) (D : Set ℂ) (γ : Curve) : Prop :=
  ∃ (c c' : ℚ × ℚ × ℚ) (j : ℕ), closure (rb c) ⊆ rb c' ∧ rb c' ⊆ H ∧ Deep f (closure D)ᶜ (rb c') j ∧
    ∀ n : ℕ, ∃ t, γ.rep t ∈ pt '' rb c ∧ ∀ s ≤ t, γ.rep s ∈ pt '' (H ∪ ball (x : ℂ) (1 / ((n : ℝ) + 1)))

theorem measurable_esc {S G : Type} [MeasurableSpace S] [MeasurableSpace G] {Φ : S → ℂ → ℂ}
    (hΦ : ∀ u, Measurable fun s => Φ s u) (x : ℝ) (D : Set ℂ) {L : G → Curve} (hL : Measurable L) :
    MeasurableSet {w : S × G | Esc x (Φ w.1) D (L w.2)} := by
  have e : {w : S × G | Esc x (Φ w.1) D (L w.2)} = ⋃ (c : ℚ × ℚ × ℚ) (c' : ℚ × ℚ × ℚ) (j : ℕ),
      {_w | closure (rb c) ⊆ rb c'} ∩ ({_w | rb c' ⊆ H} ∩ ({w | Deep (Φ w.1) (closure D)ᶜ (rb c') j} ∩
        ⋂ n : ℕ, {w | ∃ t, (L w.2).rep t ∈ pt '' rb c ∧
          ∀ s ≤ t, (L w.2).rep s ∈ pt '' (H ∪ ball (x : ℂ) (1 / ((n : ℝ) + 1)))})) := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, mem_iInter]
    exact Iff.rfl
  rw [e]
  refine MeasurableSet.iUnion fun c => .iUnion fun c' => .iUnion fun j => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((measurable_fst (measurable_deep hΦ _ _ j)).inter (.iInter fun n => ?_)))
  have h1 : IsOpen (pt '' rb c) := OnePoint.isOpenMap_coe _ isOpen_ball
  have h2 : IsOpen (pt '' (H ∪ ball (x : ℂ) (1 / ((n : ℝ) + 1)))) :=
    OnePoint.isOpenMap_coe _ (isOpen_H'.union isOpen_ball)
  exact hL.comp measurable_snd (meas_seen h1 h2)

variable {x : ℝ} {f : ℂ → ℂ} {D : Set ℂ} {γ : Curve}

theorem esc_of (hf : ContinuousOn f H) (hD : D.Nonempty) (h0 : γ.run 0 = pt x) {S : ℝ} (hS : S ∈ Ioo (0 : ℝ) 1)
    (hup : ∀ t ∈ Ioc 0 S, value (γ.run t) ∈ H) (hout : f (value (γ.run S)) ∉ closure D) : Esc x f D γ := by
  have hrun : ∀ t ∈ Ioc 0 S, γ.run t = pt (value (γ.run t)) := fun t ht => by
    have h1 := hup t ht
    revert h1
    generalize γ.run t = p
    intro h1
    induction p using OnePoint.rec with
    | infty => exact absurd (show (0 : ℝ) < (0 : ℂ).im from h1) (lt_irrefl _)
    | coe z => rfl
  have hO : IsOpen (H ∩ f ⁻¹' (closure D)ᶜ) := hf.isOpen_inter_preimage isOpen_H' isClosed_closure.isOpen_compl
  obtain ⟨c', h1, h2⟩ := exists_rb hO ⟨hup S ⟨hS.1, le_rfl⟩, hout⟩
  obtain ⟨c, h3, h4⟩ := exists_rb (O := rb c') isOpen_ball h1
  have hcl : IsCompact (closure (rb c')) := isBounded_ball.isCompact_closure
  obtain ⟨j, hj⟩ := exists_level (hcl.image_of_continuousOn (hf.mono (h2.trans inter_subset_left)))
    (O := (closure D)ᶜ) isClosed_closure.isOpen_compl (by rintro _ ⟨w, hw, rfl⟩; exact (h2 hw).2)
    (by rw [compl_compl]; exact hD.closure)
  refine ⟨c, c', j, h4, subset_closure.trans (h2.trans inter_subset_left),
    fun w hw => (hj _ ⟨_, subset_closure hw, rfl⟩).le, fun n => ⟨⟨S, hS.1.le, hS.2.le⟩, ?_, fun s hs => ?_⟩⟩
  · rw [← N1_2.run_eq_rep]; exact ⟨_, h3, (hrun S ⟨hS.1, le_rfl⟩).symm⟩
  · rw [← N1_2.run_eq_rep]
    rcases eq_or_lt_of_le s.2.1 with h | h
    · rw [← h, h0]; exact ⟨_, Or.inr (mem_ball_self (by positivity)), rfl⟩
    · exact ⟨_, Or.inl (hup s ⟨h, hs⟩), (hrun s ⟨h, hs⟩).symm⟩

theorem Esc.exit (h : Esc x f D γ) (hf : ContinuousOn f H) (h0 : γ.run 0 = pt x) (hi : InjOn γ.run (Ico 0 1)) :
    ∃ S ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Ioc 0 S, value (γ.run t) ∈ H) ∧ f (value (γ.run S)) ∉ closure D := by
  obtain ⟨c, c', j, h1, h2, h3, h4⟩ := h
  have hcl : IsCompact (closure (rb c)) := isBounded_ball.isCompact_closure
  have hZc : IsClosed {t : unitInterval | γ.rep t ∈ pt '' closure (rb c)} :=
    (hcl.image OnePoint.continuous_coe).isClosed.preimage γ.rep.continuous
  obtain ⟨t₀, ht₀, hmin⟩ := hZc.isCompact.exists_isLeast (by
    obtain ⟨t, ht, -⟩ := h4 0; exact ⟨t, image_mono subset_closure ht⟩)
  have hpast : ∀ s ≤ t₀, ∃ w : ℂ, γ.rep s = pt w ∧ (w ∈ H ∨ w = x) := fun s hs => by
    have h5 : ∀ n : ℕ, γ.rep s ∈ pt '' (H ∪ ball (x : ℂ) (1 / ((n : ℝ) + 1))) := fun n => by
      obtain ⟨t, ht, h6⟩ := h4 n
      exact h6 s (hs.trans (hmin (image_mono subset_closure ht)))
    obtain ⟨w, -, hw⟩ := h5 0
    refine ⟨w, hw.symm, or_iff_not_imp_left.2 fun hwH => ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    obtain ⟨w', h6, h7⟩ := h5 n
    have h8 : w' = w := OnePoint.coe_injective (h7.trans hw.symm)
    rw [h8] at h6
    exact h6.elim hwH fun h => (hn.trans (mem_ball.1 h)).false
  obtain ⟨w₀, hw₀, he₀⟩ := ht₀
  have ht₀0 : 0 < (t₀ : ℝ) := by
    refine lt_of_le_of_ne t₀.2.1 fun h => ?_
    have h5 : γ.rep t₀ = pt x := by rw [← N1_2.run_eq_rep, ← h, h0]
    have h6 : w₀ = x := OnePoint.coe_injective (he₀.trans h5)
    have h7 : (0 : ℝ) < w₀.im := h2 (h1 hw₀)
    rw [h6] at h7; simp at h7
  -- a time shortly before
  have hO : IsOpen (pt '' rb c') := OnePoint.isOpenMap_coe _ isOpen_ball
  have hcw : ContinuousWithinAt γ.run (Icc 0 1) t₀ := N5_2Fin.continuousOn_run γ _ t₀.2
  have h5 : ∀ᶠ t in 𝓝[Icc 0 1] (t₀ : ℝ), γ.run t ∈ pt '' rb c' :=
    hcw.eventually (hO.mem_nhds (by rw [N1_2.run_eq_rep]; exact ⟨w₀, h1 hw₀, he₀⟩))
  have h6 : ∀ᶠ t in 𝓝[<] (t₀ : ℝ), γ.run t ∈ pt '' rb c' ∧ t ∈ Ioo (0 : ℝ) t₀ :=
    (h5.filter_mono (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT ht₀0)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right t₀.2.2))))).and (Ioo_mem_nhdsLT ht₀0)
  obtain ⟨S, ⟨w, hw, hwe⟩, hS⟩ := h6.exists
  refine ⟨S, ⟨hS.1, hS.2.trans_le t₀.2.2⟩, fun (t : ℝ) ht => ?_, ?_⟩
  · have ht1 : t < 1 := (ht.2.trans_lt hS.2).trans_le t₀.2.2
    obtain ⟨v, hv, hv'⟩ := hpast ⟨t, ht.1.le, ht1.le⟩ (ht.2.trans hS.2.le)
    have hrv : γ.run t = pt v := by rw [← hv]; exact N1_2.run_eq_rep γ ⟨t, ht.1.le, ht1.le⟩
    rcases hv' with h | h
    · rw [hrv]; exact h
    · exfalso
      have := hi (show t ∈ Ico (0 : ℝ) 1 from ⟨ht.1.le, ht1⟩) (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨le_rfl, one_pos⟩)
        (by rw [hrv, h0, h])
      exact ht.1.ne' this
  · rw [← hwe]
    show f w ∉ _
    exact mem_of_deep (h3.at isOpen_ball (hf.mono h2) hw)

end IGBlueprint.Lib.N27_3Fin
