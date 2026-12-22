import IGBlueprint.Lib.N28_2P7Def
import IGBlueprint.Lib.ExtYuLeft
import IGBlueprint.Lib.N27_3K5Facts

/-!
# Node 28.2, piece P7: the two lines of a reference gate do not meet on the real line

`Basic`: the paths behind the two passages of a gate. `ae_basic`: the facts hold almost surely.
`ae_contact`: in the gate `gateOf k 0 e.sign α β` a contact of the first line (its end included) with the second line at
a positive available time is in the upper half-plane. Each line avoids the part of the real line on which the data are
the heights of its own root (IG I, no visit at weight `≥ κ/2 - 2`), and no line visits a change of the data.
`Basic.earlier_one`, `Basic.near`: the closed trace of the first line near a contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P7

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N27_4Fin
open InteractingSLE
open InteractingSLE.Restart (IsPathGood)

/-! ### One regular path -/

theorem closed_late {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (h : N5_2.Regular η ζ) (T : ℝ≥0) :
    IsClosed (η '' {t | T ≤ t ∧ (t : ℝ≥0∞) ≤ ζ}) := by
  have key : ∀ M : ℝ≥0, (M : ℝ≥0∞) ≤ ζ → IsClosed (η '' Icc T M) := fun M hM =>
    (isCompact_Icc.image_of_continuousOn (h.1.mono fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans hM)).isClosed
  rcases eq_or_ne ζ ⊤ with hζ | hζ
  · refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨M, hM⟩ := ((ExtYu.tendsto_norm_atTop_of_pole (h.2 hζ)).eventually_ge_atTop (‖z‖ + 1)).exists_forall_of_atTop
    have h1 : η '' {t | T ≤ t ∧ (t : ℝ≥0∞) ≤ ζ} ⊆ η '' Icc T M ∪ {w | ‖z‖ + 1 ≤ ‖w‖} := by
      rintro _ ⟨t, ht, rfl⟩
      rcases le_total t M with h2 | h2
      · exact Or.inl ⟨t, ⟨ht.1, h2⟩, rfl⟩
      · exact Or.inr (hM t h2)
    have h2 := closure_minimal h1 ((key M (by rw [hζ]; exact le_top)).union
      (isClosed_le continuous_const continuous_norm)) hz
    rcases h2 with ⟨t, ht, he⟩ | h2
    · exact ⟨t, ⟨ht.1, by rw [hζ]; exact le_top⟩, he⟩
    · exact absurd h2 (by simp)
  · have e : {t : ℝ≥0 | T ≤ t ∧ (t : ℝ≥0∞) ≤ ζ} = Icc T ζ.toNNReal := by
      ext t
      exact and_congr_right fun _ => by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hζ]
    rw [e]
    exact key _ (ENNReal.coe_toNNReal hζ).le

/-- The path behind a passage. -/
structure Path (a : Passage) (x : ℝ) (Γ : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (ρ : ℝ → ℝ≥0) : Prop where
  ride : Rides a Γ ζ ρ
  reg : N5_2.Regular Γ ζ
  good : IsPathGood Γ ζ x
  start : Γ 0 = x
  up : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → 0 ≤ (Γ t).im
  fin : ζ ≠ ⊤ → (Γ ζ.toNNReal).im = 0

variable {a : Passage} {x : ℝ} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {ρ : ℝ → ℝ≥0}

theorem Path.earlier (h : Path a x Γ ζ ρ) {S : ℝ} {z : ℂ} (hz : z ∈ a.earlier S) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ∧ Γ t = z := by
  have h1 : a.earlier S ⊆ Γ '' {t | 0 ≤ t ∧ (t : ℝ≥0∞) ≤ ζ} := by
    refine closure_minimal ?_ (closed_late h.reg 0)
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by have := hs.1; rwa [h.ride.I] at this
    exact ⟨ρ s, ⟨zero_le, (h.ride.lt s ⟨hs'.1.le, hs'.2⟩).le⟩, (h.ride.pos s ⟨hs'.1.le, hs'.2⟩).symm⟩
  obtain ⟨t, ht, he⟩ := h1 hz
  exact ⟨t, ht.2, he⟩

/-- A path time over the half-plane is a time of the passage. -/
theorem Path.time (h : Path a x Γ ζ ρ) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ ζ) (hH : Γ t ∈ H) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ρ s = t ∧ a.pos s = Γ t := by
  have hH' : 0 < (Γ t).im := hH
  have h1 : (t : ℝ≥0∞) < ζ := by
    refine lt_of_le_of_ne ht fun e => ?_
    have h2 := h.fin (by rw [← e]; exact ENNReal.coe_ne_top)
    rw [← e, ENNReal.toNNReal_coe] at h2
    exact hH'.ne' h2
  obtain ⟨s, hs, rfl⟩ := h.ride.surj t h1
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, rfl, h.ride.pos s hs⟩
  rintro rfl
  rw [h.ride.zero, h.start] at hH'
  simp at hH'

theorem Path.earlier_one (h : Path a x Γ ζ ρ) {S : ℝ} {z : ℂ} (hz : z ∈ a.earlier S) (hH : z ∈ H) :
    ∃ s ∈ Ioo (0 : ℝ) 1, a.pos s = z := by
  obtain ⟨t, ht, rfl⟩ := h.earlier hz
  obtain ⟨s, hs, -, he⟩ := h.time ht hH
  exact ⟨s, hs, he⟩

theorem Path.mem_earlier (h : Path a x Γ ζ ρ) {s S : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hsS : s ≤ S) :
    a.pos s ∈ a.earlier S :=
  subset_closure ⟨s, ⟨by rw [h.ride.I]; exact hs, hsS⟩, rfl⟩

/-- **Near an interior point the closed trace is a compact piece of the path.** -/
theorem Path.near (h : Path a x Γ ζ ρ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hH : a.pos s ∈ H) {S : ℝ}
    (hS : S ∈ Ioo s 1) (S' : ℝ) :
    ∀ᶠ z in 𝓝 (a.pos s), z ∈ a.earlier S' → ∃ r ∈ Ioo (0 : ℝ) S, a.pos r = z := by
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hS' : S ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le.trans hS.1.le, hS.2⟩
  have h1 : a.pos s ∉ Γ '' {t | ρ S ≤ t ∧ (t : ℝ≥0∞) ≤ ζ} := by
    rintro ⟨t, ht, he⟩
    rw [h.ride.pos s hs'] at he
    have h2 := h.good.1 ht.2 (h.ride.lt s hs').le he
    exact absurd (h.ride.mono hs' hS' hS.1) (not_lt.2 (h2 ▸ ht.1))
  filter_upwards [(closed_late h.reg (ρ S)).isOpen_compl.mem_nhds h1, isOpen_H.mem_nhds hH] with z hz hzH hze
  obtain ⟨t, ht, rfl⟩ := h.earlier hze
  obtain ⟨r, hr, rfl, he⟩ := h.time ht hzH
  refine ⟨r, ⟨hr.1, ?_⟩, he⟩
  by_contra! hn
  exact hz ⟨ρ r, ⟨h.ride.mono.monotoneOn hS' ⟨hr.1.le, hr.2⟩ hn, ht⟩, rfl⟩

/-! ### Almost sure facts -/

/-- The path facts of one line. -/
theorem ae_path {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} [IsProbabilityMeasure b.law]
    (hw : (b.word k x θ).ready) {Γ : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ b.law id Γ ζ) :
    ∀ᵐ h ∂b.law, ∃ ρ, Path (boundaryPassage k θ (b.line k x θ h)) x (Γ h) (ζ h) ρ := by
  filter_upwards [line_facts hk hb hw hF, N5_2.ae_continuousOn hF, N5_2.ae_transient hk.1 hw.1 hF,
    Restart.ae_isPathGood_of_isFlowLine Theorem15.aux25Statement.{0} hk.1 hk.2 hF,
    Restart.RetEnd.ae_flowLine_end_real hF] with h h1 h2 h3 h4 h5
  obtain ⟨⟨ρ, h6⟩, h7, h8⟩ := h1
  exact ⟨ρ, h6, ⟨h2, h3⟩, h4, h7, h8, h5⟩

/-- **No visit to the real points with the heights of the own root.** -/
theorem ae_free {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} [IsProbabilityMeasure b.law]
    {Γ : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞} (hF : IsFlowLine k b.value b.changes x θ b.law id Γ ζ) :
    ∀ᵐ h ∂b.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ h → ∀ u : ℝ, u ∉ b.changes → u ≠ x →
      b.value u = (if u < x then -lam k else lam k) - θ * chi k → Γ h t ≠ u := by
  have hχ : 0 < QuantumZipper.chiC k := Sec4.chiC_pos hk.1 hk.2
  have hp : 0 < π * QuantumZipper.chiC k := mul_pos Real.pi_pos hχ
  filter_upwards [Supp8.GB7aFlowStatement.ae_forall Supp8.gb7aFlowStatement hk.1 hk.2 hb (gff_law hb) hF]
    with h h1 t ht u hu hux hv
  rcases lt_or_gt_of_ne hux with h2 | h2
  · refine (h1 t ht u hu).2 h2 ?_
    rw [hv, ite_eq_left h2, show -lam k - θ * chi k + θ * QuantumZipper.chiC k = -sleLambda k from sub_add_cancel _ _,
      Sec4.le_cumWeightLeft_iff hk.1]
    linarith
  · refine (h1 t ht u hu).1 h2 ?_
    rw [hv, ite_eq_right h2.not_gt, show lam k - θ * chi k + θ * QuantumZipper.chiC k = sleLambda k from
      sub_add_cancel _ _, Sec4.le_cumWeightRight_iff hk.1]
    linarith

/-- **The two lines of a reference gate do not meet on the real line.** -/
theorem ae_contact {k : ℝ} (hk : flowing k) (α β : ℝ) (e : Side)
    {Γ Δ : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞} [IsProbabilityMeasure (gateOf k 0 e.sign α β).steps.law]
    (hF : IsFlowLine k (gateOf k 0 e.sign α β).steps.value (gateOf k 0 e.sign α β).steps.changes 0 α
      (gateOf k 0 e.sign α β).steps.law id Γ ζ)
    (hG : IsFlowLine k (gateOf k 0 e.sign α β).steps.value (gateOf k 0 e.sign α β).steps.changes e.sign β
      (gateOf k 0 e.sign α β).steps.law id Δ ξ) :
    ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law, ∀ t τ : ℝ≥0, (t : ℝ≥0∞) ≤ ζ h → 0 < τ → (τ : ℝ≥0∞) < ξ h →
      Γ h t = Δ h τ → (Δ h τ).im ≠ 0 := by
  have hs : (0 : ℝ) ≠ e.sign := by cases e <;> norm_num [Side.sign]
  obtain ⟨hv, -, -, -⟩ := gateOf_valid (k := k) (α := α) (β := β) hs
  filter_upwards [ae_free hk hv hF, ae_free hk hv hG,
    RLC.jumpVisitStatement k hk.1 hk.2 _ _ hv _ _ _ _ (gff_law hv) _ _ hG,
    Restart.ae_isPathGood_of_isFlowLine Theorem15.aux25Statement.{0} hk.1 hk.2 hG,
    Supp10.ae_apply_zero_of_isFlowLine hG] with h h1 h2 h3 h4 h5 t τ ht h0 hτ he him
  set u := (Δ h τ).re with hu
  have hΔ : Δ h τ = u := Complex.ext rfl (by simpa using him)
  have hy : u ≠ e.sign := by
    intro hc
    have h6 := h4.1 (show ((τ : ℝ≥0) : ℝ≥0∞) ≤ ξ h from hτ.le) (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ ξ h by simp)
      (by rw [hΔ, h5, hc])
    exact h0.ne' h6
  have hn : u ∉ (gateOf k 0 e.sign α β).steps.changes := fun hc => h3 τ h0 hτ u hc hy hΔ
  have hn0 : u ≠ 0 := fun hc => hn (by simp [gateOf, hc])
  have hnm : u ≠ (0 + e.sign) / 2 := fun hc => hn (by simp [gateOf, hc])
  rcases lt_or_ge 0 ((u - (0 + e.sign) / 2) * (e.sign - 0)) with h6 | h6
  · refine h2 τ hτ.le u hn hy ?_ hΔ
    simp only [gateOf, h6, ite_true]
  · refine h1 t ht u hn hn0 ?_ (he.trans hΔ)
    simp only [gateOf, not_lt.2 h6, ite_false]

end IGBlueprint.Lib.N28_2P7
