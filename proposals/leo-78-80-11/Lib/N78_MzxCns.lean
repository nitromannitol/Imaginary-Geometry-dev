import IGBlueprint.Lib.N78_MzxFld
import IGBlueprint.Lib.N78_MzxSid

/-!
# Node 78.1, `FactF`: the held line stays on one side of the boundary line before the merge

`X` comes to `L` for the first time at its time `t`, at `L(s)`. `off_dense`: before `s` there is no arc of `L` on `X`. `contact_side`: at a contact before `s` the line `L`
stays on one side of `X`, by the local rule. **`side_const`**: all points of `L` before `s` off `X` are on the same side of `X` as `z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N28_2Fin (IsPath Twin Fol Co neg)
open IGBlueprint.Lib.N79_1FedMrg (Turns linePass)
open IGBlueprint.Lib.N78_Msm (rayPa)

attribute [-instance] IGBlueprint.curveTopology

variable {q : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ} {h : HField} {S : ℝ → ℝ → ℝ} {L : Curve} {κ : ℝ → ℝ} {r s t u : ℝ}

section
variable (F : Fld q w z d h S) (E : Held (rayPa q (N7_1H.stepsOf q w) z h) L κ) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
  (hst : (graphPath q w h).run t = L.run s) (hf : ∀ u ∈ Ico (0:ℝ) t, (graphPath q w h).run u ∉ L.trace)
include F E hs ht hst hf

/-- **Before the first contact there is no common arc.** -/
theorem no_co (hr : r ∈ Ioo (0:ℝ) s) (hu : u ∈ Ioo (0:ℝ) 1) : ¬ Co (vl L) (vl (graphPath q w h)) r u := fun hco => by
  have hr1 : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
  have hon := on_of_co F E hr1 hu hco
  obtain ⟨ψ, p1, p2, p3⟩ := clock_on F E ordConnected_Ico (fun x hx => ⟨hr.1.trans_le hx.1, hx.2⟩) hon
  have m1 : r ∈ Ico r 1 := ⟨le_rfl, hr1.2⟩
  have m2 : s ∈ Ico r 1 := ⟨hr.2.le, hs.2⟩
  have e : ψ s = t := F.go.simple (Ioo_subset_Icc_self (p3 s m2).1) (Ioo_subset_Icc_self ht) ((p3 s m2).2.trans hst.symm)
  exact hf (ψ r) ⟨(p3 r m1).1.1.le, e ▸ p2 m1 m2 hr.2⟩ ((p3 r m1).2 ▸ ⟨r, Ioo_subset_Icc_self hr1, rfl⟩)

theorem off_dense {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ < r₂) (h2 : r₂ ≤ s) : ∃ r ∈ Ioo r₁ r₂, L.run r ∉ (graphPath q w h).trace := by
  by_contra! hcon
  have hA : Ico ((r₁ + r₂) / 2) r₂ ⊆ Ioo r₁ r₂ := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨ψ, p1, p2, p3⟩ := clock_on F E (A := Ico ((r₁ + r₂) / 2) r₂) ordConnected_Ico
    (fun x hx => ⟨h0.trans_lt (hA hx).1, (hA hx).2.trans_le (h2.trans hs.2.le)⟩) fun x hx => hcon x (hA hx)
  have m1 : (r₁ + r₂) / 2 ∈ Ico ((r₁ + r₂) / 2) r₂ := ⟨le_rfl, by linarith⟩
  exact no_co F E hs ht hst hf ⟨by linarith, by linarith⟩ (p3 _ m1).1 (co_of_clock F E (by linarith) p1 p2 fun x hx => (p3 x hx).2)

/-- **At a contact the curve stays on one side of the line.** -/
theorem contact_side (hr : r ∈ Ioo (0:ℝ) s) (hu : u ∈ Icc (0:ℝ) 1) (hur : (graphPath q w h).run u = L.run r) :
    u ∈ Ioo (0:ℝ) 1 ∧ ∃ (e : Side) (f : Flattening), f.straight (linePass (graphPath q w h) S) u ∧ ∀ᶠ v in 𝓝 r, 0 ≤ -e.sign * (f.F (vl L v)).im := by
  have hχ : 0 < chi q := N43_1Fin.chi_pos F.flow
  have hr1 : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
  obtain ⟨him, hpt⟩ := in_half F E hr1
  have hin : (graphPath q w h).run u ∈ half := by rw [hur, hpt]; exact ⟨_, him, rfl⟩
  have hu1 : u ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hu.1 fun h0 => ?_, lt_of_le_of_ne hu.2 fun h1 => ?_⟩
    · rw [← h0, F.turns.start, hpt] at hur
      have h3 : ((0:ℝ) : ℂ) = vl L r := OnePoint.coe_injective hur
      rw [← h3] at him; simp at him
    · rw [h1, F.go.last, hpt] at hur
      exact OnePoint.coe_ne_infty _ hur.symm
  refine ⟨hu1, ?_⟩
  have hI := (E.run r hr1).1
  have hp : (rayPa q (N7_1H.stepsOf q w) z h).pos (κ r) = vl (graphPath q w h) u := by rw [← E.val hr1, ← hur]; rfl
  have hn : ¬ (linePass (graphPath q w h) S).sameIn (rayPa q (N7_1H.stepsOf q w) z h) u (κ r) := fun hsi => by
    obtain ⟨v₁, hv₁, σ, h1, h2⟩ := ((N28_2Fin.sameIn_iff F.pathX F.path hu1 hI).1 hsi).symm
    have hv₁ : -κ r < v₁ := hv₁
    have c1 : ∀ᶠ x in 𝓝[<] r, -κ x ∈ Icc (-κ r) v₁ := by
      have h3 := (E.cont.continuousAt (Ioo_mem_nhds hr1.1 hr1.2)).eventually (lt_mem_nhds (show -v₁ < κ r by linarith))
      filter_upwards [h3.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT hr1.1] with x h4 h5
      exact ⟨by linarith [E.mono ⟨h5.1, h5.2.trans hr1.2⟩ hr1 h5.2], by linarith⟩
    have c2 : ∀ᶠ x in 𝓝[<] r, σ (-κ x) ∈ Ioo (-1:ℝ) 0 := by
      have h3 : Tendsto (fun x => -κ x) (𝓝[<] r) (𝓝[Icc (-κ r) v₁] (-κ r)) :=
        tendsto_nhdsWithin_iff.2 ⟨((E.cont.continuousAt (Ioo_mem_nhds hr1.1 hr1.2)).neg).tendsto.mono_left nhdsWithin_le_nhds, c1⟩
      have h4 := (h2.cont _ ⟨le_rfl, hv₁.le⟩).tendsto.comp h3
      exact h4.eventually (Ioo_mem_nhds (by rw [h1]; linarith [hu1.2]) (by rw [h1]; linarith [hu1.1]))
    have c3 : ∀ᶠ x in 𝓝[<] r, L.run x ∈ (graphPath q w h).trace := by
      filter_upwards [c1, c2, Ioo_mem_nhdsLT hr1.1] with x h3 h4 h5
      have hx1 : x ∈ Ioo (0:ℝ) 1 := ⟨h5.1, h5.2.trans hr1.2⟩
      have h6 : value ((graphPath q w h).run (-σ (-κ x))) = (rayPa q (N7_1H.stepsOf q w) z h).pos (- -κ x) := h2.pos _ h3
      rw [neg_neg, ← E.val hx1] at h6
      refine ⟨-σ (-κ x), ⟨by linarith [h4.2], by linarith [h4.1]⟩, ?_⟩
      rw [← N79_1Cross.pt_value (F.turns.finite (-σ (-κ x)) ⟨by linarith [h4.2], by linarith [h4.1]⟩), h6]
      exact (in_half F E hx1).2.symm
    obtain ⟨c, hc, hc'⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hr1.1).1 c3
    obtain ⟨x, hx, hx'⟩ := off_dense F E hs ht hst hf hc.1 hc.2 hr.2.le
    exact hx' (hc' hx)
  obtain ⟨⟨e, D, hsg⟩, h2, -⟩ := rule_con F hI hu1 hin hp hn
  obtain ⟨⟨h3, -⟩, ⟨j, hj⟩, -, h5, h6⟩ := h2 e D hsg
  have hD : D = j * period q := by rw [hj, E.off]; show (0:ℝ) - 0 + _ = _; ring
  have h7 : 0 ≤ e.sign * D := by rw [hD] at h3 ⊢; exact gap_nonneg hχ e j h3
  have h8 : e.sign * D ≠ 0 := fun h0 => by
    have h9 := (N28_2Fin.sameOut_iff F.pathX F.path hu1 hI).1 (N27_5Fin.sameOut_of_matchedOut (h5.1 h0))
    exact no_co F E hs ht hst hf hr hu1 ((co_ray F E hr1).1.trans h9.symm)
  obtain ⟨⟨-, f, h9, h10⟩, -⟩ := h6.1 (lt_of_le_of_ne h7 h8.symm)
  refine ⟨e, f, h9, ?_⟩
  filter_upwards [(E.cont.continuousAt (Ioo_mem_nhds hr1.1 hr1.2)).eventually h10, Ioo_mem_nhds hr1.1 hr1.2] with v h11 h12
  have h13 : 0 ≤ -e.sign * (f.F ((rayPa q (N7_1H.stepsOf q w) z h).pos (κ v))).im := h11
  rwa [← E.val h12] at h13

/-- **The points of the curve before the merge are on one side of the line.** -/
theorem side_const (hz : z ∈ H) (h0 : L.run 0 = pt z) : ∀ r ∈ Ico (0:ℝ) s, L.run r ∉ (graphPath q w h).trace →
    (onRight (graphPath q w h) (vl L r) ↔ onRight (graphPath q w h) z) := by
  classical
  set X := graphPath q w h with hX
  let P : Bool → ℝ → Prop := fun b r₀ => ∀ᶠ r in 𝓝[Ico 0 s] r₀, L.run r ∉ X.trace → (onRight X (vl L r) ↔ b = true)
  have hfin : ∀ r ∈ Ico (0:ℝ) s, L.run r = pt (vl L r) ∧ vl L r ∈ H := fun r hr => by
    rcases hr.1.eq_or_lt with h1 | h1
    · have : vl L r = z := by rw [← h1]; show value (L.run 0) = z; rw [h0]; rfl
      rw [this, ← h1]; exact ⟨h0, hz⟩
    · have := in_half F E (r := r) ⟨h1, hr.2.trans hs.2⟩
      exact ⟨this.2, this.1⟩
  have hvc : ∀ r ∈ Ico (0:ℝ) s, ContinuousAt (vl L) r := fun r hr =>
    ContinuousAt.comp (g := value) (N4_5.continuousAt_value (by rw [(hfin r hr).1]; exact OnePoint.coe_ne_infty _)) (N17_2Window.continuous_run L).continuousAt
  have hloc : ∀ r₀ ∈ Ico (0:ℝ) s, ∃ b, P b r₀ := fun r₀ hr₀ => by
    by_cases hon : L.run r₀ ∈ X.trace
    · obtain ⟨u, hu, hur⟩ := hon
      have hr0 : 0 < r₀ := lt_of_le_of_ne hr₀.1 fun h1 => F.off (by rw [← h0, h1, ← hur]; exact ⟨u, hu, rfl⟩)
      obtain ⟨hu1, e, f, h1, h2⟩ := contact_side F E hs ht hst hf ⟨hr0, hr₀.2⟩ hu hur
      have h3 := side_near F.turns F.good F.go.last hu1 (by rw [hur, (hfin r₀ hr₀).1]; exact ⟨_, (hfin r₀ hr₀).2, rfl⟩) h1
      rw [hur] at h3
      refine ⟨decide (e = .right), ?_⟩
      have h4 : ∀ᶠ r in 𝓝 r₀, pt (vl L r) ∉ X.trace → (f.F (vl L r)).im ≠ 0 ∧ (onRight X (vl L r) ↔ (f.F (vl L r)).im < 0) := (hvc r₀ hr₀).eventually h3
      filter_upwards [h4.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h5 h6 h7 h8
      obtain ⟨h9, h10⟩ := h5 (by rw [← (hfin r h7).1]; exact h8)
      rw [h10, decide_eq_true_iff]
      rcases lt_or_gt_of_ne h9 with h11 | h11 <;> cases e <;> simp only [Side.sign, reduceCtorEq, iff_true, iff_false, not_lt] at h6 ⊢ <;> linarith
    · refine ⟨decide (onRight X (vl L r₀)), ?_⟩
      have hop : IsOpen (H \ X.finiteTrace) := N27_1Fin.isOpen_H.sdiff ((N9_8.isClosed_trace X).preimage OnePoint.continuous_coe)
      have hm : vl L r₀ ∈ H \ X.finiteTrace := ⟨(hfin r₀ hr₀).2, fun h1 => hon (by rw [(hfin r₀ hr₀).1]; exact h1)⟩
      have h1 := (hvc r₀ hr₀).eventually ((hop.connectedComponentIn (x := vl L r₀)).mem_nhds (mem_connectedComponentIn hm))
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with r h2 _
      rw [decide_eq_true_iff]
      unfold onRight
      rw [connectedComponentIn_eq h2]
  have hu : ∀ {b b' : Bool} {r₀ : ℝ}, r₀ ∈ Ico (0:ℝ) s → P b r₀ → P b' r₀ → b = b' := fun {b b' r₀} hr₀ h1 h2 => by
    have h3 := mem_nhdsWithin.1 (h1.and h2)
    obtain ⟨O, hO, hO1, hO2⟩ := h3
    obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 hO r₀ hO1
    have h5 : r₀ < min s (r₀ + ε) := lt_min hr₀.2 (by linarith)
    obtain ⟨r, hr, hr'⟩ := off_dense F E hs ht hst hf hr₀.1 h5 (min_le_left _ _)
    have h6 : r ∈ ball r₀ ε := by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], hr.2.trans_le (min_le_right _ _)⟩
    have h7 := hO2 ⟨h4 h6, hr₀.1.trans hr.1.le, hr.2.trans_le (min_le_left _ _)⟩
    have h8 := (h7.1 hr').symm.trans (h7.2 hr')
    cases b <;> cases b' <;> simp_all
  choose! B hB using hloc
  have hBc : ContinuousOn B (Ico 0 s) := fun r₀ hr₀ => by
    refine tendsto_nhds_of_eventually_eq ?_
    have h1 := eventually_eventually_nhdsWithin.2 (hB r₀ hr₀)
    filter_upwards [h1, self_mem_nhdsWithin] with r h2 h3 using hu h3 (hB r h3) h2
  have m0 : (0:ℝ) ∈ Ico 0 s := ⟨le_rfl, hs.1⟩
  have hv0 : vl L 0 = z := by show value (L.run 0) = z; rw [h0]; rfl
  have e0 := (hB 0 m0).self_of_nhdsWithin m0 (by rw [h0]; exact F.off)
  rw [hv0] at e0
  intro r hr hr'
  rw [(hB r hr).self_of_nhdsWithin hr hr', e0, isPreconnected_Ico.constant hBc hr m0]

end

end IGBlueprint.Lib.N78_Mzx
