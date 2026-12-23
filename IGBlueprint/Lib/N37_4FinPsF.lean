import IGBlueprint.Lib.N37_4FinPsD

/-!
# Node 37.4: the times of the second ray in a face

`Two U a q`: the deterministic properties of the pair of rays. `Two.closed_iff`, `Two.last_iff`: the second ray is in a face exactly between
its visits of the opening and of the closing. `Two.off`: it is off the first ray at a dense set of times. `Two.hit_before`: it visits the pinches
in their order. `Two.visit_iff`: the times of the visits of a closed face.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N28_2Fin (low_alive)
open IGBlueprint.Lib.N29_8Geo (il il_mem il_mono lt_il il_lt)

variable {U : Window} {a q : Ray} {T t₁ s₀ s₁ r₀ r₁ s t u σ σ' : ℝ} {e : PlaneRay} {k : ℝ → ℂ} {w w' v : ℝ × ℝ} {d : SlitFace} {p : Seed}

/-- **The deterministic properties of the two rays.** -/
structure Two (U : Window) (a q : Ray) : Prop where
  r : Rays U a
  fine : N28_2Fin.Fine U q
  esc : ∀ K ⊆ points U, IsCompact K → ∃ T ∈ Alive U q, ∀ t ∈ Alive U q, T < t → posAt U q t ∉ K
  duo : ∀ T ∈ Alive U a, ∀ t₁ ∈ Alive U q, ∃ e k, Duo U a q T t₁ e k

namespace Two
variable (H : Two U a q)
include H

theorem later (ht : t ∈ Alive U q) : ∃ t' ∈ Alive U q, t < t' := by
  obtain ⟨n, hn⟩ := H.fine.walks.level ht
  exact ⟨_, N25_6Fin.endTime_alive n, hn⟩

omit H in
theorem live_max (hs : s ∈ Alive U a) (ht : t ∈ Alive U a) : max s t ∈ Alive U a := by rcases max_choice s t with h | h <;> rw [h] <;> assumption

theorem hit_unique (h : Hit U a q w σ) (h' : Hit U a q w σ') : σ = σ' := by
  have hA := N25_6Fin.endTime_alive (V := U) (γ := a) 0
  have key : ∀ {σ σ'}, σ ≤ σ' → Hit U a q w σ → Hit U a q w σ' → σ = σ' := fun {σ σ'} hle h h' => by
    obtain ⟨e, k, D⟩ := H.duo _ hA σ' h'.1
    exact D.line.inj (by rw [← D.pos σ hle, ← D.pos σ' le_rfl, h.2, h'.2])
  rcases le_total σ σ' with hle | hle
  · exact key hle h h'
  · exact (key hle h' h).symm

theorem hit_range (hw : pinchAt U a w) (h : Hit U a q w σ) : posAt U q σ ∈ Ray.rangeAt U 0 a := by
  refine H.r.range_iff.2 (Or.inr ⟨w.1, hw.1, ?_⟩)
  rw [← H.fine.walks.exp_logPath h.1 (H.fine.ne_zero h.1), h.2, H.r.fine.walks.exp_logPath hw.1 (H.r.fine.ne_zero hw.1)]

/-- **The second ray visits the pinches in their order.** -/
theorem hit_before (hw : pinchAt U a w) (hw' : pinchAt U a w') (h : w.1 < w'.1) (h' : Hit U a q w' σ') : ∃ σ < σ', Hit U a q w σ := by
  have hT := live_max (live_max hw.1 hw.2.1) (live_max hw'.1 hw'.2.1)
  set T := max (max w.1 w.2) (max w'.1 w'.2) with hTd
  have l1 : w.1 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : w.2 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : w'.1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨e, k, D⟩ := H.duo T hT σ' h'.1
  obtain ⟨σ, hσ⟩ := D.exists_time (D.contact hw l1 l2)
  have h2 := (D.hit_iff l3 le_rfl).1 h'
  have h3 := (contact_lt_iff D.m.ln.fine.line D.line D.lo (il_I _) (il_I σ) (il_I _) (il_I σ') (by rw [arc_il, arc_il, hσ]) (by rw [arc_il, arc_il, h2])).1
    (il_mono h)
  have h4 := il_mono.lt_iff_lt.1 h3
  exact ⟨σ, h4, (D.hit_iff l1 h4.le).2 hσ⟩

/-- **The second ray is off the first ray at a dense set of times.** -/
theorem off (hst : s < t) (ht : t ∈ Alive U q) : ∃ x ∈ Ioo s t, posAt U q x ∉ Ray.rangeAt U 0 a := by
  have hK : IsCompact (posAt U q '' Icc s t) := isCompact_Icc.image_of_continuousOn fun x hx =>
    (H.fine.walks.continuousAt_pos (low_alive ht hx.2)).continuousWithinAt
  obtain ⟨T, hT, h1⟩ := H.r.esc _ (by rintro _ ⟨x, hx, rfl⟩; exact H.fine.walks.pos_mem (low_alive ht hx.2)) hK
  obtain ⟨T', hT', h2⟩ := H.r.later hT
  obtain ⟨e, k, D⟩ := H.duo T' hT' t ht
  obtain ⟨x, hx, h3⟩ := D.dense s t hst
  have h4 := D.gap_slit h3
  rw [← D.at_time H.fine hx.2.le] at h4
  refine ⟨x, hx, fun h => ?_⟩
  rcases H.r.range_iff.1 h with h5 | ⟨y, hy, h5⟩
  · exact H.fine.ne_zero (low_alive ht hx.2.le) h5
  · rcases le_or_gt y T' with h6 | h6
    · rw [D.m.eta H.r.fine h6] at h5
      exact h4 (Or.inr ⟨y, h5.symm⟩)
    · exact h1 y hy (h2.trans h6) (h5 ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hx))

/-- **The times in a face with a closing.** -/
theorem closed_iff (hd : d.valid p U a) (hv : d.closes = some v) (ht : t ∈ Alive U q) : posAt U q t ∈ points d.C ↔
    posAt U q t ∉ Ray.rangeAt U 0 a ∧ (∀ u, d.opens = some u → ∃ σ < t, Hit U a q u σ) ∧ ∀ σ ≤ t, ¬ Hit U a q v σ := by
  have hpv := (hd.2.2.1 v hv).1
  have hT := live_max hpv.1 hpv.2.1
  obtain ⟨e, k, D⟩ := H.duo _ hT t ht
  obtain ⟨s₀, s₁, r₀, r₁, P, ho, rfl, hC⟩ := H.r.of_valid hd hv D.m (le_max_left _ _) (le_max_right _ _)
  have hat := D.at_time H.fine (le_refl t)
  have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
  have hlow : s₀ ≠ 0 → lt s₀ ≤ max (lt s₁) (lt r₁) := fun h0 =>
    ((lt_strictMono (P.pinch₀ D.m.ln h0).1 hs1 P.cell.slt).le).trans (le_max_left _ _)
  constructor
  · intro h
    rw [hC] at h
    have h1 := h.1
    rw [hat] at h1
    obtain ⟨h2, u, h3, h4⟩ := D.of_reg P h1
    refine ⟨disjoint_left.1 (H.r.reg_off D.m P) h.1, fun u' hu' => ?_, fun σ hσ hh => ?_⟩
    · rw [ho] at hu'
      obtain ⟨h0, rfl⟩ := opn_some hu'
      obtain ⟨u₀, h5, h6⟩ := h2 h0
      exact ⟨u₀, h5, (D.hit_iff (hlow h0) h5.le).2 h6⟩
    · have h5 := (D.hit_iff (w := (lt s₁, lt r₁)) (le_max_left _ _) hσ).1 hh
      exact absurd (D.line.inj (h5.trans h4.symm)) (hσ.trans_lt h3).ne
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨u, hu⟩ := D.exists_time P.pinch₁
    have h4 : t < u := by
      by_contra! hc
      exact h3 u hc ((D.hit_iff (w := (lt s₁, lt r₁)) (le_max_left _ _) hc).2 hu)
    rw [hC]
    refine ⟨?_, H.fine.walks.pos_mem ht⟩
    rw [hat]
    refine D.in_reg P (fun h0 => ?_) h4 hu fun h => h1 (H.r.trace_range D.m (hat ▸ h))
    obtain ⟨σ, h5, h6⟩ := h2 (lt s₀, lt r₀) (by rw [ho]; exact ite_eq_right h0)
    exact ⟨σ, h5, (D.hit_iff (w := (lt s₀, lt r₀)) (hlow h0) h5.le).1 h6⟩

/-- **The times in the last face.** -/
theorem last_iff (hd : d.valid p U a) (hv : d.closes = none) (ht : t ∈ Alive U q) : posAt U q t ∈ points d.C ↔
    posAt U q t ∉ Ray.rangeAt U 0 a ∧ ∀ u, d.opens = some u → ∃ σ < t, Hit U a q u σ := by
  have hC : points d.C = Out U a := hd.2.2.2.2 hv
  obtain ⟨z₀, hz₀⟩ := Rays.face_ne hd
  rw [hC] at hz₀ ⊢
  obtain ⟨T, hT, hp⟩ := H.r.no_late hz₀
  constructor
  · intro hz
    have hoff := H.r.out_off hz
    refine ⟨hoff, fun u hu => ?_⟩
    obtain ⟨e, k, D⟩ := H.duo T hT t ht
    have hat := D.at_time H.fine (le_refl t)
    obtain ⟨-, s₀, t₀, L, ho⟩ := Rays.of_valid_none hd hv D.m hp
    rw [ho] at hu
    obtain ⟨h0, rfl⟩ := opn_some hu
    have hu1 := hd.2.1 _ (by rw [ho]; exact ite_eq_right h0)
    have l := hp _ hu1
    have hs0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨L.s0.1.lt_of_ne' h0, L.s0.2⟩
    have ht0 : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨L.t0.1.lt_of_ne fun h => h0 ((L.zero_iff D.m.ln).2 h.symm), L.t0.2⟩
    have hct := D.contact hu1 l.1 l.2
    obtain ⟨σ, hσ⟩ := D.exists_time hct
    have h1 : σ < t := by
      by_contra! hc
      rcases hc.eq_or_lt with rfl | hc
      · exact hoff (H.hit_range hu1 ((D.hit_iff l.1 le_rfl).2 hσ))
      · have hG := D.early_gap hct l.1 l.2 hσ hc.le fun h => hoff (H.r.trace_range D.m (hat ▸ h))
        obtain ⟨x₀, x₁, y₀, y₁, c, hJ, -⟩ := exists_cell D.m.ln.fine.line D.m.ln.line' D.m.ln.below hG
        obtain ⟨h2, h3⟩ := closed_before c D.m.ln.fine.line D.line D.m.ln.line' D.lo D.hi hct hσ hJ hc
        rw [il_lt hs0] at h2
        rw [il_lt ht0] at h3
        have hx : x₁ ∈ Ioo (0 : ℝ) 1 := ⟨c.s0.trans_lt c.slt, h2.trans_lt hs0.2⟩
        have hy : y₁ ∈ Ioo (0 : ℝ) 1 := ⟨c.t0.trans_lt c.tlt, h3.trans_lt ht0.2⟩
        have P : Pck e T x₀ x₁ y₀ y₁ := ⟨c, hx.2, hy.2, ((lt_le_iff hx hs0).2 h2).trans l.1, ((lt_le_iff hy ht0).2 h3).trans l.2⟩
        exact P.not_ext D.m.ln ⟨k t, hJ, rfl⟩ (hat ▸ H.r.out_iff D.m hz le_rfl)
    exact ⟨σ, h1, (D.hit_iff l.1 h1.le).2 hσ⟩
  · rintro ⟨hoff, hop⟩
    refine ⟨H.fine.walks.pos_mem ht, fun s hs => ?_⟩
    have hs : s ∈ Alive U a := hs
    by_contra hsw
    have hT' := live_max hT hs
    set T' := max T s with hTd
    have hp' : ∀ v, pinchAt U a v → v.1 ≤ T' ∧ v.2 ≤ T' := fun v hv =>
      ⟨(hp v hv).1.trans (le_max_left _ _), (hp v hv).2.trans (le_max_left _ _)⟩
    obtain ⟨e, k, D⟩ := H.duo T' hT' t ht
    have hat := D.at_time H.fine (le_refl t)
    have h1 : posAt U q t ∉ e.exterior T' := fun h => hsw (by
      rw [H.r.clock_ext D.m (le_max_right _ _)]; exact domain_anti e (le_max_right T s) h)
    obtain ⟨x₀, x₁, y₀, y₁, P, hz⟩ := pocket D.m.ln p (fun h => hoff (H.r.trace_range D.m h)) h1
    obtain ⟨-, s₀, t₀, L, ho⟩ := Rays.of_valid_none hd hv D.m hp'
    have hx : x₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
    have hy : y₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩
    have h2 := (L.max x₁ hx y₁ hy P.st P.tt P.cell.closing).1
    have hs0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_le h2, L.s0.2⟩
    obtain ⟨σ, h3, h4⟩ := hop (lt s₀, lt t₀) (by rw [ho]; exact ite_eq_right hs0.1.ne')
    have h5 := (D.hit_iff (w := (lt s₀, lt t₀)) (L.st hs0.1) h3.le).1 h4
    rw [hat] at hz
    exact absurd (visited_before P.cell D.m.ln.fine.line D.line D.m.ln.line' D.lo D.hi h5 (D.lift P hz) (by rw [il_lt hs0]; exact h2)) (not_le.2 h3)

end Two
end IGBlueprint.Lib.N37_4Fin
