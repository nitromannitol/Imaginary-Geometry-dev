import IGBlueprint.Lib.N53_2FinFee

/-!
# Node 53.2: one joint, on every sheet

`Joint`: the first common point of the tail of the upper wall and the tail of the next lower wall, with the two boundary functions which run to it.
`Joint.joins`: the clause `joinsAt`. `Joint.arcR`, `Joint.arcL`: the two arcs of the outer view.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart)
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk lineArc_one)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk dk_vertex)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig sig_lt)

variable {c : ThinCut} {U : Window} {T : Set ℂ} {l h s : ℝ} {f : SphereMap}

/-- The first common point of the two tails, in the parameters of the lines. -/
structure Joint (c : ThinCut) (l h σ₁ τ₁ : ℝ) : Prop where
  s1 : σ₁ ∈ Icc (Real.sigmoid h) 1
  t1 : τ₁ ∈ Icc (Real.sigmoid l) 1
  eq : lineArc (up c) σ₁ = lineArc (deck 1 ∘ lo c) τ₁
  min : ∀ σ ∈ Icc (Real.sigmoid h) 1, ∀ τ ∈ Icc (Real.sigmoid l) 1, lineArc (up c) σ = lineArc (deck 1 ∘ lo c) τ → σ₁ ≤ σ ∧ τ₁ ≤ τ

theorem Cell.joint (C : Cell c U T l h) : ∃ σ₁ τ₁, Joint c l h σ₁ τ₁ := by
  obtain ⟨σ₁, h1, τ₁, h2, h3, h4⟩ := exists_first C.raw.hP (N29_2.properLine_deck C.raw.hA 1) C.raw.PB (sig_mem h) (sig_mem l)
  exact ⟨σ₁, τ₁, h1, h2, h3, h4⟩

variable {σ₁ τ₁ : ℝ}

theorem dk_dk (j k : ℤ) (z : ℂ) : dk j (dk k (pt (pk z))) = dk (j + k) (pt (pk z)) := by rw [dk_pk, dk_pk, dk_pk, N29_5Fin.deck_add, add_comm]

/-- The arc of the next lower wall on the sheet `j`. -/
theorem lo_dk (c : ThinCut) (j : ℤ) (t : ℝ) : pt (lineArc (sh (wl c .left) (j + 1)).pos t) = dk j (pt (lineArc (deck 1 ∘ lo c) t)) := by
  refine N36_2Fin.arc_deck (f := deck 1 ∘ lo c) (g := (sh (wl c .left) (j + 1)).pos) ?_ t
  funext u
  show deck (j + 1) (lo c u) = deck j (deck 1 (lo c u))
  rw [N29_5Fin.deck_add]

theorem up_dk (c : ThinCut) (j : ℤ) (t : ℝ) : pt (lineArc (sh (wl c .right) j).pos t) = dk j (pt (lineArc (up c) t)) := arc_dk (wl c .right) j t

namespace Joint

theorem pR (j : ℤ) (σ₁ : ℝ) : dk j (pt (lineArc (up c) σ₁)) = pt (lineArc (sh (wl c .right) j).pos σ₁) := (up_dk c j σ₁).symm

theorem pL (J : Joint c l h σ₁ τ₁) (j : ℤ) : dk j (pt (lineArc (up c) σ₁)) = pt (lineArc (sh (wl c .left) (j + 1)).pos τ₁) := by rw [J.eq, lo_dk]

theorem s01 (J : Joint c l h σ₁ τ₁) : σ₁ ∈ Icc (0 : ℝ) 1 := ⟨(sig_mem h).1.le.trans J.s1.1, J.s1.2⟩
theorem t01 (J : Joint c l h σ₁ τ₁) : τ₁ ∈ Icc (0 : ℝ) 1 := ⟨(sig_mem l).1.le.trans J.t1.1, J.t1.2⟩

variable (J : Joint c l h σ₁ τ₁) (C : Cell c U T l h) (W : Contacts c.p c.d)
include J C

include W in
theorem top_iff : σ₁ = 1 ↔ 2 * lam c.p.q ≤ c.p.r := by
  have hPl := C.raw.hP
  have hBl : ProperLine (deck 1 ∘ lo c) := N29_2.properLine_deck C.raw.hA 1
  constructor
  · intro h1
    by_contra hn
    obtain ⟨a, ha, b, hb, hab⟩ := W.far (not_le.1 hn) (max l h)
    have h2 : lineArc (up c) (Real.sigmoid a) = lineArc (deck 1 ∘ lo c) (Real.sigmoid b) := by
      rw [arc_sig', arc_sig']; exact congrArg pk hab
    have h3 := (J.min _ ⟨Real.sigmoid_monotone ((le_max_right _ _).trans ha), (sig_mem a).2.le⟩ _
      ⟨Real.sigmoid_monotone ((le_max_left _ _).trans hb), (sig_mem b).2.le⟩ h2).1
    exact absurd (h1 ▸ h3) (not_le.2 (sig_mem a).2)
  · intro h1
    by_contra hn
    have h2 : σ₁ ∈ Ioo (0 : ℝ) 1 := ⟨(sig_mem h).1.trans_le J.s1.1, lt_of_le_of_ne J.s1.2 hn⟩
    have h3 : τ₁ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨(sig_mem l).1.trans_le J.t1.1, lt_of_le_of_ne J.t1.2 fun h4 => ?_⟩
      have h5 := J.eq
      rw [h4, lineArc_one, ← lineArc_one (f := up c)] at h5
      exact hn (N29_5Fin.lineArc_injOn hPl (J.s01) ⟨zero_le_one, le_rfl⟩ h5)
    have h4 := J.eq
    rw [N29_5Fin.lineArc_mid h2, N29_5Fin.lineArc_mid h3] at h4
    exact W.none h1 _ _ (N29_5Fin.pk_injective h4)

include W in
/-- At equality of the two lines the first common point is a foot. -/
theorem corner (hr : c.p.r = period c.p.q / 2) : σ₁ = Real.sigmoid h ∨ τ₁ = Real.sigmoid l := by
  have hB := sh_line C.raw.hA 1
  have hP := sh_line C.raw.hP 0
  have e1 := W.same hr 0
  rw [line_deck C.raw.hP 0, zero_add, line_deck C.raw.hA 1] at e1
  obtain ⟨φ, hφ⟩ := N29_5Fin.packed_par hP
  obtain ⟨ψ, hψ⟩ := N29_5Fin.packed_par hB
  have eP : ∀ t, lineArc (sh (wallLines c.p c.d).2 0).pos t = lineArc (up c) t := fun t => by
    congr 1; funext u; exact deck_zero' _
  have hμ := Ioo_subset_Icc_self (sig_mem h)
  have hν := Ioo_subset_Icc_self (sig_mem l)
  obtain ⟨τ, hτ, hτ'⟩ := hψ.surj _ (hφ.mem _ hμ)
  have h2 : lineArc (up c) (Real.sigmoid h) = lineArc (deck 1 ∘ lo c) τ := by
    refine OnePoint.coe_injective ?_
    rw [← eP]
    refine (hφ.run _ hμ).symm.trans (Eq.trans ?_ (hψ.run _ hτ))
    rw [e1, hτ']
  by_cases hc : Real.sigmoid l ≤ τ
  · left
    exact le_antisymm (J.min _ ⟨le_rfl, hμ.2⟩ _ ⟨hc, hτ.2⟩ h2).1 J.s1.1
  · right
    obtain ⟨σ, hσ, hσ'⟩ := hφ.surj _ (hψ.mem _ hν)
    have h3 : lineArc (up c) σ = lineArc (deck 1 ∘ lo c) (Real.sigmoid l) := by
      refine OnePoint.coe_injective ?_
      rw [← eP]
      refine (hφ.run _ hσ).symm.trans (Eq.trans ?_ (hψ.run _ hν))
      rw [e1, hσ']
    have h4 : Real.sigmoid h < σ := by
      rw [← hφ.mono.lt_iff_lt hμ hσ, hσ', ← hτ']
      exact hψ.mono hτ hν (not_le.1 hc)
    exact le_antisymm (J.min _ ⟨h4.le, hσ.2⟩ _ ⟨le_rfl, hν.2⟩ h3).2 J.t1.1

include W in
/-- **The clause `joinsAt`.** -/
theorem joins (j : ℤ) : c.joinsAt j (dk j (pt (lineArc (up c) σ₁))) := by
  have hR := (C.side j .right).1
  have hL := (C.side (j + 1) .left).1
  have hμ : Real.sigmoid h ∈ Ico (0 : ℝ) 1 := ⟨(sig_mem h).1.le, (sig_mem h).2⟩
  have hν : Real.sigmoid l ∈ Ico (0 : ℝ) 1 := ⟨(sig_mem l).1.le, (sig_mem l).2⟩
  have eA : c.tail j .right = ((wl c .right).packedLine.map (packedDeck j)).between (pt (lineArc (sh (wl c .right) j).pos (Real.sigmoid h))) (pt 1) := by
    unfold ThinCut.tail; rw [hR]; rfl
  have eB : c.tail (j + 1) .left =
      ((wl c .left).packedLine.map (packedDeck (j + 1))).between (pt (lineArc (sh (wl c .left) (j + 1)).pos (Real.sigmoid l))) (pt 1) := by
    unfold ThinCut.tail; rw [hL]; rfl
  have tA := tail_trace (C.line .right) j hμ
  have tB := tail_trace (C.line .left) (j + 1) hν
  have hl1 : dk j (pt (lineArc (up c) 1)) = pt 1 := by rw [lineArc_one]; exact (dk_vertex j).2
  show _ ∈ (c.tail j .right).trace ∩ (c.tail (j + 1) .left).trace ∧ _ ∧ _ ∧ ∀ x ∈ (c.tail j .right).trace ∩ (c.tail (j + 1) .left).trace, _
  rw [eA, eB]
  refine ⟨⟨?_, ?_⟩, ?_, fun hr => ⟨W.same hr j, ?_⟩, ?_⟩
  · rw [tA, pR j σ₁]; exact ⟨σ₁, J.s1, rfl⟩
  · rw [tB, J.pL j]; exact ⟨τ₁, J.t1, rfl⟩
  · rw [← J.top_iff C W]
    constructor
    · intro h1
      exact arc_inj C.raw.hP (J.s01) ⟨zero_le_one, le_rfl⟩ ((dk j).injective (h1.trans hl1.symm))
    · intro h1; rw [h1]; exact hl1
  · rw [tail_start (C.line .right) j hμ, tail_start (C.line .left) (j + 1) hν]
    rcases J.corner C W hr with h1 | h1
    · left; rw [pR j σ₁, h1]
    · right; rw [J.pL j, h1]
  · rw [tA, tB]
    rintro x ⟨⟨q, hq, rfl⟩, ⟨q', hq', e⟩⟩
    have e' : lineArc (up c) q = lineArc (deck 1 ∘ lo c) q' := by
      refine OnePoint.coe_injective ((dk j).injective ?_)
      have h1 := up_dk c j q
      have h2 := lo_dk c j q'
      exact h1.symm.trans (e.symm.trans h2)
    have hm := J.min q hq q' hq' e'
    refine ⟨?_, ?_⟩
    · rw [pR j σ₁]; exact prec_tail (C.line .right) j hμ J.s1 hq hm.1
    · rw [J.pL j, ← show pt (lineArc (sh (wl c .left) (j + 1)).pos q') = _ from e]
      exact prec_tail (C.line .left) (j + 1) hν J.t1 hq' hm.2

end Joint

end IGBlueprint.Lib.N53_2Fin
