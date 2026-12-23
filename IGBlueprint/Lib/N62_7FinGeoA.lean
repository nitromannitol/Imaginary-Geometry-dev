import IGBlueprint.Lib.N62_7FinGeo

/-!
# Node 62.7: the slit chart is injective off one half-open bank and one corner

`geomStep : GeomStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

theorem geomStep : GeomStep := by
  intro A z x e p S
  refine ⟨S.f_pole, fun v hv => ⟨_, (S.out_real hv).1, by rw [S.f_real]; exact congrArg pt (S.out_real hv).2⟩, fun s s' => ?_⟩
  -- the values at the points of the half-plane, on the open bank, and beyond the corners
  have hpt : ∀ q ∈ closure half, q = pole ∨ ∃ v : ℂ, 0 ≤ v.im ∧ q = pt v := fun q hq => by
    induction q using OnePoint.rec with
    | infty => exact .inl rfl
    | coe v => exact .inr ⟨v, closure_half_im hq, rfl⟩
  have hbk : ∀ v : ℝ, v ∈ Icc (e .left) (e .right) → v ∉ dropped p (e s) (e s') →
      (v = e s ∧ A.hydroChart (realPt v) = realPt x) ∨ (v = e s.opp ∧ A.hydroChart (realPt v) = realPt x) ∨
        v ∈ uIoo p (e s.opp) := by
    intro v hv hd
    by_cases h1 : v = e s
    · exact .inl ⟨h1, (S.corner v).2 (by cases s <;> simp_all)⟩
    by_cases h2 : v = e s.opp
    · exact .inr (.inl ⟨h2, (S.corner v).2 (by cases s <;> simp_all [Side.opp])⟩)
    refine .inr (.inr ?_)
    have h3 : v ∉ uIcc p (e s) := fun h => hd (.inl ⟨h, h1⟩)
    have hm := S.mid
    cases s
    · rw [uIcc_of_ge hm.1.le] at h3
      show v ∈ uIoo p (e .right)
      rw [uIoo_of_lt hm.2]
      have h2' : v ≠ e .right := h2
      refine ⟨?_, lt_of_le_of_ne hv.2 h2'⟩
      by_contra hn; exact h3 ⟨hv.1, not_lt.1 hn⟩
    · rw [uIcc_of_le hm.2.le] at h3
      show v ∈ uIoo p (e .left)
      rw [uIoo_of_gt hm.1]
      have h2' : v ≠ e .left := h2
      refine ⟨lt_of_le_of_ne hv.1 (Ne.symm h2'), ?_⟩
      by_contra hn; exact h3 ⟨not_lt.1 hn, hv.2⟩
  have hin : ∀ v ∈ uIoo p (e s.opp), v ∈ Icc (e .left) (e .right) ∧ v ≠ e .left ∧ v ≠ e .right := by
    intro v hv
    have hm := S.mid
    cases s
    · have hv' : v ∈ uIoo p (e .right) := hv
      rw [uIoo_of_lt hm.2] at hv'
      exact ⟨⟨(hm.1.trans hv'.1).le, hv'.2.le⟩, (hm.1.trans hv'.1).ne', hv'.2.ne⟩
    · have hv' : v ∈ uIoo p (e .left) := hv
      rw [uIoo_of_gt hm.1] at hv'
      exact ⟨⟨hv'.1.le, (hv'.2.trans hm.2).le⟩, hv'.1.ne', (hv'.2.trans hm.2).ne⟩
  -- real points against points of the half-plane
  have hmix : ∀ (v : ℝ) (w : ℂ), w ∈ H → hf A v ≠ hf A w := fun v w hw h =>
    S.real_notMem v (h ▸ S.bij.mapsTo hw)
  have hrr : ∀ v v' : ℝ, v ∉ dropped p (e s) (e s') → v' ∉ dropped p (e s) (e s') → hf A v = hf A v' → v = v' := by
    intro v v' hv hv' h
    have h' : A.hydroChart (realPt v) = A.hydroChart (realPt v') := by rw [S.f_real, S.f_real, h]
    have hd : v ≠ e s' ∧ v' ≠ e s' := ⟨fun h => hv (.inr h), fun h => hv' (.inr h)⟩
    -- a real value beyond the corners is not on the curve
    have hoi : ∀ v v' : ℝ, v ∉ Icc (e .left) (e .right) → v' ∈ Icc (e .left) (e .right) → hf A v ≠ hf A v' := by
      intro v v' g1 g2 g
      have g3 := S.inner_mem g2
      rw [S.f_real, ← g] at g3
      have g4 := S.trace_real (w := hf A v) g3 (by rw [(S.out_real g1).2]; simp)
      exact (S.out_real g1).1 (by rw [g4]; simp)
    by_cases h1 : v ∈ Icc (e .left) (e .right) <;> by_cases h2 : v' ∈ Icc (e .left) (e .right)
    · have two : ∀ v v' : ℝ, v ∈ uIoo p (e s.opp) → A.hydroChart (realPt v') = realPt x →
          A.hydroChart (realPt v) ≠ A.hydroChart (realPt v') := by
        intro v v' g1 g2 g
        obtain ⟨-, g3, g4⟩ := hin v g1
        rcases (S.corner v).1 (g.trans g2) with g5 | g5
        · exact g3 g5
        · exact g4 g5
      rcases hbk v h1 hv with ⟨a1, a2⟩ | ⟨a1, a2⟩ | a1 <;> rcases hbk v' h2 hv' with ⟨b1, b2⟩ | ⟨b1, b2⟩ | b1
      · rw [a1, b1]
      · exfalso
        rw [a1, b1] at hd
        cases s <;> cases s' <;> simp [Side.opp] at hd
      · exact absurd h'.symm (two v' v b1 a2)
      · exfalso
        rw [a1, b1] at hd
        cases s <;> cases s' <;> simp [Side.opp] at hd
      · rw [a1, b1]
      · exact absurd h'.symm (two v' v b1 a2)
      · exact absurd h' (two v v' a1 b2)
      · exact absurd h' (two v v' a1 b2)
      · exact N43_3Fin.realPt_injective (S.inj s.opp ⟨v, a1, rfl⟩ ⟨v', b1, rfl⟩ h')
    · exact absurd h.symm (hoi v' v h2 h1)
    · exact absurd h (hoi v v' h1 h2)
    · exact S.re_inj h1 h2 (by rw [h])
  rintro q ⟨hq, hqd⟩ q' ⟨hq', hqd'⟩ h
  rcases hpt q hq with rfl | ⟨v, hv, rfl⟩ <;> rcases hpt q' hq' with rfl | ⟨v', hv', rfl⟩
  · rfl
  · rw [S.f_pole, S.f_pt hv'] at h; exact absurd h.symm (OnePoint.coe_ne_infty _)
  · rw [S.f_pole, S.f_pt hv] at h; exact absurd h (OnePoint.coe_ne_infty _)
  · rw [S.f_pt hv, S.f_pt hv'] at h
    have h := pt_inj h
    have hre : ∀ v : ℂ, 0 = v.im → v = ((v.re : ℝ) : ℂ) := fun v h => Complex.ext (by simp) (by simp [← h])
    rcases hv.eq_or_lt with h1 | h1 <;> rcases hv'.eq_or_lt with h2 | h2
    · rw [hre v h1, hre v' h2] at h ⊢
      have := hrr v.re v'.re (fun h => hqd ⟨_, h, congrArg pt (hre v h1).symm⟩)
        (fun h => hqd' ⟨_, h, congrArg pt (hre v' h2).symm⟩) h
      rw [this]
    · rw [hre v h1] at h; exact absurd h (hmix _ _ h2)
    · rw [hre v' h2] at h; exact absurd h.symm (hmix _ _ h1)
    · exact congrArg pt (S.bij.injOn h1 h2 h)

end IGBlueprint.Lib.N62_7Fin
