import IGBlueprint.Lib.N64_4FinLst
import IGBlueprint.Lib.N49_2FinLwS

/-!
# Node 64.4: the places of the contacts for the root fields (`spotStep`, `nullStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {s e : Side}

/-- A whole lap is a point over the opening. -/
theorem once_lap {u : ℂ} (hu : u ∈ H) {Z : Curve} (hA : Arm Z) (h : ∀ t ∈ Ioo (0:ℝ) 1, coverOut u (Z.run t) ≠ pole) {v : ℝ} (hv : v ≠ 0)
    (hZ : realPt v ∈ Z.trace) (n : ℤ) : coverLap v ≠ n := by
  intro hn
  obtain ⟨t, ht, e⟩ := hZ
  have hvp : realPt v ≠ pt 0 := fun h => hv (real_inj (h.trans (by unfold realPt; rw [Complex.ofReal_zero])))
  refine h t ⟨hA.pos ht e hv, hA.lt_one ht e⟩ ?_
  rw [e]
  refine N59_2Fin.coverOut_of_eq hu hvp ?_
  have hc : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv
  have e1 : N59_2Fin.wc (realPt v) = ((fullTurn * n : ℝ) : ℂ) := by
    show value (exchange (pt (v:ℂ))) = _
    rw [N59_2Fin.exchange_of_ne hc, ← hn]
    show -(v:ℂ)⁻¹ = _
    unfold coverLap
    have h2 : (fullTurn:ℝ) ≠ 0 := Real.two_pi_pos.ne'
    push_cast
    have h3 : ((fullTurn:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
    field_simp
  unfold N59_2Fin.ex
  rw [e1, Complex.exp_eq_one_iff]
  exact ⟨n, by unfold fullTurn; push_cast; ring⟩

/-- **The places**, from what is known about the arrival and the last chord. -/
theorem spots_of {g : HField} {N : Set ℝ} (h : Known K s e (arr K s e g) (bnk K s e g)) (hL : Last K s e N (arr K s e g) (bnk K s e g)) :
    Spots K s e (bnk K s e g) := by
  have e0 : -(arr K s e g).z⁻¹ = Complex.I := by show -(-Complex.I⁻¹)⁻¹ = _; rw [seedI, seedI]
  have P := liftStep K s e _ _ h
  have hone := h.once
  rw [e0] at hone
  have hσ : ∀ v : ℝ, s.opp.sign*v = -(s.sign*v) := fun v => by rw [opp_sign]; ring
  refine ⟨h.arm, fun v hv hvZ n => once_lap I_mem h.arm hone hv hvZ n, hL.opp, fun he v hv hvZ => ?_, fun he => ?_, fun h6 he v hv hvZ => ?_, fun h6 he v hv hvZ => ?_⟩
  · rcases opp_cases (arr K s e g).chosen s with hc | hc
    · have := P.near (h.same hc).2 v (by rw [hc]; exact hv) hvZ
      rwa [hc] at this
    · obtain ⟨⟨h1, h2⟩, -⟩ := P.far v (by rw [hc, hσ]; linarith) hvZ
      rw [hc, hσ] at h1 h2
      exact ⟨by linarith, by linarith⟩
  · rcases opp_cases (arr K s e g).chosen s with hc | hc
    · obtain ⟨v, h1, h2, -⟩ := P.tip (h.same hc).2
      rw [hc] at h1
      exact ⟨v, h1, h2⟩
    · exact (hL.own he hc).1
  · exact hL.high h6 he v (by rw [hσ]; linarith) hvZ
  · have hc : (arr K s e g).chosen = s.opp := (opp_cases _ s).resolve_left fun hc => by
      have := (h.same hc).1
      rw [he] at this
      cases s <;> cases this
    obtain ⟨h1, h2⟩ := P.near (h.high h6).1 v (by rw [hc, hσ]; linarith) hvZ
    rw [hc, hσ] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-- **The foot avoids a null set.** -/
theorem foot_off {g : HField} {N : Set ℝ} (h : Known K s s (arr K s s g) (bnk K s s g)) (hL : Last K s s N (arr K s s g) (bnk K s s g)) :
    ∃ x : ℝ, x ∉ N ∧ coverOut Complex.I (footOf s (bnk K s s g)) = realPt x := by
  have e0 : -(arr K s s g).z⁻¹ = Complex.I := by show -(-Complex.I⁻¹)⁻¹ = _; rw [seedI, seedI]
  rcases opp_cases (arr K s s g).chosen s with hc | hc
  · have P := liftStep K s s _ _ h
    have h0 := (h.same hc).2
    obtain ⟨v, h1, h2, h3, h4⟩ := P.tip h0
    have h5 := P.near h0 v h1 h2
    rw [hc] at h1 h4 h5
    rw [e0] at h3
    exact ⟨_, hL.tip, by rw [foot_eq h.arm h1 h2 h5 h4]; exact h3⟩
  · obtain ⟨-, x, hx, hx'⟩ := hL.own rfl hc
    exact ⟨x, hx, hx'.symm⟩

/-- From the word field to the root field. -/
theorem to_root (hK : narrow K) (s : Side) {p : BankPair → Prop} (h : ∀ᵐ g ∂JR K s, p (geometricBanks K (s.rootWord K) Complex.I g)) :
    ∀ᵐ h ∂s.rootLaw K, p (rootBanks K s Complex.I h) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hL : HasLawOn (s.rootLaw K) (rootSigned K 0) ((s.rootWord K).field K) := N49_2Fin.law_root hK0 0
  unfold JR at h
  rw [← hL.2] at h
  filter_upwards [ae_of_ae_map hL.1 h] with h a
  show p (geometricBanks K (s.rootWord K) (-Complex.I⁻¹) (rootSigned K 0 h))
  rw [seedI]; exact a

theorem spotStep (h35 : Open35_3) (h57 : RootLift) (h63 : N63_7Fin.Goal) : SpotStep := by
  intro K s hK
  refine to_root hK s (p := fun Z => ∀ e, Spots K s e (Z e)) ?_
  rw [ae_all_iff]; intro e
  filter_upwards [known_ae h35 h57 h63 hK s e, lastStep h35 h57 h63 K s e hK ∅ MeasurableSet.empty (by simp)] with g h1 h2 using spots_of h1 h2

theorem nullStep (h35 : Open35_3) (h57 : RootLift) (h63 : N63_7Fin.Goal) : NullStep := by
  intro K s hK N hN
  refine to_root hK s (p := fun Z => ∃ x : ℝ, x ∉ N ∧ coverOut Complex.I (footOf s (Z s)) = realPt x) ?_
  filter_upwards [known_ae h35 h57 h63 hK s s, lastStep h35 h57 h63 K s s hK (toMeasurable volume N) (measurableSet_toMeasurable _ _)
    (by rw [measure_toMeasurable]; exact hN)] with g h1 h2
  obtain ⟨x, hx, hx'⟩ := foot_off h1 h2
  exact ⟨x, fun h => hx (subset_toMeasurable _ _ h), hx'⟩

end IGBlueprint.Lib.N64_4Fin
