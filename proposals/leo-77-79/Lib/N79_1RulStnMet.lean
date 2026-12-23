import IGBlueprint.Lib.N79_1RulStnRay
import IGBlueprint.Lib.N79_1RulMetAsm

/-!
# Node 79.1: contacts in the open strip, from the local calibration

`meet_run`: lift `0` of a line and lift `j` of a line, each landing or stopped, also the same line, obey the local rule of 27.5 at every contact in the open strip,
with the absolute readings. `meetStep_of_near`, `copyMeetStep_of_near` are its cases for graph lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulStn

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N79_1RulMet

variable {p : PairParameters} {I : AnnularCut} {c z c' z' : ℂ} {δ η ε δ' η' ε' : ℝ}

/-- **Two fixed discs**. -/
theorem meet_discs_run (hC : CalRun) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked)
    (hs : I.separated) (s s' : Bool) (j : ℤ) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip)
    (hz' : z' ∈ ball c' δ') (h1' : δ' < η') (h2' : η' < ε') (h3' : 2 * ε' < π) (hU' : ball c' ε' ⊆ I.openStrip) :
    ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve, Run p I h s A → Run p I h s' B → ∀ a b a' b' : ℝ, 0 < a → a < b → b < 1 → 0 < a' → a' < b' →
      b' < 1 → (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h) →
      (B.part a' b').subarc (I.localRay p s' (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h) →
      ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a' b', (full p s 0 A).pos u = (full p s' j B).pos v → Contact p.q (full p s 0 A) (full p s' j B) u v := by
  have hq : flowing p.q := hp.1
  have hball : ∀ w, w ∈ ball c' ε' ↔ deck j w ∈ ball (deck j c') ε' := fun w => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]; congr! 2; unfold deck; ring
  by_cases hov : (ball c ε ∩ ball (deck j c') ε').Nonempty
  · obtain ⟨F, hF⟩ := (IGBlueprint.n28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.2.1
    have hd : ball (deck j c') ε' ⊆ I.openStrip := fun w hw => by
      have h1 : deck j (deck (-j) w) = w := by rw [deck_deck, neg_add_cancel, deck_zero]
      rw [← h1] at hw ⊢
      exact (deck_strip j).2 (hU' ((hball _).2 hw))
    obtain ⟨ρ, G, hρ, b, b'⟩ := exists_beside hp hI ((pos_of_mem_ball hz).trans h1) h2 h3 hU ((pos_of_mem_ball hz').trans h1') h2' h3' hd hov
    have hs1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
    have hs2 : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
    have : Nonempty PlaneField := ⟨0⟩
    have : Nonempty (Fld I.window) := ⟨0⟩
    rw [← b.law.2]
    refine N79_1Angle.ae_map_of_ae measurable_fst ?_
    have hσ : (sd p.q).σ ≠ 0 := (show 0 < (sd p.q).σ from chi_pos' hq).ne'
    set φ : ℝ := AnnularCut.pathAngle p s' + j * p.r / (sd p.q).σ with hφ
    have hφ' : φ * (sd p.q).σ = AnnularCut.pathAngle p s' * (sd p.q).σ + j * p.r := by rw [hφ]; field_simp
    have hang : ∀ s : Bool, AnnularCut.pathAngle p s * (sd p.q).σ = if s then p.d else 0 := fun s => by
      have hσ' : chi p.q ≠ 0 := hσ
      unfold AnnularCut.pathAngle
      show _ * chi p.q = _
      split_ifs
      · field_simp
      · ring
    filter_upwards [run_ride (s := s) hC hp hL hI hs hz h1 h2 h3 hU hF b, run_ride_copy (s := s') hC hp hL hI hs hz' h1' h2' h3' hU' hF j b' hφ',
      ae_good_of_ac hq hF (AnnularCut.pathAngle p s) φ z (deck j z') b.meas b.ac]
      with ω r1 r2 g A B hA hB a b a' b' ha hab hb ha' hab' hb' hsub hsub' u hu v hv e
    obtain ⟨m, hm⟩ := g.has₁
    obtain ⟨n, hn⟩ := g.has₂
    obtain ⟨f, r⟩ := r1 A hA a b ha hab hb hsub m hm
    obtain ⟨f', r'⟩ := r2 B hB a' b' ha' hab' hb' hsub' n hn
    have e' : ln F (AnnularCut.pathAngle p s) z (G ω) (f u) = ln F φ (deck j z') (G ω) (f' v) := by
      rw [← lay_pos g.nice₁ m, ← lay_pos g.nice₂ n, r.pos u hu, r'.pos v hv, e]
    refine contact_of_near (line_tame ((hA.facts hI.2.2.2.1).2.2.choose_spec.line s 0)) (line_tame ((hB.facts hI.2.2.2.1).2.2.choose_spec.line s' j)) (g.tame₁ m hm)
      (g.tame₂ n hn) r r' hu hv ?_ (g.rule m n hm hn _ _ e') (by rw [lay_pos g.nice₁ m, lay_pos g.nice₂ n]; exact g.norev _ _ e')
    show (-(if s' then p.d else 0) - (j : ℝ) * p.r) - (-(if s then p.d else 0) - ((0 : ℤ) : ℝ) * p.r) =
      (-φ * (sd p.q).σ - ((0 : ℤ) : ℝ) * (sd p.q).r) - (-AnnularCut.pathAngle p s * (sd p.q).σ - ((0 : ℤ) : ℝ) * (sd p.q).r)
    rw [neg_mul, neg_mul, hφ', hang, hang]; push_cast; ring
  · filter_upwards [run_near hp hI s hz h1 h2 h3 hU, run_near hp hI s' hz' h1' h2' h3' hU'] with h n1 n2 A B hA hB a b a' b' ha hab hb ha' hab' hb'
      hsub hsub' u hu v hv e
    refine absurd ⟨N79_1Cross.ext A u, n1 A hA a b ha hab hb hsub u hu, ?_⟩ hov
    have h4 : deck 0 (N79_1Cross.ext A u) = deck j (N79_1Cross.ext B v) := e
    rw [deck_zero] at h4
    rw [h4]
    exact (hball _).1 (n2 B hB a' b' ha' hab' hb' hsub' v hv)

/-- **The local rule at every contact of two lifts of lines which land or stop in the open strip.** -/
theorem meet_run (hC : CalRun) (j : ℤ) (s s' : Bool) : InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve,
    Run p I h s A → Run p I h s' B → ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1,
      (full p s 0 A).pos u = (full p s' j B).pos v → ((full p s 0 A).pos u).re ∈ Ioo 0 I.modulus →
        Contact p.q (full p s 0 A) (full p s' j B) u v := by
  intro p hp hL I hI hs
  have key : ∀ᵐ h ∂I.gaussian p, ∀ (x y x' y' : ℚ × ℚ) (δ η ε δ' η' ε' : ℚ), ctr y ∈ ball (ctr x) (δ:ℝ) → (δ:ℝ) < η → (η:ℝ) < ε → 2 * (ε:ℝ) < π →
      ball (ctr x) (ε:ℝ) ⊆ I.openStrip → ctr y' ∈ ball (ctr x') (δ':ℝ) → (δ':ℝ) < η' → (η':ℝ) < ε' → 2 * (ε':ℝ) < π →
      ball (ctr x') (ε':ℝ) ⊆ I.openStrip → ∀ A B : Curve, Run p I h s A → Run p I h s' B → ∀ a b a' b' : ℝ, 0 < a → a < b → b < 1 →
      0 < a' → a' < b' → b' < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball (ctr x) δ)) (win (ball (ctr x) η)) (win (ball (ctr x) ε)) (ctr y) h) →
      (B.part a' b').subarc (I.localRay p s' (win (ball (ctr x') δ')) (win (ball (ctr x') η')) (win (ball (ctr x') ε')) (ctr y') h) →
      ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a' b', (full p s 0 A).pos u = (full p s' j B).pos v → Contact p.q (full p s 0 A) (full p s' j B) u v := by
    simp only [ae_all_iff]
    intro x y x' y' δ η ε δ' η' ε' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have := meet_discs_run hC hp hL hI hs s s' j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simpa only [ae_all_iff] using this
  filter_upwards [key] with h hk A B hA hB u hu v hv e hre
  obtain ⟨-, FA, MA, GA⟩ := hA.facts hI.2.2.2.1
  obtain ⟨-, FB, MB, GB⟩ := hB.facts hI.2.2.2.1
  have hsp : ∀ (c : ℂ) (r : ℝ), onSphere (win (ball c r)) ⊆ I.strip → ball c r ⊆ I.openStrip := fun c r h w hw => by
    obtain ⟨w', hw', e⟩ := h ⟨w, by rw [N79_1.points_disc]; exact hw, rfl⟩
    rwa [← OnePoint.coe_injective e]
  have strip : ∀ {M : ℝ} {W : ℂ} {C : Curve}, Graph M C W → ∀ t ∈ Ioo (0:ℝ) 1, (N79_1Cross.ext C t).re ∈ Ioo 0 I.modulus → C.run t ∈ I.strip :=
    fun g t ht h => by
      rw [← g.pt_ext ⟨ht.1.le, ht.2.le⟩]; exact ⟨_, h, rfl⟩
  have hr : ∀ (i : ℤ) w, (deck i w).re = w.re := fun i w => by rw [deck_eq]; simp
  have e1 : (N79_1Cross.ext A u).re ∈ Ioo 0 I.modulus := by
    have : (deck 0 (N79_1Cross.ext A u)).re ∈ Ioo 0 I.modulus := hre
    rwa [hr] at this
  have e2 : (N79_1Cross.ext B v).re ∈ Ioo 0 I.modulus := by
    rw [e] at hre
    have : (deck j (N79_1Cross.ext B v)).re ∈ Ioo 0 I.modulus := hre
    rwa [hr] at this
  obtain ⟨c, z, δ, η, ε, a, b, ⟨x1, x2, rfl⟩, ⟨y1, y2, rfl⟩, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := FA.1 u hu (strip GA u hu e1)
  obtain ⟨c', z', δ', η', ε', a', b', ⟨x1', x2', rfl⟩, ⟨y1', y2', rfl⟩, m1', m2', m3', m4', m5', m6', m7', m8', m9', m10'⟩ :=
    FB.1 v hv (strip GB v hv e2)
  rw [N79_1.points_disc] at m4 m4'
  exact hk (x1, x2) (y1, y2) (x1', x2') (y1', y2') δ η ε δ' η' ε' m4 (by exact_mod_cast m1) (by exact_mod_cast m2) m3 (hsp _ _ m5) m4'
    (by exact_mod_cast m1') (by exact_mod_cast m2') m3' (hsp _ _ m5') A B hA hB a b a' b' m6 (m7.trans m8) m9 m6' (m7'.trans m8') m9' m10 m10'
    u ⟨m7, m8⟩ v ⟨m7', m8'⟩ e

/-- **`MeetStep` from the local calibration.** -/
theorem meetStep_of_near (h : N79_1RulCal.CalNear) : MeetStep := by
  intro p hp hL I hI hs
  filter_upwards [meet_run (calRun_of_near h) (next false) false true p hp hL I hI hs, meet_run (calRun_of_near h) (next true) true false p hp hL I hI hs]
    with h h1 h2 s A B hA hB
  cases s
  · exact h1 A B (Or.inl hA) (Or.inl hB)
  · exact h2 A B (Or.inl hA) (Or.inl hB)

/-- **`CopyMeetStep` from the local calibration.** -/
theorem copyMeetStep_of_near (h : N79_1RulCal.CalNear) : N79_1RulHld.CopyMeetStep := by
  intro p hp hL I hI hs
  filter_upwards [meet_run (calRun_of_near h) 1 false false p hp hL I hI hs, meet_run (calRun_of_near h) 1 true true p hp hL I hI hs] with h h1 h2 s A hA
  cases s
  · exact h1 A A (Or.inl hA) (Or.inl hA)
  · exact h2 A A (Or.inl hA) (Or.inl hA)

end IGBlueprint.Lib.N79_1RulStn
