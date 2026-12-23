import IGBlueprint.Lib.N65_3FinGrc
import IGBlueprint.Lib.N65_3FinMee
import IGBlueprint.Lib.N57_2Fin
import IGBlueprint.Lib.N60_1Fin

/-!
# Node 65.3: the chord case of the arrival

`chord_arrives`: if the matching bank lands on the other side of the slit, then its last chord makes the joint at its first contact beyond the far corner. A listed
ray follows the last chord into this contact (`chord_ray`), the old bank is a wall of the weight `k - 4` which runs towards the root there, and the height gap
is zero (`far_backed`, `back_det`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nwrd nlyr Str)
open IGBlueprint.Lib.N64_3Fin (outChart outLift)
open IGBlueprint.Lib.N64_4Fin (arr chd slitChord Arm)

/-- **The arrival at the joint along the last chord.** -/
theorem chord_arrives {d : Fusion} (hk : flowing (dual d.K)) (h : glue d) (hR : Rooted d) (hC : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d))
    (hin : coverOut d.u (joint d) ∈ half) {a : Arrival} (ha : a = arr d.K (Fusion.side d) (Fusion.side d) (rootSigned d.K 0 (Fusion.unsigned d)))
    (S : Slit a.stem a.z a.x a.port a.seam) (hkn : N64_4Fin.Known d.K (Fusion.side d) (Fusion.side d) a (intrinsic d (Fusion.side d))) (hc : a.chosen = (Fusion.side d).opp)
    (hq : ∀ v > a.width, (a.word a.turns).cum .left v = dual d.K - 4) (hA : Arm (chd a a.turns)) (hfar : realPt (-a.width) ∉ (chd a a.turns).trace)
    {Sm : Set Sample} {X : Stage} (hX : Str (dual d.K) Sm (nwrd a a.turns) (nlyr a a.turns) (nrun a a.turns) X) (hrul : Rules d)
    (hT : ∀ s₀ T, 0 < s₀ → s₀ < T → T < 1 → (∀ r ∈ Ico s₀ T, (nrun a a.turns).run r ∈ half) → (nrun a a.turns).run T ∈ closure half →
      big d a a.turns ((nrun a a.turns).run T) ∈ half → Tracks d a (Fusion.side d) a.turns s₀ T) : Arrives d := by
  unfold Arrives
  simp only [show col d .right = Fusion.side d from orient_right _]
  intro i hi x hx hxj τ hτ hRu
  set σ := Fusion.side d with hσ
  set N := a.turns with hN
  have hl : slitChord a N = chd a N := N64_4Fin.slit_last a
  have ez : -(a.z)⁻¹ = Complex.I := by rw [ha]; show -(-Complex.I⁻¹)⁻¹ = _; rw [N64_4Fin.seedI, N64_4Fin.seedI]
  obtain ⟨y₀, hy₀, s₀, t₀, h1, h2, h3, h4, h5, h6⟩ := far_first hA (N62_7Fin.width_pos S) hfar (hl ▸ far_ex h hkn hc)
  obtain ⟨n0, p', hp', ν, n1, n2, n3, n4, n5⟩ := chord_comes h hR hkn ez hc (hl.symm ▸ hA.simple) h1 h2 h3.le (by rw [hl]; exact h5) hy₀.le
    (by rw [hl]; exact h4) (by rw [hl]; exact h6)
  set x₀ := a.chosen.sign * y₀ with hx₀
  have hx0 : a.chosen.sign * x₀ = y₀ := N64_4Fin.sign_mul _ _
  have hx1 : a.chosen.sign * x₀ < -a.width := by rw [hx0]; exact hy₀
  have hrun : ∀ t, (nrun a N).run t = a.chosen.toRight ((chd a N).run t) := fun t => N64_4Fin.run_toRight _ _ _
  have hpl : ∀ q, nmap a N (a.chosen.toRight q) = a.place a.chosen q := fun q => by
    rw [N63_3Fin.nmap_place, ite_eq_right (lt_irrefl _), N1_1.toRight_invol]; rfl
  have hT0 : (nrun a N).run t₀ = realPt x₀ := by rw [hrun, h4, N64_4Fin.toRight_real]
  have n0' : coverOut Complex.I (σ.toRight (foot d)) = realPt (outv a x₀) := by
    rw [n0, ← hpl, N64_4Fin.toRight_real, ← hx₀]; exact outv_eq S hx1
  obtain ⟨δ₀, hδ₀, b, b0, b1, b2, b3⟩ := wall_joint h hx hxj hRu n0'
  obtain ⟨δ, hδ, hL, hW⟩ := land_joint hC hδ₀ (b0.symm ▸ hτ) b1 b2 b3
  have hin' : outChart d (realPt (outv a x₀)) ∈ half := by
    obtain ⟨ε, hε, μ, -, -, m3, m4⟩ := hRu
    have e := m4 x ⟨by linarith, by linarith⟩
    rw [← b3 _ ⟨by linarith, by linarith⟩, b0, ← m3, e]
    show coverOut d.u ((oldBanks d σ).run x) ∈ half
    rw [hxj]; exact hin
  have hhalf : ∀ r ∈ Ico s₀ t₀, (nrun a N).run r ∈ half := fun r hr => by rw [hrun]; exact (N63_6Fin.toRight_half _ _).2 (h5 r hr)
  have hbT : big d a N ((nrun a N).run t₀) = outChart d (realPt (outv a x₀)) := by
    rw [hT0]; exact congrArg (outChart d) (outv_eq S hx1)
  obtain ⟨j, hj, p, hp, ω, o1, o2, o3⟩ := hT s₀ t₀ h1 h2 h3 hhalf (by rw [hT0]; exact Slit.realPt_closure _) (by rw [hbT]; exact hin')
  obtain ⟨R, hRs, hBk⟩ := far_backed (P := lray d σ i) (Q := lray d σ j) (X := X) hC S (by rw [ha]; rfl) (by rw [ha]; exact N64_3Fin.centered_root _)
    (σ := σ) (by rw [ha]; exact add_sub_cancel_right _ _) hc hq hX.path hx1 hL hW hin' (h1.le.trans hp.1) hp.2 h3 hT0
    (fun r hr => hhalf r ⟨hp.1.trans hr.1, hr.2⟩) o1 o2 o3
  have hG := back_det (Y := ⟨nwrd a N, fun _ => 0, nlyr a N, X⟩) hk hrul hX.good.toStageGood hi hj hBk
  rw [b0] at hG
  refine ⟨j, hj, ω t₀, R.s, ?_, hG⟩
  -- the ray along the new part
  obtain ⟨ε, hε, h7⟩ := Metric.continuousWithinAt_iff.1 (n1 1 ⟨hp'.2.le, le_rfl⟩) (t₀ - p) (by linarith [hp.2])
  have hs : Icc (max p' (1 - ε / 2)) 1 ⊆ Icc p' 1 := Icc_subset_Icc_left (le_max_left _ _)
  have hm : MapsTo ν (Icc (max p' (1 - ε / 2)) 1) (Icc p t₀) := fun z hz => by
    have h8 := h7 (hs hz) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.2, (le_max_right p' (1 - ε / 2)).trans hz.1])
    rw [n3, Real.dist_eq, abs_lt] at h8
    exact ⟨by linarith [h8.1], (n4 (hs hz)).2⟩
  refine ⟨max p' (1 - ε / 2), ⟨hp'.1.trans (le_max_left _ _), max_lt hp'.2 (by linarith)⟩, ω ∘ ν, o1.comp (n1.mono hs) hm, o2.comp (n2.mono hs) hm,
    congrArg ω n3, fun z hz => ?_⟩
  refine (o3 _ (hm hz)).2.trans ?_
  show outChart d (nmap a N ((nrun a N).run (ν z))) = coverOut d.u ((newPart d .right).run z)
  rw [n5 z (hs hz), hrun, hpl, hl]

/-- What is used about the arrival of the matching bank in the chord case. -/
def ChordOk (K : ℝ) (Sm : Set Sample) (s : Side) (h : HField) : Prop :=
  let a := arr K s s (rootSigned K 0 h)
  (Slit a.stem a.z a.x a.port a.seam ∧ N64_4Fin.Known K s s a (N57_2Fin.rootBanks K s Complex.I h s)) ∧ Arm (chd a a.turns) ∧
    realPt (-a.width) ∉ (chd a a.turns).trace ∧ ∃ X, Str (dual K) Sm (nwrd a a.turns) (nlyr a a.turns) (nrun a a.turns) X

theorem chord_ok (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) {K : ℝ} (hK : narrow K) {Sm : Set Sample}
    (hS : Carrier (dual K) Sm) (s : Side) : ∀ᵐ h ∂s.rootLaw K, ChordOk K Sm s h := by
  filter_upwards [arr_ok h35 h57 h63 hK s, to_signed hK s (N64_4Fin.good_ae h63 hK s s), to_signed hK s (far_corner h63 hK s s),
    to_signed hK s (root_str h63 hK hS s s)] with h a1 a2 a3 a4
  obtain ⟨-, -, b3, -, -, b6⟩ := a1
  have g := a2 _ le_rfl
  exact ⟨⟨b3, b6⟩, ⟨g.simple, g.start, g.finish, g.sub⟩, a3 _ le_rfl, a4.2 _ le_rfl⟩

/-- **The arrival at the joint, in the chord case.** -/
theorem chord_case (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) {K : ℝ} {w : Word} {u : ℂ}
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      glue d → coverOut u (joint d) ∈ half → (arr K (Fusion.side d) (Fusion.side d) (rootSigned K 0 (Fusion.unsigned d))).chosen = (Fusion.side d).opp → Arrives d := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨Sm, hS, -⟩ := N62_8Fin.rigidStep hk
  filter_upwards [N57_2Fin.avg_ae h35 hK hw hu (R := ChordOk K Sm) fun s => chord_ok h35 h57 h63 hK hS s,
    ae_all_iff.2 (chord_ray h35 h63 hK hw hu), N51_1Fin.Krn.tgt_ae h35 hK hw hu, rootStep h35 h57 K w u hK hw hu, rules_ae u hK] with g a1 a2 a3 a4 a5
  intro d h hin hc
  obtain ⟨⟨b1, b2⟩, b3, b4, X, b5⟩ := a1
  have hns : (nrun (arr K (Fusion.side d) (Fusion.side d) (rootSigned K 0 (Fusion.unsigned d))) (arr K (Fusion.side d) (Fusion.side d) (rootSigned K 0 (Fusion.unsigned d))).turns).Simple :=
    fun p hp q hq e => b3.simple hp hq (by
      rw [show ∀ t, (nrun _ _).run t = _ from fun t => N64_4Fin.run_toRight _ _ t, show ∀ t, (nrun _ _).run t = _ from fun t => N64_4Fin.run_toRight _ _ t] at e
      exact (Function.LeftInverse.injective (N1_1.toRight_invol _)) e)
  exact chord_arrives (d := d) hk h a4 a3.ck hin rfl b1 b2 hc ((N64_4Fin.cum_cases hK ⟨_, rfl⟩ b1).2.1 hc rfl) b3 b4 b5 a5
    (fun s₀ T => a2 (Fusion.side d) b1 _ le_rfl hns s₀ T)

/-- **`ArriveStep`**, from 35.3, 47.2, the first clause of 50.2 and 63.7. -/
theorem arriveStep (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : ArriveStep := by
  have h57 := N57_2Fin.n57_2_of h35 h50
  intro K w u hK hw hu
  filter_upwards [stem_case h35 h57 (N60_1Fin.n60_1_of h35 h47) h63 hK hw hu, chord_case h35 h57 h63 hK hw hu] with g h1 h2
  intro d h _ hin
  rcases N64_4Fin.opp_cases (arr K (Fusion.side d) (Fusion.side d) (rootSigned K 0 (Fusion.unsigned d))).chosen (Fusion.side d) with hc | hc
  · exact h1 h hc
  · exact h2 h (hin .right) hc

end IGBlueprint.Lib.N65_3Fin
