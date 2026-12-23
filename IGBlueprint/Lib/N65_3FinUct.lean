import IGBlueprint.Lib.N65_3FinBiS

/-!
# Node 65.3, `RunStep`: the contacts of the next level behind its joint

`rootSide_ae`: for the root words, a real point of the bank behind the joint is an inner time of a flow stage with a known side, and the bank is not over the pole there. The stage
comes from the walks of the comparisons (`side_stage`), so nothing of 65.1 is used. `meet_ae`: at the contacts of the next level behind its joint common arcs go on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (exists_loaded)
open IGBlueprint.Lib.N65_4Fin (Facts Split HasStage KeepsAt)
open IGBlueprint.Fusion (parentArm)

/-- **The bank behind the joint is not over the pole.** -/
theorem behind_pole {d : Fusion} (h : Facts d) (hF : N65_4Fin.FrontsOk d) {s : Side} {p q : ℝ} {χ κ ψ : ℝ → ℝ} (hS : Split d s p q χ κ ψ) {x : ℝ}
    (hx : x ∈ Ioo p 1) : (parentArm d s).run x ≠ pole := by
  obtain ⟨v, hv, rfl⟩ := hS.old.surjO hx
  rw [hS.old.run v (Ioo_subset_Icc_self hv)]
  exact (N65_4Fin.old_walk h (Facts.sheets h) hF _ hv).1

/-- **The contacts of a root word behind the joint.** -/
theorem rootSide_ae (hi : N66_3Fin.Inp) {K : ℝ} (hK : narrow K) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E)
    (hEf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) (s' : Side) : ∀ᵐ h ∂(s'.rootWord K).field K,
      let d := fusedAt K (s'.rootWord K) h Complex.I
      (∀ (s σ : Side) (x y : ℝ), Behind d s x σ → (parentArm d s).run x = realPt y → HasStage E (dual K) s σ (centeredOut (dual K) h) (parentArm d s) x y) ∧
      ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split d s p q χ κ ψ → ∀ x ∈ Ioo p 1, (parentArm d s).run x ≠ pole := by
  have hw := (N49_2Fin.word_ok (s := s') hK).1
  have hu := N65_2Fin.I_mem
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨C, hC, -⟩ := exists_loaded hk.1
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae hi.h47 hK hw hu
  have hval := hfam.2.1
  filter_upwards [N65_4Fin.facts_ae hi hK hw hu, (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => N65_4Fin.ae_front hK.1 hC hw (hval c hc) s,
    (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => N65_4Fin.ae_walk hK.1 hC hE hEf hw (hval c hc) s] with h h1 h2 h3
  intro d
  have hF : N65_4Fin.FrontsOk d := fun c hc hav s => ⟨(h2 c hc s hav).1.simple, (h2 c hc s hav).1.finish⟩
  exact ⟨fun s σ x y hB hy => side_stage (d := d) h1.1 hF (fun c hc s hav => h3 c hc s hav) (fun s σ x hx => N65_4Fin.root_reading hK s' s σ hx) hB hy,
    fun s p q χ κ ψ hS x hx => behind_pole h1.1 hF hS hx⟩

/-- **Common arcs go on at the contacts of the next level behind its joint**, without 65.1. -/
theorem meet_ae (hi : N66_3Fin.Inp) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {z : ℕ → ℂ} (hz : denseList hWin z) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split d s p q χ κ ψ → ∀ (p₁ q₁ : ℝ) (χ₁ κ₁ ψ₁ : ℝ → ℝ), Split (N65_4Fin.low d) s p₁ q₁ χ₁ κ₁ ψ₁ →
        ∀ t ∈ Ioo 0 q, p₁ < t → (parentArm (N65_4Fin.low d) s).run t ∉ half → (parentArm d s).run (χ t) ∈ half → KeepsAt K w z s g (parentArm d s) (χ t) := by
  obtain ⟨E, hE, hEf, hEr, hH⟩ := N65_4Fin.hold_good (N47_2Fin.dual_flowing hK.1)
  have hlow := N65_4Fin.lowStep hi.h35 K w u hK hw hu (fun s' g => _ ∧ _) fun s' => rootSide_ae hi hK hE hEf s'
  filter_upwards [holds_ae u hK hz hH, hlow, N65_4Fin.two_ae hi (N65_4Fin.lowStep hi.h35) hK hw hu, N65_4Fin.wall_ae hi hK hw hu,
    N51_1Fin.Krn.tgt_ae hi.h35 hK hw hu, N65_4Fin.rayStep K w hK hw z hz] with g a1 ⟨a2, a3⟩ a4 a5 a6 a7
  intro d s p q χ κ ψ hS p₁ q₁ χ₁ κ₁ ψ₁ hS₁ t ht hpt hno hin i τ hτ he hco
  obtain ⟨x, hx, e1, e2, e3⟩ := hS.time a4 ht
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hS.new.hv.2⟩
  have hnp : (parentArm (N65_4Fin.low d) s).run t ≠ pole := a3 s p₁ q₁ χ₁ κ₁ ψ₁ hS₁ t ⟨hpt, ht1.2⟩
  have hcl := (N65_4Fin.endStep (N65_4Fin.low d) a4.next.pos a4.next.glue a4.next.rooted s).2.2 ⟨t, Ioo_subset_Icc_self ht1, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (parentArm (N65_4Fin.low d) s).run t = realPt y := by
    have hf : (parentArm (N65_4Fin.low d) s).run t ∈ frontier half := by rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨hcl, hno⟩
    rcases N17_2Far.frontier_half_cases hf with h | ⟨y, h⟩
    exacts [absurd h hnp, ⟨y, h⟩]
  have hin' : N64_3Fin.outChart d (realPt y) ∈ half := by
    rw [← hy, ← hS.new.run t (Ioo_subset_Icc_self ht)]; exact hin
  have hB : Behind (N65_4Fin.low d) s t (Fusion.side d).opp := by
    refine ⟨⟨p₁, q₁, χ₁, κ₁, ψ₁, hS₁, hpt, ht1.2⟩, x, hx, e2, ?_⟩
    have h1 := e3 hno
    rw [N65_4Fin.lap_right] at h1
    generalize Fusion.side d = σ at h1 ⊢
    cases σ <;> simp only [Side.sign, Side.opp] at h1 ⊢ <;> linarith
  obtain ⟨m, w', X, G, f, θ, v, r, ε, κ', A⟩ := a2 s _ t y hB hy
  obtain ⟨j, hj, hW⟩ := a5 y hin'
  obtain ⟨hr, hXc⟩ := hEr _ A.self
  obtain ⟨R, q', ρ, P⟩ := N65_4Fin.exists_rcv (d := d) a6.ck A hr.1 hW hin'
  exact N65_4Fin.go_touch hS ht A P hXc (a7.good i s).1.1 (a1 j i s hj w' X G A.self) hτ hco

end IGBlueprint.Lib.N65_3Fin
