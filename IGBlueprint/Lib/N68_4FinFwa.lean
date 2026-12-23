import IGBlueprint.Lib.N68_4FinOcc
import IGBlueprint.Lib.N68_4FinOrd
import IGBlueprint.Lib.N68_4FinTrn
import IGBlueprint.Lib.N68_4FinTcp
import IGBlueprint.Lib.N68_4FinFwf

/-!
# Node 68.4: the record `Fw` of the filling

`fw_of`: from the records `Cd`, `Br`, `Flt`. `fw_sit`: from the record of 68.3 at one field, if the seeds in a band come earlier.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)
open IGBlueprint.Lib.N67_2Fin (Rooting)
open IGBlueprint.Lib.N51_3Fin (Flt Rd)
open IGBlueprint.Lib.N68_3Fin (Sit)

variable {A : Curve} {z : SeedList} {C : ℕ → Region} {f : ℕ → SphereMap} {B : ℕ → Curve} {c : ℕ → Curve} {a : ℕ → ℝ}

/-- The seed with the time `t`. -/
def ix (A : Curve) (z : SeedList) (t : ℝ) : ℕ := Function.invFun (tm A z) t

theorem Cd.ix_tm (D : Cd A z C f B) (i : ℕ) : ix A z (tm A z i) = i := Function.leftInverse_invFun (fun _ _ h => D.tm_inj h) i

/-- The beginning of the block at a seed time. -/
def bs (A : Curve) (z : SeedList) (C : ℕ → Region) (t : ℝ) : ℝ := A.firstIn (C (ix A z t))
/-- The end of the block at a seed time. -/
def bl (A : Curve) (z : SeedList) (C : ℕ → Region) (t : ℝ) : ℝ := A.lastIn (C (ix A z t))

theorem crv_onto (hs : A.trace = closure half) {w : ℂ} (hw : ‖w‖ ≤ 1) : ∃ u ∈ Icc (0 : ℝ) 1, crv A u = w := by
  have h1 : ofRound w ∈ A.trace := hs ▸ N5_3Fin.ofRound_mem hw
  obtain ⟨u, hu, e⟩ := h1
  exact ⟨u, hu, (congrArg toRound e).trans (N5_3Fin.toRound_ofRound w)⟩

theorem fw_of (D : Cd A z C f B) (R : Br A z C c a) {Z : Curve} {t : ℕ → ℝ} {b : ℕ → Curve} {T : ℝ → ℝ} {S : Set Sph} {Bd : Sph → Curve} {e : BoundaryList} {v : Curve → ℝ}
    (hF : Flt Z t C b A T) (hR : Rd S Bd e Z v)
    (hturn : ∀ i, ∃ t₀ ∈ Ico 0 (A.firstIn (C i)), crv A t₀ = crv A (A.firstIn (C i)) ∧ inc (fun t => crv A t - crv A (tm A z i)) t₀ (A.firstIn (C i)) ≠ 0)
    (htch : ∀ i, ∀ ε > 0, ∃ p ∈ Ioo (A.firstIn (C i) - ε) (A.firstIn (C i)), ∃ p' ∈ Ioo (A.firstIn (C i)) (A.firstIn (C i) + ε), 0 ≤ p ∧ crv A p = crv A p' ∧
      ∀ t ∈ Icc (tm A z i) 1, crv A p ≠ crv A t) : Fw (crv A) (range (tm A z)) (bs A z C) (bl A z C) := by
  have on : ∀ w : ℂ, ‖w‖ ≤ 1 → ∃ u ∈ Icc (0 : ℝ) 1, crv A u = w := fun w hw => crv_onto D.shape.2.2.2.1 hw
  have key : ∀ i j, A.firstIn (C i) < tm A z j → tm A z j < A.lastIn (C i) → C i = C j := fun i j h1 h2 => by
    obtain ⟨m1, m2⟩ := D.mem_block j
    rcases D.dis i j with h | h | h
    · exact h
    · linarith
    · linarith
  refine ⟨shape_pth D.shape, on, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact D.reg i
  · exact D.dense.2
  · intro r θ₁ θ₂ hr h1 h2 o1 o2
    exact ord_of hF hR D.shape.1 hr h1 h2 (fun θ => on _ (by unfold ea; rw [Complex.norm_exp_ofReal_mul_I])) o1 o2
  · rintro _ ⟨i, rfl⟩; unfold bs bl; rw [D.ix_tm]; exact D.mem_block i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    unfold bs bl; rw [D.ix_tm, D.ix_tm]
    rcases D.dis i j with h | h | h
    · left; rw [h]; exact ⟨rfl, rfl⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro _ ⟨i, rfl⟩
    unfold bs bl; rw [D.ix_tm]
    refine ⟨_, D.cell i, ?_⟩
    rintro _ ⟨j, rfl⟩ h1 h2
    have h3 := D.mem j
    rw [← key i j h1 h2, ← D.at_seed j] at h3
    exact D.mem_ball h3
  · rintro _ ⟨i, rfl⟩
    unfold bs bl; rw [D.ix_tm]
    obtain ⟨h1, h2⟩ := D.ends i
    refine ⟨congrArg toRound (h2.trans h1.symm), ?_⟩
    show ‖toRound _‖ < 1
    rw [h1]; exact mem_ball_zero_iff.1 (N5_3Fin.toRound_mem_ball (D.rh i))
  · rintro _ ⟨i, rfl⟩ b₁ m1 c₁ n1 b₂ m2 c₂ n2
    unfold bs bl; rw [D.ix_tm]
    exact D.con i m1 n1 m2 n2
  · rintro _ ⟨i, rfl⟩ r hr
    unfold bs at hr; rw [D.ix_tm] at hr
    exact R.free D i hr
  · rintro _ ⟨i, rfl⟩
    unfold bs; rw [D.ix_tm]; exact hturn i
  · rintro _ ⟨i, rfl⟩ ε hε
    unfold bs; rw [D.ix_tm]; exact htch i ε hε

variable {R : Rooting} {K : ℝ} {w : Word} {g : HField} {e : BoundaryList}

/-- **The record of the filling at one field.** -/
theorem fw_sit (h : Sit R K w g e z A)
    (hocc : ∀ i j, pt (z j) ∈ coverIn (z i) '' (N64_5Fin.joined (fusedAt K w g (z i))).occupied → tm A z j < tm A z i)
    (hA : N36_2Fin.Shape A) (hR : ∀ i, Rtd (Rf R K w g z i)) : Fw (crv A) (range (tm A z)) (bs A z (Ce K w g z)) (bl A z (Ce K w g z)) := by
  obtain ⟨D, ⟨a, X, hP⟩, Z, t, b, T, S, B, v, hF, hRd⟩ := get h hA hR
  refine fw_of D X hF hRd (fun i => ?_) fun i ε hε => ?_
  · have G := h.good i
    obtain ⟨p, hp, e1, -, -, e2⟩ := G.turn
    exact X.turn D i (d := fusedAt K w g (z i)) rfl (hP i) G.run.gen G.time hp e1 (by cases Fusion.side (fusedAt K w g (z i)) <;> simp [Side.sign]) e2 G.marked.2.2.1.symm
  · have G := h.good i
    refine X.tch D i (h.base i) (hP i) rfl (occ_open (h.past i) ?_) (hocc i) G.marked.2.2.1.symm hε
    have h1 := (N67_2Fin.occ_facts G.pos (N68_3Fin.bks_of G.pos (h.shape i)).occ).2.1
    rw [(h.same i).2]
    exact (((N74_1Full.isCompact_trace.union N74_1Full.isCompact_trace).image_of_continuousOn (h1.mono subset_union_right))).isClosed

end IGBlueprint.Lib.N68_4Fin
