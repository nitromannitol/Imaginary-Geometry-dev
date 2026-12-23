import IGBlueprint.Lib.N66_1FinShp
import IGBlueprint.Lib.N66_1FinInv
import IGBlueprint.Lib.N60_4Fin
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N61_2Fin
import IGBlueprint.Lib.N65_4FinEnd

/-!
# Node 66.1: the glued banks are measurable (`MeasStep`)

`old_pole`, `new_pole`: the projection of a glued bank to the outward half-plane does not visit the opening before the end. Hence the exit code of 65.4
for the whole plane is the whole projected bank, and by `inv_ae` the bank itself is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Fusion (oldBanks old rPlus rMinus Γ oldLap)
open IGBlueprint.Lib.N60_4Fin (Fused)
open IGBlueprint.Fusion (intrinsic)
open IGBlueprint.Lib.N64_6Fin (Base)
open IGBlueprint.Fusion (X Y inclusion)

variable {d : Fusion} {z : Sph}

theorem out_pole (u : ℂ) : coverOut u z = pole ↔ coverIn u z = pt 0 := by
  constructor
  · intro h
    have h1 := congrArg exchange h
    have h2 : exchange (coverOut u z) = coverIn u z := IGBlueprint.Lib.N3_2.exchange_exchange _
    rw [h2] at h1
    exact h1.trans N59_2Fin.exchange_pole
  · intro h
    show exchange (coverIn u z) = _
    rw [h]; exact N59_2Fin.exchange_zero

/-- The old path meets the opening of the half-plane only at its start. -/
theorem old_pole (hF : Fused d) (ht : N60_2Fin.oneTurn d) (hin : (Fusion.past d).finish ∈ half) (hz : z ∈ (old d).trace) (h : coverIn d.u z = pt 0) : z = pole := by
  obtain ⟨E, φ, L⟩ := N60_4Fin.exists_lg hF
  have hst : (old d).run 0 = pole := ht.1.2.1
  have hp : coverIn d.u pole = pt 0 := by
    show diskToHalf d.u (coverDisk d.u pole) = pt 0
    exact (out_pole d.u).1 (N59_2Fin.coverOut_of_eq hF.pos (OnePoint.coe_ne_infty (0:ℂ)).symm N64_4Fin.ex_pole)
  obtain ⟨t, ht', rfl⟩ := hz
  rcases ht'.2.lt_or_eq with h1 | rfl
  · rw [← hst]
    exact L.cover_inj hF ⟨t, ⟨ht'.1, h1⟩, rfl⟩ ⟨0, ⟨le_rfl, one_pos⟩, rfl⟩ (h.trans ((congrArg _ hst).trans hp).symm)
  · have hc : ContinuousOn (coverIn d.u) (old d).trace := fun x hx =>
      (N60_4Fin.coverIn_cont hF.pos fun e => L.old_ne hF (e ▸ hx)).continuousWithinAt
    have h2 : (Fusion.past d).finish = coverIn d.u ((old d).run 1) := by rw [← ht.2.1]; exact N62_6Fin.finish_map' hc
    rw [h2, h] at hin
    exact absurd rfl (N57_2Fin.half_ne hin)

theorem proj_pole (h : Base d) (hF : Fused d) (hin : (Fusion.past d).finish ∈ half) {s : Side} {A B : Curve} (hL : oldLap d s A B) {e : Side}
    (hz : z ∈ (N64_6Fin.joined d e).trace) (hz0 : z ≠ pt 0) (hp : coverIn d.u z = pt 0) : z = pole := by
  have ht := hL.1.1
  by_cases ho : z ∈ (old d).trace
  · exact old_pole hF ht hin ho hp
  exfalso
  obtain ⟨m, r, hP⟩ := N64_6Fin.exists_pts h
  obtain ⟨x, x1, rfl, -⟩ := N64_6Fin.mem_new h hP hz ho
  have hx := h.bank_cl _ x1
  have hx0 : x ≠ pt 0 := fun e => hz0 (by rw [e, h.incl_zero])
  obtain ⟨-, -, -, -, -, c6, c7, -, -⟩ := h.emb
  have hxh : x ∉ half := fun hxh => by
    have h1 : coverIn d.u (inclusion d x) ∈ half := by
      obtain ⟨p, hp', e⟩ := N57_2Fin.cov_disc d.u (c6 hxh)
      show diskToHalf d.u (coverDisk d.u (inclusion d x)) ∈ half
      rw [← e]; exact N49_3Fin.toH_mem_half hF.pos hp'
    rw [hp] at h1; exact absurd rfl (N57_2Fin.half_ne h1)
  have hG : inclusion d x ∈ Γ d := by
    rw [← c7]; exact ⟨x, ⟨by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨hx, hxh⟩, hx0⟩, rfl⟩
  have h2 : pt 0 ∈ frontier (Fusion.cell d) := hp ▸ hG.2
  obtain ⟨-, hw, hA0, -, hB0, hB1, hA, hZ, hS, hAt⟩ := hL
  have h3 : (N60_4Fin.perimeter d s).trace = frontier (Fusion.cell d) := hw.2.2.2.1
  rw [← h3] at h2
  have h4 := hw.2.2.2.2.2.1 h2
  rw [h4] at hin
  exact absurd rfl (N57_2Fin.half_ne hin)

/-- The projection of a proper bank is defined up to the target. -/
theorem occ_cont {Z : BankPair} {X : Curve} {u : ℂ} (hu : u ∈ H) (h : Z.occupiedAt u X) (s : Side) : ContinuousOn (fun t => coverOut u ((Z s).run t)) (Icc 0 1) :=
  (out_cont hu).comp_continuousOn (h.2.1.comp (N59_2Fin.continuous_run _).continuousOn fun t ht =>
    rim_closed Z (by cases s; exacts [Or.inl ⟨t, ht, rfl⟩, Or.inr ⟨t, ht, rfl⟩]))

/-- **The glued banks are arms of the cover.** -/
theorem arm_ae {K : ℝ} {w : Word} {u : ℂ} (hi : Inputs) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, ∀ s,
    Arm u (joined (fusedAt K w g u) s) ∧ ∀ t ∈ Ico (0:ℝ) 1, coverOut u ((joined (fusedAt K w g u) s).run t) ≠ pole := by
  have hinner : ∀ᵐ g ∂w.field K, (Fusion.past (fusedAt K w g u)).finish ∈ half := by
    filter_upwards [(N61_2Fin.n61_2_of hi.h35 K w u hK hw hu).1] with g hg using hg.1
  filter_upwards [base_ae hi hK hw hu, shapeStep hi K w u hK hw hu, hinner,
    N60_4Fin.good_ae hi.h35 hi.h47 (L := ∅) hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _)),
    N60_4Fin.n60_4_of hi.h35 hi.h47 N59_1Fin.n59_1 K w u ∅ hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _))]
    with g g1 g2 g3 g4 g5 s
  obtain ⟨⟨e, A, B, hL⟩, -⟩ := g5
  obtain ⟨w1, w2, w3⟩ := (joined_ordered g1).1 s
  have hst : (N64_6Fin.joined (fusedAt K w g u) s).run 0 = pt 0 := start_joined g1 s
  have hfi : (N64_6Fin.joined (fusedAt K w g u) s).run 1 = pole := w3.trans g2.1.2.1
  refine ⟨⟨w1, hst, hfi, occ_cont hu g2.2.2.2.2 s⟩, fun t ht h1 => ?_⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have h2 : (N64_6Fin.joined (fusedAt K w g u) s).run t = pole := by
    refine proj_pole g1 g4.1.fused g3 hL (e := s) ⟨t, ht', rfl⟩ (fun h3 => ?_) ((out_pole u).1 h1)
    have h4 : (coverOut u (pt 0)) = pole := by rw [← h3]; exact h1
    rw [N65_4Fin.out_seed hu] at h4
    exact OnePoint.coe_ne_infty _ h4
  exact ht.2.ne (w1 ht' ⟨zero_le_one, le_rfl⟩ (h2.trans hfi.symm))

/-- **`MeasStep`.** -/
theorem measStep : MeasStep := by
  intro hi K w u hK hw hu
  refine aemeasurable_pi_iff.2 fun s => ?_
  have hu' : pt (-u⁻¹) ∈ onSphere (⊤ : Window) := ⟨_, trivial, rfl⟩
  obtain ⟨h1, f, hf, h2⟩ := (hi.h654 K w u hK hw hu).2 ⊤ s hu'
  refine inv_ae hu (hf.comp_aemeasurable h1) ?_
  filter_upwards [h2, arm_ae hi hK hw hu] with g g1 g2
  refine ⟨(g2 s).1, ?_⟩
  refine Eq.trans ?_ g1.symm
  -- the exit code for the whole plane is the whole bank
  obtain ⟨a1, a2⟩ := g2 s
  set c := joined (fusedAt K w g u) s with hc
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked a1.cont
  show c.map (coverOut u) = (c.map (coverOut u)).through (onSphere (⊤ : Window))ᶜ
  have h3 : (onSphere (⊤ : Window))ᶜ = {pole} := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun _ => rfl, fun _ ⟨y, _, hy⟩ => OnePoint.coe_ne_infty _ hy⟩
    | coe y => exact ⟨fun h => absurd ⟨y, trivial, rfl⟩ h, fun h => absurd h (OnePoint.coe_ne_infty _)⟩
  have h4 : (c.map (coverOut u)).firstTime {pole} = 1 := by
    refine le_antisymm (N60_4Fin.ft_mem _ _).2 (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    rintro r (rfl | ⟨hr, h5⟩)
    · exact le_rfl
    · obtain ⟨t, ht, rfl⟩ := hψ.surj hr
      have h6 : coverOut u (c.run t) = pole := (hψ.run t ht).symm.trans h5
      rcases ht.2.lt_or_eq with h7 | h7
      · exact absurd h6 (a2 t ⟨ht.1, h7⟩)
      · rw [h7, hψ.one]
  show _ = (c.map (coverOut u)).part 0 ((c.map (coverOut u)).firstTime _)
  rw [h3, h4, N60_4Fin.part_all]

end IGBlueprint.Lib.N66_1Fin
