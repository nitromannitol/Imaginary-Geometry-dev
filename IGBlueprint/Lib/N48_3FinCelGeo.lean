import IGBlueprint.Lib.N48_3FinDsk
import IGBlueprint.Lib.N48_2FinRev

/-!
# Node 48.3, the last clause: a detached component is a disk of the other color

`Pk`: the reversed curve `B` in a disk of the past of the contour `c`, two labels `ℓ`, `ℓa` in this disk at the seeds `v`, `x`, and the component of `ℓa` off
the piece up to `ℓ` is detached. `Pk.sub`, `Pk.iff`: in the plane this component is the whole component `rm c x (c.through v)` off the past of `v`, and it
is in the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N48_4Fin (Blk Cho Door)
open IGBlueprint.Lib.N48_4Fin.Blk (Conv First)
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls)

local notation "I" => unitInterval

/-- **The open future of a mark is the complement of its past.** -/
theorem right_eq {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} (G : Geo k q L R c) (hS : Sites q u) (m : ℕ) :
    points (c.openSide (q m) .right) = (c.η '' Iic (c.through (q m)))ᶜ := by
  obtain ⟨E, E', W, F, -, -⟩ := G.world
  have hm := mem_range_self (f := q) m
  obtain ⟨d, hd⟩ := W.alt _ hm
  have hD : Dense (range q) := N32_1Fin.dense_dy.mono hS.dy
  obtain ⟨-, h1, -, h2, h3⟩ := N32_3Fin.sideStep k E E' _ W hS.dy c _ F _ hm d hd
  have h4 := N32_3Fin.tr_closure W hm hd
  have oL := N32_1Fin.open_lf W hm d
  have oR := N32_1Fin.open_rt W hm d
  rw [h1, N32_3Fin.past_eq W hD F hm hd,
    (N32_3Fin.split_left oL oR h3 h2 (h4.trans inter_subset_left) (h4.trans inter_subset_right)).1, compl_compl]

/-- **The two labels in the disk.** -/
structure Pk (c : Contour) (l : Lens) (B b : Curve) (θ : I → ℝ) (Q : ℝ → ℝ) (v x ℓ ℓa : ℂ) : Prop where
  pd : Pd c l θ
  eq : l.lowerBlock 0 c = B
  cho : Cho B b Q
  once : ∀ t, c.η t = v → t = c.through v
  lab : ℓ ∈ H
  lab' : ℓa ∈ H
  at₁ : l.chartAt 0 (exchange (pt ℓ)) = pt v
  at₂ : l.chartAt 0 (exchange (pt ℓa)) = pt x
  det : (B.byLabel ℓ).detachedAt ℓa

namespace Pk
variable {c : Contour} {l : Lens} {B b : Curve} {θ : I → ℝ} {Q : ℝ → ℝ} {v x ℓ ℓa : ℂ}

theorem blk (P : Pk c l B b θ Q v x ℓ ℓa) : Blk c (l.chartAt 0 ∘ exchange) (points (l.window 0)) B θ := P.eq ▸ P.pd.blk

variable (P : Pk c l B b θ Q v x ℓ ℓa)
include P

/-- The time of the label. -/
theorem time : ∃ s : I, (s : ℝ) < 1 ∧ (B.byLabel ℓ).trace = Past B s ∧ B.run s = pt ℓ ∧ θ s = c.through v := by
  have hℓ : pt ℓ ∈ half := ⟨_, P.lab, rfl⟩
  have h1 : tau B ℓ ∈ I ∧ B.run (tau B ℓ) = pt ℓ := tau_mem P.blk.trace P.lab
  have h2 : B.run (B.firstTime {pt ℓ}) = pt ℓ := h1.2
  refine ⟨⟨B.firstTime {pt ℓ}, h1.1⟩, lt_of_le_of_ne h1.1.2 fun e => ?_, ?_, h2, ?_⟩
  · have h3 : B.firstTime {pt ℓ} = 1 := e
    have h4 : B.run 1 = pole := P.cho.prj.at_
    rw [h3, h4] at h2
    exact OnePoint.infty_ne_coe _ h2
  · exact N15_1.trace_part B le_rfl h1.1.1 h1.1.2
  · refine P.once _ (OnePoint.coe_injective ?_)
    refine (P.blk.eq ⟨_, h1.1⟩).symm.trans ?_
    show l.chartAt 0 (exchange (B.run _)) = _
    rw [show B.run (tau B ℓ) = pt ℓ from h1.2]; exact P.at₁

/-- The time of the second label. -/
theorem time₂ : ∃ t : I, B.run t = pt ℓa ∧ c.η (θ t) = x := by
  have h1 : tau B ℓa ∈ I ∧ B.run (tau B ℓa) = pt ℓa := tau_mem P.blk.trace P.lab'
  refine ⟨⟨_, h1.1⟩, h1.2, OnePoint.coe_injective ?_⟩
  refine (P.blk.eq ⟨_, h1.1⟩).symm.trans ?_
  show l.chartAt 0 (exchange (B.run _)) = _
  rw [show B.run (tau B ℓa) = pt ℓa from h1.2]; exact P.at₂

theorem mem_rm : x ∈ (c.η '' Iic (c.through v))ᶜ := by
  obtain ⟨s, -, h2, -, h4⟩ := P.time
  obtain ⟨t, h5, h6⟩ := P.time₂
  have hd := P.det.1
  rw [h2, ← h5] at hd
  rw [← h4, ← h6]
  intro h
  refine hd.2 ((P.blk.past_iff hd.1).1 ?_)
  have e : (l.chartAt 0 ∘ exchange) (B.run t) = pt (c.η (θ t)) := P.blk.eq t
  rw [e]; exact h

/-- **The component in the plane.** -/
theorem iff {p : Sph} (hp : p ∈ half) : value (l.chartAt 0 (exchange p)) ∈ rm c x (c.through v) ↔ p ∈ (B.byLabel ℓ).offCell ℓa := by
  obtain ⟨s, h1, h2, h3, h4⟩ := P.time
  obtain ⟨t, h5, h6⟩ := P.time₂
  have hd := P.det.1
  unfold Curve.offCell
  rw [h2, ← h5] at hd ⊢
  rw [← h4, ← h6]
  exact cell_iff P.blk P.cho P.pd.door P.pd.area P.pd.first P.pd.conv P.pd.fr h1 hd hp

/-- **The component is in the disk.** -/
theorem sub : rm c x (c.through v) ⊆ points (l.window 0) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := P.time
  obtain ⟨t, h5, h6⟩ := P.time₂
  have hd := P.det
  have hU := P.mem_rm
  have hmem := (P.iff hd.1.1).2 (mem_connectedComponentIn hd.1)
  have hC : x ∈ points (l.window 0) := by
    have h7 := P.blk.inC hd.1.1
    have e : (l.chartAt 0 ∘ exchange) (pt ℓa) = pt x := P.at₂
    rw [e] at h7; exact h7.2
  rw [← h4, ← h6] at hU ⊢
  rw [← h6] at hC
  refine off_sub P.blk P.pd.area P.pd.first P.pd.conv P.pd.fr hU hC fun h0 => ?_
  have h8 := hd.1
  have hn := hd.2
  unfold Curve.offCell at hn
  rw [h2] at h8 hn
  have h9 : value ((l.chartAt 0 ∘ exchange) (pt ℓa)) ∈ rm c 0 (θ s) := by
    have e : (l.chartAt 0 ∘ exchange) (pt ℓa) = pt x := P.at₂
    rw [e, ← rm_eq h0, ← h6]
    exact mem_connectedComponentIn hU
  have h10 := (P.blk.surv P.cho P.pd.door P.pd.area P.pd.first P.pd.conv h1 h8.1).1 h9
  have hpole : pole ∉ Past B s := P.cho.prj.not_mem h1
  unfold Sv activeRegion at h10
  rw [ite_eq_right hpole] at h10
  exact hn h10.2

end Pk

end IGBlueprint.Lib.N48_3Fin
