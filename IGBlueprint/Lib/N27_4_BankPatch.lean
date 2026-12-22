import IGBlueprint.Lib.N27_4_DiskBase
import IGBlueprint.Lib.N27_4_DiskCode
import IGBlueprint.Lib.N27_4_CoverDefs
import IGBlueprint.Lib.N27_4_RefSample

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar fwdMapInv)

theorem bank_of_patch {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hsx : 0 < sx) (hsy : 0 < sy) (hsam : RefSample k e g p sx sy f α A B (Ψ w))
    {Q : Stage} {P : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hc : PocketCut e.opp.sign Q P f (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀)
    {s₀ t₁ : ℝ} {j : LocalRecSpec p}
    (h : HeldCut e.opp.sign Q P f j.D.cball Set.univ (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₀ t₀ t₁)
    (htr : localRec_tRec Ψ j w = t₁)
    (hbank : ∀ x : ℝ, 1 < e.opp.sign * x → ∀ y ∈ j.D.cball, P x = f y → y ∈ (fun v => value ((Ψ w).1.run v)) '' Ioo 0 1)
    (hgap : ∀ v ∈ Icc (0 : ℝ) 1,
      (j.D.δ : ℝ) ≤ dist (value ((Ψ w).1.run v)) (rotPole j.D (pythUnit j.u)))
    (hgap' : ∀ v ∈ Icc (0 : ℝ) (localRec_tRec Ψ j w),
      (j.D.δ : ℝ) ≤ dist (value ((Ψ w).2.run v)) (rotPole j.D (pythUnit j.u))) :
    ∀ z ∈ H \ fillH (localRec_Kpre Ψ j w), ∀ x : ℝ, f (diskBack j z) ≠ h.shore x := by
  intro z hz x hx0
  set a : ℝ → ℂ := fun v => value ((Ψ w).1.run v) with ha
  set b : ℝ → ℂ := fun v => value ((Ψ w).2.run v) with hb
  have hxs := RefSample.read_x hsam hsx
  have hys := RefSample.read_y hsam hsy
  have hfa := finite_of_half _ hxs.2.1 hxs.2.2.1
  have hfb := finite_of_half _ hys.2.1 hys.2.2.1
  have hcode := disk_code j
  have hfi : InjOn f QuantumZipper.H := h.f_inj
  have hcH : j.D.cball ⊆ QuantumZipper.H := SepDisk.cball_subset_H j.hDv
  set y : ℂ := diskBack j z with hy
  have hyball : y ∈ j.D.ball := hcode.2.2.2.1.mapsTo hz.1
  have hycb : y ∈ j.D.cball := ball_subset_closedBall hyball
  have htm : t₁ ∈ Ioo (0:ℝ) 1 := ⟨h.t₁_pos, h.t_mem.2.2⟩
  have hmemK : h.shore x ∈ f '' j.D.cball := ⟨y, hycb, hx0⟩
  have hon : y ∈ a '' Icc 0 1 ∪ b '' Icc 0 t₁ := by
    rcases h.real_cases hmemK with ⟨hpos, x', hx', hxe⟩ | h0 | ⟨hneg, ρ, hρ0, hρ1, hxe⟩
    · have h1 : 1 < e.opp.sign * x' := by
        linarith [h.tip_gt]
      have h2 : P x' = f y := by
        rw [hx0]
        change P x' = P (extendFrom QuantumZipper.H
          (fwdMapInv Q.toDrive.realDriver (φ t₁)) (x : ℂ))
        rw [hxe]
      exact Or.inl (image_mono Ioo_subset_Icc_self (hbank x' h1 y hycb h2))
    · subst h0
      have h1 : f y = f (b t₁) := by
        rw [hx0, Complex.ofReal_zero]; exact h.shore_zero
      have h2 : y = b t₁ := hfi (hcH hycb) (h.b_H t₁ htm) h1
      exact Or.inr ⟨t₁, ⟨htm.1.le, le_rfl⟩, h2.symm⟩
    · have hsub : Icc t₀ t₁ ⊆ Ico t₀ 1 := fun v hv => ⟨hv.1, hv.2.trans_lt h.t_mem.2.2⟩
      have hρm : ρ ∈ Ioo (φ t₀) (φ t₁) := by rw [h.φ_zero]; exact ⟨hρ0, hρ1⟩
      obtain ⟨u, hu, hue⟩ := intermediate_value_Ioo h.t_mem.2.1.le (h.φ_cont.mono hsub) hρm
      have hu1 : u ∈ Ioo t₀ 1 := ⟨hu.1, hu.2.trans h.t_mem.2.2⟩
      have h1 : f y = f (b u) := by
        rw [hx0, h.φ_eq u hu1, hue]
        change P (extendFrom QuantumZipper.H
          (fwdMapInv Q.toDrive.realDriver (φ t₁)) (x : ℂ)) = _
        rw [hxe]
      have hu0 : u ∈ Ioo (0:ℝ) 1 := ⟨h.t_mem.1.trans_lt hu1.1, hu1.2⟩
      have h2 : y = b u := hfi (hcH hycb) (h.b_H u hu0) h1
      exact Or.inr ⟨u, ⟨hu0.1.le, hu.2.le⟩, h2.symm⟩
  have hbase : y ∈ rotCompactBase j.D (pythUnit j.u) := by
    refine ⟨hycb, fun hm => ?_⟩
    have hd : dist y (rotPole j.D (pythUnit j.u)) < (j.D.δ : ℝ) := hm
    rcases hon with ⟨v, hv, hve⟩ | ⟨v, hv, hve⟩
    · rw [← hve] at hd
      exact absurd hd (not_lt.2 (hgap v hv))
    · rw [← hve] at hd
      exact absurd hd (not_lt.2 (hgap' v (by rw [htr]; exact hv)))
  have htrace : pt y ∈ (Ψ w).1.run '' Icc 0 1 ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w) := by
    rcases hon with ⟨v, hv, hve⟩ | ⟨v, hv, hve⟩
    · refine Or.inl ⟨v, hv, ?_⟩
      rw [← hve]; exact hfa v hv
    · refine Or.inr ⟨v, by rw [htr]; exact hv, ?_⟩
      rw [← hve]; exact hfb v ⟨hv.1, hv.2.trans htm.2.le⟩
  have hzK : z ∈ localRec_Kpre Ψ j w := by
    refine ⟨y, ⟨pt y, ⟨mem_image_of_mem pt hbase, htrace⟩, rfl⟩, ?_⟩
    change diskCode j (diskBack j z) = z
    exact hcode.2.2.2.2.2 hz.1
  exact hz.2 ⟨hz.1, Or.inl (subset_closure hzK)⟩

end IGBlueprint.Lib.N27_4
