import IGBlueprint.Lib.N64_8FinFrm
import IGBlueprint.Lib.N64_8FinAcc

/-!
# Node 64.8: the traversal of a disk

`growStep`: every disk of a band in the frame of `Frame` has the clauses of `growth`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Kap liftC)

local notation "I" => unitInterval

/-- **The traversal of a disk**. -/
theorem growStep : GrowStep := by
  intro d C F f hv
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap f.whole f.gen
  obtain ⟨hC, hF⟩ := hv
  have hcov := (f.band.2.2.2.2.2.1.1 C hC).2
  have h := f.box hC k hF
  set j := Tra.mk d C F with hj
  set X := N64_6Fin.X d with hX
  have hXb : X.run (C.last X) = C.leave := N47_2Fin.first_run hcov.2.1
  have hv' := h.raw_valid
  have htime : ∀ ρ, j.time ρ = tm (C.first X) (C.last X) ρ := fun _ => rfl
  have hraw : j.raw = raw F X.run (C.first X) (C.last X) := rfl
  -- the radial time
  have hs : ∀ ρ, κ (ki κ (tm (C.first X) (C.last X) ρ)) = tm (C.first X) (C.last X) ρ := fun ρ => by
    have := tm_mem h.hab ρ
    exact k_ki k ⟨h.ha.trans this.1, this.2.trans_le h.hb⟩
  have hat : ∀ ρ, j.atGlobal ρ (ki κ (tm (C.first X) (C.last X) ρ)) := fun ρ => by
    show (X.part 0 (tm (C.first X) (C.last X) ρ)).map (coverDisk d.u) = _
    rw [← hs ρ, f.lift, arc_eq f.whole f.gen f.start k, ki_eq k]
  have huq : ∀ ρ s, j.atGlobal ρ s → s = ki κ (tm (C.first X) (C.last X) ρ) := fun ρ s h1 =>
    arc_inj f.whole f.gen (h1.symm.trans (hat ρ))
  have hrt : j.radialTime = fun ρ => ki κ (tm (C.first X) (C.last X) ρ) := funext fun ρ =>
    huq ρ _ (Classical.epsilon_spec (p := j.atGlobal ρ) ⟨_, hat ρ⟩)
  -- the first clause of `survives`
  have hsv : ∀ t ∈ Ico (C.first X) (C.last X), j.P '' j.V t = j.D t ∩ j.image := fun t ht => by
    obtain ⟨s, rfl⟩ := h.time_of k ht
    have h1 := h.survive k ht
    have h2 : κ s ≤ 1 := (k.lt s).le
    show coverIn d.u '' activeRegion C.U C.leave (X.part (C.first X) (κ s)).trace =
      activeRegion half (pt d.u) (coverIn d.u '' (X.part 0 (κ s)).trace) ∩ coverIn d.u '' C.U
    rw [N15_1.trace_part X h.ha ht.1 h2, N15_1.trace_part X le_rfl (kap_nonneg k s) h2, ← hXb]
    exact h1
  have hVU : ∀ t, j.V t ⊆ C.U := fun t => by
    show activeRegion C.U C.leave _ ⊆ C.U
    unfold activeRegion
    split_ifs
    · exact empty_subset _
    · exact fun x hx => hx.1.1
  obtain ⟨hdc, hdd⟩ := h.driven k
  refine ⟨h.hab, hcov, ⟨hsv, ?_⟩, hv', h.cap_strict k, h.cap_cont, h.cap_surj k, ?_, ?_, fun ρ => ⟨_, hat ρ, huq ρ⟩,
    Box.Wt F X.run (C.first X) (C.last X), hdc, hdd, fun ρ => ⟨h.hydro ρ, ?_⟩⟩
  · -- the second clause of `survives`
    have hne : (C.first X) ∈ Ico (C.first X) (C.last X) := ⟨le_rfl, h.hab⟩
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := fun t ht => mem_iInter₂.1 hx t ht
      have h1 := fun t ht => (hsv t ht).subset ⟨x, hx' t ht, rfl⟩
      exact ⟨mem_iInter₂.2 fun t ht => (h1 t ht).1, (h1 _ hne).2⟩
    · rintro ⟨hy, x, hx, rfl⟩
      refine ⟨x, mem_iInter₂.2 fun t ht => ?_, rfl⟩
      obtain ⟨x', hx', e⟩ := (hsv t ht).superset ⟨mem_iInter₂.1 hy t ht, x, hx, rfl⟩
      rwa [h.injU (hVU t hx') hx e] at hx'
  · rw [hrt]; intro ρ σ hρσ
    show ki κ _ < ki κ _
    rw [← k.mono.lt_iff_lt, hs, hs]; exact tm_strict h.hab hρσ
  · rw [hrt]
    exact (ki_cont k).comp_continuous tm_cont fun ρ => ⟨h.ha.trans (tm_mem h.hab ρ).1, (tm_mem h.hab ρ).2.trans_le h.hb⟩
  · -- the accessible point
    have hrρ : j.radialTime ρ = ki κ (tm (C.first X) (C.last X) ρ) := congrFun hrt ρ
    have e : j.inclusion ρ = Incl d.u (Fusion.r d) F (raw F X.run (C.first X) (C.last X)) ρ (ki κ (tm (C.first X) (C.last X) ρ)) := by
      funext G; unfold Tra.inclusion Tra.fromD; rw [hrρ]; rfl
    have hG : j.inclusion ρ (j.inc ρ) := by
      have h2 : ∃ G, j.inclusion ρ G := by rw [e]; exact ⟨_, h.incl k (hs ρ)⟩
      exact Classical.epsilon_spec h2
    have hG' : Incl d.u (Fusion.r d) F (raw F X.run (C.first X) (C.last X)) ρ (ki κ (tm (C.first X) (C.last X) ρ)) (j.inc ρ) := by rw [← e]; exact hG
    have h1 := h.acc k rfl (hs ρ) hG'
    rw [hXb] at h1
    refine ⟨hG, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, ?_, h1.2.2.2.2.2⟩
    rw [hrρ]; exact h1.2.2.2.2.1

end IGBlueprint.Lib.N64_8Fin
