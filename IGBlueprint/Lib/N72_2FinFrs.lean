import IGBlueprint.Lib.N72_2FinDefs
import IGBlueprint.Lib.N72_2FinFrv
import IGBlueprint.Lib.N47_2FinPas

/-!
# Node 72.2: `FreshStep`

The band at a cut whose tip is a first visit is the limit band (`disc_limit`). The pieces go over by `passStep` of 47.2, the disks away from the tip
by `valid_tail`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N60_4Fin (cut_trace cut_finish cut_start cut_prefix ordered_homeo)
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen run_mem mem0 mem1 walk_closed mem_chalf passStep dth_roundIn)
open IGBlueprint (originalPieces)

local notation "I" => unitInterval

theorem mul_le_one' {a b : ℝ} (ha : a ≤ 1) (h0 : 0 ≤ b) (hb : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_mul ha hb h0 zero_le_one).trans_eq (mul_one 1)

theorem round_cdisc {x : Sph} (hx : x ∈ closure half) : round x ∈ closure disc := by
  rw [round_eq hx]; exact (dth_roundIn I_mem hx).1

theorem map_round {X : Curve} (hX : X.trace ⊆ closure half) : X.map (roundIn Complex.I) = X.map round :=
  StrongMarkov.map_congr_half (fun _ hx => (round_eq hx).symm) hX

/-- **`FreshStep`.** -/
theorem freshStep : FreshStep := by
  intro K w g z X T hK hw h0 hX hT hin hfirst hdn
  have hTI : T ∈ I := ⟨hT.1.le, hT.2⟩
  have hsub : ∀ {τ}, τ ∈ I → (X.part 0 τ).trace ⊆ closure half := fun {τ} hτ => by
    rw [cut_trace X hτ]; rintro _ ⟨r, hr, rfl⟩; exact hX ⟨r, ⟨hr.1, hr.2.trans hτ.2⟩, rfl⟩
  set X' := X.part 0 T with hX'
  have hR : X'.map (roundIn Complex.I) = X'.map round := map_round (hsub hTI)
  obtain ⟨α, hα⟩ := seenH round X'
  set Y := X'.map round with hY
  have hst : Y.start = pt (-1) := by rw [hα.start, hX', cut_start X hTI, h0, round_zero]
  have hYs : Y.trace ⊆ closure disc := by
    rw [hα.trace]; rintro _ ⟨x, hx, rfl⟩; exact round_cdisc (hsub hTI hx)
  have honce : Y.times Y.finish = {1} := by
    have h1 : X'.times X'.finish = {1} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem1, rfl⟩)
      rintro t ⟨ht, e⟩
      rw [hX', cut_finish X hTI, N17_1Fin.part_run X hTI ht] at e
      have h2 := N4_1.firstTime_le (c := X) (A := {X.run T}) ⟨mul_nonneg hT.1.le ht.1, mul_le_one' hT.2 ht.1 ht.2⟩ e
      rw [hfirst] at h2
      exact le_antisymm ht.2 (by by_contra h; nlinarith [hT.1, not_le.1 h])
    rw [hα.finish, hα.times (z := X'.finish) (run_mem X' mem1), h1, image_singleton, hα.one]
  have hpart : ∀ {t}, t ∈ I → Y.part 0 (α t) = (X.part 0 (T*t)).map round := fun {t} ht => by
    have := hα.part mem0 ht ht.1
    rwa [hα.zero, hX', N1_1.part_part X hTI ht] at this
  -- the cuts
  let P : ℝ → BankPair → Prop := fun ρ V => ∃ Q : Curve, ∃ Z₁ : BankPair, Shown K w g z Q Z₁ univ ∧ Q.map (roundIn Complex.I) = Y.part 0 ρ ∧
    Z₁.projected (roundIn Complex.I) = V
  have hP : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ σ ∈ Ioo a b, ∃ W : BankPair, W.bandLaw K (Y.part 0 σ) ∧ P σ W := by
    intro a b ha hab hb
    obtain ⟨a, ha', rfl⟩ := hα.surj ⟨ha, hab.le.trans hb⟩
    obtain ⟨b, hb', rfl⟩ := hα.surj ⟨ha.trans hab.le, hb⟩
    have hab' := (hα.mono.lt_iff_lt ha' hb').1 hab
    obtain ⟨τ, hτ, -, Z₁, hZ⟩ := hdn (T*a) (T*b) (mul_nonneg hT.1.le ha'.1) (mul_lt_mul_of_pos_left hab' hT.1)
      (mul_le_of_le_one_right hT.1.le hb'.2)
    have h1 : a < τ/T := (lt_div_iff₀ hT.1).2 (by rw [mul_comm]; exact hτ.1)
    have h2 : τ/T < b := (div_lt_iff₀ hT.1).2 (by rw [mul_comm]; exact hτ.2)
    have h3 : τ/T ∈ I := ⟨ha'.1.trans h1.le, h2.le.trans hb'.2⟩
    have h4 : T*(τ/T) = τ := mul_div_cancel₀ _ hT.1.ne'
    have h5 : τ ∈ I := h4 ▸ ⟨mul_nonneg hT.1.le h3.1, mul_le_one' hT.2 h3.1 h3.2⟩
    have h6 : (X.part 0 τ).map (roundIn Complex.I) = Y.part 0 (α (τ/T)) := by rw [hpart h3, h4]; exact map_round (hsub h5)
    refine ⟨α (τ/T), ⟨hα.mono ha' h3 h1, hα.mono h3 hb' h2⟩, Z₁.projected (roundIn Complex.I), ?_, X.part 0 τ, Z₁, hZ, h6, rfl⟩
    rw [← h6]; exact hZ.2.1
  obtain ⟨A, hA, hd, hl⟩ := disc_limit hst hYs honce P hP
  -- the band in the half-plane
  have ho := (ordered_homeo round.symm hA.1 (emb_round_symm fun _ hC => disks_disc hA.2.2.1 hC)).1
  rw [hY, map_symm] at ho
  have hZs : ∀ s, (A.projected round.symm s).trace ⊆ closure half := fun s => (ho.2.2.2.2.2.2.1 s).1.trans (hsub hTI)
  have hAe : (A.projected round.symm).projected (roundIn Complex.I) = A := by
    funext s
    exact (map_round (hZs s)).trans (symm_map round (A s))
  refine ⟨A.projected round.symm, ho, ?_⟩
  rw [hR, hAe]
  refine ⟨hA, ?_, ?_⟩
  · intro s a ha
    have hx : Y.finish ∉ a.trace := fun h => (ha.2.2.1 h).2 rfl
    have hn : a.traceᶜ ∈ 𝓝 Y.finish := (N19_2.isCompact_trace a).isClosed.isOpen_compl.mem_nhds hx
    obtain ⟨B, ⟨hB1, hB2⟩, hB3⟩ := (closed_nhds_basis Y.finish).mem_iff.1 hn
    obtain ⟨ρ, hρ, V, ⟨Q, Z₁, hZ, hQ, rfl⟩, k1, k2, k3⟩ := hl B (mem_interior_iff_mem_nhds.2 hB1)
    have hρI := Ioo_subset_Icc_self hρ
    have h1 := passStep Y (Y.part 0 ρ) B hB2 ⟨ρ, hρI, rfl⟩ k2 k3 (by rw [cut_finish Y hρI]; exact k1) s a ha
      (disjoint_left.2 fun y hy hyB => hB3 hyB hy)
    have h2 := hZ.2.2.1
    rw [hQ] at h2
    exact h2 s a h1
  · rintro C ⟨hC, hf⟩
    obtain ⟨ρ, hρ, V, hV, ⟨Q, Z₁, hZ, hQ, rfl⟩, hCV, hpc, ht⟩ := hd C hC hf
    obtain ⟨d, hd1, hd2⟩ := hZ.2.2.2 C ⟨hCV, mem_univ _⟩
    refine ⟨d, valid_tail (wlk_of hV ((cut_start Y (Ioo_subset_Icc_self hρ)).trans hst)) (wlk_of hA hst) hCV ht hd1, ?_⟩
    unfold drawn at hd2 ⊢
    rw [hQ, hpc] at hd2
    exact hd2

end IGBlueprint.Lib.N72_2Fin
