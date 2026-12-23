import IGBlueprint.Lib.N47_2FinStb
import IGBlueprint.Lib.N47_2FinEdg
import IGBlueprint.Lib.N47_2FinPas
import IGBlueprint.Lib.N60_4FinDefs

/-!
# Node 60.4: `FillStep`

After a late cut `σ` the new piece `J = X[σ,τ]` is near the end `p`. It meets the filled path `F` only on its frontier, because later cuts
have their tip on the frontier. The walks run backwards on `X`, so the initial pieces of the two walks up to the last point on `J` are near
`p` too; they are connected and contain `F ∩ J`. By the theorem of Janiszewski the fill of `F ∪ J` is `F` with something near `p`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 fill_eq fill_union fill_mono subset_fill isClosed_fill compl_fill frontier_eq_rim prefix_first first_run prec_iff)

local notation "I" => unitInterval

variable {X : Curve} {W : BankPair} {K : ℝ}

/-- The closed disk around `c` on the sphere. -/
def disk (c : ℂ) (r : ℝ) : Set Sph := pt '' closedBall c r

theorem disk_isClosed (c : ℂ) (r : ℝ) : IsClosed (disk c r) :=
  ((isCompact_closedBall c r).image OnePoint.continuous_coe).isClosed

theorem disk_pole (c : ℂ) (r : ℝ) : pole ∉ disk c r := by
  rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h

theorem disk_out (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : IsPreconnected (disk c r)ᶜ := by
  have h := N47_2Fin.out_conn c hr
  convert h using 1
  ext z
  induction z using OnePoint.rec with
  | infty => exact ⟨fun _ => Or.inl rfl, fun _ => disk_pole c r⟩
  | coe z =>
    constructor
    · intro hz; exact Or.inr ⟨z, fun h1 => hz ⟨z, h1, rfl⟩, rfl⟩
    · rintro (h1 | ⟨w, hw, h1⟩)
      · exact absurd h1 (OnePoint.coe_ne_infty _)
      · rintro ⟨v, hv, h2⟩
        exact hw (OnePoint.coe_injective (h1.trans h2.symm) ▸ hv)

theorem fill_disk (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : planarFill (disk c r) = disk c r :=
  fill_eq (disk_isClosed c r) (disk_out c hr) (disk_pole c r) Subset.rfl (disk_isClosed c r).frontier_subset

theorem disk_nhds (c : ℂ) {r : ℝ} (hr : 0 < r) : pt c ∈ interior (disk c r) :=
  interior_maximal (image_mono ball_subset_closedBall) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    ⟨c, mem_ball_self hr, rfl⟩

/-- Every neighbourhood of a finite point contains a closed disk. -/
theorem disk_in {p : Sph} (hp : p ≠ pole) {O : Set Sph} (hO : IsOpen O) (h : p ∈ O) : ∃ r, 0 < r ∧ disk (value p) r ⊆ O := by
  have e := N47_2Fin.pt_value hp
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hO.preimage OnePoint.continuous_coe).mem_nhds (show value p ∈ pt ⁻¹' O by show pt (value p) ∈ O; rwa [e]))
  exact ⟨r, hr, image_subset_iff.2 hb⟩

theorem fill_idem {A : Set Sph} (hA : IsClosed A) (hp : pole ∉ planarFill A) : planarFill (planarFill A) = planarFill A := by
  have h := isClosed_fill hA
  refine fill_eq h ?_ hp Subset.rfl h.frontier_subset
  rw [compl_fill]; exact isPreconnected_connectedComponentIn

/-- The part of the path up to `σ`. -/
theorem cut_trace (X : Curve) {σ : ℝ} (hσ : σ ∈ I) : (X.part 0 σ).trace = X.run '' Icc 0 σ := N15_1.trace_part X le_rfl hσ.1 hσ.2

theorem cut_finish (X : Curve) {σ : ℝ} (hσ : σ ∈ I) : (X.part 0 σ).finish = X.run σ := by
  have := N17_1Fin.part_run X hσ mem1
  rwa [mul_one] at this

theorem cut_start (X : Curve) {σ : ℝ} (hσ : σ ∈ I) : (X.part 0 σ).start = X.start := by
  have := N17_1Fin.part_run X hσ mem0
  rwa [mul_zero] at this

/-- The tip of a band is on the frontier of the filled path. -/
theorem tip_front (hW : W.bandLaw K X) : X.finish ∈ frontier (planarFill X.trace) := by
  rw [frontier_eq_rim hW]
  exact Or.inl ((hW.1.1 .left).2.1 ▸ run_mem _ mem0)

/-- **A later point of the path is not inside an earlier fill.** -/
theorem not_inside (hX : Fresh K X) {σ t : ℝ} (hσ : 0 ≤ σ) (h1 : σ < 1) (ht : t ∈ Icc σ 1) :
    X.run t ∉ interior (planarFill (X.part 0 σ).trace) := by
  intro hin
  have ho : IsOpen (X.run ⁻¹' interior (planarFill (X.part 0 σ).trace)) := isOpen_interior.preimage (N17_2Window.continuous_run X)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho t hin
  obtain ⟨a, b, ha, hab, hb1, hsub⟩ : ∃ a b : ℝ, σ ≤ a ∧ a < b ∧ b ≤ 1 ∧ Ioo a b ⊆ ball t ε := by
    rcases ht.2.lt_or_eq with h | h
    · refine ⟨t, min 1 (t + ε), ht.1, lt_min h (by linarith), min_le_left _ _, fun u hu => ?_⟩
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2, min_le_right 1 (t + ε)]⟩
    · refine ⟨max σ (t - ε), t, le_max_left _ _, max_lt (h ▸ h1) (by linarith), ht.2, fun u hu => ?_⟩
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1, le_max_right σ (t - ε)], by linarith [hu.2]⟩
  obtain ⟨σ', h', W', hW'⟩ := hX.dense a b (hσ.trans ha) hab hb1
  have m1 : σ' ∈ I := ⟨hσ.trans (ha.trans h'.1.le), h'.2.le.trans hb1⟩
  have hfr := tip_front hW'
  rw [cut_finish X m1] at hfr
  refine hfr.2 (interior_mono (fill_mono ?_) (hb (hsub h')))
  rw [cut_trace X ⟨hσ, h1.le⟩, cut_trace X m1]
  exact image_mono (Icc_subset_Icc le_rfl (ha.trans h'.1.le))

theorem band_pole (hW : W.bandLaw K X) : pole ∉ planarFill X.trace := N47_2Fin.pole_not_mem_fill ⟨_, tip_front hW⟩

theorem finite_disc {z : Sph} (h : z ∈ disc) : z ≠ pole := by
  rintro rfl; obtain ⟨v, -, e⟩ := h; exact OnePoint.coe_ne_infty _ e

theorem Fresh.ne (hX : Fresh K X) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : X.run t ≠ X.finish := fun e => by
  have h2 : t ∈ X.times X.finish := ⟨⟨h0, h1.le⟩, e⟩
  rw [hX.once, mem_singleton_iff] at h2
  exact h1.ne h2

theorem Fresh.fin (hX : Fresh K X) : X.finish ∈ disc :=
  (hX.sub (run_mem X mem1)).resolve_left fun e => hX.ne le_rfl one_pos e.symm

/-- **`FillStep`.** -/
theorem fillStep : FillStep := by
  intro K X hX O hO hpO
  have hrun := N17_2Window.continuous_run X
  have hpf := finite_disc hX.fin
  obtain ⟨r, hr, hrO⟩ := disk_in hpf hO hpO
  have hpr := disk_nhds (value X.finish) hr
  rw [N47_2Fin.pt_value hpf] at hpr
  set B := disk (value X.finish) r with hB
  have hBc : IsClosed B := disk_isClosed _ _
  -- a late time
  have late : ∀ N : Set Sph, IsOpen N → X.finish ∈ N → ∃ ρ ∈ Ico (0 : ℝ) 1, X.run '' Icc ρ 1 ⊆ N := fun N hN hpN => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hN.preimage hrun) 1 hpN
    refine ⟨max 0 (1 - ε / 2), ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine hb ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1, le_max_right 0 (1 - ε / 2)], by linarith [ht.2]⟩
  obtain ⟨ρ, hρ, hρB⟩ := late _ isOpen_interior hpr
  have hold : IsClosed (X.run '' Icc 0 ρ) := (isCompact_Icc.image hrun).isClosed
  have hpold : X.finish ∉ X.run '' Icc 0 ρ := by
    rintro ⟨t, ht, e⟩; exact hX.ne ht.1 (ht.2.trans_lt hρ.2) e
  obtain ⟨σ₀, hσ₀, hN⟩ := late _ (isOpen_interior.inter hold.isOpen_compl) ⟨hpr, hpold⟩
  refine ⟨σ₀, hσ₀, fun z hz => hrO (interior_subset (hN hz).1), ?_⟩
  rintro σ hσ ⟨W, hW⟩ τ hτ
  have mσ : σ ∈ I := ⟨hσ₀.1.trans hσ.1.le, hσ.2.le⟩
  have mτ : τ ∈ I := ⟨mσ.1.trans hτ.1, hτ.2⟩
  have hσ0 : 0 < σ := hσ₀.1.trans_lt hσ.1
  set Y := X.part 0 σ with hY
  set F := planarFill Y.trace with hF
  set J := X.run '' Icc σ τ with hJ
  have hFc : IsClosed F := isClosed_fill (N9_8.isClosed_trace _)
  have hJc : IsCompact J := isCompact_Icc.image hrun
  have hJN : J ⊆ interior B ∩ (X.run '' Icc 0 ρ)ᶜ := (image_mono (Icc_subset_Icc hσ.1.le hτ.2)).trans hN
  have hYt : Y.trace = X.run '' Icc 0 σ := cut_trace X mσ
  have hYf : Y.finish = X.run σ := cut_finish X mσ
  have h0 : ∀ s, (W s).run 0 = X.run σ := fun s => (hW.1.1 s).2.1.trans hYf
  have hσJ : X.run σ ∈ J := ⟨σ, ⟨le_rfl, hτ.1⟩, rfl⟩
  have hback := fun s => hW.1.2.2.2.2.2.2.1 s
  -- the last point of a walk on the new piece
  have hlast : ∀ s, ∃ r ∈ I, (W s).run r ∈ J ∧ ∀ r' ∈ I, (W s).run r' ∈ J → r' ≤ r := fun s => by
    have hc : IsCompact {r ∈ I | (W s).run r ∈ J} :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hJc.isClosed.preimage (N17_2Window.continuous_run (W s)))) fun r hr => hr.1
    obtain ⟨r, hr, hm⟩ := hc.exists_isGreatest ⟨0, mem0, (h0 s).symm ▸ hσJ⟩
    exact ⟨r, hr.1, hr.2, fun r' h1 h2 => hm ⟨h1, h2⟩⟩
  choose e he heJ hemax using hlast
  set A : Set Sph := ⋃ s, (W s).run '' Icc 0 (e s) with hA
  haveI : Finite Side := Finite.of_surjective (fun b : Bool => if b then Side.left else .right) fun s => by
    cases s; exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun s => (isCompact_Icc.image (N17_2Window.continuous_run (W s))).isClosed
  have hAconn : IsPreconnected A :=
    isPreconnected_iUnion ⟨X.run σ, mem_iInter.2 fun s => ⟨0, ⟨le_rfl, (he s).1⟩, h0 s⟩⟩ fun s =>
      isPreconnected_Icc.image _ (N17_2Window.continuous_run (W s)).continuousOn
  have hWF : ∀ s, (W s).trace ⊆ F := fun s => (hback s).1.trans (subset_fill _)
  have hAF : A ⊆ F := iUnion_subset fun s => (image_mono (Icc_subset_Icc le_rfl (he s).2)).trans (hWF s)
  have hAB : A ⊆ B := by
    refine iUnion_subset fun s => ?_
    rintro _ ⟨r, hr, rfl⟩
    have mr : r ∈ I := ⟨hr.1, hr.2.trans (he s).2⟩
    have m1 := run_mem (W s) mr
    have m2 := run_mem (W s) (he s)
    have h1 := (((hback s).2 _ m1 _ m2).1 ((prec_iff (hW.1.1 s).1 mr (he s)).2 hr.2)).2.2
    have h2 := prefix_first mσ ((hback s).1 m1)
    have h3 := prefix_first mσ ((hback s).1 m2)
    have h4 : ρ < X.firstTime {(W s).run (e s)} := by
      by_contra hle
      exact (hJN (heJ s)).2 ⟨_, ⟨(N4_1.firstTime_mem _ _).1, not_lt.1 hle⟩, first_run h3.1⟩
    have h5 : ρ < X.firstTime {(W s).run r} := by
      rw [h2.2]; rw [h3.2] at h4; exact h4.trans_le (mul_le_mul_of_nonneg_left h1 hσ0.le)
    exact interior_subset (hρB ⟨_, ⟨h5.le, (N4_1.firstTime_mem _ _).2⟩, first_run h2.1⟩)
  have hFJ : F ∩ J ⊆ A := by
    rintro _ ⟨hk, t, ht, rfl⟩
    have h1 : X.run t ∈ W.rim := by
      rw [← frontier_eq_rim hW, hFc.frontier_eq]
      exact ⟨hk, not_inside hX hσ0.le hσ.2 ⟨ht.1, ht.2.trans hτ.2⟩⟩
    have h2 : ∃ s, X.run t ∈ (W s).trace := h1.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨s, q, hq, e'⟩ := h2
    exact mem_iUnion.2 ⟨s, q, ⟨hq.1, hemax s q hq (e' ▸ ⟨t, ht, rfl⟩)⟩, e'⟩
  have hJA : J ∪ A ⊆ B := union_subset (fun z hz => interior_subset (hJN hz).1) hAB
  have hmeet : F ∩ (J ∪ A) = A := by
    rw [inter_union_distrib_left, inter_eq_self_of_subset_right hAF]
    exact union_eq_self_of_subset_left hFJ
  have hpF : pole ∉ F := band_pole hW
  have hpB : pole ∉ B := disk_pole _ _
  have hun := fill_union hFc (hJc.isClosed.union hAc) hpF (fun h => hpB (hJA h)) (by rw [hmeet]; exact hAconn)
  have hsub : (X.part 0 τ).trace ⊆ F ∪ (J ∪ A) := by
    rw [cut_trace X mτ]
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t σ with h | h
    · exact Or.inl (subset_fill _ (hYt ▸ ⟨t, ⟨ht.1, h⟩, rfl⟩))
    · exact Or.inr (Or.inl ⟨t, ⟨h, ht.2⟩, rfl⟩)
  rintro z ⟨hz, hzO⟩
  have h1 := fill_mono hsub hz
  rw [hun, fill_idem (N9_8.isClosed_trace _) hpF] at h1
  refine h1.resolve_right fun h2 => hzO (hrO ?_)
  have := fill_mono hJA h2
  rwa [hB, fill_disk _ hr.le] at this

end IGBlueprint.Lib.N60_4Fin
