import IGBlueprint.Lib.N69_4FinOrg
import IGBlueprint.Lib.N69_1FinGeo

/-!
# Node 69.4: helper facts for the assembly

* `agree_*`: initial agreement of parts of curves.
* `cut_unique`, `gap_path`: a contact cuts the lift; a simple path on the lift from the exit to the entry of a gap stays in the closed gap.
* `read_congr`: `precedingRead` at `x` only depends on the paths up to `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (arcF arc_clock ord_bk ord_once ord_gap after_contact)
open IGBlueprint.Lib.N60_4Fin (run_cont Bk ft ft_mem)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)

local notation "I" => unitInterval

section Agree

variable {A B C O Y : Curve} {Φ : SphereMap}

theorem pre_trans (h1 : A.Prefix B) (h2 : B.Prefix C) : A.Prefix C := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, unitInterval.mul_mem ht hs, (N1_1.part_part C ht hs).symm⟩

theorem pre_total (h1 : A.Prefix C) (h2 : B.Prefix C) : A.Prefix B ∨ B.Prefix A := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  have key : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (C.part 0 s).Prefix (C.part 0 t) := fun s hs t ht h => by
    rcases ht.1.eq_or_lt with h0 | h0
    · have : s = t := le_antisymm h (h0 ▸ hs.1)
      rw [this]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩
    · have hm : s / t ∈ I := ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 h⟩
      exact ⟨s / t, hm, by rw [N1_1.part_part C ht hm, mul_div_cancel₀ _ h0.ne']⟩
  rcases le_total s t with h | h
  exacts [Or.inl (key s hs t ht h), Or.inr (key t ht s hs h)]

/-- Agreement passes to a longer curve. -/
theorem agree_up (h : A.initialAgreement O) (hp : A.Prefix C) : C.initialAgreement O := by
  obtain ⟨b, h1, h2, h3⟩ := h; exact ⟨b, h1, pre_trans h2 hp, h3⟩

/-- Agreement passes to an initial part. -/
theorem agree_down (h : C.initialAgreement O) (hp : A.Prefix C) (hn : A.Nontrivial) : A.initialAgreement O := by
  obtain ⟨b, h1, h2, h3⟩ := h
  rcases pre_total hp h2 with h4 | h4
  · exact ⟨A, hn, ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩, pre_trans h4 h3⟩
  · exact ⟨b, h1, h4, h3⟩

theorem map_prefix (hc : ContinuousOn Φ Y.trace) {a : ℝ} (ha : a ∈ I) : ((Y.part 0 a).map Φ).Prefix (Y.map Φ) := by
  have g : ContinuousOn (Φ ∘ Y.run) (Icc 0 1) := hc.comp (run_cont Y).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨μ, m0, m1, m2, -⟩ := arc_clock (G := Φ ∘ Y.run) zero_lt_one g
  have h1 := m2 0 a le_rfl ha.1 ha.2
  have h2 := (m2 a 1 ha.1 ha.2 le_rfl).1
  rw [m0] at h1; rw [m1] at h2
  refine ⟨μ a, ⟨h1.1, h2⟩, ?_⟩
  rw [show Y.map Φ = arcF (Φ ∘ Y.run) 0 1 from by unfold Curve.map arcF; congr 1; funext s; simp, h1.2]
  exact (N69_1Fin.arcF_map ha.1 (run_cont Y).continuousOn (g.mono (Icc_subset_Icc_right ha.2))).symm

theorem nontriv_part (hY : Y.Simple) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) : (Y.part a b).Nontrivial := by
  show (Y.part a b).trace.Nontrivial
  rw [N15_1.trace_part Y ha.1 hab.le hb.2]
  exact ⟨_, ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, _, ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, fun e => hab.ne (hY ha hb e)⟩

/-- The rest of a simple curve starts with each of its pieces. -/
theorem agree_between (hY : Y.Simple) {x z : Sph} (h : Y.precedes x z) (hne : x ≠ z) :
    (Y.after (Y.through {x})).initialAgreement (Y.between x z) := by
  have ha : Y.firstTime {x} ∈ I := N4_1.firstTime_mem _ _
  have hb : Y.firstTime {z} ∈ I := N4_1.firstTime_mem _ _
  have hab : Y.firstTime {x} < Y.firstTime {z} := h.2.2.lt_of_ne fun e => hne (by
    rw [← first_run h.1, ← first_run h.2.1, e])
  rw [N14_1.after_through_simple hY]
  unfold Curve.between
  set a := Y.firstTime {x}
  set b := Y.firstTime {z}
  obtain ⟨κ, k0, k1, k2, -⟩ := arc_clock (G := Y.run) (a := a) (c := 1) (hab.trans_le hb.2) (run_cont Y).continuousOn
  have h1 := k2 a b le_rfl hab.le hb.2
  have h2 := (k2 b 1 hab.le hb.2 le_rfl).1
  rw [k0] at h1; rw [k1] at h2
  exact ⟨Y.part a b, nontriv_part hY ha hb hab, ⟨κ b, ⟨h1.1, h2⟩, h1.2⟩, 1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩

end Agree

section Cut

variable {Z : BankPair} {X V : Curve} {C : Chamber} {x z : Sph}

/-- **A contact cuts the lift.** -/
theorem cut_unique (h : Z.ordered X) (hx : x ∈ Z.contacts) (h1 : z ∈ X.run '' Icc 0 (ft X x)) (h2 : z ∈ X.run '' Icc (ft X x) 1) : z = x := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, e⟩ := h2
  have hsI : s ∈ I := ⟨hs.1, hs.2.trans (ft_mem X x).2⟩
  have htI : t ∈ I := ⟨(ft_mem X x).1.trans ht.1, ht.2⟩
  have hxt := (ord_bk h).sub hx.1
  by_cases hn : X.run s ∈ Z.contacts
  · have e1 := ord_once h hn hsI rfl
    have e2 := ord_once h hn htI e
    have e3 : s = ft X x := le_antisymm hs.2 (by rw [e1, ← e2]; exact ht.1)
    rw [e3]; exact first_run hxt
  · obtain ⟨C, hC, h3⟩ := ord_gap h hsI hn
    have a1 := h3 s hsI rfl
    have a2 := h3 t htI e
    exact absurd ((ord_bk h).free hC hx (a1.1.trans_le hs.2)) (not_le.2 (ht.1.trans_lt a2.2))

theorem arc_closed (X : Curve) {a b : ℝ} : IsClosed (X.run '' Icc a b) := (isCompact_Icc.image (run_cont X)).isClosed

/-- **A simple path on the lift from the exit to the entry of a gap stays in the closed gap.** -/
theorem gap_path (h : Z.ordered X) (hC : C ∈ Z.disks) (hV : V.Simple) (hsub : V.trace ⊆ X.trace) (hp : V.precedes C.leave C.enter) :
    (V.between C.leave C.enter).trace ⊆ closure C.U := by
  have hb := ord_bk h
  have hlt := hb.lt hC
  have me := ft_mem X C.enter
  have ml := ft_mem X C.leave
  have he : C.enter ∈ Z.contacts := hC.1
  have hl : C.leave ∈ Z.contacts := hC.2.1
  obtain ⟨a, ha, b, hb', hab, ea, eb⟩ := N15_8Fin.order_times hV hp (N47_2Fin.disk_ne hC)
  have hbt : (V.between C.leave C.enter).trace = V.run '' Icc a b := by
    unfold Curve.between
    rw [← ea, ← eb, N15_1.firstTime_run hV ha, N15_1.firstTime_run hV hb', N15_1.trace_part V ha.1 hab.le hb'.2]
  set N1 := X.run '' Icc 0 (ft X C.enter) with e1
  set N2 := X.run '' Icc (ft X C.enter) (ft X C.leave) with e2
  set N3 := X.run '' Icc (ft X C.leave) 1 with e3
  have hin : ∀ t ∈ Ioo a b, t ∈ I := fun t ht => ⟨ha.1.trans ht.1.le, ht.2.le.trans hb'.2⟩
  have hne : ∀ t ∈ Ioo a b, V.run t ≠ C.enter ∧ V.run t ≠ C.leave := fun t ht =>
    ⟨fun e => ht.2.ne (hV (hin t ht) hb' (e.trans eb.symm)), fun e => ht.1.ne' (hV (hin t ht) ha (e.trans ea.symm))⟩
  have h23 : N2 ⊆ X.run '' Icc (ft X C.enter) 1 := image_mono (Icc_subset_Icc_right ml.2)
  have h12 : N2 ⊆ X.run '' Icc 0 (ft X C.leave) := image_mono (Icc_subset_Icc_left me.1)
  have h3 : N3 ⊆ X.run '' Icc (ft X C.enter) 1 := image_mono (Icc_subset_Icc_left hlt.le)
  have hle1 : C.leave ∉ N1 := fun h1 => N47_2Fin.disk_ne hC (cut_unique h he h1 ⟨_, ⟨hlt.le, ml.2⟩, first_run (hb.sub hl.1)⟩)
  have hen3 : C.enter ∉ N3 := fun h1 => N47_2Fin.disk_ne hC (cut_unique h hl ⟨_, ⟨me.1, hlt.le⟩, first_run (hb.sub he.1)⟩ h1).symm
  set S := V.run '' Ioo a b with eS
  have hSc : IsPreconnected S := isPreconnected_Ioo.image _ (run_cont V).continuousOn
  have hcl : V.run '' Icc a b ⊆ closure S := by
    rw [← closure_Ioo hab.ne]; exact image_closure_subset_closure_image (run_cont V)
  have hcov : S ⊆ N1 ∪ (N2 ∪ N3) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, e⟩ := hsub ⟨t, hin t ht, rfl⟩
    rw [← e]
    rcases le_total s (ft X C.enter) with h1 | h1
    · exact Or.inl ⟨s, ⟨hs.1, h1⟩, rfl⟩
    rcases le_total s (ft X C.leave) with h2 | h2
    · exact Or.inr (Or.inl ⟨s, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, ⟨h2, hs.2⟩, rfl⟩)
  have hd1 : S ∩ (N1 ∩ (N2 ∪ N3)) = ∅ := eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨⟨t, ht, rfl⟩, h4, h5⟩ := hz
    exact (hne t ht).1 (cut_unique h he h4 (h5.elim (fun h => h23 h) fun h => h3 h))
  have hd2 : S ∩ (N2 ∩ N3) = ∅ := eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨⟨t, ht, rfl⟩, h4, h5⟩ := hz
    exact (hne t ht).2 (cut_unique h hl (h12 h4) h5)
  have hS2 : S ⊆ N2 := by
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hSc) N1 (N2 ∪ N3) (arc_closed X) ((arc_closed X).union (arc_closed X)) hcov hd1 with h4 | h4
    · exact absurd (closure_minimal h4 (arc_closed X) (hcl ⟨a, ⟨le_rfl, hab.le⟩, ea⟩)) hle1
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hSc) N2 N3 (arc_closed X) (arc_closed X) h4 hd2 with h5 | h5
    · exact h5
    · exact absurd (closure_minimal h5 (arc_closed X) (hcl ⟨b, ⟨hab.le, le_rfl⟩, eb⟩)) hen3
  rw [hbt]
  have hpt : (C.piece X).trace = N2 := N15_1.trace_part _ me.1 hlt.le ml.2
  exact (hcl.trans (closure_minimal hS2 (arc_closed X))).trans (hpt ▸ (h.2.2.2.2.2.1.1 C hC).2.2.2.2.1)

end Cut

theorem read_congr {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {W W' : HitProgram → Curve} {x : Sph}
    (h : ∀ p ∈ HitProgram.dictionary D, (W' p).through {x} = (W p).through {x} ∧ x ∈ (W' p).trace) (hr : precedingRead D K w u g W x) :
    precedingRead D K w u g W' x := by
  refine ⟨fun p hp => ?_, fun C hC hx => ?_⟩
  · have h1 := hr.1 p hp
    simp only [] at h1 ⊢
    rw [(h p hp).1]; exact ⟨(h p hp).2, h1.2⟩
  · obtain ⟨d, h1, h2, h3⟩ := hr.2 C hC hx
    refine ⟨d, h1, h2, fun p hp => ?_⟩
    have h4 := h3 p hp
    simp only [] at h4 ⊢
    rw [(h p hp).1]; exact h4

end IGBlueprint.Lib.N69_4Fin
