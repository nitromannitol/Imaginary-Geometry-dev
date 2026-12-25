import IGBlueprint.Lib.N76_5Side
import IGBlueprint.Lib.N76_5FarKoebe

/-! Lemma 76.5, far field: the seam before an overlap loop. It does not return to its start, it
does not meet the side of the pole, and it stays inside the radius of the loop. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

variable {γ : ℝ} {D : BeadSequence} {A : Curve}

theorem upto_le_whole (n : ℕ) (s : Side) (x : ℝ) : upto γ D n s x ≤ whole γ D n s :=
  measure_mono (subset_univ _)

theorem whole_toReal_pos (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) :
    0 < (whole γ D n s).toReal := by
  have h1 := upto_strictMono C M n s (show (0 : ℝ) - 1 < 0 by norm_num)
  have h2 := ENNReal.toReal_mono (whole_lt_top C M n s).ne
    (upto_le_whole (γ := γ) (D := D) n s 0)
  have h3 : (0 : ℝ) ≤ (upto γ D n s (0 - 1)).toReal := ENNReal.toReal_nonneg
  change (upto γ D n s (0 - 1)).toReal < (upto γ D n s 0).toReal at h1
  linarith

theorem sideMass_downward_lt_top (C : Chain γ D A) (M : Maps D A) (n : ℕ) (s : Side) :
    sideMass γ D s (Ioc 0 (D n).1) < ⊤ := by
  rw [sideMass_Ioc C]
  exact ENNReal.add_lt_top.2 ⟨(before_ne_top C M n s).lt_top, whole_lt_top C M n s⟩

/-- An initial set of bead times of small mass on one side has small mass on the other. -/
theorem sideMass_small (C : Chain γ D A) (M : Maps D A) (s s' : Side) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ I : Set ℝ, I ⊆ Ioi 0 → (∀ t ∈ I, ∀ u, 0 < u → u ≤ t → u ∈ I) →
      sideMass γ D s I < ENNReal.ofReal δ → sideMass γ D s' I < ENNReal.ofReal ε := by
  set g : ℕ → ℝ≥0∞ := fun k => if (D k).1 ∈ Ioc 0 (D 0).1 then (D k).2.length γ s' univ else 0
    with hg
  have hsum : ∑' k, g k ≠ ⊤ := by
    refine ne_of_eq_of_ne (tsum_congr fun k => ?_) (sideMass_downward_lt_top C M 0 s').ne
    simp only [hg]
    split_ifs <;> rfl
  have h1 := ENNReal.tendsto_tsum_compl_atTop_zero hsum
  obtain ⟨F, hF⟩ := (h1.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  set G : Finset ℕ := insert 0 F with hG
  have hne : G.Nonempty := Finset.insert_nonempty 0 F
  set δ := G.inf' hne fun k => (whole γ D k s).toReal with hδ
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff hne).2 fun k _ => whole_toReal_pos C M k s
  refine ⟨δ, hδ0, fun I hI0 hI hs => ?_⟩
  have hnot : ∀ k ∈ G, (D k).1 ∉ I := by
    intro k hk hkI
    have h2 : whole γ D k s ≤ sideMass γ D s I := by
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum k)
      rw [if_pos hkI]
      rfl
    have h3 : ENNReal.ofReal δ ≤ whole γ D k s := by
      refine ENNReal.ofReal_le_of_le_toReal ?_
      exact Finset.inf'_le _ hk
    exact absurd ((h3.trans h2).trans_lt hs) (lt_irrefl _)
  refine lt_of_le_of_lt ?_ hF
  have h4 : ∑' k : {k // k ∉ F}, g k = ∑' k, ({k | k ∉ F} : Set ℕ).indicator g k :=
    tsum_subtype {k | k ∉ F} g
  rw [h4]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : (D k).1 ∈ I
  · rw [if_pos hk]
    have hkF : k ∉ F := fun h => hnot k (Finset.mem_insert_of_mem h) hk
    have hk0 : (D k).1 ∈ Ioc 0 (D 0).1 := by
      refine ⟨hI0 hk, le_of_not_ge fun h => ?_⟩
      exact hnot 0 (Finset.mem_insert_self 0 F) (hI _ hk _ (C.pos 0) h)
    rw [indicator_of_mem (show k ∈ {k | k ∉ F} from hkF)]
    simp only [hg, if_pos hk0]
    exact le_rfl
  · rw [if_neg hk]
    exact zero_le

/-- A pinch with one clock `0` has both clocks `0`. -/
theorem seamRelation_zero (C : Chain γ D A) (M : Maps D A) {x y : ℝ}
    (h : seamRelation γ D (Ioi 0) x y) : x = 0 ↔ y = 0 := by
  set S : Set (ℝ × ℝ) := {z : ℝ × ℝ | ∃ n, (D n).1 ∈ Ioi (0 : ℝ) ∧
    (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))} with hS
  change (x, y) ∈ closure S at h
  have shape : ∀ z ∈ S, ∃ I : Set ℝ, I ⊆ Ioi 0 ∧ (∀ t ∈ I, ∀ u, 0 < u → u ≤ t → u ∈ I) ∧
      (∀ s, sideMass γ D s I < ⊤) ∧ z = beadTotals γ D I := by
    rintro z ⟨n, -, e | e⟩
    · refine ⟨Ioo 0 (D n).1, fun t ht => ht.1, fun t ht u hu hut => ⟨hu, hut.trans_lt ht.2⟩, fun s => ?_, e⟩
      rw [sideMass_Ioo C]
      exact (before_ne_top C M n s).lt_top
    · exact ⟨Ioc 0 (D n).1, fun t ht => ht.1, fun t ht u hu hut => ⟨hu, hut.trans ht.2⟩,
        fun s => sideMass_downward_lt_top C M n s, e⟩
  have nonneg : (x, y) ∈ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} := by
    refine closure_minimal (fun z hz => ?_)
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_const continuous_snd)) h
    obtain ⟨I, -, -, -, rfl⟩ := shape z hz
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
  have key : ∀ (s s' : Side) (p q : ℝ × ℝ → ℝ), Continuous p → Continuous q →
      (∀ I, p (beadTotals γ D I) = (sideMass γ D s I).toReal) →
      (∀ I, q (beadTotals γ D I) = (sideMass γ D s' I).toReal) →
      p (x, y) = 0 → 0 ≤ q (x, y) → q (x, y) = 0 := by
    intro s s' p q hp hq ep eq h0 hq0
    by_contra hne
    have hpos : 0 < q (x, y) := lt_of_le_of_ne hq0 (Ne.symm hne)
    obtain ⟨δ, hδ, hsm⟩ := sideMass_small C M s s' (half_pos hpos)
    have ho : IsOpen {z : ℝ × ℝ | p z < δ ∧ q (x, y) / 2 < q z} :=
      (isOpen_lt hp continuous_const).inter (isOpen_lt continuous_const hq)
    obtain ⟨z, ⟨hz1, hz2⟩, hzS⟩ := mem_closure_iff.1 h _ ho
      (show p (x, y) < δ ∧ q (x, y) / 2 < q (x, y) from ⟨h0 ▸ hδ, half_lt_self hpos⟩)
    obtain ⟨I, hI0, hI, hfin, rfl⟩ := shape z hzS
    rw [ep] at hz1
    rw [eq] at hz2
    have h5 := hsm I hI0 hI ((ENNReal.lt_ofReal_iff_toReal_lt (hfin s).ne).2 hz1)
    rw [ENNReal.lt_ofReal_iff_toReal_lt (hfin s').ne] at h5
    exact lt_asymm h5 hz2
  exact ⟨fun hx => key .left .right Prod.fst Prod.snd continuous_fst continuous_snd
      (fun _ => rfl) (fun _ => rfl) hx nonneg.2,
    fun hy => key .right .left Prod.snd Prod.fst continuous_snd continuous_fst
      (fun _ => rfl) (fun _ => rfl) hy nonneg.1⟩

/-- The seam does not return to its start. -/
theorem run_ne_zero (C : Chain γ D A) (M : Maps D A) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    A.run t ≠ pt 0 := by
  intro e
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have c0 : clk γ D 0 = 0 := (C.seam.1 .left).2.2.1
  have e' : A.run t = A.run 0 := e.trans C.start.symm
  have h1 := (C.seam.2.2.2 t ht' 0 h0).1 e'
  change Relation.EqvGen (seamRelation γ D (Ioi 0)) (clk γ D t) (clk γ D 0) at h1
  have h2 : ∀ a b, Relation.EqvGen (seamRelation γ D (Ioi 0)) a b → (a = 0 ↔ b = 0) := by
    intro a b h
    induction h with
    | rel a b h => exact seamRelation_zero C M h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  have h3 := (h2 _ _ h1).2 c0
  have h4 := clk_mono C h0 ht' ht.1
  rw [c0, h3] at h4
  exact lt_irrefl _ h4

namespace Side₀

variable {n₀ : ℕ} {x₀ : ℝ} {xs : Side → ℝ} (S : Side₀ γ D A n₀ x₀ xs)

/-- The seam before the loop does not meet the side of the pole. -/
theorem past_off_side {s : ℝ} (hs : s ∈ Icc 0 S.t₀) : A.run s ∉ S.side := by
  rintro (⟨τ, hτ, e⟩ | h)
  · exact S.no_cross hτ hs e
  obtain ⟨n, -, h⟩ := mem_iUnion₂.1 h
  have h1 := famI_image (n₀ := n₀) (xs := xs) S.M n h
  obtain ⟨p, -, ep⟩ := S.M.comp n
  rw [ep] at h1
  have h2 := connectedComponentIn_subset _ _ h1
  exact h2 ⟨s, ⟨hs.1, hs.2.trans S.t_mem.2.le⟩, rfl⟩

/-- The seam before the loop stays inside the radius of the loop. -/
theorem past_radius {R : ℝ} (hR : 0 ≤ R) (hloop : ∀ w : ℂ, pt w ∈ S.loop → ‖w‖ ≤ R)
    (hpole : pole ∉ S.loop) {s : ℝ} (hs : s ∈ Icc 0 S.t₀) (w : ℂ) (hw : A.run s = pt w) :
    ‖w‖ ≤ R := by
  by_contra h
  rw [not_le] at h
  set E : Set ℂ := outer R with hE
  have hEc : IsPreconnected E := isPreconnected_outer hR
  have hinf : pole ∈ closure (pt '' E) := by
    refine mem_closure_of_tendsto (b := cocompact ℂ)
      (f := pt) (show Tendsto pt (cocompact ℂ) (𝓝 pole) by
      have h := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h
      exact h) ?_
    have h1 : ∀ᶠ z in cocompact ℂ, R < ‖z‖ := tendsto_norm_cocompact_atTop.eventually_gt_atTop R
    exact h1.mono fun z hz => mem_image_of_mem _ hz
  have hO : IsPreconnected (insert pole (pt '' E)) :=
    (hEc.image pt OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hinf subset_closure)
  have hsub : insert pole (pt '' E) ⊆ S.loopᶜ := by
    rintro q (rfl | ⟨z, hz, rfl⟩)
    · exact hpole
    · exact fun hc => absurd (hloop z hc) (not_le.2 hz)
  have h2 := hO.subset_connectedComponentIn (mem_insert _ _) hsub
  rw [S.component_eq] at h2
  exact S.past_off_side hs (h2 (mem_insert_of_mem _ ⟨w, h, hw.symm⟩))

end Side₀

end IGBlueprint.Lib.N76_5Tail
