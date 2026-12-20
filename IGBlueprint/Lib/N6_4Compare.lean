import IGBlueprint.Lib.N6_4OffWin
import IGBlueprint.Lib.N6_4FieldCorr
import IGBlueprint.Lib.N6_4Locality
import IGBlueprint.Lib.N5_3PhysicalHolder

/-! Node 6.4, the generic comparison lemma. A matched chart on the whole
half-plane whose real set misses only a closed interval of the left ray, on
which the source word carries no weight, carries the source chordal law to a law
absolutely continuous to the target chordal law. For each margin the reference
field comparison gives a pair coupling on the window off a rectangle around the
interval, the cap cover and the locality lemma give agreement of the chart image
on traces missing the rectangle, and the traces miss some rectangle a.s. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

/-- **The generic comparison lemma.** -/
theorem chordal_map_ac {k : ℝ} (hk : ordinary k) (h41 : N4_6.Launch41 k) {v w : Word}
    (hv : v.legal) (hw : w.legal) (hvr : v.ready) (hwr : w.ready)
    (he : ∀ s, v.cum s 0 = w.cum s 0) (M : MatchChart v w)
    (hf0 : M.f 0 = 0) (hΦp : M.Φ pole = pole) (hΦc : ContinuousOn M.Φ (closure half))
    (hWH : ∀ z ∈ QuantumZipper.H, z ∈ points M.W)
    {a b : ℝ} (hab : a < b) (hb0 : b < 0) (ha : a ∈ v.marks) (hb : b ∈ v.marks)
    (hcum : ∀ x ∈ Ioo a b, v.cum .left |x| = 0) (hcL : ∀ m ∈ v.left, a ≤ m.1)
    (hIc : ∀ x : ℝ, x ∉ Icc a b → x ∈ M.I)
    {R0 B : ℝ} (hfarA : ∀ ζ ∈ points M.W, R0 < ‖ζ‖ → |M.a ζ| ≤ B)
    (hfarF : ∀ K ⊆ QuantumZipper.H, IsCompact K → ∃ R1, ∀ ζ ∈ points M.W, R1 < ‖ζ‖ → M.f ζ ∉ K) :
    (chordal k v).map (fun c : Curve => c.map M.Φ) ≪ chordal k w := by
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (show 0 < -b by linarith)
  set D : ℕ → ℝ := fun n => 1 / (((n + N0 : ℕ) : ℝ) + 1) with hD
  have hDpos : ∀ n, 0 < D n := fun n => by positivity
  have hDb : ∀ n, b + D n < 0 := fun n => by
    have : D n ≤ 1 / ((N0 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith
  have key : ∀ n : ℕ, ∃ J : Measure ((Curve × HField) × (Curve × HField)),
      IsProbabilityMeasure J ∧ J.map Prod.fst ≪ paired k w ∧ J.map Prod.snd = paired k v ∧
      ∀ᵐ p ∂J, halfChord p.2.1 → halfChord p.1.1 → p.2.1.Simple → p.1.1.Simple →
        ∀ K : Set Sph, IsCompact K → p.2.1.trace ⊆ K → ContinuousOn M.Φ K → InjOn M.Φ K →
        p.2.1.trace ⊆ (fun z : ℂ => pt z) '' (points (offWin (a - D n) (b + D n) (D n)) ∪
          Complex.ofReal '' {x : ℝ | x ∉ Icc (a - D n) (b + D n)}) ∪ {pole} →
        p.2.1.map M.Φ = p.1.1 := by
    intro n
    have hd := hDpos n
    have hdb := hDb n
    set d := D n with hd'
    have hW'M : points (offWin (a - d) (b + d) d) ⊆ points M.W := fun z hz => hWH z hz.1
    obtain ⟨P, hP, hP1, hP2, hPrel⟩ := exists_field_coupling (k := k) (j := b + d / 2)
      (c := a - d / 2) hk.1 (by linarith) (by linarith) hv.1 hw.1
      (fun m hm => by linarith [hcL m hm]) M
      (W' := offWin (a - d) (b + d) d) (W'' := offWin (a - d / 2) (b + d / 2) (d / 2))
      (offWin_anti (by linarith) (by linarith) (by linarith)) (fun z hz => hWH z hz.1)
      (closure_offWin_sub (by linarith) (by linarith) (by linarith))
      (isConnected_offWin hd) (isConnected_offWin (by linarith))
      (lt_min (lt_min (by linarith) (by linarith)) hd)
      (dist_offWin (by linarith) (by linarith))
      (show 0 < -(b + d) by linarith) (near_zero_offWin hdb)
      (fun x hx => by
        rcases real_of_closure hd hx with h1 | h1
        · exact ⟨Or.inl (by linarith), real_near_offWin (p := a - d) (q := b + d) (p' := a - d / 2) (q' := b + d / 2) (h' := d / 2) (Or.inl h1)
            (by linarith) (by linarith)⟩
        · exact ⟨Or.inr (by linarith), real_near_offWin (p := a - d) (q := b + d) (p' := a - d / 2) (q' := b + d / 2) (h' := d / 2) (Or.inr h1)
            (by linarith) (by linarith)⟩)
      (fun x hx => by
        refine hIc x fun hm => ?_
        rcases real_of_closure (show 0 < d / 2 by linarith) hx with h1 | h1
        · linarith [hm.1]
        · linarith [hm.2])
      (R0 := max R0 (|a - d / 2| + |b + d / 2| + |d / 2|))
      (fun ζ hζ hn => far_offWin ζ hζ ((le_max_right _ _).trans_lt hn))
      (fun ζ hζ hn => hfarA ζ hζ ((le_max_left _ _).trans_lt hn)) hfarF
    obtain ⟨J, hJ, hJ1, hJ2, hJrel⟩ := exists_pair_coupling hk.1 hv.1 hw.1
      (W' := offWin (a - d) (b + d) d) (fun z hz => hz.1) (M.diff.mono hW'M)
      (M.inj.mono (hW'M.trans subset_union_left)) (M.maps.mono_left hW'M)
      ⟨M.lift.1.mono hW'M, fun z hz => M.lift.2 z (hW'M hz)⟩ hP hP1 hP2 hPrel
    set Mn := shrinkChart M (offWin (a - d) (b + d) d) {x : ℝ | x ∉ Icc (a - d) (b + d)} hW'M
      (fun x hx => hIc x fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩)
      isClosed_Icc.isOpen_compl collar_offWin with hMn
    obtain ⟨ι, hι, Cs, xs, ρs, ss, hCs, hfits, hcov⟩ := exists_cap_cover Mn
      (show b + d < 0 from hdb) hd (fun z hz hr => ⟨hz, hr⟩) (fun x hx => hx)
    refine ⟨J, hJ, hJ1, hJ2, ?_⟩
    exact ae_map_eq_of_cover hk h41 hv hw hvr hwr he Mn
      (fun h0 => by have := h0.2; linarith) hf0 (fun x hx hm => by have := hm.2; have : (0 : ℝ) < x := hx; linarith)
      hΦp hJ hJ1 (Measure.absolutelyContinuous_of_le hJ2.le) hJrel Cs xs ρs ss hCs hfits
      (fun z hz => hcov z hz.1 hz.2)
  choose J hJ hJ1 hJ2 hJa using key
  set U : (Curve × HField) × (Curve × HField) → Curve := fun p => p.2.1 with hUdef
  set V : (Curve × HField) × (Curve × HField) → Curve := fun p => p.1.1 with hVdef
  have hU : Measurable U := measurable_fst.comp measurable_snd
  have hV : Measurable V := measurable_fst.comp measurable_fst
  have hJU : ∀ n, (J n).map U = chordal k v := fun n => by
    have h : (J n).map U = ((J n).map Prod.snd).map Prod.fst :=
      (Measure.map_map measurable_fst measurable_snd).symm
    rw [h, hJ2 n, N15_6.paired_fst hk.1 hv.1]
  have hJV : ∀ n, (J n).map V ≪ chordal k w := fun n => by
    have h : (J n).map V = ((J n).map Prod.fst).map Prod.fst :=
      (Measure.map_map measurable_fst measurable_fst).symm
    rw [h, ← N15_6.paired_fst hk.1 hw.1]
    exact (hJ1 n).map measurable_fst
  have hmain := map_ac_of_joinings J hU hV hJU hJV
    (N14_1.aemeasurable_map_chordal hk.1 hv.1 hΦc) measurable_id
    (fun n => {c : Curve | Disjoint c.trace ((fun z : ℂ => pt z) '' rectN a b (n + N0))})
    (fun n => measurableSet_miss_rectN a b (n + N0))
    (by
      filter_upwards [ae_miss_Icc hk hv hvr hab hb0 ha hb hcum] with c hc
      obtain ⟨m, hm⟩ := exists_disjoint_rectN hc
      exact ⟨m, hm.mono_right (image_mono
        ((antitone_nat_of_succ_le (rectN_succ a b)) (Nat.le_add_right m N0)))⟩)
    (fun n => by
      have hvC : ∀ᵐ p ∂J n, (U p).Simple ∧ halfChord (U p) := by
        have h := N5_3.ae_legal_chord hk hv
        rw [← hJU n] at h
        exact ae_of_ae_map (p := fun c : Curve => c.Simple ∧ halfChord c) hU.aemeasurable h
      have hwC : ∀ᵐ p ∂J n, (V p).Simple ∧ halfChord (V p) :=
        ae_of_ae_map (p := fun c : Curve => c.Simple ∧ halfChord c) hV.aemeasurable
          ((hJV n).ae_le (N5_3.ae_legal_chord hk hw))
      have hvT : ∀ᵐ p ∂J n, (U p).trace ⊆ closure half := by
        have h := N3_2.ae_trace hk.1 hv.1
        rw [← hJU n] at h
        exact ae_of_ae_map (p := fun c : Curve => c.trace ⊆ closure half) hU.aemeasurable h
      filter_upwards [hJa n, hvC, hwC, hvT] with p hp hpv hpw hpt hA
      have hA' : Disjoint p.2.1.trace ((fun z : ℂ => pt z) '' rectN a b (n + N0)) := hA
      have hsub : p.2.1.trace ⊆ (fun z : ℂ => pt z) '' (points (offWin (a - D n) (b + D n) (D n)) ∪
          Complex.ofReal '' {x : ℝ | x ∉ Icc (a - D n) (b + D n)}) ∪ {pole} := by
        intro y hy
        have hyc := hpt hy
        induction y using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe z =>
          have hz : 0 ≤ z.im := N1_1.mem_closure_half hyc
          have hzR : z ∉ rectN a b (n + N0) := fun hr => Set.disjoint_left.1 hA' hy ⟨z, hr, rfl⟩
          refine Or.inl ⟨z, ?_, rfl⟩
          rcases hz.lt_or_eq with hz | hz
          · exact Or.inl ⟨hz, hzR⟩
          · refine Or.inr ⟨z.re, fun hre => hzR ⟨hre, ?_⟩, ?_⟩
            · rw [← hz]
              exact ⟨by linarith [hDpos n], (hDpos n).le⟩
            · exact Complex.ext (by simp) (by simp [hz])
      exact hp hpv.2 hpw.2 hpv.1 hpw.1 p.2.1.trace (N37_3.isCompact_trace _) subset_rfl
        (hΦc.mono hpt) ((injOn_chart M hΦp).mono (hsub.trans (union_subset_union_left _
          (image_mono (union_subset_union (fun z hz => hWH z hz.1) (image_mono fun x hx =>
            hIc x fun hm => hx ⟨by linarith [hm.1, hDpos n], by linarith [hm.2, hDpos n]⟩))))))
        hsub)
  rwa [Measure.map_id] at hmain

end IGBlueprint.Lib.N6_4
