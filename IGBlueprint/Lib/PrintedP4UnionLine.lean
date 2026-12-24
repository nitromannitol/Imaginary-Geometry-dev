import IGBlueprint.Lib.PrintedP4LineLocal

/-!
# The history of the boundary flow line at its entrance into an open set

`line_history`: for every open set `U` of the half plane, the capped boundary flow line, stopped when
it first enters `U`, is a function of the part of the field away from `U`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.PrintedIV.LineLocal
open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec6 IGBlueprint.Lib
open LQGMetric (DistOn TestOn CondIndepEv)

theorem line_history {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (u₀ : ℂ → ℝ)
    (hu₀ : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes u₀)
    (U : TopologicalSpace.Opens ℂ) (hUH : (U : Set ℂ) ⊆ QuantumZipper.H)
    (G : HField → HField) (hGm : Measurable G)
    (hd : InteractingSLE.GFF.IsMarkovDecomposition U InteractingSLE.upperHalfPlaneOpens
      (InteractingSLE.WholeField.centredField h u₀)
      (fun ω => G (InteractingSLE.WholeField.centredField h u₀ ω)) P)
    (m : ℕ) :
    ∃ (ηc : Ω → ℝ≥0 → ℂ) (F : HField → KHist), Measurable F ∧ (∀ ω, Continuous (ηc ω)) ∧
      (∀ t, Measurable fun ω => ηc ω t) ∧ (∀ ω, ηc ω 0 = x) ∧
      (∀ᵐ ω ∂P, ∀ s, ηc ω s = η ω (capTime m (ζ ω) s)) ∧
      ∀ᵐ ω ∂P, khistOf (pathCoord (ηc ω)) (cutLife (ζ ω) m) (firstEntrance U (pathCoord (ηc ω))) =
        F (InteractingSLE.LocalSets.markovCompl G
          (InteractingSLE.WholeField.centredField h u₀ ω)) := by
  set h₀ : Ω → HField := InteractingSLE.WholeField.centredField h u₀ with hh₀
  have hz : LQGMetric.IsZeroBoundaryGFF hWin h₀ P :=
    InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  have hh₀m : Measurable h₀ := hz.measurable
  have hcomplm : Measurable fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω) :=
    (InteractingSLE.LocalSets.measurable_markovCompl hGm).comp hh₀m
  obtain ⟨ηc, hc, hm, h0, -, hae, hcoord, hlife⟩ := exists_capped_version IGBlueprint.Lib.N14_3Strict.lemma75_closed
    hk.1 hk.2 hb hh hη u₀ (m : ℝ≥0)
  set Hm : Ω → KHist := fun ω =>
    khistOf (pathCoord (ηc ω)) (cutLife (ζ ω) m) (firstEntrance U (pathCoord (ηc ω)))
  have hloc := InteractingSLE.WholeField.retainedRangeEntranceStatement k hk.1 hk.2 b.value b.changes hb x φ P h
    hh η ζ hη u₀ hu₀ (m : ℝ≥0) ηc hc hm hae U G hUH hGm hd
  have havoid : ∀ ω, AvoidsUpTo (ηc ω) (firstEntrance U (pathCoord (ηc ω))) U := by
    intro ω s hs hsU
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [h0] at hsU
      have := hUH hsU
      change 0 < (x : ℂ).im at this
      simp at this
    have hopen : IsOpen (ηc ω ⁻¹' U) := U.isOpen.preimage (hc ω)
    obtain ⟨l, hl, hlu⟩ := exists_Ioc_subset_of_mem_nhds (hopen.mem_nhds hsU) ⟨0, pos_iff_ne_zero.2 hs0⟩
    obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ≥0, l < (q : ℝ≥0) ∧ (q : ℝ≥0) < s := by
      obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_dyad ((l + s) / 2))).1 l
        (left_lt_add_div_two.2 hl)).exists
      exact ⟨_, hn, (dyad_le _ _).trans_lt (add_div_two_lt_right.2 hl)⟩
    have h1 : firstEntrance U (pathCoord (ηc ω)) ≤ ((q : ℝ≥0) : ℝ≥0∞) :=
      iInf₂_le q (show ηc ω q ∈ U from hlu ⟨hq1, hq2.le⟩)
    exact absurd (hs.trans h1) (not_le.2 (ENNReal.coe_lt_coe.2 hq2))
  -- the history is a measurable function of the centred field
  choose f hf hfe using fun q : ℚ≥0 => hcoord q
  obtain ⟨fl, hfl, hfle⟩ := hlife
  set Φ : HField → KHist := fun g =>
    khistOf (fun q => f q g) (fl g) (firstEntrance U fun q => f q g)
  have hΦ : Measurable Φ := by
    have h1 : Measurable fun g : HField => fun q => f q g := measurable_pi_iff.2 hf
    have h2 : Measurable fun g : HField => firstEntrance U fun q => f q g :=
      (measurable_firstEntrance U.isOpen.measurableSet).comp h1
    exact (measurable_histOf.comp (h2.prodMk h1)).prodMk (measurable_lifeRec.comp (hfl.prodMk h2))
  have hHΦ : ∀ᵐ ω ∂P, Hm ω = Φ (h₀ ω) := by
    filter_upwards [ae_all_iff.2 hfe, hfle] with ω h1 h2
    have h3 : pathCoord (ηc ω) = fun q => f q (h₀ ω) := funext h1
    simp only [Hm, Φ]
    rw [h3, h2]
  have hknown : ∀ B, MeasurableSet B → Known P (observed (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω))) (Hm ⁻¹' B) := by
    intro B hB
    have hsplit : MeasurableSet[MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω))
        inferInstance ⊔ MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance] (h₀ ⁻¹' (Φ ⁻¹' B)) := by
      refine (show Measurable[MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω))
          inferInstance ⊔ MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance] h₀ from ?_) (hΦ hB)
      refine (@LQGMetric.measurable_distOn_iff _ Ω (MeasurableSpace.comap
        (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance ⊔
        MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance) _).2 fun ψ => ?_
      have e : (fun ω => h₀ ω ψ) = fun ω =>
          InteractingSLE.LocalSets.markovCompl G (h₀ ω) ψ + G (h₀ ω) ψ := by
        funext ω
        show h₀ ω ψ = (h₀ ω ψ - G (h₀ ω) ψ) + G (h₀ ω) ψ
        ring
      rw [e]
      refine Measurable.add ?_ ?_
      · exact (LQGMetric.measurable_distOn_apply ψ).comp
          ((comap_measurable _).mono le_sup_left le_rfl)
      · exact (LQGMetric.measurable_distOn_apply ψ).comp
          ((comap_measurable _).mono le_sup_right le_rfl)
    have ha : MeasurableSet[markedHistSigma {ω | AvoidsUpTo (ηc ω) (firstEntrance U (pathCoord (ηc ω))) U} Hm]
        (Hm ⁻¹' B) := by
      refine MeasurableSpace.measurableSet_generateFrom ⟨B, hB, ?_⟩
      rw [eq_univ_of_forall (s := {ω | AvoidsUpTo (ηc ω) (firstEntrance U (pathCoord (ηc ω))) U}) havoid,
        univ_inter]
    have hae' : (Hm ⁻¹' B) =ᵐ[P] h₀ ⁻¹' (Φ ⁻¹' B) := by
      filter_upwards [hHΦ] with ω h1
      show (Hm ω ∈ B) = (Φ (h₀ ω) ∈ B)
      rw [h1]
    have hci : ∀ b, MeasurableSet[MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance] b →
        P[(h₀ ⁻¹' (Φ ⁻¹' B) ∩ b).indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance] =ᵐ[P]
          fun x => (P[(h₀ ⁻¹' (Φ ⁻¹' B)).indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance]) x *
            (P[b.indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance]) x := by
      intro b hb
      have e1 : (Hm ⁻¹' B ∩ b).indicator (fun _ => (1 : ℝ)) =ᵐ[P]
          (h₀ ⁻¹' (Φ ⁻¹' B) ∩ b).indicator (fun _ => (1 : ℝ)) :=
        indicator_ae_eq_of_ae_eq_set (hae'.inter (Filter.EventuallyEq.refl _ b))
      have e2 : (Hm ⁻¹' B).indicator (fun _ => (1 : ℝ)) =ᵐ[P]
          (h₀ ⁻¹' (Φ ⁻¹' B)).indicator (fun _ => (1 : ℝ)) := indicator_ae_eq_of_ae_eq_set hae'
      filter_upwards [hloc _ b ha hb, condExp_congr_ae e1, condExp_congr_ae e2] with x h1 h2 h3
      rw [← h2, ← h3]
      exact h1
    obtain ⟨g, hg, hge⟩ := known_of_condIndep hcomplm.comap_le (hGm.comp hh₀m).comap_le hci hsplit
    refine ⟨_, hg, ?_⟩
    filter_upwards [hae', hge] with ω h1 h2
    exact (iff_of_eq h1).trans h2
  obtain ⟨F, hF, hFe⟩ := exists_factor hknown
  exact ⟨ηc, F, hF, hc, hm, h0, hae, hFe⟩

/-- The boundary flow line up to any time before it enters `U` is read from the field away from `U`:
one Borel function gives the entrance time, another gives the line stopped at a time `s` not after it. -/
theorem line_read {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (u₀ : ℂ → ℝ)
    (hu₀ : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes u₀)
    (U : TopologicalSpace.Opens ℂ) (hUH : (U : Set ℂ) ⊆ QuantumZipper.H)
    (G : HField → HField) (hGm : Measurable G)
    (hd : InteractingSLE.GFF.IsMarkovDecomposition U InteractingSLE.upperHalfPlaneOpens
      (InteractingSLE.WholeField.centredField h u₀)
      (fun ω => G (InteractingSLE.WholeField.centredField h u₀ ω)) P) :
    ∃ (T : HField → ℝ≥0∞) (R : HField × ℝ≥0∞ → ℝ≥0∞ × (ℚ≥0 → ℂ)), Measurable T ∧ Measurable R ∧
      ∀ᵐ ω ∂P,
        T (InteractingSLE.LocalSets.markovCompl G (InteractingSLE.WholeField.centredField h u₀ ω)) =
          firstEntrance U (fun q : ℚ≥0 => η ω (min ((q : ℝ≥0) : ℝ≥0∞) (ζ ω)).toNNReal) ∧
        ∀ s : ℝ≥0∞,
          s ≤ T (InteractingSLE.LocalSets.markovCompl G (InteractingSLE.WholeField.centredField h u₀ ω)) →
          R (InteractingSLE.LocalSets.markovCompl G (InteractingSLE.WholeField.centredField h u₀ ω), s) =
            linePast η ζ s ω := by
  choose ηc F hF hc hm h0 hae hFe using fun m : ℕ =>
    line_history P k x φ hk b hb h hh η ζ hη u₀ hu₀ U hUH G hGm hd m
  set Z : Ω → HField := fun ω =>
    InteractingSLE.LocalSets.markovCompl G (InteractingSLE.WholeField.centredField h u₀ ω) with hZ
  set T : HField → ℝ≥0∞ := fun y => ⨅ m : ℕ, (F m y).1.1 with hT
  set L : HField × ℝ≥0∞ → ℝ≥0∞ := fun p =>
    ⨅ m : ℕ, if (F m p.1).2 ≤ p.2 then (F m p.1).2 else ⊤ with hL
  set V : HField × ℝ≥0∞ → ℚ≥0 → ℂ := fun p q =>
    limUnder atTop fun n => (F ⌈q⌉₊ p.1).1.2 (dyad n (min ((q : ℝ≥0) : ℝ≥0∞) p.2).toNNReal) with hV
  have hTm : Measurable T := Measurable.iInf fun m => measurable_fst.comp (measurable_fst.comp (hF m))
  have hLm : Measurable L := Measurable.iInf fun m => by
    have h1 : Measurable fun p : HField × ℝ≥0∞ => (F m p.1).2 :=
      measurable_snd.comp ((hF m).comp measurable_fst)
    exact Measurable.ite (measurableSet_le h1 measurable_snd) h1 measurable_const
  have hVm : Measurable V := by
    refine measurable_pi_iff.2 fun q => ?_
    refine (StronglyMeasurable.limUnder (l := atTop) fun n => Measurable.stronglyMeasurable ?_).measurable
    have h1 : Measurable fun p : HField × ℕ => (F ⌈q⌉₊ p.1).1.2 ((p.2 : ℚ≥0) / 2 ^ n) :=
      measurable_from_prod_countable_left fun j => by
        show Measurable fun y => (F ⌈q⌉₊ y).1.2 ((j : ℚ≥0) / 2 ^ n)
        exact (measurable_pi_apply ((j : ℚ≥0) / 2 ^ n)).comp
          (measurable_snd.comp (measurable_fst.comp (hF ⌈q⌉₊)))
    have h2 : Measurable fun p : HField × ℝ≥0∞ =>
        ⌊(min ((q : ℝ≥0) : ℝ≥0∞) p.2).toNNReal * 2 ^ n⌋₊ :=
      Nat.measurable_floor.comp
        ((ENNReal.measurable_toNNReal.comp (measurable_const.min measurable_snd)).mul_const _)
    exact h1.comp (measurable_fst.prodMk h2)
  refine ⟨T, fun p => (L p, V p), hTm, hLm.prodMk hVm, ?_⟩
  filter_upwards [ae_all_iff.2 hae, ae_all_iff.2 hFe] with ω hae' hFe'
  have hF1 : ∀ m, (F m (Z ω)).1.1 = firstEntrance U (pathCoord (ηc m ω)) := fun m => by
    rw [← hFe' m]; rfl
  have hF2 : ∀ (m : ℕ) (q : ℚ≥0), ((q : ℝ≥0) : ℝ≥0∞) ≤ firstEntrance U (pathCoord (ηc m ω)) →
      (F m (Z ω)).1.2 q = ηc m ω q := fun m q hq => by
    rw [← hFe' m]
    exact if_pos hq
  have hF3 : ∀ m : ℕ, (F m (Z ω)).2 =
      lifeRec (cutLife (ζ ω) m) (firstEntrance U (pathCoord (ηc m ω))) := fun m => by
    rw [← hFe' m]; rfl
  -- the capped path at a time not after the cap is the path stopped at its lifetime
  have hcap : ∀ (m : ℕ) (t : ℝ≥0), t ≤ m → ηc m ω t = η ω (min (t : ℝ≥0∞) (ζ ω)).toNNReal := by
    intro m t ht
    rw [hae' m t]
    congr 1
    have h2 : min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    have h3 : min (t : ℝ≥0∞) (ζ ω) = min (t : ℝ≥0∞) (min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞)) := by
      rw [← min_assoc]
      refine (min_eq_left ?_).symm
      exact (min_le_left _ _).trans (ENNReal.coe_le_coe.2 ht)
    show min t (min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞)).toNNReal = _
    rw [h3]
    conv_rhs => rw [← ENNReal.coe_toNNReal h2, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
  have hceil : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ (⌈q⌉₊ : ℝ≥0) := fun q => by
    have := NNRat.cast_mono (K := ℝ≥0) (Nat.le_ceil q)
    simpa using this
  set γ : ℚ≥0 → ℂ := fun q => η ω (min ((q : ℝ≥0) : ℝ≥0∞) (ζ ω)).toNNReal with hγ
  have hTγ : T (Z ω) = firstEntrance U γ := by
    refine le_antisymm (le_iInf₂ fun q hq => ?_) (le_iInf fun m => ?_)
    · refine (iInf_le _ ⌈q⌉₊).trans ?_
      rw [hF1]
      refine iInf₂_le q ?_
      show ηc ⌈q⌉₊ ω q ∈ U
      rw [hcap _ _ (hceil q)]
      exact hq
    · rw [hF1]
      refine le_iInf₂ fun q hq => ?_
      have h1 : ((min q (m : ℚ≥0) : ℚ≥0) : ℝ≥0) = min (q : ℝ≥0) (m : ℝ≥0) := by
        rw [(NNRat.cast_mono (K := ℝ≥0)).map_min, NNRat.cast_natCast]
      have h2 : γ (min q m) ∈ U := by
        have h3 : γ (min q m) = ηc m ω q := by
          have h4 : ηc m ω q = η ω (capTime m (ζ ω) q) := hae' m q
          rw [h4]
          show η ω (min (((min q (m : ℚ≥0) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) (ζ ω)).toNNReal = _
          congr 1
          show _ = min (q : ℝ≥0) (min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞)).toNNReal
          have h5 : min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
          have h6 : min (((min q (m : ℚ≥0) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) (ζ ω) =
              min ((q : ℝ≥0) : ℝ≥0∞) (min (ζ ω) ((m : ℝ≥0) : ℝ≥0∞)) := by
            rw [h1, ENNReal.coe_min, min_assoc, min_comm ((m : ℝ≥0) : ℝ≥0∞)]
          rw [h6]
          conv_lhs => rw [← ENNReal.coe_toNNReal h5, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
        rw [h3]
        exact hq
      refine (iInf₂_le (min q (m : ℚ≥0)) h2).trans ?_
      exact ENNReal.coe_le_coe.2 (NNRat.cast_le.2 (min_le_left _ _))
  refine ⟨hTγ, fun s hs => ?_⟩
  have hsm : ∀ m, s ≤ firstEntrance U (pathCoord (ηc m ω)) := fun m => by
    rw [← hF1]; exact hs.trans (iInf_le _ m)
  have hL1 : L (Z ω, s) = if ζ ω ≤ s then ζ ω else ⊤ := by
    have hterm : ∀ m : ℕ, (F m (Z ω)).2 = ⊤ ∨ (F m (Z ω)).2 = ζ ω := by
      intro m
      rw [hF3]
      unfold lifeRec cutLife
      split_ifs <;> simp
    show (⨅ m : ℕ, if (F m (Z ω)).2 ≤ s then (F m (Z ω)).2 else ⊤) = _
    split_ifs with hζ
    · by_cases htop : ζ ω = ⊤
      · rw [htop]
        refine iInf_eq_top.2 fun m => ?_
        split_ifs with h1
        · rcases hterm m with h2 | h2
          · exact h2
          · rw [h2, htop]
        · rfl
      refine le_antisymm ?_ (le_iInf fun m => ?_)
      · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt htop
        have h1 : (F m (Z ω)).2 = ζ ω := by
          have h2 : cutLife (ζ ω) m = ζ ω := if_pos (by simpa using hm.le)
          rw [hF3, h2]
          exact if_pos (hζ.trans (hsm m))
        refine (iInf_le _ m).trans ?_
        rw [h1, if_pos hζ]
      · split_ifs with h1
        · rcases hterm m with h2 | h2
          · rw [h2]; exact le_top
          · rw [h2]
        · exact le_top
    · refine iInf_eq_top.2 fun m => ?_
      split_ifs with h1
      · rcases hterm m with h2 | h2
        · exact h2
        · rw [h2] at h1
          exact absurd h1 hζ
      · rfl
  have hV1 : V (Z ω, s) = fun q : ℚ≥0 => η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) s) (ζ ω)).toNNReal := by
    funext q
    have hs' : min ((q : ℝ≥0) : ℝ≥0∞) s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    set t : ℝ≥0 := (min ((q : ℝ≥0) : ℝ≥0∞) s).toNNReal with htdef
    have htc : (t : ℝ≥0∞) = min ((q : ℝ≥0) : ℝ≥0∞) s := ENNReal.coe_toNNReal hs'
    have htq : t ≤ (q : ℝ≥0) := ENNReal.coe_le_coe.1 (htc.le.trans (min_le_left _ _))
    have hts : (t : ℝ≥0∞) ≤ s := htc.le.trans (min_le_right _ _)
    have htm : t ≤ (⌈q⌉₊ : ℝ≥0) := htq.trans (hceil q)
    have hrhs : η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) s) (ζ ω)).toNNReal = ηc ⌈q⌉₊ ω t := by
      rw [← htc, hcap _ _ htm]
    rw [hrhs]
    refine Tendsto.limUnder_eq ?_
    refine (((hc ⌈q⌉₊ ω).tendsto t).comp (tendsto_dyad t)).congr fun n => ?_
    exact (hF2 _ _ ((ENNReal.coe_le_coe.2 (dyad_le n t)).trans (hts.trans (hsm _)))).symm
  show (L (Z ω, s), V (Z ω, s)) = linePast η ζ s ω
  rw [hL1, hV1]
  rfl

end IGBlueprint.PrintedIV
