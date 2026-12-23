import IGBlueprint.Lib.N8_1FinShift

/-!
# Node 8.1, the coupling of moved chords

`shift_coupling`: for moving words with allowed splits there are couplings of the chord laws under
which the second chord is, with probability tending to one, the first one dilated by the factor
read off its end point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint IGBlueprint.Lib.N6_3Fin

variable {w : Word} {v : ℕ → Word}

theorem ev_disjoint {δ : ℝ} (hδ : 0 < δ) :
    Pairwise fun ℓ ℓ' : Lab w v => Disjoint (Ev δ ℓ) (Ev δ ℓ') := by
  have key : ∀ x : {x : ℝ // x ∈ mk w ∧ ¬ SplitAt w v x},
      Disjoint (Ev δ (none : Lab w v)) (Ev δ (some x)) := by
    refine fun x => Set.disjoint_left.2 fun c hc hc' => ?_
    refine Set.disjoint_left.1 hc.1 (finish_mem c) ?_
    rw [hc'.2 x rfl, realPt_mem_boxOf]
    exact ⟨x, others_iff.2 ⟨x.2.1, fun y hy => by cases hy⟩, by simpa using hδ.le⟩
  intro ℓ ℓ' hne
  cases ℓ with
  | none =>
    cases ℓ' with
    | none => exact absurd rfl hne
    | some y => exact key y
  | some x =>
    cases ℓ' with
    | none => exact (key x).symm
    | some y =>
      refine Set.disjoint_left.2 fun c hc hc' => ?_
      have h2 := realPt_inj ((hc.2 x rfl).symm.trans (hc'.2 y rfl))
      exact hne (by rw [Subtype.ext h2])

/-- The bad pairs: the second chord is not the moved first one. -/
def Bad (w v' : Word) : Set (Curve × Curve) := {p | p.2 ≠ shiftC w v' p.1}

theorem measurableSet_bad (hM : Moving w v) (n : ℕ) : MeasurableSet (Bad w (v n)) := by
  have hm : Measurable (shiftC w (v n)) := measurable_shiftC _ _ fun p =>
    (fac_pos hM.1.1 (hM.2.1 n).1 (hM.2.2.2.1 n) p).ne'
  have : Bad w (v n) = (fun p : Curve × Curve => (p.2, shiftC w (v n) p.1)) ⁻¹' (diagonal Curve)ᶜ := by
    ext p; rfl
  rw [this]
  exact (measurable_snd.prodMk (hm.comp measurable_fst)) isClosed_diagonal.measurableSet.compl

/-- **Couplings with small bad probability.** -/
theorem eventually_coupling {k : ℝ} (hk : ordinary k) (hM : Moving w v) (hA : AllowedSplits k w v)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεt : ε ≠ ⊤) : ∀ᶠ n in atTop, ∃ J : Measure (Curve × Curve),
      J.map Prod.fst = chordal k w ∧ J.map Prod.snd = chordal k (v n) ∧ J (Bad w (v n)) ≤ ε := by
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hM.1.1
  have := Fintype.ofFinite (Lab w v)
  obtain ⟨ρ, hρ0, hρ⟩ := exists_sep (insert 0 (mk w))
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, hδρ, hex⟩ := ev_exhaust hk hM.1 hA hε2 (δ₀ := ρ / 3) (by positivity)
  have hδρ' : 3 * δ < ρ := by linarith
  -- the precision of every comparison
  set N : ℝ≥0∞ := (Fintype.card (Lab w v) : ℝ≥0∞) with hN
  have hN0 : N ≠ 0 := by simp [hN]
  have hNt : N ≠ ⊤ := by simp [hN]
  set ε₁ : ℝ≥0∞ := ε / 2 / N with hε₁
  have hε₁0 : ε₁ ≠ 0 := (ENNReal.div_pos hε2.ne' hNt).ne'
  have hε₁t : ε₁ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hεt two_ne_zero) hN0
  obtain ⟨B, hB, hlim⟩ := limited_of (w := w)
  obtain ⟨C, hC, htv⟩ := tv_step hk.1 (w.left.length + w.right.length) B hB
  have hε₁r : 0 < ε₁.toReal := ENNReal.toReal_pos hε₁0 hε₁t
  set θ : ℝ := min (1 / 4) (ε₁.toReal / C) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hη : 0 < θ * δ := by positivity
  have hηδ : θ * δ ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / 4) (ε₁.toReal / C)) hδ.le
    linarith
  filter_upwards [compare_label hM hρ hδ hδρ' hη hηδ, fv_disjoint hM hρ hδ hδρ'] with n hcmp hFd
  have hPv : IsProbabilityMeasure (chordal k (v n)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (hM.2.1 n).1
  -- the common parts
  have hcp : ∀ ℓ : Lab w v, ∃ m : Measure Curve, m ≤ (chordal k w).restrict (Ev δ ℓ) ∧
      m ≤ (chordal k (resc (v n) ℓ)).restrict (Ev δ ℓ) ∧
      chordal k w (Ev δ ℓ) ≤ m univ + ε₁ := fun ℓ => by
    refine common_part _ _ (measurableSet_ev δ ℓ) fun A hAE hAm => ?_
    refine (htv _ w (resc (v n) ℓ) _ (hcmp ℓ) (hlim w fun _ => rfl) (hlim _ fun s =>
      (snd_wdil _ _ s).trans (hM.2.2.1 n s)) A hAm (hAE.trans inter_subset_left)).trans ?_
    gcongr
    rw [mul_div_cancel_right₀ _ hδ.ne', ← ENNReal.ofReal_toReal hε₁t]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C * θ ≤ C * (ε₁.toReal / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = ε₁.toReal := by field_simp
  choose m hm1 hm2 hm3 using hcp
  have hpos : ∀ ℓ : Lab w v, 0 < labFac (v n) ℓ := labFac_pos hM n
  have hφ : ∀ ℓ : Lab w v, Measurable fun c : Curve => c.map (dilation (labFac (v n) ℓ)) :=
    fun ℓ => measurable_dil (hpos ℓ).ne'
  have hψ : ∀ ℓ : Lab w v, Measurable fun c : Curve => c.map (dilation (labFac (v n) ℓ)⁻¹) :=
    fun ℓ => measurable_dil (inv_pos.2 (hpos ℓ)).ne'
  have hFm : ∀ ℓ : Lab w v, MeasurableSet (Fv (v n) δ ℓ) := fun ℓ => hψ ℓ (measurableSet_ev δ ℓ)
  have h2 : ∀ ℓ : Lab w v, (m ℓ).map (fun c => c.map (dilation (labFac (v n) ℓ))) ≤
      (chordal k (v n)).restrict (Fv (v n) δ ℓ) := fun ℓ => by
    have h1 : chordal k (resc (v n) ℓ) = (chordal k (v n)).map
        fun c => c.map (dilation (labFac (v n) ℓ)⁻¹) :=
      N61_1.chordal_wdil' hk.1 (hM.2.1 n).1 (inv_pos.2 (hpos ℓ))
    calc (m ℓ).map (fun c => c.map (dilation (labFac (v n) ℓ)))
        ≤ ((chordal k (resc (v n) ℓ)).restrict (Ev δ ℓ)).map
            (fun c => c.map (dilation (labFac (v n) ℓ))) := Measure.map_mono (hm2 ℓ) (hφ ℓ)
      _ = (chordal k (v n)).restrict (Fv (v n) δ ℓ) := by
          rw [h1, Measure.restrict_map (hψ ℓ) (measurableSet_ev δ ℓ),
            Measure.map_map (hφ ℓ) (hψ ℓ)]
          have : ((fun c : Curve => c.map (dilation (labFac (v n) ℓ))) ∘
              fun c : Curve => c.map (dilation (labFac (v n) ℓ)⁻¹)) = id :=
            funext fun c => map_dil_cancel (hpos ℓ) c
          rw [this, Measure.map_id]
          rfl
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := glue (chordal k w) (chordal k (v n)) m
    (fun ℓ c => c.map (dilation (labFac (v n) ℓ))) hφ (Ev δ) (measurableSet_ev δ)
    (ev_disjoint hδ) (Fv (v n) δ) hFm hFd hm1 h2 (Bad w (v n)) (measurableSet_bad hM n)
    fun ℓ c hc h => h (shiftC_of_ev hδ hc (v n)).symm
  refine ⟨J, hJ1, hJ2, hJ3.trans ?_⟩
  rw [finsum_eq_sum_of_fintype, tsub_le_iff_right]
  have h1 : chordal k w (⋃ ℓ : Lab w v, Ev δ ℓ) ≤ ∑ ℓ, m ℓ univ + ε / 2 := by
    calc chordal k w (⋃ ℓ : Lab w v, Ev δ ℓ) ≤ ∑ ℓ : Lab w v, chordal k w (Ev δ ℓ) :=
          (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ ℓ, (m ℓ univ + ε₁) := Finset.sum_le_sum fun ℓ _ => hm3 ℓ
      _ = ∑ ℓ, m ℓ univ + ε / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hN, hε₁,
            ENNReal.mul_div_cancel hN0 hNt]
  calc 1 ≤ chordal k w (⋃ ℓ : Lab w v, Ev δ ℓ) + ε / 2 := hex
    _ ≤ ∑ ℓ, m ℓ univ + ε / 2 + ε / 2 := by gcongr
    _ = ε + ∑ ℓ, m ℓ univ := by rw [add_assoc, ENNReal.add_halves, add_comm]

/-- **The couplings of moved chords.** -/
theorem shift_coupling {k : ℝ} (hk : ordinary k) (hM : Moving w v) (hA : AllowedSplits k w v) :
    ∃ J : ℕ → Measure (Curve × Curve),
      (∀ n, (J n).map Prod.fst = chordal k w ∧ (J n).map Prod.snd = chordal k (v n)) ∧
      Tendsto (fun n => J n (Bad w (v n))) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hM.1.1
  let G : ℕ → Set ℝ≥0∞ := fun n => {r | ∃ J : Measure (Curve × Curve),
    J.map Prod.fst = chordal k w ∧ J.map Prod.snd = chordal k (v n) ∧ J (Bad w (v n)) = r}
  have hne : ∀ n, (G n).Nonempty := fun n => by
    have hPv : IsProbabilityMeasure (chordal k (v n)) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (hM.2.1 n).1
    exact ⟨_, (chordal k w).prod (chordal k (v n)), by simp, by simp, rfl⟩
  have hch : ∀ n : ℕ, ∃ J : Measure (Curve × Curve), J.map Prod.fst = chordal k w ∧
      J.map Prod.snd = chordal k (v n) ∧ J (Bad w (v n)) ≤ sInf (G n) + (n : ℝ≥0∞)⁻¹ := fun n => by
    by_cases htop : sInf (G n) = ⊤
    · obtain ⟨r, J, h1, h2, h3⟩ := hne n
      exact ⟨J, h1, h2, by rw [htop, top_add]; exact le_top⟩
    · have hlt : sInf (G n) < sInf (G n) + (n : ℝ≥0∞)⁻¹ :=
        ENNReal.lt_add_right htop (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
      obtain ⟨r, ⟨J, h1, h2, h3⟩, hr⟩ := sInf_lt_iff.1 hlt
      exact ⟨J, h1, h2, h3.trans_le hr.le⟩
  choose J h1 h2 h3 using hch
  refine ⟨J, fun n => ⟨h1 n, h2 n⟩, ?_⟩
  have h4 : Tendsto (fun n => sInf (G n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hεt : ε = ⊤
    · exact Eventually.of_forall fun n => hεt ▸ le_top
    · filter_upwards [eventually_coupling hk hM hA hε hεt] with n hn
      obtain ⟨J', a1, a2, a3⟩ := hn
      exact (sInf_le (show J' (Bad w (v n)) ∈ G n from ⟨J', a1, a2, rfl⟩)).trans a3
  have h5 := h4.add ENNReal.tendsto_inv_nat_nhds_zero
  rw [add_zero] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) h3

end IGBlueprint.Lib.N8_1Fin
