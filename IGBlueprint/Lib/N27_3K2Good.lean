import IGBlueprint.Lib.N27_3K2

/-!
# Node 27.3, piece K2: the chart of the chamber with a measurable set of good records

`exists_chart_good`: the chart of `exists_chart` together with a measurable set `G` of pairs of records on
which the chart is conformal into `D`, and which contains almost all ported pairs. `Ported` itself is not
known to be measurable. `G` says that the cell of `q` off the wall is proper and that the scale of the
Möbius map is positive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K2

open IGBlueprint.Lib.N30_2Fin (cell cellOK cell_subset measurableSet_cellOK)
open IGBlueprint.Lib.N27_1Fin (mobI norm_mobI mob_mobI)

/-! ### The Möbius map with positive scale -/

/-- If the disk map is injective through the Möbius map, the scale is positive. -/
theorem Pm_pos {s : ℝ} (hs : s = 1 ∨ s = -1) {q₀ q₁ : ℂ} {F : ℂ → ℂ} (hi : InjOn (F ∘ Mb (Pm s q₀ q₁)) H) :
    0 < (Pm s q₀ q₁).2.1 := by
  refine lt_of_le_of_ne (Pm_scale hs q₀ q₁) fun h0 => ?_
  have h2 : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have h3 : 2 * Complex.I ∈ H := by show 0 < (2 * Complex.I).im; simp
  have h4 := hi h2 h3 (by simp [Mb, ← h0])
  have h5 := congrArg Complex.im h4
  norm_num at h5

theorem aff_mem {P : ℝ × ℝ × ℝ} (hP : 0 < P.2.1) {u : ℂ} (hu : u ∈ H) :
    (P.2.1 : ℂ) * u + (P.2.2 : ℂ) ∈ H := by
  show 0 < ((P.2.1 : ℂ) * u + (P.2.2 : ℂ)).im
  simpa using mul_pos hP hu

theorem Mb_ball {P : ℝ × ℝ × ℝ} (hP : 0 < P.2.1) {u : ℂ} (hu : u ∈ H) : Mb P u ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (norm_mobI (aff_mem hP hu))

theorem Mb_inj {P : ℝ × ℝ × ℝ} (hP : 0 < P.2.1) : InjOn (Mb P) H := fun u hu v hv h => by
  have h1 := congrArg (N27_1Fin.mob P.1) h
  unfold Mb at h1
  rw [mob_mobI (aff_mem hP hu), mob_mobI (aff_mem hP hv)] at h1
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hP.ne') (add_right_cancel h1)

theorem Mb_diff {P : ℝ × ℝ × ℝ} (hP : 0 < P.2.1) : DifferentiableOn ℂ (Mb P) H := fun u hu => by
  have h1 : 0 < ((P.2.1 : ℂ) * u + (P.2.2 : ℂ)).im := aff_mem hP hu
  have h2 : (P.2.1 : ℂ) * u + (P.2.2 : ℂ) + Complex.I ≠ 0 := fun h => by
    have h3 := congrArg Complex.im h
    rw [Complex.add_im, Complex.I_im, Complex.zero_im] at h3
    linarith
  have h4 : DifferentiableAt ℂ (fun u : ℂ => (P.2.1 : ℂ) * u + (P.2.2 : ℂ)) u := by fun_prop
  exact (((h4.sub_const _).div (h4.add_const _) h2).const_mul _).differentiableWithinAt

/-! ### The chart -/

/-- **The chart of the chamber, with a measurable set of good records.** -/
theorem exists_chart_good {D : Set ℂ} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDc : IsPreconnected Dᶜ)
    (z : Fin 2 → ℂ) (q : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) (ν : Measure (Fin 2 → Rcd)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ r ∂ν, ∀ i, (r i).2 ∈ IGBlueprint.Lib.N22_1Fin.Good) :
    ∃ (Φ : (Fin 2 → Rcd) → ℂ → ℂ) (G : Set (Fin 2 → Rcd)), (∀ u, Measurable fun r => Φ r u) ∧ MeasurableSet G ∧
      (∀ r ∈ G, DifferentiableOn ℂ (Φ r) H ∧ InjOn (Φ r) H ∧ MapsTo (Φ r) H D) ∧
      ∀ᵐ r ∂ν, Ported D z r q → r ∈ G ∧
        DifferentiableOn ℂ (Φ r) H ∧ BijOn (Φ r) H (chamber D z r q) ∧
          Anchored (Φ r) (z 0) (r 0) 0 ∧ Anchored (Φ r) (z 1) (r 1) s := by
  obtain ⟨R, hR0, hDR⟩ := hDb.subset_ball_lt 0 q
  -- the wall: the complement of `D` with the two pasts
  let K : (Fin 2 → Rcd) → Set ℂ := fun r => wall Dᶜ (arc (z 0) (r 0)) (arc (z 1) (r 1))
  have hma : ∀ i : Fin 2, ∀ C, IsCompact C → MeasurableSet {r : Fin 2 → Rcd | Disjoint C (arc (z i) (r i))} :=
    fun i _ hC => (meas_arc (z i) hC).preimage (measurable_pi_apply i)
  have hKcl : ∀ r, IsClosed (K r) := fun r => isClosed_wall hD.isClosed_compl _ _
  have hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet {r | Disjoint (closedBall a t) (K r)} := fun a t =>
    meas_wall (hma 0) (hma 1) hD.isClosed_compl (isCompact_closedBall a t)
  obtain ⟨F, φ, hF, hφ, hFφ⟩ := exists_cell_pair (K := K) hKcl
    (fun r => isPreconnected_wall hDc (isPreconnected_arc _ _) (isPreconnected_arc _ _)) hKm q R q
  -- the two prime ends
  choose b hbm hb using fun (i : Fin 2) (n : ℕ) => exists_bank (z i) (apt_mem n)
  choose c hcm hc using fun (i : Fin 2) (n : ℕ) =>
    exists_read hφ (w := fun r : Fin 2 → Rcd => b i n (r i)) ((hbm i n).comp (measurable_pi_apply i))
  let Q : Fin 2 → (Fin 2 → Rcd) → ℂ := fun i r => limUnder atTop fun n => c i n r
  have hQ : ∀ i, Measurable (Q i) := fun i =>
    (StronglyMeasurable.limUnder fun n => (hcm i n).stronglyMeasurable).measurable
  have hP : Measurable fun r => Pm s (Q 0 r) (Q 1 r) := (measurable_Pm s).comp ((hQ 0).prodMk (hQ 1))
  -- the chart
  choose Ψ hΨm hΨ using fun u : ℂ => exists_read hF (measurable_Mb hP u)
  have hE : ∀ r ∈ cellOK q R q K, 0 < (Pm s (Q 0 r) (Q 1 r)).2.1 →
      EqOn (fun u => Ψ u r) (F r ∘ Mb (Pm s (Q 0 r) (Q 1 r))) H := fun r hr hr' u hu =>
    hΨ u r ((hFφ r hr).dF.continuousOn.continuousAt (isOpen_ball.mem_nhds (Mb_ball hr' hu)))
  refine ⟨fun r u => Ψ u r, cellOK q R q K ∩ {r | 0 < (Pm s (Q 0 r) (Q 1 r)).2.1}, hΨm, ?_, ?_, ?_⟩
  · exact (measurableSet_cellOK hKcl hKm q R q).inter
      (measurableSet_lt measurable_const (measurable_fst.comp (measurable_snd.comp hP)))
  · rintro r ⟨hr, hr'⟩
    have hM := hFφ r hr
    refine ⟨(hM.dF.comp (Mb_diff hr') fun u hu => Mb_ball hr' hu).congr (hE r hr hr'), ?_, ?_⟩
    · refine InjOn.congr (fun u hu v hv h => ?_) (hE r hr hr').symm
      refine Mb_inj hr' hu hv ?_
      rw [← hM.l _ (Mb_ball hr' hu), ← hM.l _ (Mb_ball hr' hv)]
      exact congrArg (φ r) h
    · refine MapsTo.congr (fun u hu => ?_) (hE r hr hr').symm
      have h1 := cell_subset _ _ _ _ (hM.mF (Mb_ball hr' hu))
      by_contra h2
      exact h1.2 (Or.inl (Or.inl h2))
  filter_upwards [hν] with r hr hp
  have hcl : ∀ i, closure (arc (z i) (r i)) = hul (z i) (r i) := fun i => closure_arc (hr i) (hp.geo i)
  have hpc : ∀ i, piece Dᶜ (arc (z i) (r i)) = hul (z i) (r i) := fun i => by
    obtain ⟨w, h1, h2⟩ := hp.reach i
    rw [piece_eq ⟨w, by rw [hcl i]; exact h1, h2⟩, hcl i]
  have hKr : K r = Dᶜ ∪ hul (z 0) (r 0) ∪ hul (z 1) (r 1) := by
    show (Dᶜ ∪ piece Dᶜ (arc (z 0) (r 0))) ∪ piece Dᶜ (arc (z 1) (r 1)) = _
    rw [hpc 0, hpc 1]
  have hW : ball q R \ K r = D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1)) := by
    rw [hKr]
    ext w
    simp only [Set.mem_sdiff, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨-, h2⟩; tauto
    · rintro ⟨h1, h2⟩; exact ⟨hDR h1, by tauto⟩
  have hcell : cell q R q (K r) = chamber D z r q := by
    unfold cell chamber; rw [hW]
  choose δ hδ hport using hp.port
  have hqmem : q ∈ D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1)) := by
    have h1 : ((δ 0 / 2 : ℝ) : ℂ) * Complex.I ∈ H ∩ ball 0 (δ 0) := by
      have h0 := hδ 0
      constructor
      · show 0 < (((δ 0 / 2 : ℝ) : ℂ) * Complex.I).im
        simp [h0]
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
    exact connectedComponentIn_nonempty_iff.1 ⟨_, hport 0 h1⟩
  have hOK : r ∈ cellOK q R q K := by
    refine ⟨by rw [hW]; exact hqmem, fun h => ?_⟩
    have h1 : q + ((R + 1 : ℝ) : ℂ) ∉ closedBall q R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    refine h1 (h ?_)
    rw [hKr]
    exact Or.inl (Or.inl fun h2 => h1 (ball_subset_closedBall (hDR h2)))
  have hM := hFφ r hOK
  rw [hcell] at hM
  have hdis : ∀ i, Disjoint (chamber D z r q) (hul (z i) (r i)) := fun i => by
    refine disjoint_left.2 fun w hw hw' => ?_
    have h1 := (connectedComponentIn_subset _ _ hw).2
    fin_cases i
    · exact h1 (Or.inl hw')
    · exact h1 (Or.inr hw')
  have hBk : ∀ i, BkChart (chamber D z r q) (N27_3Fin.bank (z i) (r i)) 0 (min (δ i) 1) (tipOf (z i) (r i)) :=
    fun i => bkChart_bank (hp.geo i) (hdis i) (hδ i) (hport i)
  -- the limits are the prime ends
  have hlim : ∀ i, Tendsto (fun u => φ r (N27_3Fin.bank (z i) (r i) u)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (Q i r)) := by
    intro i
    obtain ⟨q', hq'⟩ := (hBk i).disk_lim hM
    have h1 : Tendsto (fun n => c i n r) atTop (𝓝 q') := by
      refine (hq'.comp apt_tendsto).congr' ?_
      have h2 : ∀ᶠ n in atTop, apt n ∈ H ∩ ball ((0 : ℝ) : ℂ) (min (δ i) 1) :=
        apt_tendsto.eventually (inter_mem_nhdsWithin H (ball_mem_nhds _ (hBk i).rpos))
      filter_upwards [h2] with n hn
      have h3 := hb i n (r i) (hr i) (hp.geo i)
      have h4 : N27_3Fin.bank (z i) (r i) (apt n) ∈ chamber D z r q := (hBk i).up hn
      rw [hc i n r (by
        rw [h3]; exact hM.dφ.continuousOn.continuousAt (hM.op.mem_nhds h4)), h3]
      rfl
    have h5 : Q i r = q' := h1.limUnder_eq
    rw [h5]; exact hq'
  have hd : tipOf (z 0) (r 0) ≠ tipOf (z 1) (r 1) := fun h => by
    refine hp.off 1 ?_
    show tipOf (z 1) (r 1) ∈ hul (z 0) (r 0)
    rw [← h]
    exact ⟨_, mem_insert_of_mem _ ⟨(r 0).1, mem_Iic.2 le_rfl, rfl⟩, rfl⟩
  obtain ⟨g1, g2, k₀, k₁, ε, hε, ⟨a1, a2, -, a4⟩, b1, b2, -, b4⟩ :=
    two_bank hM (hBk 0) (hBk 1) hd (hlim 0) (hlim 1) hs
  have hpos := Pm_pos hs g2.injOn
  have hE := hE r hOK hpos
  refine ⟨⟨hOK, hpos⟩, g1.congr hE, g2.congr hE.symm, ⟨k₀, ε, hε, a1, ?_, ?_⟩, ⟨k₁, ε, hε, b1, ?_, ?_⟩⟩
  · rw [Complex.ofReal_zero, a2, Complex.ofReal_zero]
  · rw [Complex.ofReal_zero]
    exact (hE.mono inter_subset_left).trans a4
  · rw [b2, Complex.ofReal_zero]
  · exact (hE.mono inter_subset_left).trans b4

end IGBlueprint.Lib.N27_3K2
