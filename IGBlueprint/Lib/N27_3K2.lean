import IGBlueprint.Lib.N27_3K2Gen
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N28_2FinFine

/-!
# Node 27.3, piece K2: the chart of the chamber between two pasts

`exists_chart`: one conformal map of the half-plane onto the chamber of `q`, measurable in the two records,
which is flat at `0` and at `s` over the two tips.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K2

open IGBlueprint.Lib.N30_2Fin (cell cellOK)
open IGBlueprint.Lib.N27_1Fin (mobI norm_mobI)

/-! ### The parameters of the Möbius map -/

theorem gapA_mem (q₀ q₁ : ℂ) : gapA q₀ q₁ ∈ Ioc 0 (2 * π) := by
  have h := Complex.arg_mem_Ioc (q₁ / q₀)
  have hp := Real.pi_pos
  unfold gapA
  split_ifs with h1
  · exact ⟨h1, by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith⟩

/-- The scale of the Möbius map is never negative. -/
theorem Pm_scale {s : ℝ} (hs : s = 1 ∨ s = -1) (q₀ q₁ : ℂ) : 0 ≤ (Pm s q₀ q₁).2.1 := by
  obtain ⟨h1, h2⟩ := gapA_mem q₀ q₁
  have hp := Real.pi_pos
  set g := gapA q₀ q₁ with hg
  set t := q₀.arg with ht
  have hsin : 0 ≤ Real.sin (g / 4) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : 0 ≤ Real.cos (g / 4) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rcases hs with rfl | rfl
  · have e : (Pm 1 q₀ q₁).2.1 = 1 * (-(Real.cos (g / 4 - π / 2) / Real.sin (g / 4 - π / 2)) -
        -(Real.cos (-(g / 4 + π / 2)) / Real.sin (-(g / 4 + π / 2)))) := by
      unfold Pm
      simp only [ite_true, ← hg, ← ht]
      congr 6 <;> ring
    rw [e, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_neg, Real.sin_neg,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, div_neg, neg_div_neg_eq]
    have := div_nonneg hsin hcos
    linarith
  · have e : (Pm (-1) q₀ q₁).2.1 = -1 * (-(Real.cos (g / 4 - π) / Real.sin (g / 4 - π)) -
        -(Real.cos (-(g / 4)) / Real.sin (-(g / 4)))) := by
      unfold Pm
      have h3 : ¬ ((-1 : ℝ) = 1) := by norm_num
      simp only [h3, ite_false, ← hg, ← ht]
      congr 6 <;> ring
    rw [e, Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_neg, Real.sin_neg, neg_div_neg_eq, div_neg]
    have := div_nonneg hcos hsin
    linarith

theorem measurable_Mb {X : Type*} [MeasurableSpace X] {P : X → ℝ × ℝ × ℝ} (hP : Measurable P) (u : ℂ) :
    Measurable fun x => Mb (P x) u := by
  have h1 : Measurable fun x => ((P x).2.1 : ℂ) * u + ((P x).2.2 : ℂ) :=
    ((Complex.measurable_ofReal.comp (measurable_fst.comp (measurable_snd.comp hP))).mul_const u).add
      (Complex.measurable_ofReal.comp (measurable_snd.comp (measurable_snd.comp hP)))
  have h2 : Measurable fun x => cis (P x).1 :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (measurable_fst.comp hP)).mul_const _)
  exact h2.mul ((h1.sub_const _).div (h1.add_const _))

/-- If the disk map is injective through the Möbius map, the Möbius map goes into the disk. -/
theorem Mb_mem {s : ℝ} (hs : s = 1 ∨ s = -1) {q₀ q₁ : ℂ} {F : ℂ → ℂ} (hi : InjOn (F ∘ Mb (Pm s q₀ q₁)) H)
    {u : ℂ} (hu : u ∈ H) : Mb (Pm s q₀ q₁) u ∈ ball (0 : ℂ) 1 := by
  have h1 : (Pm s q₀ q₁).2.1 ≠ 0 := fun h0 => by
    have h2 : Complex.I ∈ H := by show 0 < Complex.I.im; simp
    have h3 : 2 * Complex.I ∈ H := by show 0 < (2 * Complex.I).im; simp
    have h4 := hi h2 h3 (by simp [Mb, h0])
    have h5 := congrArg Complex.im h4
    norm_num at h5
  have h2 := lt_of_le_of_ne (Pm_scale hs q₀ q₁) h1.symm
  refine mem_ball_zero_iff.2 (norm_mobI ?_)
  show 0 < (((Pm s q₀ q₁).2.1 : ℂ) * u + ((Pm s q₀ q₁).2.2 : ℂ)).im
  simpa using mul_pos h2 hu

/-! ### The points towards the origin -/

/-- Points of the half-plane which tend to the origin. -/
def apt (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem apt_mem (n : ℕ) : apt n ∈ H := by
  show 0 < (apt n).im
  simp only [apt, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
    mul_zero, add_zero]
  positivity

theorem apt_tendsto : Tendsto apt atTop (𝓝[H] ((0 : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall apt_mem⟩
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 := h1.mul_const Complex.I
  rw [show ((0 : ℝ) : ℂ) * Complex.I = ((0 : ℝ) : ℂ) by simp] at h2
  exact h2

/-! ### The chart -/

theorem exists_chart {D : Set ℂ} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDc : IsPreconnected Dᶜ)
    (z : Fin 2 → ℂ) (q : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) (ν : Measure (Fin 2 → Rcd)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ r ∂ν, ∀ i, (r i).2 ∈ IGBlueprint.Lib.N22_1Fin.Good) :
    ∃ Φ : (Fin 2 → Rcd) → ℂ → ℂ, (∀ u, Measurable fun r => Φ r u) ∧ ∀ᵐ r ∂ν, Ported D z r q →
      DifferentiableOn ℂ (Φ r) H ∧ BijOn (Φ r) H (chamber D z r q) ∧
        Anchored (Φ r) (z 0) (r 0) 0 ∧ Anchored (Φ r) (z 1) (r 1) s := by
  obtain ⟨R, hR0, hDR⟩ := hDb.subset_ball_lt 0 q
  -- the wall: the complement of `D` with the two pasts
  let K : (Fin 2 → Rcd) → Set ℂ := fun r => wall Dᶜ (arc (z 0) (r 0)) (arc (z 1) (r 1))
  have hma : ∀ i : Fin 2, ∀ C, IsCompact C → MeasurableSet {r : Fin 2 → Rcd | Disjoint C (arc (z i) (r i))} :=
    fun i _ hC => (meas_arc (z i) hC).preimage (measurable_pi_apply i)
  obtain ⟨F, φ, hF, hφ, hFφ⟩ := exists_cell_pair (K := K)
    (fun r => isClosed_wall hD.isClosed_compl _ _)
    (fun r => isPreconnected_wall hDc (isPreconnected_arc _ _) (isPreconnected_arc _ _))
    (fun a t => meas_wall (hma 0) (hma 1) hD.isClosed_compl (isCompact_closedBall a t)) q R q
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
  refine ⟨fun r u => Ψ u r, hΨm, ?_⟩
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
  have hE : EqOn (fun u => Ψ u r) (F r ∘ Mb (Pm s (Q 0 r) (Q 1 r))) H := fun u hu =>
    hΨ u r (hM.dF.continuousOn.continuousAt (isOpen_ball.mem_nhds (Mb_mem hs g2.injOn hu)))
  refine ⟨g1.congr hE, g2.congr hE.symm, ⟨k₀, ε, hε, a1, ?_, ?_⟩, ⟨k₁, ε, hε, b1, ?_, ?_⟩⟩
  · rw [Complex.ofReal_zero, a2, Complex.ofReal_zero]
  · rw [Complex.ofReal_zero]
    exact (hE.mono inter_subset_left).trans a4
  · rw [b2, Complex.ofReal_zero]
  · exact (hE.mono inter_subset_left).trans b4

end IGBlueprint.Lib.N27_3K2
