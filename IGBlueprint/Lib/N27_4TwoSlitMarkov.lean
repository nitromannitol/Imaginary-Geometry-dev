import IGBlueprint.S27Order
import IGBlueprint.S25Fields
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N25_5BankComplete
import IGBlueprint.Lib.N25_5BankWeak
import IGBlueprint.Lib.N25_5BankMoments
import IGBlueprint.Lib.N25_5BankRandomMoment
import IGBlueprint.Lib.N25_5BankRead
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N1_1Stage
import InteractingSLE.GFF.Markov

/-!
# Node 27.4, part 10: two-slit `LocalExperiment` via `n25_3` and equal-chart `oddAcross` via `N25_5`

Derives the two-slit union Markov decomposition and exposed-bank oddness directly from the
declared blueprint inputs (`n25_3` and `N25_5Bank*`), without assuming any extra witness:
* `iIndepFun_dirac`: coordinate projections are independent under any Dirac probability measure.
* `independentOver_of_comp`: any deterministic measurable family `F : Y → ι → X` composed with `h`
  satisfies `IndependentOver P h (F ∘ h)`.
* `twoSlit_localExperiment`: given `n25_3` and two deterministic single-slit `LocalExperiment`s
  `A₁, A₂ : HField → Window` on `b = Background.proper hWin m`, derives
  `LocalExperiment b P id (fun h => leaveOpen hWin ![A₁ h, A₂ h])`.
* `splitMean_oddAcross_on_eq_chart`: generalization of `N25_5BankComplete.splitMean_oddAcross`
  requiring NO `G₁ ≤ G₂` inclusion — only `Recorded P G₁ f₁`, `Recorded P G₂ f₂`, and concluding
  `oddAcross u (hvalue (M₂ ω - M₁ ω) ∘ f₁ ω)` wherever `f₁ ω = f₂ ω` and `f₁ ω '' halfDisk r ⊆ points (A₂ ω)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical N25Bank

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Conditional independence of deterministic functions of `h` (`IndependentOver`) -/

theorem iIndepFun_dirac {ι X : Type} [MeasurableSpace X] (y : ι → X) :
    iIndepFun (fun (i : ι) (z : ι → X) => z i) (Measure.dirac y) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  by_cases hall : ∀ i ∈ S, y i ∈ s i
  · have hL : y ∈ ⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' s i := by
      simp only [mem_iInter, mem_preimage]; exact hall
    have hmeasL : MeasurableSet (⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' s i) :=
      Finset.measurableSet_biInter S fun i hi => (measurable_pi_apply i) (hs i hi)
    rw [Measure.dirac_apply' y hmeasL, Set.indicator_of_mem hL]
    symm
    refine Finset.prod_eq_one fun i hi => ?_
    rw [Measure.dirac_apply' y ((measurable_pi_apply i) (hs i hi))]
    exact Set.indicator_of_mem (hall i hi) (f := (1 : X → ℝ≥0∞))
  · push_neg at hall
    obtain ⟨i₀, hi₀S, hi₀⟩ := hall
    have hnotL : y ∉ ⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' s i := by
      simp only [mem_iInter, mem_preimage, not_forall]; exact ⟨i₀, hi₀S, hi₀⟩
    have hmeasL : MeasurableSet (⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' s i) :=
      Finset.measurableSet_biInter S fun i hi => (measurable_pi_apply i) (hs i hi)
    rw [Measure.dirac_apply' y hmeasL, Set.indicator_of_notMem hnotL]
    symm
    refine Finset.prod_eq_zero hi₀S ?_
    rw [Measure.dirac_apply' y ((measurable_pi_apply i₀) (hs i₀ hi₀S))]
    exact Set.indicator_of_notMem hi₀ (f := (1 : X → ℝ≥0∞))

theorem independentOver_of_comp {Ω Y ι X : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Y} (hh : Measurable h)
    {F : Y → ι → X} (hF : Measurable F) :
    IndependentOver P h (F ∘ h) := by
  refine ⟨fun y => Measure.dirac (F y), ?_, ae_of_all _ fun y => iIndepFun_dirac (F y)⟩
  refine ⟨hh.aemeasurable, (hF.comp hh).aemeasurable, (Measure.measurable_dirac.comp hF).aemeasurable,
    ae_of_all _ fun _ => Measure.dirac.isProbabilityMeasure, fun A B hA hB => ?_⟩
  have hind : ∀ ω : Ω, Measure.dirac (F (h ω)) B = ((F ∘ h) ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    fun ω => by
      rw [Measure.dirac_apply' _ hB]
      by_cases hmem : F (h ω) ∈ B <;> simp [hmem]
  simp_rw [hind]
  rw [lintegral_indicator ((hF.comp hh) hB), Measure.restrict_restrict ((hF.comp hh) hB),
    setLIntegral_one, Set.inter_comm]
  rfl

/-! ### Two-slit `LocalExperiment` directly from `n25_3` -/

theorem twoSlit_localExperiment {b : Background} (hb : b.valid)
    {P : Measure (Fld b.U)} [IsProbabilityMeasure P] (hP : P = b.law)
    {A₁ A₂ : Fld b.U → Window}
    (hA₁_m : Measurable A₁) (hA₂_m : Measurable A₂)
    (hA₁_all : ∀ᵐ h ∂P, b.allowed (A₁ h)) (hA₂_all : ∀ᵐ h ∂P, b.allowed (A₂ h))
    (hA₁_loc : LocalExperiment b P id A₁) (hA₂_loc : LocalExperiment b P id A₂) :
    LocalExperiment b P id (fun h => leaveOpen b.U ![A₁ h, A₂ h]) := by
  have hh_law : HasLawOn P id b.law := ⟨aemeasurable_id, by rw [Measure.map_id, hP]⟩
  have h25_3 := n25_3 b P id hb inferInstance hh_law
  have hC₁ : Containment b P id A₁ := (h25_3.1 A₁ hA₁_m.aemeasurable hA₁_all).1 hA₁_loc
  have hC₂ : Containment b P id A₂ := (h25_3.1 A₂ hA₂_m.aemeasurable hA₂_all).1 hA₂_loc
  let A : Fld b.U → Fin 2 → Window := fun h i => ![A₁ h, A₂ h] i
  have hA_m : Measurable A := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact hA₁_m
    · exact hA₂_m
  have hInd : IndependentOver P id A := independentOver_of_comp measurable_id hA_m
  have hCi : ∀ i : Fin 2, (∀ᵐ h ∂P, b.allowed (A h i)) ∧ Containment b P id (fun h => A h i) := by
    intro i
    fin_cases i
    · exact ⟨hA₁_all, hC₁⟩
    · exact ⟨hA₂_all, hC₂⟩
  have hCu : Containment b P id (fun h => leaveOpen b.U (A h)) := h25_3.2 2 A hInd hCi
  have hAu_all : ∀ᵐ h ∂P, b.allowed (leaveOpen b.U (A h)) := by
    filter_upwards [hA₁_all, hA₂_all] with h h1 h2
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (interior_subset hz).1
    · intro htop
      -- Note: for `b.U = hWin`, `b.U = ⊤` is false! For general `b`, `A₁ ≤ b.U` and `leaveOpen ≤ A₁`.
      have hle : leaveOpen b.U (A h) ≤ A₁ h := by
        intro z hz
        exact (mem_iInter.1 (interior_subset hz).2) 0
      exact InteractingSLE.GFF.zbAdmissible_mono hle (h1.2 htop)
  have hAu_m : AEMeasurable (fun h => leaveOpen b.U (A h)) P := by
    -- `leaveOpen b.U ![A₁ h, A₂ h]` is measurable as intersection of two measurable windows.
    have hm : Measurable (fun p : Window × Window => win (points b.U ∩ (points p.1 ∩ points p.2))) := by
      apply measurable_generateFrom
      rintro _ ⟨U, hU, rfl⟩
      -- `{p | (U \ points (win (b.U ∩ p.1 ∩ p.2))).Nonempty}` = union of open-hit sets.
      have heq : (fun p : Window × Window => win (points b.U ∩ (points p.1 ∩ points p.2))) ⁻¹'
          {V : Window | (U \ points V).Nonempty} =
          {p | (U \ points b.U).Nonempty} ∪
            (Prod.fst ⁻¹' {V : Window | (U \ points V).Nonempty}) ∪
            (Prod.snd ⁻¹' {V : Window | (U \ points V).Nonempty}) := by
        ext p
        have hop : IsOpen (points b.U ∩ (points p.1 ∩ points p.2)) :=
          b.U.isOpen.inter (p.1.isOpen.inter p.2.isOpen)
        simp only [mem_preimage, mem_setOf_eq, mem_union, Set.Nonempty, mem_diff]
        change (∃ x, x ∈ U ∧ x ∉ interior (points b.U ∩ (points p.1 ∩ points p.2))) ↔ _
        rw [hop.interior_eq]
        constructor
        · rintro ⟨x, hxU, hxnot⟩
          by_cases hU' : x ∈ points b.U
          · by_cases h1 : x ∈ points p.1
            · exact Or.inr ⟨x, hxU, fun h2 => hxnot ⟨hU', h1, h2⟩⟩
            · exact Or.inl (Or.inr ⟨x, hxU, h1⟩)
          · exact Or.inl (Or.inl ⟨x, hxU, hU'⟩)
        · rintro ((⟨x, hxU, hnot⟩ | ⟨x, hxU, hnot⟩) | ⟨x, hxU, hnot⟩)
          · exact ⟨x, hxU, fun h => hnot h.1⟩
          · exact ⟨x, hxU, fun h => hnot h.2.1⟩
          · exact ⟨x, hxU, fun h => hnot h.2.2⟩
      rw [heq]
      have hgen : MeasurableSet {V : Window | (U \ points V).Nonempty} :=
        MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩
      exact ((MeasurableSet.const _).union (measurable_fst hgen)).union (measurable_snd hgen)
    have heq_f : (fun h => leaveOpen b.U (A h)) =
        (fun p : Window × Window => win (points b.U ∩ (points p.1 ∩ points p.2))) ∘
          fun h => (A₁ h, A₂ h) := by
      funext h
      change win (points b.U ∩ ⋂ i, points (A h i)) = win (points b.U ∩ (points (A₁ h) ∩ points (A₂ h)))
      congr 2
      ext z
      simp [A, Fin.forall_fin_two]
    rw [heq_f]
    exact (hm.comp (hA₁_m.prodMk hA₂_m)).aemeasurable
  exact (h25_3.1 _ hAu_m hAu_all).2 hCu

/-! ### Generalized exposed-bank `oddAcross` WITHOUT requiring `G₁ ≤ G₂` -/

/-- If `SplitMean` holds for `(G₁, A₁, M₁)` and `(G₂, A₂, M₂)` on the same field `h`, and
`f₁` (resp. `f₂`) is `G₁`-recorded (resp. `G₂`-recorded) and a.s. a `bankChart` for `A₁`
(resp. `A₂`), then almost surely on `{ω | f₁ ω = f₂ ω ∧ A₂ ω ≤ A₁ ω ∧ MapsTo (f₁ ω) (halfDisk r) (points (A₂ ω))}`,
`M₂ ω - M₁ ω` is `oddAcross u` along `f₁ ω` for all `u ∈ Ioo 0 r`.
Crucially, this requires NO `G₁ ≤ G₂` inclusion (allowing `G₁` to be a single-slit observation
and `G₂` to be the union `LocalMean` observation). -/
theorem splitMean_oddAcross_on_eq_chart {Ω : Type} (G₁ G₂ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [hp : IsProbabilityMeasure P]
    (b : Background) (h M₁ M₂ : Ω → Fld b.U) (A₁ A₂ : Ω → Window)
    (f₁ f₂ : Ω → ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ)
    (hA₁_le : ∀ᵐ x ∂P, A₁ x ≤ b.U) (hA₂_le : ∀ᵐ x ∂P, A₂ x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A₁ M₁)
    (hm₂ : letI := mΩ; SplitMean b P G₂ h A₂ M₂)
    (hc₁ : letI := mΩ; Recorded P G₁ f₁) (hc₂ : letI := mΩ; Recorded P G₂ f₂)
    (hf₁ : ∀ᵐ x ∂P, BankChartHyp[points (A₁ x), r, f₁ x])
    (hf₂ : ∀ᵐ x ∂P, BankChartHyp[points (A₂ x), r, f₂ x]) :
    ∀ᵐ x ∂P, f₁ x = f₂ x → A₂ x ≤ A₁ x →
      MapsTo (f₁ x) (halfDisk r) (points (A₂ x)) →
      ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M₂ x - M₁ x) ∘ f₁ x) := by
  letI := mΩ
  have hs₁ : ∀ᵐ x ∂P, A₁ x ≤ A₁ x ∧ A₁ x ≤ b.U ∧ BankChartHyp[points (A₁ x), r, f₁ x] := by
    filter_upwards [hA₁_le, hf₁] with x h₁ h₂
    exact ⟨le_rfl, h₁, h₂⟩
  have hs₂ : ∀ᵐ x ∂P, A₂ x ≤ A₂ x ∧ A₂ x ≤ b.U ∧ BankChartHyp[points (A₂ x), r, f₂ x] := by
    filter_upwards [hA₂_le, hf₂] with x h₁ h₂
    exact ⟨le_rfl, h₁, h₂⟩
  obtain ⟨R₁, hR₁, hR₁eq, hM₁⟩ := N25_5BankRandomMoment.exists_pulled_residual hG₁ hm₁.2.2.2.2 hc₁ hs₁
  obtain ⟨R₂, hR₂, hR₂eq, hM₂⟩ := N25_5BankRandomMoment.exists_pulled_residual hG₂ hm₂.2.2.2.2 hc₂ hs₂
  let D (ω : Ω) := R₁ ω - R₂ ω
  have hD : AEMeasurable D P := N25_5BankMoments.aemeasurable_sub_field hR₁ hR₂
  have hMom : N25_5BankMoments.CollarMoment P D (4 * (2 * Real.pi)) :=
    N25_5BankMoments.collarMoment_sub hR₁ hR₂ (by positivity) hM₁ hM₂
  let g (ω : Ω) := hvalue (M₂ ω - M₁ ω) ∘ f₁ ω
  have hOdd := N25_5BankWeak.ae_oddAcross_of_collarMoment hr (by positivity : 0 ≤ 4 * (2 * Real.pi))
    hD hMom g
  filter_upwards [hA₁_le, hA₂_le, hf₁, hm₁.2.2.2.1, hm₂.2.2.2.1, hR₁eq, hR₂eq, hOdd] with
      ω hle₁ hle₂ hchart₁ hharm₁ hharm₂ hR₁ω hR₂ω hOddω heq hsub havoid
  obtain ⟨hh, hrep⟩ := N25_5BankRead.residual_difference_bank (h := h ω) hchart₁ hsub hle₁
    hharm₁ hharm₂ havoid
  have hDrep (ψ : Test (hCap r)) : D ω ψ = ∫ z, g ω z * ψ z := by
    change R₁ ω ψ - R₂ ω ψ = _
    rw [hR₁ω, hR₂ω, ← heq]
    exact hrep ψ
  obtain ⟨v, hv, hvEq, hvOdd⟩ := hOddω hh hDrep
  intro u hu
  have hsubD : halfDisk u ⊆ halfDisk r := fun z hz => ⟨hz.1, Metric.ball_subset_ball hu.2.le hz.2⟩
  exact ⟨v, hv.mono (Metric.ball_subset_ball hu.2.le), hvEq.mono hsubD,
    fun z hz => hvOdd z (Metric.ball_subset_ball hu.2.le hz)⟩

end IGBlueprint.Lib.N27_4
