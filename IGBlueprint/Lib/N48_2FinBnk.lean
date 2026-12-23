import IGBlueprint.Lib.N43_5FinOddP
import IGBlueprint.Lib.N43_5FinGro
import IGBlueprint.Lib.N27_1FinPot
import IGBlueprint.Lib.N43_5FinVan
import IGBlueprint.Lib.N26_1FinField

/-!
# Node 48.2: the boundary values of a conditional mean at the real line

`bank_lim`: let `X` be the Gaussian field with the mean `m` on the half-plane, and let it be Gaussian with the mean `M` off the set `S`
given a richer record. Then `M` grows logarithmically at `S` and at the real line, and `M` has the values of `m` at each part of the
real line which `S` does not reach. The record is on any space, so that it may contain more than the field `X`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N48_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_2Fin (one_chart)
open IGBlueprint.Lib.N43_5Fin (Mean Grows wdw points_wdw wdw_sub im_pos_invCayley shift_mem)

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {X M : Ω → HField} {S : Ω → Set ℂ} {m : ℂ → ℝ}

/-- The distance to the removed set and to the circle. -/
theorem grows_of {S : Set ℂ} {M : HField}
    (h : logBound (hvalue M ∘ N26_2.invCayley) D (N26_2.invCayley ⁻¹' ((H \ S)ᶜ ∩ H) ∪ circle)) : Grows S M := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun z hz => ?_⟩
  set K₁ : Set ℂ := N26_2.invCayley ⁻¹' ((H \ S)ᶜ ∩ H) ∪ circle with hK₁
  set K₂ : Set ℂ := invCayley ⁻¹' S ∪ circle with hK₂
  have hzD : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
  have hc : circle.Nonempty := ⟨1, by simp [circle]⟩
  have h12 : K₁ ⊆ K₂ := by
    rintro w (hw | hw)
    · left
      have hw : invCayley w ∈ (H \ S)ᶜ ∩ H := hw
      by_contra hcon
      exact hw.1 ⟨hw.2, hcon⟩
    · exact Or.inr hw
  have he : Metric.infDist z K₁ = Metric.infDist z K₂ := by
    refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset h12 (hc.mono subset_union_right))
    refine (Metric.le_infDist (hc.mono subset_union_right)).2 fun y hy => ?_
    by_cases hyD : ‖y‖ < 1
    · refine Metric.infDist_le_dist_of_mem ?_
      rcases hy with hy | hy
      · exact Or.inl ⟨fun h => h.2 hy, im_pos_invCayley hyD⟩
      · exact Or.inr hy
    · have hcont : ContinuousOn (fun t : ℝ => ‖z + t * (y - z)‖) (Icc 0 1) := by fun_prop
      obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc zero_le_one hcont (show (1 : ℝ) ∈ Icc _ _ from
        ⟨by simpa using hzD.le, by simpa using not_lt.1 hyD⟩)
      have hm : z + t * (y - z) ∈ K₁ := Or.inr (mem_sphere_zero_iff_norm.2 ht1)
      refine (Metric.infDist_le_dist_of_mem hm).trans ?_
      rw [dist_eq_norm, dist_eq_norm, show z - (z + t * (y - z)) = -(t * (y - z)) by ring, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev z y]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [← he]
  exact hb z ⟨hz.1, fun h => hz.2 (h12 h)⟩

theorem bank_lim [IsProbabilityMeasure P] (hG : G ≤ mΩ) (hm : Mean m) (hfd : GFF P X m)
    (hrec : Recorded P G fun x => wdw (S x)) (hop : ∀ᵐ x ∂P, IsOpen (H \ S x)) (hharm : ∀ᵐ x ∂P, HarmonicDist (M x) (H \ S x))
    (hg : GreenGiven P G X M fun x => H \ S x) :
    ∀ᵐ x ∂P, Grows (S x) (M x) ∧ ∀ (y r : ℝ), 0 < r → (∀ w ∈ halfDisk r, w + (y : ℂ) ∈ H \ S x) →
      Tendsto (fun w => hvalue (M x) w - m w) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  have hX : AEMeasurable X P := hfd.2.1.aemeasurable
  have hreg : ∀ φ : HTest, regular hWin m φ = ∫ z, m z * φ z := N25_2.regular_apply (N37_3Cy.locInt_harmH hm.1)
  -- the growth
  have hcond : N26_2.ConditionalField G P X M := ⟨hG, ⟨hg.1, hg.2.1⟩, fun φ =>
    N4_5M.condExp_of_greenGiven hg (hop.mono fun h hh => ⟨hh, sdiff_subset⟩) φ (N26_1Fin.gff_integrable hfd φ)⟩
  have h1 := N29_8Fin.disk_log G (K := fun x => (H \ S x)ᶜ) N6_4Fin.greenian_hWin hm.1 hfd hcond (by
    filter_upwards [hop, hharm] with x h1 h2
    refine ⟨h1.isClosed_compl, ?_⟩
    have e : points hWin \ (H \ S x)ᶜ = H \ S x := by
      rw [Set.sdiff_compl]; exact inter_eq_self_of_subset_right sdiff_subset
    rw [e]; exact h2)
  -- the odd difference
  have hs₁ : SplitMean (.proper hWin m) P ⊥ X (fun _ => hWin) (fun _ => regular hWin m) := by
    refine N27_3K1.split_of_green bot_le hX ⟨aemeasurable_const, fun B _ => ?_⟩ (ae_of_all _ fun _ => ⟨m, hm.1, fun φ _ => hreg φ⟩)
      (N26_1Fin.gff_green (LQGMetric.zbAdmissible_of_subset_H subset_rfl) (N37_3Cy.locInt_harmH hm.1) hfd)
    exact ⟨{x | hWin ∈ B}, @MeasurableSet.const _ ⊥ _, ae_of_all _ fun _ => Iff.rfl⟩
  have hs₂ : SplitMean (.proper hWin m) P G X (fun x => wdw (S x)) M := by
    refine N27_3K1.split_of_green hG hX hrec ?_ ?_
    · filter_upwards [hharm, hop] with x h2 h3
      rw [points_wdw h3]; exact h2
    · exact N26_1Fin.greenGiven_congr hg (ae_of_all _ fun _ => rfl) (hop.mono fun x hx => (points_wdw hx).symm)
  have hone : ∀ (a ρ : ℚ), 0 < ρ → ∀ᵐ x ∂P, x ∈ (univ : Set Ω) →
      MapsTo (fun w : ℂ => w + (a : ℝ)) (halfDisk ρ) (points (wdw (S x))) →
        ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u (hvalue (M x - regular hWin m) ∘ fun w : ℂ => w + (a : ℝ)) := by
    intro a ρ hρ
    refine one_chart (fun G₁ G _ P b h M₁ M A B f r => N25_5Fin.n25_5_of G₁ G P b h M₁ M A B f r) (G₁ := ⊥) bot_le hG
      (b := .proper hWin m) hX (ae_of_all _ fun x => ⟨wdw_sub _, le_rfl⟩) hs₁ hs₂ (f := fun _ w => w + (a : ℝ)) (fun w => @measurable_const _ _ _ ⊥ _)
      (@MeasurableSet.univ _ ⊥) (ae_of_all _ fun x _ => ?_)
    refine ⟨by exact_mod_cast hρ, (differentiableOn_id.add_const _), fun w _ v _ h => add_right_cancel h, fun w hw => shift_mem hw.1 _,
      fun t ht L hL hLc => ?_⟩
    have h3 : IsClosed ((fun w : ℂ => w + (a : ℝ)) ⁻¹' L) := hLc.isClosed.preimage (by fun_prop)
    have h4 : (t : ℂ) ∉ (fun w : ℂ => w + (a : ℝ)) ⁻¹' L := fun h => by
      have h5 : 0 < ((t : ℂ) + (a : ℝ)).im := hL h
      simp at h5
    exact nhdsWithin_le_nhds (h3.isOpen_compl.mem_nhds h4)
  have hall : ∀ᵐ x ∂P, ∀ (a ρ : ℚ), 0 < ρ → MapsTo (fun w : ℂ => w + (a : ℝ)) (halfDisk ρ) (points (wdw (S x))) →
        ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u (hvalue (M x - regular hWin m) ∘ fun w : ℂ => w + (a : ℝ)) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun ρ => ?_
    by_cases hρ : 0 < ρ
    · exact (hone a ρ hρ).mono fun x hx _ => hx trivial
    · exact ae_of_all _ fun x hx => absurd hx hρ
  filter_upwards [h1, hall, hop, hharm] with x g1 g2 g3 g4
  refine ⟨grows_of (g1 rfl hm.2), fun y r hr hy => ?_⟩
  -- a rational half disk around `y`
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show y < y + r / 4 by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show r / 4 < r / 2 by linarith)
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hmaps : MapsTo (fun w : ℂ => w + (a : ℝ)) (halfDisk ρ) (points (wdw (S x))) := fun w hw => by
    rw [points_wdw g3]
    have h3 : w + ((a - y : ℝ) : ℂ) ∈ halfDisk r := by
      refine ⟨shift_mem hw.1 _, mem_ball_zero_iff.2 ?_⟩
      have h4 := mem_ball_zero_iff.1 hw.2
      have h5 : ‖((a - y : ℝ) : ℂ)‖ < r / 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
      linarith [norm_add_le w ((a - y : ℝ) : ℂ)]
    have h4 := hy _ h3
    have e : w + ((a - y : ℝ) : ℂ) + y = w + (a : ℝ) := by push_cast; ring
    rwa [e] at h4
  obtain ⟨u, hu1, hu2⟩ := exists_between (show r / 4 < (ρ : ℝ) from hρ1)
  have h5 := N27_1Fin.oddAcross_lim (g2 a ρ (by exact_mod_cast hρ0) hmaps u ⟨by linarith, hu2⟩) (y - a) ⟨by linarith, by linarith⟩
  have h6 : Tendsto (fun w : ℂ => w - (a : ℝ)) (𝓝[H] (y : ℂ)) (𝓝[H] ((y - a : ℝ) : ℂ)) := by
    have := N43_5Fin.tendsto_shift (-a) y
    simpa [sub_eq_add_neg] using this
  have h7 := h5.comp h6
  obtain ⟨g, c1, c2⟩ := g4
  -- the values near `y`
  have hnear : ∀ᶠ w in 𝓝[H] (y : ℂ), w ∈ H \ S x := by
    have h8 : ∀ᶠ w in 𝓝[H] ((y - a : ℝ) : ℂ), w ∈ halfDisk ρ := by
      refine inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds ?_))
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    filter_upwards [h6.eventually h8] with w hw
    have := hmaps hw
    rw [points_wdw g3] at this
    simpa using this
  refine h7.congr' ?_
  filter_upwards [hnear] with w hw
  simp only [Function.comp_apply, sub_add_cancel]
  rw [N27_3K1.hvalue_sub g3 sdiff_subset c1 (fun w hw => hm.1 w hw.1) c2 (fun φ _ => hreg φ) hw,
    N26_2.hvalue_eq (U := hWin) g3 sdiff_subset c1 c2 hw]

end IGBlueprint.Lib.N48_2Fin
