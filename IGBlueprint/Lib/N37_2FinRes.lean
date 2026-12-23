import IGBlueprint.Lib.N37_2FinRec
import IGBlueprint.Lib.N37_2FinCen
import IGBlueprint.Lib.N37_2FinRnd
import IGBlueprint.Lib.N30_4FinOwMa

/-!
# Node 37.2: the kernel for the corrected data, and its residual at the tip

`kernel_zc`: the second clause of 37.2 for the corrected data, without the tips. `res_ae`: the residual vanishes at the bank of all
charts at the tip of the second ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi
  N30_4FinCur N30_4FinSMe LQGMetric

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
variable {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω} {S : Ω → RayCut}

/-- **The kernel for the corrected data.** -/
theorem kernel_zc (hd : d.valid P m) (hs : d.stop P S) : ∃ M : Ω → Fld U, Recovers P (ZC d S) M ∧
    GreenGiven P (readSigma P (ZC d S)) d.h M (points ∘ d.remains S) ∧ ∀ᵐ x ∂P, HarmonicDist (M x) (points (d.remains S x)) := by
  obtain ⟨M, hM⟩ := kernel_rn hd hs
  obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := hM
  have hpos : P.restrict (rn d m S).positive = P := Measure.restrict_eq_self_of_ae_mem (ae_of_all _ fun x =>
    ⟨0, by show RayCut.full ≠ .seed; simp⟩)
  rw [hpos] at h1 h2 h3
  have hfield : (rn d m S).field = d.h := funext fun x => by
    have ho : (rn d m S).origin x = 0 := origin_zero (ne_top hd) _ _ _
    show shift (d.h x) (-((rn d m S).origin x : ℝ) * p.r) = _
    rw [ho, Int.cast_zero, neg_zero, zero_mul, N21_2Fin.shift_zero]
  have hsig : readSigma P (rn d m S).R = readSigma P (ZC d S) := by
    obtain ⟨-, f, hf, hfe⟩ := recovers_all hd hs
    obtain ⟨-, g, hg, hge⟩ := recovers_back (m := m) hd hs
    exact le_antisymm (N26_1Fin.readSigma_mono hf hfe) (N26_1Fin.readSigma_mono hg hge)
  rw [hfield, hsig] at h3
  have hc := ae_compl hd hs
  refine ⟨M, N30_4Fin.Recovers.trans (recovers_all hd hs) h1, ⟨h3.1, h3.2.1, fun φ => ?_⟩, ?_⟩
  · filter_upwards [h3.2.2 φ, hc] with x h4 h5
    refine h4.trans ?_
    show charGaussian _ (greenCov (points ((rn d m S).complement x)) φ φ) = charGaussian _ (greenCov (points (d.remains S x)) φ φ)
    rw [h5.2.1]; rfl
  · filter_upwards [h2, hc] with x h4 h5
    rw [← h5.2.1]; exact h4

/-- The data with a live cut before the end of the level `k`. -/
def okS (U : Window) (k : ℕ) : Set (RayCut × Ray × Ray) :=
  {y | (y.1 ≠ .seed ∧ y.1 ≠ .full) ∧ y.2.2 (lvl U (exhauster U k)) ∉ N27_1Q10.Out (exhauster U k)}

theorem measurableSet_okS (U : Window) (k : ℕ) : MeasurableSet (okS U k) := by
  have h1 : Measurable fun y : RayCut × Ray × Ray => y.2.2 (lvl U (exhauster U k)) :=
    (measurable_pi_apply (lvl U (exhauster U k))).comp (measurable_snd.comp measurable_snd)
  exact ((measurable_fst measurableSet_seed.compl).inter (measurable_fst measurableSet_fullCut.compl)).inter
    (h1 (N27_1Q10.measurableSet_out _).compl)

/-- **The residual at the tip.** -/
theorem res_ae (hd : d.valid P m) (hs : d.stop P S) {M : Ω → Fld U} (hM : Recovers P (ZC d S) M)
    (hG : GreenGiven P (readSigma P (ZC d S)) d.h M (points ∘ d.remains S)) :
    ∀ᵐ x ∂P, ∀ (k j : ℕ) (t : ℝ), S x = .cut t → t < Ray.endTime U (d.second x) k → 8 * rad j < 1 →
      bankChart (points (d.remains S x)) (2 * rad j) ((d.second x k).capMap p t (rad j)) →
      Nice (2 * rad j) (pullAdd (hCap (2 * rad j)) ((d.second x k).capMap p t (rad j)) (fun _ => 0) (d.h x - M x)) := by
  have hprob : IsProbabilityMeasure P := hd.2.2.2.2.2.2.2.1
  have hh : AEMeasurable d.h P := hd.2.2.2.2.2.2.2.2.1.1
  have hu := hd.2.2.1
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ?_
  by_cases h8 : 8 * rad j < 1
  swap
  · exact ae_of_all _ fun x t _ _ h => absurd h h8
  set l := lvl U (exhauster U k) with hl
  -- the data of a live cut have a regular past
  have hread : ∀ᵐ x ∂P, ∀ t, S x = .cut t → (ZC d S x ∈ okS U k ↔ t < Ray.endTime U (d.second x) k) ∧
      (t < Ray.endTime U (d.second x) k → ∃ i : ℤ, (ZC d S x).2.2 k = ((d.second x k).absolute t).addIndex i ∧
        (ZC d S x).2.2 k ∈ Good ∧ ((ZC d S x).2.2 k).geometricTo t) := by
    filter_upwards [(ae_rg hd).2] with x hx t ht
    have hγ : Rg p U (d.second x) := hx 1
    have hc : S x ≠ .seed := by rw [ht]; simp
    have hz : ZC d S x = (.cut t, d.first x, ((RayCut.cut t).sample (d.second x)).addIndex (-(RayCut.cut t).index U (d.second x))) := by
      rw [zc_cut hc, ht]
    rw [hz]
    refine ⟨?_, fun hlt => ⟨_, rfl, ?_, ?_⟩⟩
    · have h1 := out_iff hγ (hγ.ex.1 k).1 t (-(RayCut.cut t).index U (d.second x))
      rw [en_eq hγ k] at h1
      rw [← not_le, ← h1]
      exact ⟨fun h => h.2, fun h => ⟨by simp, h⟩⟩
    · exact N26_1Fin.good_addIndex (good_absolute (hγ.adm k).good t) _
    · exact N26_1Fin.geometricTo_addIndex _ _ ((SamePast.absolute _ t).geometricTo ((hγ.adm k).geometricTo_le hlt.le))
  obtain ⟨F, hF, hFe, hFs⟩ := N30_4FinOwM.subtype_obs (F₀ := ZC d S) (aem_zc hd hs)
    (S := {y | y ∈ okS U k → y.2.2 k ∈ Good ∧ (y.2.2 k).geometricTo (tcv y.1)}) (by
      filter_upwards [hread] with x hx hok
      rcases hS : S x with _ | t | _
      · exact absurd hS hok.1.1
      · obtain ⟨h1, h2⟩ := hx t hS
        obtain ⟨i, -, h3, h4⟩ := h2 (h1.1 hok)
        refine ⟨h3, ?_⟩
        show PlaneRay.geometricTo _ (tcv (S x))
        rw [hS]; exact h4
      · exact absurd hS hok.1.2)
  obtain ⟨f, hf, hfe⟩ := tipRead p (rad j) (rad_pos j) h8
  set f₁ : {y : RayCut × Ray × Ray | y ∈ okS U k → y.2.2 k ∈ Good ∧ (y.2.2 k).geometricTo (tcv y.1)} → ℂ → ℂ :=
    fun y => if y.1 ∈ okS U k then f (tcv y.1.1, y.1.2.2 k) else id with hf₁
  have hrd : Measurable fun y : RayCut × Ray × Ray => (tcv y.1, y.2.2 k) :=
    (measurable_tcv.comp measurable_fst).prodMk ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hch : Charts (P.map F) (hCap (2 * rad j)) f₁ := by
    refine ⟨fun w hw => ?_, ae_of_all _ fun y => ?_⟩
    · rw [points_hCap] at hw
      have : (fun y => f₁ y w) = fun y => if y.1 ∈ okS U k then f (tcv y.1.1, y.1.2.2 k) w else w := by
        funext y; simp only [hf₁]; split_ifs <;> rfl
      rw [this]
      exact Measurable.ite (measurable_subtype_coe (measurableSet_okS U k)) (((hf w hw).comp hrd).comp measurable_subtype_coe)
        measurable_const
    · by_cases hy : y.1 ∈ okS U k
      · obtain ⟨h1, h2⟩ := y.2 hy
        obtain ⟨h3, h4, -⟩ := capMap_conf (p := p) h2 (rad_pos j) h8
        have he : EqOn (f₁ y) ((y.1.2.2 k).capMap p (tcv y.1.1) (rad j)) (halfDisk (2 * rad j)) := fun w hw => by
          simp only [hf₁]
          rw [ite_eq_left hy]
          exact hfe _ h1 h2 w hw
        rw [points_hCap]
        exact ⟨h3.congr he, h4.congr he.symm⟩
      · simp only [hf₁]
        rw [ite_eq_right hy]
        exact ⟨differentiableOn_id, injOn_id _⟩
  have hAU : ∀ᵐ x ∂P, d.remains S x ≤ U := (ae_compl hd hs).mono fun x hx => by
    show points _ ⊆ points U
    rw [hx.2.2]; exact sdiff_subset
  have hG' := green_res hh hM hG
  rw [← hFs] at hG'
  have hD : AEMeasurable (fun x => d.h x - M x) P :=
    (N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp_aemeasurable (hh.prodMk hG.1)
  have h1 := randNice P hu.1.2 hu.2.1.nonempty hF hD hAU hG' hch
  filter_upwards [h1, hread, hFe] with x h2 h3 h4 t ht hlt _ hb
  obtain ⟨h5, h6⟩ := h3 t ht
  have hok := h5.2 hlt
  obtain ⟨i, h7, h9, h10⟩ := h6 hlt
  have hsp : SamePast (d.second x k) ((d.second x k).absolute t) t := SamePast.absolute _ _
  have he : EqOn (f₁ (F x)) ((d.second x k).capMap p t (rad j)) (halfDisk (2 * rad j)) := fun w hw => by
    simp only [hf₁]
    rw [h4, ite_eq_left hok]
    have ht' : tcv (ZC d S x).1 = t := by show tcv (S x) = t; rw [ht]; rfl
    rw [ht', hfe (t, (ZC d S x).2.2 k) h9 h10 w hw]
    show ((ZC d S x).2.2 k).capMap p t (rad j) w = _
    rw [h7, capMap_addIndex, capMap_past hsp.symm le_rfl]
  have h11 := h2 (bankChart_congr he hb)
  rwa [N21_2Fin.pullAdd_congr_window (d.h x - M x) (V := hCap (2 * rad j)) (by rw [points_hCap]; exact he) fun _ _ => rfl] at h11

end IGBlueprint.Lib.N37_2Fin
