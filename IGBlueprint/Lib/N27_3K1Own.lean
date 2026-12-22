import IGBlueprint.Lib.N27_3K1Def
import IGBlueprint.Lib.N27_3K1Pull
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N27_1FinMy
import IGBlueprint.Lib.N26_1FinRecover

/-!
# Node 27.3, piece K1: the mean of one ray alone at its past

`own_mean`: off the past a grounded field is a harmonic function, and near the tip, read in the chart `bank`,
its difference with the exterior mean of the ray tends to zero at the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N27_3Fin LQGMetric
open IGBlueprint.Lib.N24_3Fin (hull_trace)

/-- The past of a ray as the past of its record. -/
theorem rcd_geo {e : PlaneRay} {s T : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) :
    (e.absolute s).geometricTo s :=
  (N22_1Fin.SamePast.absolute e s).geometricTo (N30_1PastGeometry.geometricTo_mono hg hs)

theorem rcd_trace (e : PlaneRay) (s : ℝ) : (e.absolute s).trace s = e.trace s := N27_3Fin.trace_absolute e s

theorem rcd_extMean (e : PlaneRay) (s : ℝ) (p : Seed) : (e.absolute s).extMean p s = e.extMean p s :=
  ((N22_1Fin.SamePast.absolute e s).extMean le_rfl p).symm

theorem hul_rcd (z : ℂ) (T : PlaneRay → ℝ) (e : PlaneRay) : hul z (rcdAt T e) = (· + z) '' e.trace (T e) := by
  show (fun w => w + z) '' (e.absolute (T e)).trace (T e) = _
  rw [rcd_trace]

/-- The chart at the tip runs in the exterior of the past. -/
theorem bank_ext {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) {u : ℂ} (hu : u ∈ IGBlueprint.H) :
    N27_3Fin.bank z r u - z ∈ r.2.exterior r.1 := by
  have h1 := (hull_trace hg le_rfl).F_mem (N27_3K2.E_punc hu (r.2.U r.1))
  show N24_3Fin.F _ _ + z - z ∈ _
  rw [add_sub_cancel_right]
  exact h1

theorem bank_zero (z : ℂ) (r : Rcd) (u : ℂ) : N27_3Fin.bank z r u - z = N27_3Fin.bank 0 r u := by
  show N24_3Fin.F _ _ + z - z = N24_3Fin.F _ _ + 0
  ring

/-- **The mean of a grounded field at the past.** -/
theorem own_mean {V : Window} (hV : ZBAdmissible V) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {e : PlaneRay}
    {s T : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) (hKV : e.trace s ⊆ points V) {p : Seed} {N : Fld V}
    (hN : e.grounded p m s N) :
    ∃ g : ℂ → ℝ, Harmonic (points V \ e.trace s) g ∧
      (∀ φ : Test V, tsupport φ ⊆ points V \ e.trace s → N φ = ∫ w, g w * φ w) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, Tendsto (fun u => g (N27_3Fin.bank 0 (s, e.absolute s) u) -
        e.extMean p s (N27_3Fin.bank 0 (s, e.absolute s) u)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) := by
  set r : Rcd := (s, e.absolute s) with hr
  have hgr : r.2.geometricTo r.1 := rcd_geo hg hs
  have htr : r.2.trace r.1 = e.trace s := rcd_trace e s
  have hhul : hul 0 r = e.trace s := by
    show (fun w => w + 0) '' r.2.trace r.1 = _
    rw [htr]; simp
  have hH := hull_trace hg hs
  have hKc : IsClosed (e.trace s) := hH.comp.isClosed
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau hH.comp hKV
  obtain ⟨g, S, h1, h2, h3⟩ := N27_1Fin.exists_mean hKc hm hV hψ hN
  refine ⟨g, h1, h2, fun t ht => ?_⟩
  obtain ⟨V₁, hV₁, hKV₁, hψ₁⟩ := hψ.2.2.2
  let A : Window := ⟨points V \ e.trace s, V.isOpen.sdiff hKc⟩
  set W : Set ℂ := (V₁ ∩ points V) \ e.trace s
  have hWA : W ⊆ points A := fun w hw => ⟨hw.1.2, hw.2⟩
  have hd : Harmonic W fun w => g w - e.mean p s w := fun w hw => by
    have a1 := h1 w (hWA hw)
    have a2 := hN.1.1 w hw.2
    exact a1.sub a2
  have hS : ∀ φ : Test V, tsupport φ ⊆ W → ∫ w, (g w - e.mean p s w) * φ w = greenCov (points A) S φ := by
    intro φ hφ
    rw [show points A = points V \ e.trace s from rfl, ← h3 φ (hφ.trans hWA)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    beta_reduce
    by_cases hw : w ∈ tsupport φ
    · rw [hψ₁ (hφ hw).1.1]; ring
    · rw [image_eq_zero_of_notMem_tsupport hw]; ring
  have hB := N27_3K2.bkChart_bank (z := 0) hgr (Ω := (hul 0 r)ᶜ) disjoint_compl_left one_pos
    (fun u hu hh => by
      rw [hhul] at hh
      have h5 := bank_ext (z := 0) hgr hu.1
      rw [sub_zero] at h5
      have h6 : N27_3Fin.bank 0 r u ∉ r.2.trace r.1 := N24_3Fin.Hull.ext_disjoint h5
      exact h6 (htr ▸ hh))
  -- a small half disc goes into the good neighbourhood
  have hK1 : ∀ t : ℝ, ∀ᶠ u in 𝓝[IGBlueprint.H] (t : ℂ), N27_3Fin.bank 0 r u ∈ V₁ ∩ points V := fun t =>
    (N27_3K2.bank_tendsto hgr t).eventually ((hV₁.inter V.isOpen).mem_nhds (by
      have := N27_3K2.bank_real_mem (z := 0) hgr t
      rw [hhul] at this
      exact ⟨hKV₁ this, hKV this⟩))
  obtain ⟨ρ, hρ, hρ1⟩ := Metric.mem_nhdsWithin_iff.1 (hK1 t)
  set δ : ℝ := min ρ (1 - |t|)
  have ht1 : |t| < 1 := abs_lt.2 ht
  have hδ : 0 < δ := lt_min hρ (by linarith)
  have hsub : ball (t : ℂ) δ ⊆ ball ((0 : ℝ) : ℂ) (min 1 1) := by
    intro u hu
    rw [min_self, mem_ball, Complex.ofReal_zero, dist_zero_right]
    have a1 : ‖u - t‖ < 1 - |t| := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hu).trans_le (min_le_right _ _)
    have a2 : ‖u‖ ≤ ‖u - t‖ + ‖(t : ℂ)‖ := by simpa using norm_add_le (u - t) t
    rw [Complex.norm_real, Real.norm_eq_abs] at a2
    linarith
  have hext : ∀ u ∈ IGBlueprint.H, N27_3Fin.bank 0 r u ∈ e.exterior s := fun u hu => by
    have h5 := bank_ext (z := 0) hgr hu
    rw [sub_zero] at h5
    rwa [show r.2.exterior r.1 = e.exterior s from ((N22_1Fin.SamePast.absolute e s).exterior le_rfl).symm] at h5
  have hmap : MapsTo (N27_3Fin.bank 0 r) (IGBlueprint.H ∩ ball (t : ℂ) δ) W := fun u hu =>
    ⟨hρ1 ⟨ball_subset_ball (min_le_left _ _) hu.2, hu.1⟩, N24_3Fin.Hull.ext_disjoint (hext u hu.1)⟩
  have key := N27_1Fin.bank_point hV (A := A) (fun w hw => hw.1) S hWA hd hS hδ
    (hB.diff.mono (inter_subset_inter_right _ hsub)) (hB.inj.mono (inter_subset_inter_right _ hsub)) hmap
    (fun t' _ L hL hLc => (N27_3K2.bank_tendsto hgr t').eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => by
      have := N27_3K2.bank_real_mem (z := 0) hgr t'
      rw [hhul] at this
      exact (hL h).2 this))
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  show g _ - e.mean p s _ = _
  rw [PlaneRay.mean, ite_eq_left (hext u hu)]

end IGBlueprint.Lib.N27_3K1
