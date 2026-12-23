import IGBlueprint.Lib.N37_4FinTipAtr
import IGBlueprint.Lib.N37_4FinTipPtu
import IGBlueprint.Lib.N37_4FinTipCor
import IGBlueprint.Lib.N37_4FinGeq

/-!
# Node 37.4: an index for a view at a free tip

`geo_idx`: for a view at the free tip of the part of the ray in a face, a nest of the view and a good chord, there is an index which is good for the
ray, such that the ray after the stop can be read in the view after unzipping the partner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N28_2P2 (Inlay)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)

variable {p : Seed} {U C : Window} {a q : Ray} {J : Measure (MaxPair U)} {T : ℝ} {n : ℕ} {v : SlitView} {N : Nest} {b : Curve}

theorem face_sub (hC : Face U a C) : points C ⊆ points U \ Ray.rangeAt U 0 a := by
  obtain ⟨w, hw, h5⟩ := hC
  rw [h5]; exact connectedComponentIn_subset _ _

theorem face_zero (h : Fib p U a J) (hC : Face U a C) : (0 : ℂ) ∉ points C := fun h1 => (face_sub hC h1).2 h.org

/-- **The index for a view at a free tip.** -/
theorem geo_idx (h : Fib p U a J) (hq : flowing p.q) (hρ : -2 < p.ρ) (hg : TGd U q) (hr : N25_1Fin.Rg p U q) (hb : Vb U q) (hm : ∃ e, Mate U q T e)
    (hC : Face U a C) (hT : T ∈ Ray.inFace U q C) (hf : atFreeTip C (Bt U C q T)) (hv : v.atTip (Rm C (Bt U C q T)) (Bt U C q T))
    (hN : N.valid) (hNI : N.outer.flat ⊆ v.I) (hbc : Core b) (hn : T < Ray.endTime U q n) (hV : (q n).trace T ⊆ points (exhauster U n))
    (hM : MapsTo (localCoord v.f) (points N.middle.inside) (points (exhauster U n))) :
    ∃ i : Chx, IdxAt p U C a q n T i ∧ ∀ (a' : Stage) (t : ℝ≥0), Rgl p.q a' → Goes p.ρ (q n) T i a' t → ∃ (τ : ℂ → ℂ) (β : ℂ → ℝ),
      Inlay i.N₁ (τ '' H) (τ Complex.I) τ β ∧ MapsTo τ H (points N.middle.inside) ∧ (∀ z ∈ H, localCoord v.f (τ z) = i.χ p.ρ (q n) (a'.unzip t z)) ∧
      value '' (b.through N.inner.edge.trace).trace ⊆ τ '' (kcap i.h i.a₁ ∪ Complex.ofReal '' Ioo (-(i.a₁ : ℝ)) i.a₁) ∧
      (∀ z ∈ closure (kcap i.h i.a₁) ∩ H, a'.unzip t z ∈ kcap i.h i.a₂) ∧ ∀ z ∈ kcap i.h i.a₂, a'.unzip t z ∈ kcap i.h i.a₃ := by
  have hfi := hg.fine
  have hA := atRay_of p hg hb hm (face_zero h hC) hT hf hn hv
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := core_set hbc hN
  obtain ⟨s₁, hs₁, hsub⟩ : ∃ s₁ < T, Ioc s₁ T ⊆ Ray.inFace U q C := by
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (inFace_open (C := C) hfi) T hT
    refine ⟨T - ε, by linarith, fun u hu => h1 ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
  obtain ⟨i, hi, k1, k2, k3, k4, k5, k6⟩ := geoStep p.q p.ρ v _ (q n) T (Ray.endTime U q n) s₁ (points (exhauster U n)) _ N hq hρ hA hN hNI hs₁
    (exhauster U n).isOpen hV hM c1 c2 c3 c4 c5
  have hpos : ∀ u ≤ T, posAt U q u = (q n).η u := fun u hu => pos_stage hfi hn.le hu
  have hsT : (i.s : ℝ) ≤ Ray.endTime U q n := (k2.trans hn).le
  have hK := N24_3Fin.hull_trace (hfi.walks.geo n) hsT
  refine ⟨i, ⟨hi, k2, hsub ⟨k1, k2.le⟩, k3, fun z hz => ?_, k5⟩, k6⟩
  have h1 : i.χ p.ρ (q n) z ∈ points C := by
    rcases k4 hz with ⟨w, hw, h2⟩ | ⟨u, hu, h2⟩
    · rw [← h2]
      exact (rm_le C _) (hv.1.1 (view_at hv.1 (N4_1.inside_le_hWin hN.2.1 hw)).2)
    · rw [← h2, ← hpos u hu.2]
      exact (mem_inFace.1 (hsub ⟨k1.trans hu.1, hu.2⟩)).2
  have h2 := face_sub hC h1
  have h3 : i.χ p.ρ (q n) z ≠ 0 := fun h4 => face_zero h hC (h4 ▸ h1)
  have hal : (i.s : ℝ) ∈ Alive U q := ⟨n, hsT⟩
  rw [wn_points h hr hal]
  refine ⟨h2.1, ?_⟩
  rintro (h4 | h4)
  · exact h2.2 h4
  · obtain ⟨u, hu, h5⟩ := (seen_iff hfi hal h3).1 h4
    have h6 := k3.χ_ext hi hK hz
    refine N24_3Fin.Hull.ext_disjoint h6 (Or.inr ⟨u, hu, ?_⟩)
    rw [← hpos u (hu.trans k2.le)]; exact h5

end IGBlueprint.Lib.N37_4Fin
