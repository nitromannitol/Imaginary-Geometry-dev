import IGBlueprint.Lib.N23_1ObserverChartBase
import IGBlueprint.Lib.N24_3ClockInverseRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint.Lib.N23_1 (ExteriorHull hullCapacity)
open IGBlueprint N21_3 N20_0 N22_1
open TopologicalSpace (NonemptyCompacts)

/-- The seed convergence and global continuity are retained on every
absolute cut, so its hull code can be read independently of the full ray. -/
theorem goodCond_absolute {e : PlaneRay} (he : GoodCond e) (s : ℝ) : GoodCond (e.absolute s) := by
  refine ⟨⟨he.1.1.comp (continuous_const.min continuous_id),
    he.1.2.comp (continuous_const.min continuous_id)⟩,?_⟩
  intro k
  obtain ⟨N,hN⟩ := he.2 k
  obtain ⟨M,hM⟩ := exists_nat_ge (-s)
  refine ⟨max N M,?_⟩
  intro q
  have hqN : (q.1:ℝ)≤-(N:ℝ) := q.2.trans (by exact neg_le_neg (by exact_mod_cast le_max_left N M))
  have hqs : (q.1:ℝ)≤ s := q.2.trans (by
    have hm : -((max N M : ℕ):ℝ)≤-(M:ℝ) := by exact neg_le_neg (by exact_mod_cast le_max_right N M)
    linarith)
  simpa [PlaneRay.absolute,min_eq_right hqs] using hN ⟨q.1,hqN⟩

theorem hullNC_absolute {e : PlaneRay} (he : GoodCond e) (s t : ℝ) :
    hullNC (e.absolute s) t=hullNC e (min s t) := by
  apply NonemptyCompacts.ext
  rw [coe_hullNC (goodRay_of_goodCond (goodCond_absolute he s)),
    coe_hullNC (goodRay_of_goodCond he),trace_absolute]

/-- The extended clock at a deterministic source time is read from
that source history, including times later than the actual exit. -/
theorem image_clock_prefix_reader {V : Window} {W : ℂ≃ₜℂ} (hW : W 0=0)
    {θ : PlaneRay×ℝ→ℝ} (hθ : Measurable θ)
    (hθeq : ∀ e s,e∈planeCont→ GoodCond e→(hullNC e s).map W W.continuous∈ExteriorHull→
      θ (e,s)=hullCapacity ((hullNC e s).map W W.continuous))
    (s : ℝ) :
    ∃ C : PlaneRay→ℝ,Measurable C ∧ ∀ e,e∈planeCont→ GoodCond e→ e.stoppedAt V→
      e.geometricTo (e.exitTime V)→ C (e.absolute s)=extendedImageClock θ V (e,s) := by
  let C (e : PlaneRay) := θ (e,exitClockRead V s e)+s-exitClockRead V s e
  refine ⟨C,((hθ.comp (measurable_id.prodMk (measurable_exitClockRead V s))).add_const s).sub
    (measurable_exitClockRead V s),?_⟩
  intro e hc hg he hgeo
  let t := min s (e.exitTime V)
  have ht : t≤ e.exitTime V := min_le_right _ _
  have hts : t≤ s := min_le_left _ _
  have hgc : e.geometricTo t := by
    refine ⟨hgeo.1,hgeo.2.1.mono (Iic_subset_Iic.2 ht),
      hgeo.2.2.1.mono (Iic_subset_Iic.2 ht),fun u hu=>?_⟩
    obtain ⟨hx,htip,hct,hstep⟩ := hgeo.2.2.2 u (hu.trans ht)
    exact ⟨hx,htip,hct.mono (fun r hr=>hr.trans ht),fun r hr=>hstep r (hr.trans ht)⟩
  have hex := image_hull_exterior (goodRay_of_goodCond hg) hgc W hW
  have hca : e.absolute s∈planeCont :=
    ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),hc.1.2.comp (continuous_const.min continuous_id)⟩,
      hc.2.comp (continuous_const.min continuous_id)⟩
  have hHull : hullNC (e.absolute s) t=hullNC e t := by
    rw [hullNC_absolute hg,min_eq_right hts]
  have hθa := hθeq (e.absolute s) t hca (goodCond_absolute hg s) (hHull.symm ▸ hex)
  have hθe := hθeq e t hc hg hex
  dsimp only [C,extendedImageClock]
  rw [exitClockRead_absolute hc he,planeContinuous,if_pos hc]
  change θ (e.absolute s,t)+s-t=θ (e,t)+max 0 (s-e.exitTime V)
  rw [hθa,hHull,hθe]
  dsimp only [t]
  by_cases h : s≤ e.exitTime V
  · rw [min_eq_left h,max_eq_left (sub_nonpos.2 h)]
    ring
  · have h' := le_of_not_ge h
    rw [min_eq_right h',max_eq_right (sub_nonneg.2 h')]
    ring

end IGBlueprint.Lib.N24_3
