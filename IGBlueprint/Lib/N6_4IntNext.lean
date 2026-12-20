import IGBlueprint.Lib.N6_4IntExtend
import IGBlueprint.Lib.N6_4Tip

/-! Node 6.4, interior tips. Continuation of a read prefix agreement at an
interior tip: when the first path is read through a matched chart as an
initial piece of the second and its tip lies inside a fitting cap, the
agreement extends past the tip, for samples with interior receiving
carriers read from equal fields. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N4_6ClosedHit IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N4_6LandingDensity
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts IGBlueprint.Lib.N4_6ReceiverSample

/-- **Continuation at an interior tip.** -/
theorem int_tip_next {v w : Word} (hv : v.ordered) (hvr : v.ready) (hw : w.ready)
    {M : MatchChart v w} (hI : Ioi 0 ⊆ M.I) {s : Side} {C : Cap} (hC : C.valid) {x ρ : ℝ}
    (hfit : CapFitsOn M s C x ρ) {k : ℝ}
    (D : ∀ i : IntDiskIndex C, IntDiskCharts C (bankA v x ρ) i)
    (D' : ∀ i : IntDiskIndex C, IntDiskCharts C (bankB M x ρ) i)
    (R : ∀ i : IntChartIndex C, IntReceiverCharts C (bankA v x ρ) (bankA v x ρ).w i (D i.1))
    (S : ∀ i : IntChartIndex C, IntReceiverCharts C (bankB M x ρ) (bankB M x ρ).w i (D' i.1))
    (G : ReferenceGraphs) {κ : Type} (Sa Sb : κ → PrefixStop)
    (hSab : ∀ c : ℚ × ℚ, ∀ r : ℚ, 0 < r →
      closedBall (WangWu.ratPt c.1 c.2) (r : ℝ) ⊆ points C.inside →
      ∃ j, Sa j = closedHit ((bankA v x ρ).f '' (pt '' closedBall (WangWu.ratPt c.1 c.2) (r : ℝ))) ∧
        Sb j = closedHit ((bankB M x ρ).f '' (pt '' closedBall (WangWu.ratPt c.1 c.2) (r : ℝ))))
    {a b : Stage} {h h' : HField}
    (hsa : IntSample Sa R G k s a h) (hsb : IntSample Sb S G k s b h')
    (hfield : (bankA v x ρ).read C k h = (bankB M x ρ).read C k h')
    {K : Set Sph} (hK : IsCompact K) (hXK : a.path.trace ⊆ K) (hΦ : ContinuousOn M.Φ K)
    (hΦi : InjOn M.Φ K) (hX : a.path.Simple) (hY : b.path.Simple)
    {t s' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s' ∈ Ioo (0 : ℝ) 1)
    (hpre : (a.path.part 0 t).map M.Φ = b.path.part 0 s')
    (hXP : a.path.run '' Icc 0 t ⊆ (fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I))
    {p : ℂ} (hp : p ∈ points C.inside) (hrun : a.path.run t = (bankA v x ρ).f (pt p)) :
    ∃ d e, t < d ∧ d ≤ 1 ∧ s' < e ∧ e ≤ 1 ∧ (a.path.part 0 d).map M.Φ = b.path.part 0 e := by
  have hga := hsa.1
  have hWa := hsa.2.1
  have ha0 := hsa.2.2.1
  have hla := hsa.2.2.2.1
  have hgb := hsb.1
  have hWb := hsb.2.1
  have hb0 := hsb.2.2.1
  have hlb := hsb.2.2.2.1
  have hLa := clock_raw_pos_alive hga hWa ha0 hla
  have hLb := clock_raw_pos_alive hgb hWb hb0 hlb
  obtain ⟨τ,hτL,hτc,hτr⟩ := exists_alive_time_of_run hga hWa ha0 hla ⟨ht.1.le,ht.2⟩
  obtain ⟨σ,hσL,hσc,-⟩ := exists_alive_time_of_run hgb hWb hb0 hlb ⟨hs.1.le,hs.2⟩
  have hHtip : pt (a.η τ) = (bankA v x ρ).f (pt p) := hτr.symm.trans hrun
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h1 : a.η τ = aff x ρ p := OnePoint.coe_injective hHtip
    rw [h0,hga.1.1] at h1
    have h2 : (aff x ρ p).im = 0 := by rw [← h1]; exact Complex.zero_im
    have h3 : (aff x ρ p).im = ρ * p.im := by simp [aff]
    linarith [mul_pos hfit.pos (inside_im_pos hC hp)]
  have hseg : (a.segment τ).map M.Φ = b.segment σ := by
    rw [segment_eq_part_alive hga hLa τ,segment_eq_part_alive hgb hLb σ,hτc,hσc]
    exact hpre
  have hsub : ∀ u ≤ τ, a.η u ∈ points M.W ∪ Complex.ofReal '' M.I := by
    intro u hu
    have hm : pt (a.η u) ∈ a.path.run '' Icc 0 t := by
      rw [← run_cl_eq hga hLa u]
      exact mem_image_of_mem _ ⟨(cl_mem a u).1,(cl_mono a hu).trans hτc.le⟩
    obtain ⟨z,hz,he⟩ := hXP hm
    rwa [OnePoint.coe_injective he] at hz
  obtain ⟨d,e,hd,hd1,he,he1,hrA,hrB,hpiece,-⟩ := int_extend hv hvr hw hI hC hfit D D' R S G Sa Sb hSab
    hsa hsb hfield hτ0 hτL hσL hsub hseg hp hHtip
  rw [hτc] at hd hrA hpiece
  rw [hσc] at he hrB hpiece
  have hA := bankA_good_on hvr hC hfit.pos hfit.ray hfit.free
  have hB := bankB_good_on hv hw hC hfit
  have hΦN : ContinuousOn M.Φ ((bankA v x ρ).neighborhood C) := by
    refine (matchChart_Φ_on M).1.mono ?_
    intro y hy
    obtain ⟨y',hy',rfl⟩ := (hy : y ∈ (bankA v x ρ).f '' closure (onSphere C.inside))
    obtain ⟨q',rfl,-⟩ := cap_closure_pt hC hy'
    exact ⟨aff x ρ q',hfit.aff_closure hC hy',rfl⟩
  have hphys := N14_1.bankPiece_physical_agreement hB hA hΦN (fun _ _ => rfl) hs.1.le he.le he1
    ht.1.le hd.le hd1 hrB hrA hpiece.symm
  exact ⟨d,e,hd,hd1,he,he1,prefix_join hK hXK hΦ hΦi hX hY ht.1 hd hd1 hs.1 he he1 hpre hphys.symm⟩

end IGBlueprint.Lib.N6_4
