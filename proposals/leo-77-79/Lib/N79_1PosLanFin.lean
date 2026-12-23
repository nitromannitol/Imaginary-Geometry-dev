import IGBlueprint.Lib.N79_1PosLanEvt
import IGBlueprint.Lib.N77_3FinSuh
import IGBlueprint.Lib.N62_8FinRigEnd
import IGBlueprint.Lib.N5_1Full

/-!
# Step 1a of 79.1: `LandStep`

`ae_off`: the first chord does not come back to the inner edge (5.1, partial sums 0). `rcv`: the conditions of the third clause of 77.3.
`landStep`: the stopped chord is close to the middle line with positive probability, so it stays in the band and lands.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Classical Real

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos
open IGBlueprint.Lib.N80_3Fin (RibbonFits)
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem)
open IGBlueprint.Lib.N79_1Cross (continuous_pt pt_injective value_pt pt_ne)
open IGBlueprint.Lib.N7_3Fin (realPt_not_half realPt_mem realPt_inj closed_cases)

local notation "band" => N79_1Pos.band

variable {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η δ : ℝ} {j : Bool} {T : N79_1Pos.Tube} {f : SphereMap}

/-- **The first chord does not come back to the inner edge.** -/
theorem ae_off (hp : p.good) (hI : 0 < I.modulus) (hη : 0 < η) (hR : RibbonFits I m η) (hT : T.fits p I m η false) :
    ∀ᵐ c ∂chordal p.q T.word, Off I m (2 * η) false T.chart c := by
  have hC := cht_of hI hη hT
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have hav : avoid p.q ≤ 0 := by unfold avoid; linarith [hp.1.2]
  have h1 : ∀ᵐ c ∂chordal p.q T.word, ∀ (s : Side) (a b : ℚ), OpenReading T.word s (Ioo (a : ℝ) b) 0 → Disjoint c.realTrace (Ioo (a : ℝ) b) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases h : OpenReading T.word s (Ioo (a : ℝ) b) 0
    · filter_upwards [N5_1Full.n5_1_full p.q T.word s _ 0 hk hT.2.2.2.1 h hav] with c hc _ using hc
    · exact .of_forall fun c hc => absurd hc h
  filter_upwards [h1] with c hc x hx hre hh hxc
  obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨.left, by show 0 < (-1 : ℝ) * x; linarith⟩
    · exact ⟨.right, by show 0 < (1 : ℝ) * x; linarith⟩
  have hsO : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ((hC.near_edge (.inl rfl) hre hh).and (hsO.mem_nhds hs))
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  have hsub : ∀ y ∈ Ioo (a : ℝ) b, dist y x < ε := fun y hy => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  refine disjoint_left.1 (hc s a b ⟨isOpen_Ioo, isConnected_Ioo (by exact_mod_cast ha2.trans hb1), fun y hy => (hb (hsub y hy)).2, fun y hy => ?_⟩)
    (show x ∈ c.realTrace from hxc) ⟨ha2, hb1⟩
  obtain ⟨⟨h2, h3⟩, h4⟩ := hb (hsub y hy)
  have e : s.sign * |y| = y := by
    have h5 : 0 < s.sign * y := h4
    cases s
    · simp only [Side.sign] at h5 ⊢; rw [abs_of_neg (by linarith)]; ring
    · simp only [Side.sign] at h5 ⊢; rw [abs_of_pos (by linarith)]; ring
  have := left_cum (s := s) (r := |y|) hp hI hη hR hT (abs_nonneg y) (by rw [e]; exact h2) (by rw [e]; exact h3)
  simpa using this

/-- An access of a chart read in the chart itself. -/
theorem access_self {x y : Sph} {U : Region} (hf : ChordChart f U x y) {u : Sph} (hu : u ∈ closure half) :
    Tendsto (InverseOn f half ∘ f) (𝓝[half] u) (𝓝 u) ∧ ∀ z, Tendsto (InverseOn f half ∘ f) (𝓝[half] u) (𝓝 z) → z = u := by
  have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  have h1 : Tendsto (InverseOn f half ∘ f) (𝓝[half] u) (𝓝 u) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have h2 : InverseOn f half (f v) ∈ half ∧ f (InverseOn f half (f v)) = f v :=
      Classical.epsilon_spec (⟨v, hv, rfl⟩ : ∃ y, y ∈ half ∧ f y = f v)
    exact (hf.1.1.2.2.1.injOn h2.1 hv h2.2).symm
  exact ⟨h1, fun z hz => tendsto_nhds_unique hz h1⟩

/-- Far out the real line is on the outer edge. -/
theorem Cht.far (h : Cht I m j δ f) : ∀ᶠ r : ℝ in atTop, ∀ s : Side, f (realPt (s.sign * r)) ∈ wall I := by
  have hI := h.mod
  have key : ∀ s : Side, ∀ᶠ r : ℝ in atTop, f (realPt (s.sign * r)) ∈ wall I := fun s => by
    have h1 := (h.chart.1.2 pole pole_mem).tendsto.comp (N77_3Fin.real_far s)
    rw [h.chart.2.2] at h1
    have hO : IsOpen (pt '' ({w : ℂ | 0 < w.re} ∩ {w | |hg I m j w| < δ * I.modulus})) :=
      OnePoint.isOpenMap_coe _ ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt hg_cont.abs continuous_const))
    filter_upwards [h1.eventually (hO.mem_nhds ⟨_, ⟨by simpa using hI, by
      show |hg I m j _| < _
      have : hg I m j ((I.modulus : ℂ) + goal I m j * Complex.I) = 0 := by simp [hg, goal_eq']
      rw [this, abs_zero]; exact h.width⟩, rfl⟩)] with r ⟨w, hw, e⟩
    obtain ⟨w', hw', e', hn⟩ := h.edge (s.sign * r)
    have e2 := pt_injective (e.trans e')
    subst e2
    rw [e', mem_wall]
    by_contra hc
    exact hn ⟨⟨hw.1, lt_of_le_of_ne hw'.1.2 hc⟩, hw.2⟩
  filter_upwards [key .left, key .right] with r h1 h2 s
  cases s
  · exact h1
  · exact h2

/-- **The conditions of the third clause of 77.3.** -/
theorem rcv (hp : p.good) (hI : I.marked) (hM : I.outer.matched p) (hη : 0 < η) (hR : RibbonFits I m η) (hT : T.fits p I m η j) :
    N77_3Fin.Rcv p.q (rib I m η j T.chart) (pt '' band I m j (2 * η)) (wall I) (slot I m η j) T.chart T.word T.word := by
  have hI0 : 0 < I.modulus := hI.2.2.2.1
  have hC := cht_of hI0 hη hT
  refine ⟨hC.valid hη, hC.ends hη, ⟨hC.chart, subset_rfl, (access_self hC.chart pt_zero_mem).1, (access_self hC.chart pole_mem).1, ?_⟩,
    hT.2.2.2.1, hT.2.2.2.1, wall_closed, wall_disj, ⟨_, slot_open, rfl⟩, hC.landing hη, ?_, ?_⟩
  · intro u _ z _ _
    filter_upwards [self_mem_nhdsWithin] with x hx using hC.chart.1.1.2.2.1.mapsTo hx
  · filter_upwards [hC.far] with r hr s using .inl (hr s)
  · intro s r t hr ht hfl hac
    have e1 := realPt_inj ((access_self hC.chart (realPt_mem _)).2 _ hac)
    have e2 : t = r := mul_left_cancel₀ (N7_3Fin.sign_ne s) e1
    refine ⟨?_, by rw [e2]⟩
    obtain ⟨w, hw, e⟩ := rib_pt (f := T.chart) hη hI0 (Or.inr hfl : T.chart (realPt (s.sign * r)) ∈ _)
    have hh : |hg I m j w| < 2 * η * I.modulus := hw.2.trans_lt (by nlinarith [mul_pos hη hI0])
    have hre : w.re = 0 ∨ w.re = I.modulus := by
      by_contra hc
      push Not at hc
      refine hfl.2 ?_
      show T.chart (realPt (s.sign * r)) ∈ pt '' band I m j (2 * η)
      rw [e]
      exact ⟨w, ⟨⟨lt_of_le_of_ne hw.1.1 (Ne.symm hc.1), lt_of_le_of_ne hw.1.2 hc.2⟩, hh⟩, rfl⟩
    rcases hre with hre | hre
    · rw [left_cum hp hI0 hη hR hT hr (by rw [e]; exact hre) (by rw [e]; exact hh)]
      have hL := lam_pos hp
      have h1 : 0 < p.d / lam p.q := div_pos hp.2.1 hL
      have h2 : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hL
      have h3 := hp.1.2
      unfold crit PairParameters.left PairParameters.right
      split_ifs <;> linarith
    · exact right_crit hp hI hM hη hR hT hr (by rw [e]; exact hre) (by rw [e]; exact hh)

end IGBlueprint.Lib.N79_1PosLan

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint
open IGBlueprint.Lib.N79_1PosLan
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem)

/-- **`LandStep`.** -/
theorem landStep : LandStep := by
  intro p I m η hp hI _ hM hη hR j T hT h0
  have hI0 : 0 < I.modulus := hI.2.2.2.1
  have hC := cht_of hI0 hη hT
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have hw := hT.2.2.2.1
  have H := rcv hp hI hM hη hR hT
  have H' := N77_3Fin.Sup.hold_self H.val H.ends
  -- 77.3: the law of the stopped chord is not zero
  obtain ⟨S, -, -, hS⟩ := N77_3Fin.su_half ⟨hp.1.1, hp.1.2⟩ _ _ _ _ _ _ _ H 1 one_pos
  have h1 : N77_3Fin.Ribbon.stopped (rib I m η j T.chart) (wall I) (slot I m η j) T.chart p.q T.word univ ≠ 0 := fun h =>
    hS.ne' (measure_mono_null (subset_univ S) h)
  refine h1 ((H'.stop_null H.ends H.shut H.disj H.entry_not H.meas hk hw MeasurableSet.univ).2 ?_)
  -- almost every chord
  obtain ⟨g, hg, hge⟩ := N7_4Fin.exists_mmap hC.chart.1.2
  have hE : MeasurableSet {c : Curve | (g c).through (wall I) ∉ N77_3Fin.Sup.EvC (rib I m η j T.chart) (wall I) (slot I m η j)} :=
    ((N77_3Fin.Sup.meas_ev H.ends.1 H.shut H.meas (N77_3Fin.Sup.flanks_closed H.val)).compl).preimage
      ((N37_3.measurable_through H.shut).comp hg)
  have hsim := N62_8Fin.ae_path hk hw
  have hoff : ∀ᵐ c ∂chordal p.q T.word, j = false → Off I m (2 * η) j T.chart c := by
    cases j
    · exact (ae_off hp hI0 hη hR hT).mono fun c hc _ => hc
    · exact .of_forall fun c hc => absurd hc (by simp)
  have hfst := N15_6.paired_fst (k := p.q) hp.1.1 hw.1
  rw [← hfst] at hsim hoff
  have h2 : ∀ᵐ x ∂paired p.q T.word, (g x.1).through (wall I) ∉
      N77_3Fin.Sup.EvC (rib I m η j T.chart) (wall I) (slot I m η j) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, N4_1.ae_paired_geom hp.1.1 hw.1,
      ae_of_ae_map measurable_fst.aemeasurable hsim, ae_of_ae_map measurable_fst.aemeasurable hoff] with x a1 a2 a3 a4 a5
    rw [hge _ a2.2] at a5
    exact a1 (lands_of hη hC a3.1 a2.1 a2.2 a4 a5)
  have h3 := (ae_map_iff measurable_fst.aemeasurable hE).2 h2
  rw [hfst] at h3
  filter_upwards [h3, N3_2.ae_trace hp.1.1 hw.1] with c b1 b2 b3
  rw [hge c b2] at b1
  exact b1 b3.2

end IGBlueprint.Lib.N79_1Pos
