import IGBlueprint.Lib.N11_4ArvCov
import IGBlueprint.Lib.S2_N11_4FrWRoot

/-!
# Node 11.4, the arrival, part A6: where the slit goes after its crossing, uniformly in the key

`backs J`: the points which a central arc of the family visits after the line `re = 9/4` of its box. It is closed
(`backs_closed`), since the family is compact, and by `Straight` it misses the part `re ≤ 2`, `|im| ≤ 2` of the box.
`slit_rear`: after its crossing the slit of every key lies in `zone ∪ backs`. `route_off`: a route which follows the broad
tube misses all of `zone`, `backs` and `far`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW
open IGBlueprint.Lib.N11_4R (boxValid)
open IGBlueprint.Lib.N11_4Fre (near_sub)

/-- What the central arcs visit after the line `re = 9/4`. -/
def backs (J : Junction) : Set Sph := {p | ∃ c ∈ J.midK J.i, ∃ u v : unitInterval, u ≤ v ∧
  c.rep u ∈ (J.box .free).F.box.line (9 / 4) ∧ c.rep v = p}

variable {J : Junction} {k : Key}

section Closed

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- Moving along a sequence of small steps. -/
theorem tendsto_of_near {X Y : ℕ → Sph} {η : ℕ → ℝ} {y : Sph} (hY : Tendsto Y atTop (𝓝 y)) (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ n, sdist (X n) (Y n) ≤ η n) : Tendsto X atTop (𝓝 y) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 := hη.add (tendsto_iff_dist_tendsto_zero.1 hY)
  rw [add_zero] at h1
  refine squeeze_zero (fun n => dist_nonneg) (fun n => (dist_triangle _ (Y n) _).trans ?_) h1
  exact add_le_add ((IGBlueprint.Lib.CurveBorel.dist_le_sdist _ _).trans (h n)) le_rfl

theorem backs_closed (hJ : J.OK) : IsClosed (backs J) := by
  have hE := (box_near hJ).1
  have hK := K_compact ((hJ.central.midCompact J.i).1)
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  choose c hc u v huv hu hv using hp
  obtain ⟨A, hA, φ, hφ, hlim⟩ := N74_1Scale.exists_subseq hK hc
  have hmc : Tendsto (fun n => matchCost (c (φ n)).rep A.rep) atTop (𝓝 0) := by
    simpa only [N74_1Mod.matchCost_rep] using hlim
  obtain ⟨E, η, hη, hEη⟩ := N74_1Prefix.exists_matchings hmc
  obtain ⟨⟨x, y⟩, -, ψ, hψ, hl⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => ((E n (u (φ n)), E n (v (φ n))) : unitInterval × unitInterval)) (fun n => mem_univ _)
  have hx : Tendsto (fun n => E (ψ n) (u (φ (ψ n)))) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hl
  have hy : Tendsto (fun n => E (ψ n) (v (φ (ψ n)))) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hl
  have hη' : Tendsto (fun n => η (ψ n)) atTop (𝓝 0) := hη.comp hψ.tendsto_atTop
  have h1 := tendsto_of_near (X := fun n => (c (φ (ψ n))).rep (u (φ (ψ n)))) ((A.rep.continuous.tendsto x).comp hx) hη'
    fun n => hEη _ _
  have h2 := tendsto_of_near (X := fun n => (c (φ (ψ n))).rep (v (φ (ψ n)))) ((A.rep.continuous.tendsto y).comp hy) hη'
    fun n => hEη _ _
  have h3 : Tendsto (fun n => (c (φ (ψ n))).rep (v (φ (ψ n)))) atTop (𝓝 q) := by
    simp only [hv]
    exact hq.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  exact ⟨A, hA, x, y, le_of_tendsto_of_tendsto' hx hy fun n => (E (ψ n)).monotone (huv _),
    (N11_3Fin.line_closed hE _).mem_of_tendsto h1 (Eventually.of_forall fun n => hu _), tendsto_nhds_unique h2 h3⟩

end Closed

theorem box_eq (hJ : J.OK) : (J.box .free).F.box = (J.A.mid J.i).B := (hJ.models.midBox J.i).box

/-- `Straight`: the arcs do not come back to the crossings. -/
theorem backs_off (hJ : J.OK) : Disjoint (backs J) ((J.box .free).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2}) := by
  rw [disjoint_left]
  rintro _ ⟨c, hc, u, v, huv, hu, rfl⟩ h
  obtain ⟨-, -, -, -, -, -, hs⟩ := (hJ.central.midCompact J.i).2 c hc
  rw [← N17_2Chart.run_coe] at hu h
  rw [box_eq hJ] at hu h
  exact hs u u.2 v v.2 huv hu h

theorem backs_member {p : Sph} (h : p ∈ backs J) : ∃ c ∈ J.midK J.i, p ∈ c.trace := by
  obtain ⟨c, hc, u, v, -, -, rfl⟩ := h
  exact ⟨c, hc, v, v.2, N17_2Chart.run_coe c v⟩

/-- A path in the box from the left to the right of a line crosses it. -/
theorem box_cross {E : EndBox} (hE : E.valid) {F : ℝ → Sph} {s x : ℝ} (hs : 0 ≤ s) (hF : ContinuousOn F (Icc 0 s))
    (hin : ∀ v ∈ Icc 0 s, F v ∈ E.F '' EndBox.frame) {z z' : ℂ} (hz : z ∈ EndBox.frame) (hz' : z' ∈ EndBox.frame)
    (e : E.F z = F 0) (e' : E.F z' = F s) (h : z.re ≤ x) (h' : x ≤ z'.re) : ∃ v ∈ Icc 0 s, F v ∈ E.line x := by
  have hc : ∀ S : Set ℂ, IsClosed S → IsClosed (E.F '' (EndBox.frame ∩ S)) := fun S hS =>
    ((N11_3Fin.frame_compact.inter_right hS).image_of_continuousOn (hE.1.mono inter_subset_left)).isClosed
  obtain ⟨p, ⟨v, hv, rfl⟩, ⟨w, hw, e1⟩, w', hw', e2⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc.image F hF)
    (E.F '' (EndBox.frame ∩ {z | z.re ≤ x})) (E.F '' (EndBox.frame ∩ {z | x ≤ z.re}))
    (hc _ (isClosed_le Complex.continuous_re continuous_const)) (hc _ (isClosed_le continuous_const Complex.continuous_re))
    (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, e1⟩ := hin v hv
      rcases le_total w.re x with h1 | h1
      · exact Or.inl ⟨w, ⟨hw, h1⟩, e1⟩
      · exact Or.inr ⟨w, ⟨hw, h1⟩, e1⟩)
    ⟨_, ⟨0, ⟨le_rfl, hs⟩, rfl⟩, z, ⟨hz, h⟩, e⟩ ⟨_, ⟨s, ⟨hs, le_rfl⟩, rfl⟩, z', ⟨hz', h'⟩, e'⟩
  have e3 : w = w' := hE.2.1 hw.1 hw'.1 (e1.trans e2.symm)
  exact ⟨v, hv, w, ⟨hw.1, le_antisymm hw.2 (e3 ▸ hw'.2)⟩, e1⟩

/-- **The slit after its crossing**: in the part of the box right of `re = 1/2`, or on the way back. -/
theorem slit_rear (hJ : J.OK) (hk : SlitKey J k) :
    ((J.box .free).F.box.fromW k.2).trace ⊆ zone (J.box .free).F.box ∪ backs J := by
  have hE := (box_near hJ).1
  obtain ⟨c, hc, ek⟩ := hk.fam
  obtain ⟨-, -, -, -, -, ⟨u, hu, ⟨z', ⟨hz'f, hz'⟩, e'⟩, hs⟩, -⟩ := (hJ.central.midCompact J.i).2 c hc
  rw [← box_eq hJ] at e' hs
  have hkc : k.2.trace ⊆ c.trace := by
    rw [ek]
    refine (N15_3G1Cut.trace_through_subset c _).trans (image_mono (Icc_subset_Icc le_rfl ?_))
    exact (N15_3G1Cut.firstTime_mem c _).2
  have hfw : ((J.box .free).F.box.fromW k.2).trace ⊆ k.2.trace := by
    obtain ⟨T, σ, d, -, -⟩ := N11_3Fin.exists_cut hE k.2
    rw [d.fromW, N11_3Fin.seg_trace (N11_3Fin.run_cont k.2) d.T_mem N11_3Fin.I1, uIcc_of_le d.T_mem.2]
    exact image_mono (Icc_subset_Icc d.T_mem.1 le_rfl)
  have hst : c.run 0 = k.2.start := by
    obtain ⟨x, hx, -, -, e⟩ := N11_3Fin.seg_through (N11_3Fin.run_cont c) N11_3Fin.I0 N11_3Fin.I1
      (show IsClosed (extendedLevel J.e (-(20 * J.L))) from N14_1.isClosed_atLevel _)
    rw [← N11_3Fin.seg_run] at e
    rw [ek, e, (N11_3Fin.seg_ends (N11_3Fin.run_cont c) N11_3Fin.I0 (by simpa using hx)).1]
  obtain ⟨z, ⟨hzf, hz⟩, ez⟩ := hk.start
  obtain ⟨t, ht, hl⟩ := box_cross hE (x := 9 / 4) hu.1 ((N11_3Fin.run_cont c).mono (Icc_subset_Icc le_rfl hu.2))
    (fun v hv => image_mono (fun _ h => h.1) (hs v hv)) hzf hz'f (ez.trans hst.symm) e' (by rw [hz]; norm_num)
    (by rw [hz']; norm_num)
  intro p hp
  obtain ⟨v, hv, rfl⟩ := hkc (hfw hp)
  rcases le_total t v with h | h
  · refine Or.inr ⟨c, hc, ⟨t, ht.1, ht.2.trans hu.2⟩, ⟨v, hv⟩, h, ?_, ?_⟩
    · rw [← N17_2Chart.run_coe]; exact hl
    · rw [← N17_2Chart.run_coe]
  · obtain ⟨w, ⟨hwf, hw⟩, e⟩ := hs v ⟨hv.1, h.trans ht.2⟩
    refine Or.inl ⟨w, ⟨hwf, ?_, by linarith⟩, e⟩
    by_contra h1
    exact disjoint_left.1 hk.center hp ⟨w, ⟨hwf, by linarith, by linarith⟩, e⟩

/-- **A route through the broad tube misses what the slits do after their crossings, and the far levels.** -/
theorem route_off (hJ : J.OK) {ρ : Curve} (hb : (J.A.mid J.i).broad.follows ρ) (hh : ρ.trace ⊆ closure half)
    (hz : Disjoint ρ.trace (zone (J.box .free).F.box)) :
    Disjoint ρ.trace (backs J) ∧ ρ.trace ⊆ J.e.near (-(4 * J.L)) := by
  have hbox := hJ.models.midBox J.i
  have hthr := (hJ.models.midThrough J.i).1
  refine ⟨disjoint_left.2 fun p hp hpb => ?_, fun p hp => ?_⟩
  · obtain ⟨i, hi, hpi⟩ := follows_trace hb hp
    obtain ⟨c', hc', hpc⟩ := backs_member hpb
    obtain ⟨-, -, htube, -, hst, -⟩ := (hJ.central.midCompact J.i).2 c' hc'
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨z, hz1, e⟩ := (hJ.models.midInner J.i).start (subset_closure (by rw [hbox.outer]; exact hpi))
      rcases le_total (1 / 2) z.re with h1 | h1
      · exact disjoint_left.1 hz hp ⟨z, ⟨hz1.1, h1, hz1.2⟩, e⟩
      · exact disjoint_left.1 (backs_off hJ) hpb ⟨z, ⟨hz1.1, by linarith, hz1.2⟩, e⟩
    rcases Nat.lt_or_ge (i + 1) (J.A.mid J.i).broad.n with h1 | h1
    · refine disjoint_left.1 (htube i hi0 h1) (subset_closure ⟨p, hpi, ?_⟩) hpc
      rw [mul_zero, Real.exp_zero]
      induction p using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show pt (((1 : ℝ) : ℂ) * z) = pt z
        rw [ofReal_one, one_mul]
    · have h2 : i = (J.A.mid J.i).broad.n - 1 := by omega
      have h3 := hthr.ends.2.2.1 ⟨h2 ▸ hpi, hh hp⟩
      exact disjoint_left.1 hst.1 hpc (subset_closure (near_sub J.e (by linarith [hJ.pos]) h3))
  · obtain ⟨i, hi, hpi⟩ := follows_trace hb hp
    exact hthr.banks i hi ⟨hpi, hh hp⟩

end IGBlueprint.Lib.N11_4Arv
