import IGBlueprint.Lib.N63_1FinFol
import IGBlueprint.Lib.N50_2FinCov
import IGBlueprint.Lib.N50_2FinChd
import IGBlueprint.Lib.N44_2FinVlr
import IGBlueprint.Lib.N63_7FinOut

/-!
# Node 63.1: the actual arm

`fol_det`: for one host the actual arm of the side `s` is the arm of the second label up to the attachment point of the final arc, followed by the final arc.
`folStep_of`: the step `FolStep` from the explicit form of the band of 50.2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N28_4Fin (Nice Ridge pathX crv pathX_zero pathX_one)
open IGBlueprint.Lib.N50_2Fin (Lft BandEq Fra bnk BandForm Every Inp)

local notation "I" => unitInterval

variable {d : Host} {s : Side} {E : Side → PlaneRay}

/-- The banks of the host are the banks of the band. -/
theorem banks_of {Z : BankPair} (h : N56_9Fin.properShape d.K .bare d.q d.g Z) : geometricBanks d.K .bare d.q d.g = Z := by
  have h' : N56_9Fin.properShape d.K .bare d.q d.g (geometricBanks d.K .bare d.q d.g) :=
    Classical.epsilon_spec (p := N56_9Fin.properShape d.K .bare d.q d.g) ⟨Z, h⟩
  have e := h.2.2.2.2.1
  have e' := h'.2.2.2.2.1
  exact N57_2Fin.banks_eq e'.1 e.1 rfl rfl h.1.2.1 (e'.2.1.trans e.2.1.symm)

theorem fol_det (S : N50_2Fin.Site d) (R : resolved d) (X : Sit d) (hE : Ry d E) (hA : Arcs d.K (depth d) (field d)) {F : SphereMap}
    {C : Chamber} (hF : Fra d F C) {Z : BankPair} (hZ : BandEq d F C Z) (s : Side) : ∃ A, follows d s A := by
  have he := depths R
  have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨o1, o2, o3, o4⟩ := olS_ok he s
  obtain ⟨σ, σc, σm, σI, σl, σe, hσ⟩ := old_walk S R hE s
  obtain ⟨β, βc, hβ, τ, hτ, p1, p2⟩ := bank_split S R hE hA hF hZ s (σI z0) σe
  have hbk := banks_of hZ.bnd.shape
  have y0 := σI z0
  have y1 := σI z1
  have hy0 : σ 0 ∈ I := ⟨y0.1.le, y0.2.le⟩
  have hy1 : σ 1 ∈ I := ⟨y1.1.le, y1.2.le⟩
  -- the arm of the second label
  set q := pathX (N28_4Fin.pos (E s) d.u) d.u with hq
  have hRi : Ridge (N28_4Fin.pos (E s) d.u) d.u := (hE s).1.ridge _
  have hqc : Continuous q := hRi.cont_path
  have harm : d.b.arm d.j s = Curve.ofFun q := by
    obtain ⟨nE, n, hn⟩ := hE s
    show planeBranch _ (d.b.ray d.j s) = _
    rw [hn]; exact N48_1Fin.branch_eq nE n
  obtain ⟨φ, hφ⟩ := clocked_fun (q := q) hqc.continuousOn
  have hφs := clk_strict hφ (mvs_ray hRi)
  have φ0 : φ 0 = 0 := by
    obtain ⟨y, hy, e⟩ := hφ.surj z0
    exact le_antisymm ((hφ.mono z0 hy hy.1).trans e.le) (hφ.maps z0).1
  have φ1 : φ 1 = 1 := by
    obtain ⟨y, hy, e⟩ := hφ.surj z1
    exact le_antisymm (hφ.maps z1).2 (e.ge.trans (hφ.mono hy z1 hy.2))
  set M := Curve.ofFun q with hM
  set a := φ (σ 0) with ha
  set b := φ (σ 1) with hb
  have a0 : 0 < a := by have := hφs z0 hy0 y0.1; rwa [φ0] at this
  have ab : a < b := hφs hy0 hy1 σl
  have b1 : b < 1 := by have := hφs hy1 z1 y1.2; rwa [φ1] at this
  have Ma : M.run a = q (σ 0) := hφ.run _ hy0
  have Mb : M.run b = q (σ 1) := hφ.run _ hy1
  have M0 : M.run 0 = pt d.u := by have := hφ.run 0 z0; rwa [φ0, show q 0 = _ from pathX_zero] at this
  have M1 : M.run 1 = pole := by have := hφ.run 1 z1; rwa [φ1, show q 1 = _ from pathX_one] at this
  -- the part of the arm along the old shore
  have hoc := outD_cont R
  have hold : (olS (depth d) s).map (outD d) = M.part a b := by
    rw [hφ.part hqc.continuousOn hy0 hy1 σl.le ab]
    have h0 : 0 < σ 1 - σ 0 := sub_pos.2 σl
    have hc1 : ContinuousOn (fun r : ℝ => q (σ 0 + (σ 1 - σ 0) * r)) I := (hqc.comp (by fun_prop)).continuousOn
    rw [← N5_2.ofFun_comp hc1 (φ := fun r => (σ r - σ 0) / (σ 1 - σ 0))
      (fun r hr => ⟨div_nonneg (sub_nonneg.2 (σm z0 hr hr.1)) h0.le, (div_le_one h0).2 (sub_le_sub_right (σm hr z1 hr.2) _)⟩)
      ((σc.sub continuousOn_const).div_const _) (fun r hr r' hr' hrr => div_le_div_of_nonneg_right (sub_le_sub_right (σm hr hr' hrr) _) h0.le)
      (by show (σ 0 - σ 0) / _ = 0; rw [sub_self, zero_div]) (div_self h0.ne')]
    refine N1_2.ofFun_congr fun r hr => ?_
    show outD d ((olS (depth d) s).run r) = q (σ 0 + (σ 1 - σ 0) * ((σ r - σ 0) / (σ 1 - σ 0)))
    rw [hσ r hr, mul_div_cancel₀ _ h0.ne', add_sub_cancel]
  -- the actual arm
  set Q : SphereMap := d.outC ∘ coverOut d.q with hQ
  have hQe : ∀ x, Q x = (d.inC ∘ coverIn d.q) x := fun x => by
    show d.inC (exchange (exchange (coverIn d.q x))) = _; rw [exch_exch]; rfl
  have hcl : ∀ x ∈ (Z s).trace, x ∈ Z.closed := N47_2Fin.walk_closed s
  have hoc' := hZ.bnd.shape.2.2.2.2
  have k1 : ContinuousOn (coverOut d.q) (Z s).trace := N17_2Rev.continuous_exchange.comp_continuousOn
    (((N59_2Fin.continuous_diskToHalf d.q S.q_mem).comp_continuousOn hoc'.2.1).mono hcl)
  have k2 : MapsTo (coverOut d.q) (Z s).trace (closure half) := fun x hx => by
    obtain ⟨p, hp, e⟩ := N63_7Fin.cov_le d.q (hoc'.1.2.2.1 (hcl x hx))
    show exchange (diskToHalf d.q (coverDisk d.q x)) ∈ _
    rw [e]; exact exch_cl (N47_2Fin.dth_mem S.q_mem hp)
  have k3 : ContinuousOn Q (Z s).trace := (outC_cont X).comp k1 k2
  have hcZ : IsCompact (Z s).trace := N4_1.isCompact_trace _
  have hact : actualArm d s = (Z s).map Q := by
    show (((geometricBanks d.K .bare d.q d.g) s).map (coverOut d.q)).map d.outC = _
    rw [hbk]
    exact N17_2Chart.map_map hcZ (hcZ.image_of_continuousOn k1) subset_rfl k1 (mapsTo_image _ _)
      ((outC_cont X).mono (by rintro _ ⟨x, hx, rfl⟩; exact k2 hx))
  have hend : ((Z s).part 0 τ).finish = ((Z s).part τ 1).start := by rw [N60_4Fin.part_finish, N60_4Fin.part_start]
  have t1 : ((Z s).part 0 τ).trace ⊆ (Z s).trace := by
    rw [N15_1.trace_part _ le_rfl hτ.1 hτ.2]; rintro _ ⟨r, hr, rfl⟩; exact ⟨r, ⟨hr.1, hr.2.trans hτ.2⟩, rfl⟩
  have t2 : ((Z s).part τ 1).trace ⊆ (Z s).trace := by
    rw [N15_1.trace_part _ hτ.1 hτ.2 le_rfl]; rintro _ ⟨r, hr, rfl⟩; exact ⟨r, ⟨hτ.1.trans hr.1, hr.2⟩, rfl⟩
  have hsp : actualArm d s = (((Z s).part 0 τ).map Q).join (((Z s).part τ 1).map Q) := by
    rw [hact]
    conv_lhs => rw [← N64_2Fin.join_cut (Z s) hτ]
    exact N44_2Fin.map_joinK hcZ hend t1 t2 k3
  -- the wall
  have hm1 : ∀ r ∈ I, σ 0 * r ∈ Icc 0 (σ 0) := fun r hr => ⟨mul_nonneg y0.1.le hr.1, by nlinarith [hr.2, y0.1]⟩
  have hw1 : ((Z s).part 0 τ).map Q = M.part 0 a := by
    have h1 : M.part 0 a = Curve.ofFun fun r => q (0 + (σ 0 - 0) * r) := by
      have := hφ.part hqc.continuousOn z0 hy0 y0.1.le (by rw [φ0]; exact a0)
      rwa [φ0] at this
    have h2 : ∀ r ∈ I, Q (β (σ 0 * r)) = q (0 + (σ 0 - 0) * r) := fun r hr => by rw [hQe, hβ _ (hm1 r hr), zero_add, sub_zero]
    have h3 : ContinuousOn (fun r => Q (β (σ 0 * r))) I := by
      have : ContinuousOn (fun r : ℝ => q (0 + (σ 0 - 0) * r)) I := (hqc.comp (by fun_prop)).continuousOn
      exact this.congr h2
    have h4 : ContinuousOn (fun r => β (σ 0 * r)) I := βc.comp (by fun_prop) hm1
    rw [p1, N62_7Fin.map_ofFun h4 h3, h1]
    exact N1_2.ofFun_congr h2
  -- the bank of the closing chord
  have hB : (bnk d s).trace ⊆ closure half := by
    have hB := hA.band
    cases s
    · exact hB.2.2.1.2.2
    · exact hB.2.2.2.1.2.2
  have hG := N15_7Fin.chart_exchange hF.strip
  have hw2 : ((Z s).part τ 1).map Q = (bnk d s).map (outD d) := by
    have h1 : ContinuousOn Q ((F ∘ exchange) '' (bnk d s).trace) := by
      have : (F ∘ exchange) '' (bnk d s).trace = ((Z s).part τ 1).trace := by
        rw [p2]; exact (N6_4Fin.trace_map_on isClosed_closure.isCompact hB hG.1.1.2).symm
      rw [this]; exact k3.mono t2
    have hcB : IsCompact (bnk d s).trace := N4_1.isCompact_trace _
    rw [p2, N17_2Chart.map_map hcB (hcB.image_of_continuousOn (hG.1.1.2.mono hB)) subset_rfl (hG.1.1.2.mono hB) (mapsTo_image _ _) h1]
    refine N1_2.ofFun_congr fun r hr => ?_
    show Q (F (exchange ((bnk d s).run r))) = outD d ((bnk d s).run r)
    rw [hQe]; exact hF.eq (exch_cl (hB ⟨r, hr, rfl⟩))
  have hfa : finalArc d s = arc d.K (depth d) (field d) s := finalArc_eq d s
  have hab : (olS (depth d) s).finish = (arc d.K (depth d) (field d) s).start := by rw [o3, hA.start s]
  have t3 : (arc d.K (depth d) (field d) s).trace ⊆ closure half := by
    refine Subset.trans ?_ hB
    show _ ⊆ ((olS (depth d) s).join (arc d.K (depth d) (field d) s)).trace
    rw [N7_3Fin.trace_join hab]; exact subset_union_right
  have hw3 : (bnk d s).map (outD d) = ((olS (depth d) s).map (outD d)).join ((finalArc d s).map (outD d)) := by
    rw [hfa]
    exact N44_2Fin.map_joinK isClosed_closure.isCompact hab o4 t3 hoc
  -- the conclusion
  have hj1 : (M.part 0 a).finish = ((olS (depth d) s).map (outD d)).start := by rw [hold, N60_4Fin.part_finish, N60_4Fin.part_start]
  have hj2 : ((olS (depth d) s).map (outD d)).finish = ((finalArc d s).map (outD d)).start := by
    rw [N6_4Fin.finish_map_on o4 hoc, hfa, N6_4Fin.start_map_on t3 hoc, hab]
  have hBe : (M.part 0 a).join ((oldSide d s).map (outD d)) = M.part 0 b := by
    show (M.part 0 a).join ((olS (depth d) s).map (outD d)) = _
    rw [hold]; exact N60_4Fin.join_adj M a0.le ab.le
  refine ⟨M.part 0 a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N60_4Fin.part_start]; exact M0
  · rw [N60_4Fin.part_finish, Ma, hq, ← lam_proj hE s hy0, σe]
    show _ = d.V.chartAt d.u (exchange pole)
    rw [N17_2Ends.exchange_pole]; rfl
  · rw [Curve.Nontrivial, N15_1.trace_part _ le_rfl a0.le (ab.trans b1).le]
    refine ⟨M.run 0, ⟨0, ⟨le_rfl, a0.le⟩, rfl⟩, M.run a, ⟨a, ⟨a0.le, le_rfl⟩, rfl⟩, ?_⟩
    rw [M0, Ma]; exact (path_ne hE s y0).1.symm
  · rw [hBe, N60_4Fin.part_finish, Mb, ← hσ 1 z1]
    show outD d (olS (depth d) s).finish = outD d (ft (depth d) s)
    rw [o3]
  · rw [hBe, harm]
    refine ⟨⟨b, ⟨(a0.trans ab).le, b1.le⟩, rfl⟩, fun e => ?_⟩
    have h1 : (M.part 0 b).finish = M.finish := by rw [e]
    rw [N60_4Fin.part_finish, Mb] at h1
    exact (path_ne hE s y1).2 (h1.trans M1)
  · rw [hsp, hw1, hw2, hw3]
    exact (N8_2Fin.join_assoc' hj1 hj2).symm

/-- **Step `FolStep`**, from the explicit form of the band of 50.2. -/
theorem folStep_of (h : BandForm) : FolStep := by
  intro Ip K z L R hK hR
  filter_upwards [h Ip K z L R hK hR, N50_2Fin.pathStep Ip K z L R hK hR, N50_2Fin.siteStep Ip K z L R hK hR, N50_2Fin.resStep Ip K z L R hK hR,
    sitStep Ip K z L R hK hR, rys_host K z L R hK hR, arcsStep Ip K z L R hK hR] with x h1 h2 h3 h4 h5 h6 h7 i j hc s
  obtain ⟨F, C, hF⟩ := N50_2Fin.covStep _ hK hc (h3 i j hc) (h4 i j hc)
  obtain ⟨Z, hZ⟩ := h1 i j hc F C hF (h2 i j hc F C hF)
  obtain ⟨e, he, -⟩ := h6 i j hc
  exact fol_det (E := e _) (h3 i j hc) (h4 i j hc) (h5 i j hc) (he _) (h7 i j hc) hF hZ s

end IGBlueprint.Lib.N63_1Fin
