import IGBlueprint.Lib.N7_3GeomAux

/-! # Node 7.3, Module 3: the terminal connect factorization

Split from `N7_3Geometry`, same namespace and statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Geometry

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H
/-! ### 7. Terminal affine factorization for `Pass.noise` -/

set_option maxHeartbeats 3200000 in
/-- Terminal connect branch (`¬ c_N.w.ready`, `E = ∅`, `p.arc = c_N.past.join ((alongRay s).map c_N.chart)`):
`p.retained.chart = c_N.chart ∘ (z ↦ λ * z + y_*)` with `λ > 0`, so `p.noise` is a real affine
pullback `pullAdd hWin (fun z => λ * z + y_*) 0 c_N.h` whose mean on `QH` equals
`(passWord k s p.remaining).mean k`! -/
theorem terminal_connect_affine {k : ℝ} (hk : ordinary k) {p : Pass} (hpk : p.k = k)
    (hu : p.data.valid) (N : ℕ) (hlen : p.length = N + 1)
    (hgeomN : CursorGeom k p.side p.data p.field (p.cursor N))
    (hgeomDone : CursorGeom k p.side p.data p.field (p.cursor (N + 1)))
    (hndN : (p.cursor N).done = false) (hnrN : ¬ (p.cursor N).w.ready) :
    ∃ (lam_s y₀ : ℝ), 0 < lam_s ∧
      (∀ z ∈ QH, localCoord p.retained.chart z = localCoord (p.cursor N).chart ((lam_s : ℂ) * z + (y₀ : ℂ))) ∧
      p.noise = pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) (p.cursor N).h ∧
      (∀ z ∈ QH, (p.cursor N).w.mean k ((lam_s : ℂ) * z + (y₀ : ℂ)) =
        (passWord k p.side p.remaining).mean k z) := by
  set cN := p.cursor N
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeomN.chart_spec hndN
  have hterm : p.terminates := by
    by_contra hnt
    have hemp : {n | (p.cursor n).done = true} = ∅ := by
      ext n; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hd => hnt ⟨n, hd⟩
    rw [Pass.length, hemp, Nat.sInf_empty] at hlen
    omega
  have hgood := (pass_good_of_cursorGeom hk hpk hu hterm (hlen ▸ hgeomDone)).1
  have hret := hgood.2.2.2.2.1
  have hpf := N4_5J.pocket_facts hret
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hgood.2.2.1 hgood.2.1 hgood.2.2.2.1
  -- Since `p.arc = cN.past.join ((alongRay s).map cN.chart)` adds NO points in `QH`,
  -- `QH \ p.arc.finiteTrace = QH \ cN.past.finiteTrace`, and BOTH `p.retained.dom` and `localCoord cN.chart '' QH`
  -- are connected components of `QH \ cN.past.finiteTrace` meeting the open half-disk around `cN.chart (realPt (y_star + s.opp.sign)) ∈ s.opp.physicalRay`!
  have hdom_eq : (p.retained.dom : Set ℂ) = localCoord cN.chart '' QH := by
    have harc : p.arc = cN.past.join ((alongRay p.side).map cN.chart) := by
      have hstep : p.cursor (N + 1) = cN.connect p.k p.side := by
        rw [Pass.cursor, Function.iterate_succ_apply']
        change cN.step p.k p.side = cN.connect p.k p.side
        unfold Cursor.step; rw [if_neg (by simp [hndN]), if_neg hnrN]
      have hE : cN.w.sites p.side ∩ p.side.ray = ∅ := by
        by_contra hne
        have hdone_next : (p.cursor (N + 1)).done = true := hlen ▸ Nat.sInf_mem hterm
        rw [hstep] at hdone_next
        unfold Cursor.connect at hdone_next; dsimp only at hdone_next
        rw [if_neg hne] at hdone_next; exact Bool.noConfusion hdone_next
      show (p.cursor p.length).past = _
      rw [hlen, hstep]; unfold Cursor.connect; dsimp only; rw [if_pos hE]; rfl
    have hfin_c : cN.past.finish = cN.chart (pt 0) := by simpa [hndN] using hgeomN.finish_eq
    have hW_eq : QH \ p.arc.finiteTrace = QH \ cN.past.finiteTrace := by
      ext z; simp only [mem_diff, and_congr_right_iff]; intro hzH
      rw [harc, N7_3Base.curve_finiteTrace_join (hfin_c.trans (alongRay_map_start hcont).symm)]
      constructor
      · intro hnot hm; exact hnot (Or.inl hm)
      · rintro hnot (h1 | h2)
        · exact hnot h1
        · rcases mem_alongRay_map_trace hcont (show pt z ∈ _ from h2) with h0 | hp | ⟨r₀, hr₀, hr₀e⟩
          · exact hnot ⟨1, ⟨zero_le_one, le_rfl⟩, hfin_c.trans h0.symm⟩
          · rw [hpole] at hp; exact OnePoint.coe_ne_infty z hp
          · obtain ⟨r, _, hr⟩ := hs_ray _ hr₀
            have hz_eq : z = (r : ℂ) := OnePoint.coe_injective (hr₀e.trans hr.symm)
            rw [hz_eq] at hzH; exact lt_irrefl 0 (show (0 : ℝ) < ((r : ℂ)).im from hzH)
    have hcl_past : IsClosed cN.past.finiteTrace :=
      (isCompact_Icc.image (N17_2Window.continuous_run cN.past)).isClosed.preimage OnePoint.continuous_coe
    have hD_comp : IsComp (QH \ p.arc.finiteTrace) (localCoord cN.chart '' QH) := by
      rw [hW_eq]
      have hsub_W : localCoord cN.chart '' QH ⊆ QH \ cN.past.finiteTrace := fun w hw => by
        rw [hdom] at hw; exact ⟨hw.1, fun hm => hw.2 (N7_3Base.mem_fillH_of_mem ⟨hw.1, hm⟩)⟩
      have hA_conn : IsPreconnected (localCoord cN.chart '' QH) :=
        InteractingSLE.convex_H.isPreconnected.image _ hdiff.continuousOn
      have hA_open : IsOpen (localCoord cN.chart '' QH) :=
        QuantumZipper.CA.isOpen_image_of_injOn N1_1.isOpen_H hdiff hinj N1_1.isOpen_H subset_rfl
      obtain ⟨w1, hw1⟩ : (localCoord cN.chart '' QH).Nonempty := ⟨localCoord cN.chart Complex.I, ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩⟩
      -- Compact-closure proof that `closure (localCoord cN.chart '' QH) ∩ (QH \ cN.past.finiteTrace) ⊆ localCoord cN.chart '' QH`!
      have hA_cl : closure (localCoord cN.chart '' QH) ∩ (QH \ cN.past.finiteTrace) ⊆ localCoord cN.chart '' QH := by
        intro w ⟨hwcl, hwH, hw_not⟩
        obtain ⟨u_seq, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 hwcl
        choose z_seq hz_H hz_eq using hu_mem
        have hKcomp : IsCompact (closure half) := isClosed_closure.isCompact
        obtain ⟨u₀, hu₀_cl, hcl_u₀⟩ := hKcomp.exists_mapClusterPt
          (f := atTop) (u := fun n => pt (z_seq n))
          (by rw [Filter.le_principal_iff, Filter.mem_map]
              exact Eventually.of_forall fun n => N1_1.pt_mem_cl (le_of_lt (hz_H n)))
        have hle_cl : Filter.map (fun n => pt (z_seq n)) atTop ≤ 𝓟 (closure half) := by
          rw [Filter.le_principal_iff, Filter.mem_map]
          exact Eventually.of_forall fun n => N1_1.pt_mem_cl (le_of_lt (hz_H n))
        have hcl_within : ClusterPt u₀ (Filter.map (fun n => pt (z_seq n)) atTop ⊓ 𝓟 (closure half)) := by
          rwa [inf_of_le_left hle_cl]
        have hc_cl : MapClusterPt (cN.chart u₀) atTop (fun n => cN.chart (pt (z_seq n))) := by
          have h1 : ClusterPt (cN.chart u₀) (Filter.map cN.chart (Filter.map (fun n => pt (z_seq n)) atTop ⊓ 𝓟 (closure half))) := by
            have hne : (𝓝 u₀ ⊓ (Filter.map (fun n => pt (z_seq n)) atTop ⊓ 𝓟 (closure half))).NeBot := hcl_within
            exact (hne.map cN.chart).mono (le_inf ((hcont u₀ hu₀_cl).tendsto.mono_left
              (le_inf inf_le_left (inf_le_right.trans inf_le_right))) (Filter.map_mono inf_le_right))
          rw [inf_of_le_left hle_cl, Filter.map_map] at h1
          exact h1
        have hpt_tend : Tendsto (fun n => cN.chart (pt (z_seq n))) atTop (𝓝 (pt w)) :=
          (OnePoint.continuous_coe.tendsto w |>.comp hu_tend).congr fun n => by
            show pt (u_seq n) = cN.chart (pt (z_seq n))
            rw [← hz_eq n]; exact N17_2Chart.pt_value (hgeomN.finite_on_cl hndN _ (le_of_lt (hz_H n)))
        have hcu : cN.chart u₀ = pt w := by
          by_contra hne
          obtain ⟨U, V, hUo, hVo, huU, hwV, hdisj⟩ := t2_separation hne
          have hV_ev : ∀ᶠ n in atTop, cN.chart (pt (z_seq n)) ∈ V := hpt_tend.eventually (hVo.mem_nhds hwV)
          have hU_freq : ∃ᶠ n in atTop, cN.chart (pt (z_seq n)) ∈ U :=
            (mapClusterPt_iff_frequently.1 hc_cl) U (hUo.mem_nhds huU)
          obtain ⟨n, hnU, hnV⟩ := (hU_freq.and_eventually hV_ev).exists
          exact Set.disjoint_left.1 hdisj hnU hnV
        cases hu0 : u₀ using OnePoint.rec with
        | infty =>
          rw [hu0] at hcu; change cN.chart pole = pt w at hcu
          rw [hpole] at hcu; exact (OnePoint.coe_ne_infty w hcu.symm).elim
        | coe z₀ =>
          have hzim : 0 ≤ z₀.im := by
            by_contra hneg; push_neg at hneg
            have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
              OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
            obtain ⟨_, ⟨v, hv, heqv⟩, ⟨z', hz', heqz'⟩⟩ := mem_closure_iff.1 (hu0 ▸ hu₀_cl) _ hopen ⟨z₀, hneg, rfl⟩
            have hv' : v = z' := OnePoint.coe_injective (heqv.trans heqz'.symm)
            have hvneg : v.im < 0 := hv
            have hz'pos : 0 < z'.im := hz'
            rw [hv'] at hvneg; linarith
          rcases eq_or_lt_of_le hzim with him0 | himpos
          · exfalso
            have hz0_real : (z₀ : Sph) = realPt z₀.re := congrArg pt (Complex.ext rfl him0.symm)
            rw [hu0, hz0_real] at hcu
            rcases lt_trichotomy (p.side.sign * z₀.re) 0 with hneg | hz0' | hpos
            · have hzr_opp : z₀.re ∈ p.side.opp.ray := by show 0 < p.side.opp.sign * z₀.re; rw [Side.opp_sign, neg_mul]; linarith
              rcases lt_trichotomy (p.side.opp.sign * z₀.re) (p.side.opp.sign * y_star) with hlt | heq | hgt
              · exact hw_not (by have hm := (hside_past z₀.re hzr_opp hlt).1; rw [hcu] at hm; exact hm)
              · have hy_eq : z₀.re = y_star := mul_left_cancel₀ (by cases p.side <;> norm_num [Side.opp, Side.sign]) heq
                rw [hy_eq, h0_eq] at hcu; have := OnePoint.coe_injective hcu; rw [← this] at hwH; simp [QuantumZipper.H] at hwH
              · obtain ⟨r, _, hr⟩ := hopp_ray z₀.re (by rw [mul_sub]; linarith)
                rw [← hr] at hcu; have := OnePoint.coe_injective hcu; rw [← this] at hwH; simp [QuantumZipper.H] at hwH
            · have hr0 : z₀.re = 0 := (mul_eq_zero.1 hz0').resolve_left (by cases p.side <;> norm_num [Side.sign])
              rw [hr0] at hcu
              exact hw_not (⟨1, ⟨zero_le_one, le_rfl⟩, hfin_c.trans (by simpa [realPt] using hcu)⟩)
            · obtain ⟨r, _, hr⟩ := hs_ray z₀.re hpos
              rw [← hr] at hcu; have := OnePoint.coe_injective hcu; rw [← this] at hwH; simp [QuantumZipper.H] at hwH
          · refine ⟨z₀, himpos, ?_⟩
            rw [hu0] at hcu; show value (cN.chart (z₀ : Sph)) = w; rw [hcu]; simp [value, pt]
      refine ⟨w1, hsub_W hw1, ?_⟩
      refine subset_antisymm (hA_conn.subset_connectedComponentIn hw1 hsub_W) ?_
      have hcc_conn : IsPreconnected (connectedComponentIn (QH \ cN.past.finiteTrace) w1) := isPreconnected_connectedComponentIn
      have hcc_sub := connectedComponentIn_subset (QH \ cN.past.finiteTrace) w1
      by_contra hnsub; rw [Set.not_subset] at hnsub
      obtain ⟨w2, hw2_cc, hw2_nA⟩ := hnsub
      have hcov : connectedComponentIn (QH \ cN.past.finiteTrace) w1 ⊆
          (localCoord cN.chart '' QH) ∪ (closure (localCoord cN.chart '' QH))ᶜ := fun z hz => by
        by_cases hzc : z ∈ closure (localCoord cN.chart '' QH)
        · exact Or.inl (hA_cl ⟨hzc, hcc_sub hz⟩)
        · exact Or.inr hzc
      obtain ⟨z, _, hzA, hznc⟩ := hcc_conn _ _ hA_open isClosed_closure.isOpen_compl hcov
        ⟨w1, mem_connectedComponentIn (hsub_W hw1), hw1⟩
        ⟨w2, hw2_cc, fun hcl => hw2_nA (hA_cl ⟨hcl, hcc_sub hw2_cc⟩)⟩
      exact hznc (subset_closure hzA)
    -- Now `p.retained.dom` and `localCoord cN.chart '' QH` are BOTH connected components of `QH \ p.arc.finiteTrace`
    -- and BOTH meet a small half-disk around `cN.chart (realPt (y_star + p.side.opp.sign)) ∈ p.side.opp.physicalRay`!
    obtain ⟨w₀, _, hw₀_eq⟩ := hret.2.2.2.1
    obtain ⟨w₁, _, hw₁_eq⟩ := hD_comp
    have hw₀' : (p.retained.dom : Set ℂ) = connectedComponentIn (QH \ p.arc.finiteTrace) w₀ := hw₀_eq
    have hy1_gt : p.side.opp.sign * ((y_star + p.side.opp.sign) - y_star) > 0 := by
      rw [add_sub_cancel_left, Side.sign_sq]; exact one_pos
    obtain ⟨r_phys, hr_phys, hfr_eq⟩ := hopp_ray (y_star + p.side.opp.sign) hy1_gt
    have hr_not_arc : realPt r_phys ∉ p.arc.trace :=
      fun hm => Set.disjoint_left.1 hgood.2.2.2.1 hm ⟨r_phys, hr_phys, rfl⟩
    have hcl_arc : IsClosed p.arc.finiteTrace :=
      (isCompact_Icc.image (N17_2Window.continuous_run p.arc)).isClosed.preimage OnePoint.continuous_coe
    obtain ⟨δ, hδ, hball_disj⟩ := Metric.isOpen_iff.1 hcl_arc.isOpen_compl (r_phys : ℂ) hr_not_arc
    have hball_conn : IsPreconnected (Metric.ball (r_phys : ℂ) δ ∩ QH) :=
      ((convex_ball (r_phys : ℂ) δ).inter InteractingSLE.convex_H).isPreconnected
    have hbase_ret : p.retained.chart '' p.side.opp.physicalRay = p.side.opp.physicalRay := by
      have h1 : p.retained.base = p.side.opp.physicalRay := hfp.2.2.2.1
      have h2 : p.retained.side = p.side.opp := hfp.2.2.1
      have hb : p.retained.base = p.retained.chart '' p.retained.side.physicalRay := rfl
      rw [hb, h2] at h1; exact h1
    have hr_in_ret : realPt r_phys ∈ p.retained.chart '' p.side.opp.physicalRay :=
      hbase_ret.symm ▸ ⟨r_phys, hr_phys, rfl⟩
    obtain ⟨_, ⟨x', hx'r, rfl⟩, hx'_eq⟩ := hr_in_ret
    have hret_tend : Tendsto (fun n : ℕ => localCoord p.retained.chart ((x' : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (r_phys : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ => p.retained.chart (pt ((x' : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
          atTop (𝓝 (realPt r_phys)) := by
        rw [← hx'_eq]
        refine (hret.2.2.2.2.1.1.1.2 (realPt x') (N4_5J.realPt_mem_closure x')).tendsto.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N1_1.pt_mem_cl (by rw [im_vert]; positivity)⟩
        have ht0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
        exact OnePoint.continuous_coe.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add ht0)
      exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty (r_phys : ℂ))).tendsto.comp h1).congr fun _ => rfl
    obtain ⟨n₁, hn₁⟩ := (hret_tend.eventually (Metric.ball_mem_nhds (r_phys : ℂ) hδ)).exists
    have hball_sub_ret : Metric.ball (r_phys : ℂ) δ ∩ QH ⊆ (p.retained.dom : Set ℂ) := by
      rw [hw₀']
      have hmem_dom : localCoord p.retained.chart ((x' : ℂ) + ((1 / ((n₁ : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ∈
          connectedComponentIn (QH \ p.arc.finiteTrace) w₀ := by
        have h2 : localCoord p.retained.chart '' QH = (p.retained.dom : Set ℂ) := hpf.2.2.2.1
        rw [← hw₀', ← h2]; exact mem_image_of_mem _ (mem_H_vert _ (by positivity))
      rw [connectedComponentIn_eq hmem_dom]
      exact hball_conn.subset_connectedComponentIn ⟨hn₁, hpf.2.1 (mem_H_vert _ (by positivity))⟩
        fun w hw => ⟨hw.2, hball_disj hw.1⟩
    have hcN_tend : Tendsto (fun n : ℕ => localCoord cN.chart (((y_star + p.side.opp.sign : ℝ) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (r_phys : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ => cN.chart (pt (((y_star + p.side.opp.sign : ℝ) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
          atTop (𝓝 (realPt r_phys)) := by
        rw [hfr_eq]
        refine (hcont (realPt (y_star + p.side.opp.sign)) (N4_5J.realPt_mem_closure _)).tendsto.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N1_1.pt_mem_cl (by rw [im_vert]; positivity)⟩
        have ht0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
        exact OnePoint.continuous_coe.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add ht0)
      exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty (r_phys : ℂ))).tendsto.comp h1).congr fun _ => rfl
    obtain ⟨n₂, hn₂⟩ := (hcN_tend.eventually (Metric.ball_mem_nhds (r_phys : ℂ) hδ)).exists
    have hz₂H : ((y_star + p.side.opp.sign : ℝ) : ℂ) + ((1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ) * Complex.I ∈ QH := mem_H_vert _ (by positivity)
    set w_m := localCoord cN.chart (((y_star + p.side.opp.sign : ℝ) : ℂ) + ((1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
    have hwm_D : w_m ∈ localCoord cN.chart '' QH := ⟨_, hz₂H, rfl⟩
    have hwm_ret : w_m ∈ (p.retained.dom : Set ℂ) := hball_sub_ret ⟨hn₂, (hdom ▸ hwm_D).1⟩
    have h1 : w_m ∈ connectedComponentIn (QH \ p.arc.finiteTrace) w₀ := by rw [← hw₀']; exact hwm_ret
    have h2 : w_m ∈ connectedComponentIn (QH \ p.arc.finiteTrace) w₁ := by rw [← hw₁_eq]; exact hwm_D
    rw [hw₀', hw₁_eq]
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  have hret_pole : p.retained.chart pole = pole := hfp.2.2.2.2.2.2.2
  have hret_zero : p.retained.chart (pt 0) = pt 0 := hfp.2.2.2.2.2.2.1
  have hD_sub : (p.retained.dom : Set ℂ) ⊆ QH := fun w hw => by rw [hdom_eq, hdom] at hw; exact hw.1
  obtain ⟨lam_s, y₀, hlam, hfac⟩ := conformal_factor_of_same_dom p.retained.dom.isOpen hD_sub
    hcont (hgeomN.finite_on_cl hndN) hdiff hinj hdom_eq.symm
    hret.2.2.2.2.1.1.1.2 hret_pole hpf.1 hpf.2.2.1 hpf.2.2.2.1
  -- Continuity on `closure half` extends `hfac` to all of `ℝ`: `p.retained.chart (realPt x) = cN.chart (realPt (lam_s * x + y₀))`!
  have hfac_cl : ∀ x : ℝ, p.retained.chart (realPt x) = cN.chart (realPt (lam_s * x + y₀)) := fun x => by
    have heq : EqOn p.retained.chart (fun w => cN.chart (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) w)) (closure half) := by
      have haff_tend : Tendsto (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (Filter.coclosedCompact ℂ) (Filter.coclosedCompact ℂ) := by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
        intro R
        have hcb : (Metric.closedBall (0 : ℂ) ((max R 0 + |y₀|) / lam_s))ᶜ ∈ Bornology.cobounded ℂ := by
          rw [Metric.cobounded_eq_cocompact]; exact (isCompact_closedBall (0 : ℂ) _).compl_mem_cocompact
        filter_upwards [hcb] with z hz_c
        have hz : (max R 0 + |y₀|) / lam_s ≤ ‖z‖ := by
          by_contra hlt; push_neg at hlt
          exact hz_c (by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le)
        have h1 : lam_s * ‖z‖ - |y₀| ≤ ‖(lam_s : ℂ) * z + (y₀ : ℂ)‖ := by
          have := norm_sub_norm_le ((lam_s : ℂ) * z) (-(y₀ : ℂ))
          simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam] at this
          exact this
        have h2 : max R 0 + |y₀| ≤ lam_s * ‖z‖ := by
          have := mul_le_mul_of_nonneg_left hz hlam.le
          rwa [mul_div_cancel₀ _ hlam.ne'] at this
        linarith [le_max_left R 0]
      have haff_cont : Continuous (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) :=
        OnePoint.continuous_map ((continuous_const.mul continuous_id).add continuous_const) haff_tend
      have haff_maps : MapsTo (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) half half := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨(lam_s : ℂ) * z + (y₀ : ℂ), by
          show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
          simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
          exact mul_pos hlam hz, rfl⟩
      refine EqOn.of_subset_closure (s := half) ?_ hret.2.2.2.2.1.1.1.2
        (hcont.comp haff_cont.continuousOn (haff_maps.closure_of_continuousOn haff_cont.continuousOn))
        subset_closure le_rfl
      rintro _ ⟨z, hz, rfl⟩
      have h1 : p.retained.chart (pt z) = pt (localCoord p.retained.chart z) := by
        have hne : p.retained.chart (pt z) ≠ pole := fun hp => by
          have : localCoord p.retained.chart z = 0 := by
            show value (p.retained.chart (pt z)) = 0
            rw [hp]; rfl
          have hm : localCoord p.retained.chart z ∈ QH := hpf.2.1 hz
          rw [this] at hm; simp [QuantumZipper.H] at hm
        exact (N17_2Chart.pt_value hne).symm
      have hz' : (lam_s : ℂ) * z + (y₀ : ℂ) ∈ QH := by
        show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
        simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam hz
      have h2 : cN.chart (pt ((lam_s : ℂ) * z + (y₀ : ℂ))) = pt (localCoord cN.chart ((lam_s : ℂ) * z + (y₀ : ℂ))) :=
        (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN _ (le_of_lt hz'))).symm
      rw [h1, hfac z hz, ← h2]; rfl
    have := heq (N4_5J.realPt_mem_closure x)
    have h3 : p.retained.chart (realPt x) = cN.chart (pt ((lam_s : ℂ) * (x : ℂ) + (y₀ : ℂ))) := this
    rw [h3, show realPt (lam_s * x + y₀) = pt ((lam_s : ℂ) * (x : ℂ) + (y₀ : ℂ)) by simp [realPt]]
  -- Identify `y₀ = y_star` by evaluating `hfac_cl 0` (`cN.chart (realPt y₀) = pt 0`)!
  have hy0_eq : y₀ = y_star := by
    have h0' : cN.chart (realPt y₀) = pt 0 := by
      have h := hfac_cl 0
      rw [mul_zero, zero_add] at h
      exact h.symm.trans (by simpa [realPt] using hret_zero)
    by_contra hne
    rcases lt_or_gt_of_ne (show p.side.opp.sign * (y₀ - y_star) ≠ 0 by
      exact fun hz => hne (sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left (N4_5G.sign_ne _)))) with hlt | hgt
    · -- `s.opp.sign * y₀ < s.opp.sign * y_star`: either `y₀ ∈ s.ray`, `y₀ = 0` (with `y_star ≠ 0`), or `0 < s.opp.sign * y₀ < s.opp.sign * y_star`!
      rcases lt_trichotomy (p.side.opp.sign * y₀) 0 with hy_s | hy_z | hy_mid
      · have hy_ray : 0 < p.side.sign * y₀ := by rw [Side.opp_sign, neg_mul] at hy_s; linarith
        obtain ⟨r, hr, he⟩ := hs_ray y₀ hy_ray
        rw [h0'] at he
        have hr0 : r = 0 := Complex.ofReal_injective (OnePoint.coe_injective he)
        rw [hr0] at hr; simp [Side.ray] at hr
      · have hy0z : y₀ = 0 := (mul_eq_zero.1 hy_z).resolve_left (N4_5G.sign_ne _)
        subst hy0z
        have hfin_c : cN.past.finish = pt 0 := by
          have := hgeomN.finish_eq; rw [hndN, if_neg Bool.false_ne_true] at this; exact this.trans h0'
        rcases hgeomN.piece.simple with hconst | hsimp
        · exact hne (hy_star.2 hconst).symm
        · exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hgeomN.piece.start_eq.trans hfin_c.symm))
      · -- Pick `ε > 0` tiny so `y' := lam_s * (p.side.opp.sign * ε) + y₀` lies strictly in `(0, y_star)` on `p.side.opp.ray`,
        -- giving `p.retained.chart (realPt (p.side.opp.sign * ε)) ∈ cN.past.trace ∩ p.side.opp.physicalRay`, contradicting `disj_opp`!
        let ε := (p.side.opp.sign * (y_star - y₀)) / (2 * lam_s)
        have hε : 0 < ε := div_pos (by rw [mul_sub] at hlt ⊢; linarith) (by positivity)
        let x' := p.side.opp.sign * ε
        have hx'_opp : x' ∈ p.side.opp.ray := by
          show 0 < p.side.opp.sign * (p.side.opp.sign * ε); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hε
        have hy'_pos : 0 < p.side.opp.sign * (lam_s * x' + y₀) := by
          have h1 : p.side.opp.sign * (lam_s * x' + y₀) = lam_s * ε + p.side.opp.sign * y₀ := by
            dsimp only [x']; have hsq := Side.sign_sq p.side.opp; linear_combination lam_s * ε * hsq
          linarith [mul_pos hlam hε]
        have hy'_lt : p.side.opp.sign * (lam_s * x' + y₀) < p.side.opp.sign * y_star := by
          have h1 : p.side.opp.sign * (lam_s * x' + y₀) = lam_s * ε + p.side.opp.sign * y₀ := by
            dsimp only [x']; have hsq := Side.sign_sq p.side.opp; linear_combination lam_s * ε * hsq
          have h2 : lam_s * ε = p.side.opp.sign * (y_star - y₀) / 2 := by
            dsimp only [ε]; field_simp [hlam.ne']
          rw [h1, h2, mul_sub]; rw [mul_sub] at hlt; linarith
        have hmem_tr : cN.chart (realPt (lam_s * x' + y₀)) ∈ cN.past.trace := (hside_past _ hy'_pos hy'_lt).1
        have hbase_ret : p.retained.chart '' p.side.opp.physicalRay = p.side.opp.physicalRay := by
          have h1 : p.retained.base = p.side.opp.physicalRay := hfp.2.2.2.1
          have h2 : p.retained.side = p.side.opp := hfp.2.2.1
          have hb : p.retained.base = p.retained.chart '' p.retained.side.physicalRay := rfl
          rw [hb, h2] at h1; exact h1
        have hmem_opp : cN.chart (realPt (lam_s * x' + y₀)) ∈ p.side.opp.physicalRay := by
          rw [← hfac_cl x']; exact hbase_ret ▸ mem_image_of_mem _ ⟨x', hx'_opp, rfl⟩
        exact Set.disjoint_left.1 hgeomN.piece.disj_opp hmem_tr hmem_opp
    · obtain ⟨r, hr, he⟩ := hopp_ray y₀ hgt
      rw [h0'] at he
      have hr0 : r = 0 := Complex.ofReal_injective (OnePoint.coe_injective he)
      rw [hr0] at hr; simp [Side.ray] at hr
  subst hy0_eq
  refine ⟨lam_s, y₀, hlam, hfac, ?_, ?_⟩
  · -- `p.noise = pullAdd (z ↦ lam_s * z + y₀) 0 cN.h` via `N4_6FieldCompose.pullAdd_comp` + `lift_eqOn_of_tendsto_zero`!
    rw [hh_eq]
    have hmapsH : MapsTo (localCoord cN.chart) (points hWin) (points hWin) := fun z hz => (hdom ▸ mem_image_of_mem _ hz).1
    have haff_d : DifferentiableOn ℂ (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (points hWin) :=
      (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
    have haff_i : InjOn (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (points hWin) := fun z₁ _ z₂ _ he =>
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hlam.ne') (add_right_cancel he)
    have haff_m : MapsTo (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (points hWin) (points hWin) := fun z hz => by
      show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
      simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam hz
    have hlift_comp : Lift QH (localCoord p.retained.chart) (fun z => α ((lam_s : ℂ) * z + (y₀ : ℂ))) := by
      refine ⟨hlift.1.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn haff_m, fun z hz => ?_⟩
      have hev : localCoord p.retained.chart =ᶠ[𝓝 z] fun w => localCoord cN.chart ((lam_s : ℂ) * w + (y₀ : ℂ)) :=
        Filter.eventuallyEq_of_mem (N1_1.isOpen_H.mem_nhds hz) hfac
      rw [hev.deriv_eq]
      have hhd := (hdiff _ (haff_m hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (haff_m hz))
      have hda : HasDerivAt (fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) (lam_s : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (lam_s : ℂ)).add_const (y₀ : ℂ)
      rw [show deriv (fun w : ℂ => localCoord cN.chart ((lam_s : ℂ) * w + (y₀ : ℂ))) z =
            deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ)) * (lam_s : ℂ) from
            (show HasDerivAt (fun w : ℂ => localCoord cN.chart ((lam_s : ℂ) * w + (y₀ : ℂ)))
              (deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ)) * (lam_s : ℂ)) z from
              HasDerivAt.comp z (h₂ := localCoord cN.chart)
                (h := fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) hhd.hasDerivAt hda).deriv]
      have harg := hlift.2 _ (haff_m hz)
      refine ⟨mul_ne_zero harg.1 (Complex.ofReal_ne_zero.2 hlam.ne'), ?_⟩
      have h : deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ)) =
          (‖deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))‖ : ℂ) *
            cis (α ((lam_s : ℂ) * z + (y₀ : ℂ))) := harg.2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam, Complex.ofReal_mul]
      calc deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ)) * (lam_s : ℂ)
          = ((‖deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))‖ : ℂ) *
              cis (α ((lam_s : ℂ) * z + (y₀ : ℂ)))) * (lam_s : ℂ) := congrArg (· * (lam_s : ℂ)) h
        _ = (‖deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))‖ : ℂ) * (lam_s : ℂ) *
              cis (α ((lam_s : ℂ) * z + (y₀ : ℂ))) := by ring
    -- Both `p.retained.arg` and `z ↦ α (lam_s * z + y₀)` tend to `0` at `p.side.opp.sign * 1 ∈ p.side.opp.ray`!
    have harg_eq : EqOn p.retained.arg (fun z => α ((lam_s : ℂ) * z + (y₀ : ℂ))) QH := by
      refine lift_eqOn_of_tendsto_zero (r := p.side.opp.sign) hpf.1 hpf.2.2.1 hret.2.2.2.2.2.2.2.2.2.1 hlift_comp ?_ ?_
      · exact hret.2.2.2.2.2.2.2.2.2.2 (p.side.opp.sign) (by
          change p.side.opp.sign ∈ p.retained.side.ray
          rw [show p.retained.side = p.side.opp from hfp.2.2.1]; show 0 < p.side.opp.sign * p.side.opp.sign; rw [Side.sign_sq]; exact one_pos)
      · have hgt : p.side.opp.sign * ((lam_s * p.side.opp.sign + y₀) - y₀) > 0 := by
          rw [add_sub_cancel_right, mul_left_comm, Side.sign_sq, mul_one]; exact hlam
        exact (hα0 (lam_s * p.side.opp.sign + y₀) hgt).comp (tendsto_nhdsWithin_iff.2
          ⟨by have hc : Continuous (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) :=
                (continuous_const.mul continuous_id).add continuous_const
              simpa [Complex.ofReal_add, Complex.ofReal_mul] using
                (hc.continuousAt (x := (p.side.opp.sign : ℂ))).tendsto.mono_left nhdsWithin_le_nhds,
           eventually_nhdsWithin_of_forall haff_m⟩)
    show p.retained.inPocket p.k p.field = _
    rw [hpk]
    unfold Pocket.inPocket coordField
    rw [N4_6FieldCompose.pullAdd_comp hdiff hinj hmapsH (hlift.1.const_mul (-chi k))
      haff_d haff_i haff_m continuousOn_const]
    exact N4_6FieldRead.pullAdd_congr_on p.field hfac fun z hz => by
      simp only [harg_eq hz, add_zero]
  · -- Mean equality on `QH`: both sides are bounded harmonic functions on `QH` whose boundary limits
    -- match off a finite set `E ⊆ ℝ` (`InteractingSLE.eqOn_of_tendsto_sub_H` + `N4_1.mean_spec'`)!
    intro z hz
    obtain ⟨hh1, ⟨C1, hC1⟩, hlim1⟩ := N4_1.mean_spec' k cN.w
    obtain ⟨hh2, ⟨C2, hC2⟩, hlim2⟩ := N4_1.mean_spec' k (passWord k p.side p.remaining)
    have haff_d : DifferentiableOn ℂ (fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) QH :=
      (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
    have haff_m : MapsTo (fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) QH QH := fun w hw => by
      show 0 < ((lam_s : ℂ) * w + (y₀ : ℂ)).im
      simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam hw
    have hh1' : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => cN.w.mean k ((lam_s : ℂ) * w + (y₀ : ℂ))) QH :=
      harmonicOnNhd_comp_holo N1_1.isOpen_H N1_1.isOpen_H hh1 haff_d haff_m
    have hb1' : Bornology.IsBounded ((fun w : ℂ => cN.w.mean k ((lam_s : ℂ) * w + (y₀ : ℂ))) '' QH) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨C1, by
        rintro _ ⟨w, hw, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact hC1 _ (haff_m hw)⟩
    have hb2 : Bornology.IsBounded ((passWord k p.side p.remaining).mean k '' QH) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨C2, by
        rintro _ ⟨w, hw, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact hC2 _ hw⟩
    -- Finite exceptional set `E`: `0`, `-y₀ / lam_s`, preimages of `cN.w.marks`, `(passWord k s p.remaining).marks`,
    -- preimages of `u.steps`, and the finitely many piece-transition points of `p.arc`!
    obtain ⟨m_pc, τ_pc, hτ_pc_m, hτ_pc_0, hτ_pc_1, hpieces_pc⟩ := hgeomDone.piece.finite_pieces
    -- Preimage of each `p.arc.run (τ_pc i)` on `p.side.ray` is at most one point (by injectivity of `p.retained.chart`)!
    have hfin_tr : ({x : ℝ | p.retained.chart (realPt x) ∈ p.arc.run '' (Set.range τ_pc)}).Finite := by
      refine Set.Finite.preimage (fun a _ b _ hab => ?_) ((Set.finite_range τ_pc).image _)
      exact Complex.ofReal_injective (OnePoint.coe_injective
        (hret.2.2.2.2.1.2 (N4_5J.realPt_mem_closure a) (N4_5J.realPt_mem_closure b) hab))
    have hfin_u : ({x : ℝ | |(value (p.retained.chart (realPt x))).re| ∈ (p.data.steps.map Prod.fst).toFinset ∧
        p.retained.chart (realPt x) ∈ p.side.physicalRay}).Finite := by
      refine Set.Finite.subset (s := (fun x : ℝ => p.retained.chart (realPt x)) ⁻¹'
          (realPt '' (((p.data.steps.map Prod.fst).toFinset : Set ℝ) ∪
            (Neg.neg '' ((p.data.steps.map Prod.fst).toFinset : Set ℝ))))) ?_ ?_
      · refine Set.Finite.preimage (fun a _ b _ hab => ?_)
          (((Finset.finite_toSet _).union ((Finset.finite_toSet _).image _)).image _)
        exact Complex.ofReal_injective (OnePoint.coe_injective
          (hret.2.2.2.2.1.2 (N4_5J.realPt_mem_closure a) (N4_5J.realPt_mem_closure b) hab))
      · rintro x ⟨hmem, y, _, hy⟩
        have hv : (value (p.retained.chart (realPt x))).re = y := by rw [← hy]; simp [realPt, value, pt]
        rw [hv] at hmem
        refine ⟨y, ?_, hy⟩
        rcases le_or_gt 0 y with h0 | h0
        · left; rwa [abs_of_nonneg h0] at hmem
        · right; exact ⟨-y, by rwa [abs_of_neg h0] at hmem, neg_neg y⟩
    have hfin_desc : ({x : ℝ | 0 < p.side.sign * x ∧ p.remaining.val |x| ≠ p.exposed |x|}).Finite := by
      -- From `p.describes p.remaining`: `p.remaining.val =ᵐ[volume.restrict (Ioi 0)] p.exposed`, AND both
      -- `p.remaining.val` and `p.exposed` are piecewise constant with finitely many jumps, so they agree off a finite set!
      obtain ⟨m_b, b_b, v_b, hbm_b, hbpos_b, h0_b, hmid_b⟩ :=
        exposed_piecewise_const_of_pieces hret hgood.2.2.1
          (by
            have h1 := hfp.2.1.2.2.2.2.2.2.2.1
            show bank (incident p.arc p.side.opp.sign).chart p.side = p.arc.openTrace
            simpa [hfp.2.2.1, Side.opp_opp, Pocket.arc, hfp.2.2.2.2.1, hfp.2.2.2.2.2.1, N1_1.part_zero_one] using h1)
          (by have := hfp.2.1.2.2.2.2.1.1.2.1; rwa [hfp.2.2.2.2.1] at this)
          (by have := hfp.2.1.2.2.2.2.1.1.2.2; rwa [hfp.2.2.2.2.2.1] at this)
          (by have hpc := hgeomDone.piece.finite_pieces; rw [show (p.cursor (N + 1)).past = p.arc from by rw [← hlen]; rfl] at hpc; exact hpc)
      refine Set.Finite.subset (s := (fun r => p.side.sign * r) '' (Set.range b_b ∪ Set.range p.remaining.pos))
        (((Set.finite_range b_b).union (Set.finite_range p.remaining.pos)).image _) ?_
      intro x ⟨hxs, hne⟩
      by_contra hnot
      have hxabs : |x| = p.side.sign * x := abs_eq_sign_mul hxs
      have hx_not_b : |x| ∉ Set.range b_b := fun hm => hnot ⟨|x|, Or.inl hm, by
        show p.side.sign * |x| = x
        rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]⟩
      have hx_not_p : |x| ∉ Set.range p.remaining.pos := fun hm => hnot ⟨|x|, Or.inr hm, by
        show p.side.sign * |x| = x
        rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]⟩
      -- Both `p.remaining.val` and `p.exposed` are locally constant near `|x| > 0`, so if they differed at `|x|`
      -- they would differ on an open interval `( |x| - δ, |x| + δ ) ⊆ Ioi 0` of positive Lebesgue measure, contradicting `p.describes`!
      have hopen_b : IsOpen (Ioi (0 : ℝ) \ (Set.range b_b ∪ Set.range p.remaining.pos)) :=
        isOpen_Ioi.sdiff ((Set.finite_range b_b).union (Set.finite_range p.remaining.pos)).isClosed
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen_b |x| ⟨hxabs ▸ hxs, fun h => h.elim hx_not_b hx_not_p⟩
      have hconst_rem : ∀ r ∈ Metric.ball |x| δ, p.remaining.val r = p.remaining.val |x| := fun r hr => by
        unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : p.remaining.pos i ≤ r ↔ p.remaining.pos i ≤ |x| := by
          constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt
          · have hmem_b : p.remaining.pos i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inr ⟨i, rfl⟩)
          · have hmem_b : p.remaining.pos i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inr ⟨i, rfl⟩)
        simp [hiff]
      have hconst_exp : ∀ r ∈ Metric.ball |x| δ, p.exposed r = p.exposed |x| := fun r hr => by
        -- Neither `r` nor `|x|` crosses any breakpoint `b_b i` inside `Metric.ball |x| δ`!
        have hsame_side : ∀ i : Fin m_b, b_b i < r ↔ b_b i < |x| := fun i => by
          constructor <;> intro hlt <;> by_contra hge <;> push_neg at hge
          · have hmem_b : b_b i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inl ⟨i, rfl⟩)
          · have hmem_b : b_b i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inl ⟨i, rfl⟩)
        by_cases hlt0 : ∀ i : Fin m_b, |x| < b_b i
        · have h1 := h0_b |x| (by refine ⟨hxabs ▸ hxs, ?_⟩; split_ifs with hm; exact hlt0 ⟨0, hm⟩; exact lt_add_one _)
          have h2 := h0_b r (by
            refine ⟨(hball hr).1, ?_⟩; split_ifs with hm
            · exact lt_of_le_of_ne (not_lt.1 fun h => (not_lt.2 (hlt0 ⟨0, hm⟩).le) ((hsame_side ⟨0, hm⟩).1 h))
                (fun heq => (hball hr).2 (Or.inl ⟨⟨0, hm⟩, heq.symm⟩))
            · exact lt_add_one _)
          exact h2.trans h1.symm
        · push_neg at hlt0
          -- Take the largest `i` with `b_b i < |x|`!
          let S_lt : Finset (Fin m_b) := Finset.univ.filter fun i => b_b i < |x|
          have hSne : S_lt.Nonempty := by
            obtain ⟨i, hi⟩ := hlt0
            exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne hi fun heq => hx_not_b ⟨i, heq⟩⟩⟩
          let i₀ := S_lt.max' hSne
          have hi₀_lt : b_b i₀ < |x| := (Finset.mem_filter.1 (Finset.max'_mem S_lt hSne)).2
          have hi₀_gt : ∀ j : Fin m_b, i₀ < j → |x| < b_b j := fun j hj => by
            by_contra hle; push_neg at hle
            have hj_lt : b_b j < |x| := lt_of_le_of_ne hle fun heq => hx_not_b ⟨j, heq⟩
            exact (not_le.2 hj) (Finset.le_max' S_lt j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_lt⟩))
          have h1 := hmid_b i₀ |x| hi₀_lt hi₀_gt
          have h2 := hmid_b i₀ r ((hsame_side i₀).2 hi₀_lt) fun j hj =>
            lt_of_le_of_ne (not_lt.1 fun h => (not_lt.2 (hi₀_gt j hj).le) ((hsame_side j).1 h))
              (fun heq => (hball hr).2 (Or.inl ⟨j, heq.symm⟩))
          exact h2.trans h1.symm
      have hdesc_ae := hgood.2.2.2.2.2.2.1.2.2
      have hpos_m : (volume.restrict (Ioi (0 : ℝ))) (Metric.ball |x| δ) > 0 := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
          inter_eq_left.2 (fun r hr => (hball hr).1), Real.volume_ball]
        exact ENNReal.ofReal_pos.2 (by linarith)
      have hne_ae : (volume.restrict (Ioi (0 : ℝ))) {r | p.remaining.val r ≠ p.exposed r} = 0 := ae_iff.1 hdesc_ae
      have hsub_ne : Metric.ball |x| δ ⊆ {r | p.remaining.val r ≠ p.exposed r} := fun r hr => by
        rw [mem_setOf_eq, hconst_rem r hr, hconst_exp r hr]; exact hne
      exact hpos_m.ne' (measure_mono_null hsub_ne hne_ae)
    let E : Set ℝ := {0, -y₀ / lam_s} ∪ ((fun r => (r - y₀) / lam_s) '' cN.w.marks) ∪
      (passWord k p.side p.remaining).marks ∪ hfin_tr.toFinset ∪ hfin_u.toFinset ∪ hfin_desc.toFinset
    have hEfin : E.Finite :=
      (((((Set.toFinite _).union ((N4_5J.marks_fin cN.w).image _)).union
        (N4_5J.marks_fin _)).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
    have hEq := InteractingSLE.eqOn_of_tendsto_sub_H hEfin.toFinset hh1' hh2 hb1' hb2 fun x hx => ?_
    · exact hEq hz
    · have hxE : x ∉ E := fun h => hx (hEfin.mem_toFinset.2 h)
      have hx0 : x ≠ 0 := fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      have hxy : lam_s * x + y₀ ≠ 0 := fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (show x = -y₀ / lam_s from
        eq_div_of_mul_eq hlam.ne' (by linarith))))))))
      have hxm1 : lam_s * x + y₀ ∉ cN.w.marks := fun hm =>
        hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨lam_s * x + y₀, hm, by field_simp [hlam.ne']; ring⟩)))))
      have hxm2 : x ∉ (passWord k p.side p.remaining).marks := fun hm =>
        hxE (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      have hlim_lhs : Tendsto (fun w : ℂ => cN.w.mean k ((lam_s : ℂ) * w + (y₀ : ℂ))) (𝓝[QH] (x : ℂ))
          (𝓝 (cN.w.heights k (lam_s * x + y₀))) :=
        (hlim1 (lam_s * x + y₀) hxm1).comp (tendsto_nhdsWithin_iff.2
          ⟨by have hc : Continuous (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) :=
                (continuous_const.mul continuous_id).add continuous_const
              simpa [Complex.ofReal_add, Complex.ofReal_mul] using
                (hc.continuousAt (x := (x : ℂ))).tendsto.mono_left nhdsWithin_le_nhds,
           eventually_nhdsWithin_of_forall haff_m⟩)
      have hlim_rhs : Tendsto ((passWord k p.side p.remaining).mean k) (𝓝[QH] (x : ℂ))
          (𝓝 ((passWord k p.side p.remaining).heights k x)) := hlim2 x hxm2
      -- Match the boundary heights `cN.w.heights k (lam_s * x + y₀) = (passWord k p.side p.remaining).heights k x`!
      have hht_eq : cN.w.heights k (lam_s * x + y₀) = (passWord k p.side p.remaining).heights k x := by
        have hrem_valid : p.remaining.valid := hgood.2.2.2.2.2.2.1.1
        have hpw_ord : (passWord k p.side p.remaining).ordered := (passWord_ok hk p.side hrem_valid).1
        rcases lt_or_gt_of_ne (show p.side.sign * x ≠ 0 from mul_ne_zero (N4_5G.sign_ne _) hx0) with hx_opp | hx_s
        · -- Case 1: `x ∈ p.side.opp.ray`: both heights equal `p.side.opp.sign * lam k * (1 + avoid k)`!
          have hxopp_ray : 0 < p.side.opp.sign * x := by rw [Side.opp_sign, neg_mul]; linarith
          have hgt_y : p.side.opp.sign * ((lam_s * x + y₀) - y₀) > 0 := by
            rw [add_sub_cancel_right, mul_left_comm]; exact mul_pos hlam hxopp_ray
          have hy_opp_pos : 0 < p.side.opp.sign * (lam_s * x + y₀) := by
            have hy0 : 0 ≤ p.side.opp.sign * y₀ := by
              rcases hy_star.1 with rfl | h; simp; exact h.le
            rw [mul_sub] at hgt_y; linarith
          have hcum1 : cN.w.cum p.side.opp |lam_s * x + y₀| = avoid k := hopp_cum _ hgt_y
          have hcum2 : (passWord k p.side p.remaining).cum p.side.opp |x| = avoid k := by
            have hat : (passWord k p.side p.remaining).atSide p.side.opp = [(0, avoid k)] := by cases p.side <;> rfl
            unfold Word.cum; rw [hat]; simp [abs_nonneg x]
          rw [heights_side hgeomN.word_ok.1 k hy_opp_pos hxm1, heights_side hpw_ord k hxopp_ray hxm2,
            hcum1, hcum2]
        · -- Case 2: `x ∈ p.side.ray`: `(passWord k s p.remaining).heights k x = s.sign * lam k * (-1 + p.exposed |x|)`!
          have hxabs : |x| = p.side.sign * x := abs_eq_sign_mul hx_s
          have hrem_eq : p.remaining.val |x| = p.exposed |x| := by
            by_contra hne
            exact hxE (Or.inr (hfin_desc.mem_toFinset.2 ⟨hx_s, hne⟩))
          have hrhs : (passWord k p.side p.remaining).heights k x = p.side.sign * lam k * (-1 + p.exposed |x|) := by
            rw [heights_side hpw_ord k hx_s hxm2]
            have hcum_r : (passWord k p.side p.remaining).cum p.side |x| = -2 + p.remaining.val |x| :=
              N7_3Base.passWord_cum_self k p.side hrem_valid (abs_nonneg _)
            rw [hrem_eq] at hcum_r
            rw [hcum_r]; ring
          rw [hrhs]
          -- Split on whether `r := lam_s * x + y₀` lies in `p.side.ray` or in `(0, y₀)` on `p.side.opp.ray`!
          rcases lt_or_gt_of_ne (show p.side.sign * (lam_s * x + y₀) ≠ 0 from mul_ne_zero (N4_5G.sign_ne _) hxy) with hr_opp | hr_s
          · -- Subcase 2a: `0 < p.side.opp.sign * r < p.side.opp.sign * y₀` → use `hside_past`!
            have hr_opp_pos : 0 < p.side.opp.sign * (lam_s * x + y₀) := by rw [Side.opp_sign, neg_mul]; linarith
            have hr_lt_y : p.side.opp.sign * (lam_s * x + y₀) < p.side.opp.sign * y₀ := by
              have : p.side.opp.sign * x < 0 := by rw [Side.opp_sign, neg_mul]; linarith
              rw [mul_add, ← mul_assoc, mul_comm p.side.opp.sign lam_s, mul_assoc]; nlinarith
            obtain ⟨_, _, hsp_orig, hsp_act⟩ := hside_past (lam_s * x + y₀) hr_opp_pos hr_lt_y
            by_cases horig : p.original |x|
            · -- `p.original |x|` means `∀ᶠ y in 𝓝 x, cN.chart (realPt (lam_s * y + y₀)) ∈ p.side.physicalRay`!
              have hch_orig : ∀ᶠ y in 𝓝 (lam_s * x + y₀), cN.chart (realPt y) ∈ p.side.physicalRay := by
                have hcont_inv : Continuous (fun y : ℝ => p.side.sign * ((y - y₀) / lam_s)) :=
                  continuous_const.mul ((continuous_id.sub continuous_const).div_const _)
                have hpre := hcont_inv.continuousAt.preimage_mem_nhds (by
                  have : p.side.sign * (((lam_s * x + y₀) - y₀) / lam_s) = |x| := by
                    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hlam.ne', hxabs]
                  rw [this]; exact horig)
                filter_upwards [hpre] with y hy
                have hpt_eq : p.retained.chart (realPt (p.side.sign * (p.side.sign * ((y - y₀) / lam_s)))) = cN.chart (realPt y) := by
                  rw [← mul_assoc, Side.sign_sq, one_mul, hfac_cl, mul_div_cancel₀ _ hlam.ne', sub_add_cancel]
                rwa [← hpt_eq]
              have hnotU : |(value (cN.chart (realPt (lam_s * x + y₀)))).re| ∉ p.data.steps.map Prod.fst := fun hm =>
                hxE (Or.inl (Or.inr (hfin_u.mem_toFinset.2 ⟨by rw [hfac_cl]; exact List.mem_toFinset.2 hm,
                  by rw [hfac_cl]; exact hch_orig.self_of_nhds⟩)))
              have hval_eq := hsp_orig hxm1 hch_orig hnotU
              have hpt_x : p.retained.chart (realPt (p.side.sign * |x|)) = cN.chart (realPt (lam_s * x + y₀)) := by
                rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul, hfac_cl]
              have hexp : p.exposed |x| = p.data.val |(value (cN.chart (realPt (lam_s * x + y₀)))).re| := by
                rw [show p.exposed |x| = p.data.val |(value (p.retained.chart (realPt (p.side.sign * |x|)))).re| from
                  if_pos horig, hpt_x]
              rw [hval_eq, hexp]
            · -- `¬ p.original |x|`: since `x ∉ hfin_tr`, `x` is strictly inside an ACTIVE piece of `p.arc`,
              -- so `p.retained.chart (realPt x) ∉ p.side.physicalRay` and `p.exposed |x| = 0`!
              have hnot_ch : ¬ ∀ᶠ y in 𝓝 (lam_s * x + y₀), cN.chart (realPt y) ∈ p.side.physicalRay := fun hev => by
                apply horig
                have hcont_f : Continuous (fun a : ℝ => lam_s * (p.side.sign * a) + y₀) :=
                  (continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const
                have hpre := hcont_f.continuousAt.preimage_mem_nhds (by
                  have : lam_s * (p.side.sign * |x|) + y₀ = lam_s * x + y₀ := by
                    rw [hxabs, ← mul_assoc p.side.sign, Side.sign_sq, one_mul]
                  rw [this]; exact hev)
                filter_upwards [hpre] with a ha
                rwa [hfac_cl]
              have hact_ev : ∀ᶠ y in 𝓝 (lam_s * x + y₀),
                  cN.chart (realPt y) ∉ p.side.physicalRay → cN.w.heights k y = -p.side.sign * lam k := by
                filter_upwards [hsp_act hxm1 hnot_ch, (N4_5J.marks_fin cN.w).isClosed.isOpen_compl.mem_nhds hxm1] with y hy1 hy2
                exact hy1 hy2
              -- Direct local-constancy proof (works EVEN IF `cN.chart (realPt r)` IS an isolated point of an active piece on `s.physicalRay`!!):
              have hloc_const : ∀ᶠ y in 𝓝 (lam_s * x + y₀),
                  cN.w.heights k y = cN.w.heights k (lam_s * x + y₀) := by
                exact heights_eventually_eq cN.w k hxm1
              have hne_ev : ∃ y, cN.chart (realPt y) ∉ p.side.physicalRay ∧
                  (cN.chart (realPt y) ∉ p.side.physicalRay → cN.w.heights k y = -p.side.sign * lam k) ∧
                  cN.w.heights k y = cN.w.heights k (lam_s * x + y₀) := by
                by_contra hno; push_neg at hno
                apply hnot_ch
                filter_upwards [hact_ev, hloc_const] with y hy1 hy2
                by_contra hnot_y; exact hno y hnot_y hy1 hy2
              obtain ⟨y, hy1, hy2, hy3⟩ := hne_ev
              rw [show p.exposed |x| = 0 from if_neg horig]
              rw [← hy3, hy2 hy1]; ring
          · -- Subcase 2b: `lam_s * x + y₀ ∈ p.side.ray` → `p.original |x|` holds and `hs_cum` matches!
            have hr_ray : lam_s * x + y₀ ∈ p.side.ray := hr_s
            have horig : p.original |x| := by
              have hcont_f : Continuous (fun a : ℝ => p.side.sign * (lam_s * (p.side.sign * a) + y₀)) :=
                continuous_const.mul ((continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const)
              have hpre := hcont_f.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
                have : p.side.sign * (lam_s * (p.side.sign * |x|) + y₀) = p.side.sign * (lam_s * x + y₀) := by
                  rw [hxabs, ← mul_assoc p.side.sign, Side.sign_sq, one_mul]
                rw [this]; exact hr_ray))
              filter_upwards [hpre] with a ha
              rw [hfac_cl]; exact hs_ray _ ha
            have hnot_u : |(value (cN.chart (realPt (lam_s * x + y₀)))).re| ∉ p.data.steps.map Prod.fst := by
              intro hmem
              apply hxE; refine Or.inl (Or.inr (hfin_u.mem_toFinset.2 ?_))
              show |(value (p.retained.chart (realPt x))).re| ∈ (p.data.steps.map Prod.fst).toFinset ∧
                p.retained.chart (realPt x) ∈ p.side.physicalRay
              rw [hfac_cl]; exact ⟨List.mem_toFinset.2 hmem, hs_ray _ hr_ray⟩
            have hcum_s := hs_cum _ hr_ray hnot_u
            have hpt_x : p.retained.chart (realPt (p.side.sign * |x|)) = cN.chart (realPt (lam_s * x + y₀)) := by
              rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul, hfac_cl]
            have hexp : p.exposed |x| = p.data.val |(value (cN.chart (realPt (lam_s * x + y₀)))).re| := by
              rw [show p.exposed |x| = p.data.val |(value (p.retained.chart (realPt (p.side.sign * |x|)))).re| from
                if_pos horig, hpt_x]
            rw [heights_side hgeomN.word_ok.1 k hr_s hxm1, hexp, hcum_s]; ring
      simpa [hht_eq] using hlim_lhs.sub hlim_rhs

end IGBlueprint.Lib.N7_3Geometry
