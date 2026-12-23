import IGBlueprint.Lib.N72_9Fin
import IGBlueprint.Lib.N72_9FinArcCor
import IGBlueprint.Lib.N72_9FinArcSht
import IGBlueprint.Lib.N61_1C

/-!
# Node 72.9: the third step, `ArcStep`

`start_ae`: the right bank begins with a line and the left bank with the same line on the next sheet (`r = P/2`, so the angles `π/2` and `3π/2` differ by
one period). `arcs`: the two arcs, for one sample. `arcStep`: the step, from 72.1 alone.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9FinArc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N40_3Fin (wl sigma_facts)
open IGBlueprint.Lib.N40_4Fin (ae_fine_origin)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)

variable {p : ConeProfile}

/-- **The beginnings of the two banks.** -/
theorem start_ae (h72 : type_of% @IGBlueprint.n72_1) (hp : p.good) (hr : p.a₀ ≤ p.r) (hσ2 : p.sourceSeed.r / p.sourceSeed.σ = π) :
    ∀ᵐ x ∂p.markedLaw, p.shape x (p.banks x) ∧ ∃ ℓ S, ProperLine ℓ ∧ (∀ u ≤ S, kp (ℓ u) ∈ (p.banks x .right).trace) ∧
      ∀ u ≤ S, kp (deck 1 (ℓ u)) ∈ (p.banks x .left).trace := by
  have hs := src_sector hp hr
  set q := p.sourceSeed with hq
  have hk := sector_q_lt hs
  have hg := hs.2.2.1
  obtain ⟨hσ, -⟩ := sigma_facts hs
  have hc : -2 < p.c := (Src.r_pos_iff hp.1).1 (Src.r_pos_of_a₀ hp.1 hr)
  have hd := N26_4Fin.disk_data
  have hm : properData dWin p.sourceMean := ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, Src.source_harmonic p⟩
  have hP : IsProbabilityMeasure (gffLaw dWin p.sourceMean) := N25_2.isProbabilityMeasure_gffLaw hm.1.2 (N24_3Fin.harm_loc hm.2.2.2.2)
  let θ : Fin 2 → ℝ := ![π/2, π/2 + π]
  have hpl : ∀ᵐ g ∂N28_4Fin.plaw q, (ProperLine (wl q (π/2) g) ∧ wl q (π/2 + π) g = deck 1 ∘ wl q (π/2) g) ∧
      ∀ (n : ℕ) (i : Fin 2) t, Complex.exp (wl q (θ i) g t) ≠ fixedPt n := by
    refine (Pln.to_plaw hg ?_).and
      (ae_all_iff.2 fun n => ae_all_iff.2 fun i => Pln.ae_miss hg hk (θ i) (ae_fine_origin hs _) (Complex.exp_ne_zero _))
    filter_upwards [ae_next hs (π/2), ae_fine_origin hs (π/2)] with y e a
    rw [hσ2] at e
    exact ⟨N40_4Fin.wl_eq a ▸ a.line, e⟩
  have key := Pln.ae_common (P := gffLaw dWin p.sourceMean) (h := id) (γ := fun φ i => p.sourceRay (θ i) φ) hg hk
    (fun i => ae_fine_origin hs (θ i)) hm ⟨aemeasurable_id, Measure.map_id⟩ (fun i => (Src.sourceVersion_of_a₀ hp hr (θ i)).2) hσ.ne' hpl
  have hmn : AEMeasurable (fun x : DiskPair => -x.2) p.markedLaw :=
    ((N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg : Measurable fun T : DiskField => -T).comp measurable_snd).aemeasurable
  rw [← neg_field hp hc] at key
  filter_upwards [(h72 p hp hr).2.1 (fun _ _ => univ) (fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _), ae_of_ae_map hmn key]
    with x ⟨hsh, hger, _⟩ ⟨g, N, ⟨⟨h1, h2⟩, h4⟩, h5⟩
  have hpos : ∀ i, ∃ T, ∀ t ≤ T, (p.sourceLine (θ i) x).pos t = deck N (wl q (θ i) g t) := fun i => by
    obtain ⟨hf, T, hT, h6⟩ := h5 i
    exact ⟨T, fun t ht => (N29_7Fin.deck_zero' _).trans (h6 t ht)⟩
  have hrun : ∀ (s : Side) (i : Fin 2), s.θ + π = θ i → ∃ S, ∀ t ≤ S, kp ((deck N ∘ wl q (θ i) g) t) ∈ (p.banks x s).trace := fun s i e => by
    have hge := hger s
    rw [e] at hge
    obtain ⟨T, h6⟩ := hpos i
    refine germ_run ((h5 i).1.logArc 0) h6 (fun n t => ?_) hge
    show Complex.exp (deck N _) ≠ _
    rw [N29_1.exp_deck]; exact h4 n i t
  obtain ⟨S0, hS0⟩ := hrun .right 0 (by show -(1:ℝ)*π/2 + π = π/2; ring)
  obtain ⟨S1, hS1⟩ := hrun .left 1 (by show -(-1:ℝ)*π/2 + π = π/2 + π; ring)
  refine ⟨hsh, deck N ∘ wl q (π/2) g, min S0 S1, N29_2.properLine_deck h1 N, fun u hu => hS0 u (hu.trans (min_le_left _ _)), fun u hu => ?_⟩
  have h7 : (deck N ∘ wl q (θ 1) g) u = deck 1 ((deck N ∘ wl q (π/2) g) u) := by
    show deck N (wl q (π/2 + π) g u) = deck 1 (deck N _)
    rw [h2]; show deck N (deck 1 _) = _
    rw [deck_add, deck_add, add_comm]
  rw [← h7]; exact hS1 u (hu.trans (min_le_right _ _))

/-- A point of the axis in the logarithmic coordinate. -/
theorem real_kp {x : ℝ} (hx : x ≠ 0) : realPt x = kp (((-x⁻¹ : ℝ) : ℂ) * Complex.I) := by
  have h1 : (((-x⁻¹ : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast neg_ne_zero.2 (inv_ne_zero hx)) Complex.I_ne_zero
  rw [kp_eq h1]
  unfold realPt coverTurn
  congr 1
  have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have := Complex.I_ne_zero
  push_cast; field_simp

theorem proj_axis (y : ℝ) : coneProjection (kp ((y : ℂ) * Complex.I)) = cpt y := proj_kp _

theorem cpt_turn (y : ℝ) : cpt (y + fullTurn) = cpt y := by
  unfold cpt cis fullTurn; congr 1
  push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The real points of the band are on the banks. -/
theorem real_rim {Z : BankPair} {X : Curve} (h : Z.ordered X) (hh : Z.closed ⊆ closure half) {x : ℝ} (hx : realPt x ∈ Z.closed) :
    realPt x ∈ Z.rim := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hfr⟩ := h
  rw [← hfr]
  refine ⟨subset_closure hx, fun hi => ?_⟩
  have h1 : Tendsto (fun ε : ℝ => pt ((x : ℂ) - (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (realPt x)) := by
    have h2 : Continuous fun ε : ℝ => pt ((x : ℂ) - (ε : ℂ) * Complex.I) := OnePoint.continuous_coe.comp (by fun_prop)
    have h3 := h2.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h2, h3⟩ := ((h1.eventually (isOpen_interior.mem_nhds hi)).and self_mem_nhdsWithin).exists
  have h4 := N9_4Fin.mem_shut.1 (hh (interior_subset h2))
  have h5 : (0 : ℝ) < ε := h3
  simp at h4; linarith

/-- **The two arcs.** -/
theorem arcs {Z : BankPair} {X : Curve} (hZ : Z.encloses X) (h0 : X.start = pole) (h1 : X.finish = pt 0) (hF : ContinuousOn coneProjection Z.closed)
    {ℓ : ℝ → ℂ} {S : ℝ} (hℓ : ProperLine ℓ) (gR : ∀ u ≤ S, kp (ℓ u) ∈ (Z .right).trace) (gL : ∀ u ≤ S, kp (deck 1 (ℓ u)) ∈ (Z .left).trace)
    {e t v : ℝ} (hC : Covered Z e) (hJ : Joint Z t v) :
    coneProjection ((Z .left).run t) = cpt e ∧ coneProjection '' ((Z .left).part t 1).trace = cpt '' Icc 0 e ∧
      coneProjection '' ((Z .right).part v 1).trace = cpt '' Icc e fullTurn := by
  obtain ⟨hord, -, hcl, hhalf⟩ := hZ
  obtain ⟨⟨he0, he1⟩, hcov⟩ := hC
  obtain ⟨ht, hv, hjo, hout, hbefo⟩ := hJ
  have hS : ∀ s, (Z s).Simple := fun s => (hord.1 s).1
  have hs0 : ∀ s, (Z s).start = pt 0 := fun s => (hord.1 s).2.1.trans h1
  have hs1 : ∀ s, (Z s).finish = pole := fun s => (hord.1 s).2.2.trans h0
  have hrim : ∀ s, (Z s).trace ⊆ Z.closed := fun s => by
    cases s
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  have hmem : ∀ s, ∀ a ∈ Icc (0 : ℝ) 1, (Z s).run a ∈ Z.closed := fun s a ha => hrim s ⟨a, ha, rfl⟩
  obtain ⟨hsh, hbR⟩ := sheet (hS .left) (hS .right) (hs0 _) (hs0 _) (hs1 _) (hF.mono (hrim _)) (hF.mono (hrim _)) ht hv hjo hℓ gR gL
  -- a point of a bank whose projection is in the disk is in the half-plane
  have hin : ∀ s, ∀ a ∈ Ioo (0 : ℝ) 1, coneProjection ((Z s).run a) ∈ disc → (Z s).run a ∈ half := fun s a ha h2 => by
    have ha' : a ∈ Ioc (0 : ℝ) 1 := ⟨ha.1, ha.2.le⟩
    by_contra h3
    have h4 := N57_2Fin.real_of (hcl (hmem s a ⟨ha.1.le, ha.2.le⟩)) h3 (run_ne (hS s) (hs0 s) ha')
    have h5 : (kv ((Z s).run a)).re = 0 := by rw [kv_re, h4, neg_zero]
    rw [proj_run (hS s) (hs0 s) ha'] at h2
    obtain ⟨w, hw, e2⟩ := h2
    have h6 : ‖w‖ < 1 := mem_ball_zero_iff.1 (show w ∈ Metric.ball (0 : ℂ) 1 from hw)
    rw [OnePoint.coe_injective e2, Complex.norm_exp, h5, Real.exp_zero] at h6
    exact lt_irrefl _ h6
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hv' : v ∈ Ioc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  have hLne := run_ne (hS .left) (hs0 _) ht'
  have hRne := run_ne (hS .right) (hs0 _) hv'
  -- the place of the first visit
  have hre : (kv ((Z .left).run t)).re = 0 := by
    refine le_antisymm (kv_re_le hLne (hcl (hmem _ t ⟨ht.1.le, ht.2.le⟩))) (not_lt.1 fun h2 => hout ?_)
    rw [proj_run (hS _) (hs0 _) ht']
    refine ⟨_, ?_, rfl⟩
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h2
  set y := (kv ((Z .left).run t)).im with hy
  have hky : kv ((Z .left).run t) = (y : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp [hy])
  have hky' : kv ((Z .right).run v) = ((y - fullTurn : ℝ) : ℂ) * Complex.I := by
    rw [eq_sub_of_add_eq hsh.symm, hky]; unfold fullTurn; push_cast; ring
  have hy1 := (hcov y).1 (by rw [← hky, kp_kv hLne]; exact hmem _ t ⟨ht.1.le, ht.2.le⟩)
  have hy2 := (hcov (y - fullTurn)).1 (by rw [← hky', kp_kv hRne]; exact hmem _ v ⟨hv.1.le, hv.2.le⟩)
  have hye : y = e := le_antisymm hy1.2 (by linarith [hy2.1])
  rw [hye] at hky hky'
  have hf0 : 0 < fullTurn - e := sub_pos.2 he1
  have hrpL : ∀ u > 0, rp .left u = kp (((u⁻¹ : ℝ) : ℂ) * Complex.I) := fun u hu => by
    unfold rp; rw [real_kp (by simp [Side.sign, hu.ne'])]; simp [Side.sign, inv_neg]
  have hrpR : ∀ u > 0, rp .right u = kp (((-u⁻¹ : ℝ) : ℂ) * Complex.I) := fun u hu => by
    unfold rp; rw [real_kp (by simp [Side.sign, hu.ne'])]; simp [Side.sign]
  have hord' : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y := hord.2.1
  have sL : Set2 (Z .left) (Z .right) .left t e⁻¹ :=
    { sA := hS _, a0 := hs0 _, a1 := hs1 _, hA := (hrim _).trans hcl, sB := hS _, b1 := hs1 _, τm := ht, γ0 := inv_pos.2 he0
      at' := by rw [hrpL _ (inv_pos.2 he0), inv_inv, ← hky, kp_kv hLne]
      bef := fun a ha => hin _ a ⟨ha.1, ha.2.trans ht.2⟩ (hbefo a ⟨ha.1.le, ha.2⟩)
      cov := fun u hu => by
        have hu0 : 0 < u := (inv_pos.2 he0).trans_le hu
        have h2 : rp .left u ∈ Z.closed := by
          rw [hrpL u hu0]
          exact (hcov _).2 ⟨by linarith [inv_pos.2 hu0], inv_le_of_inv_le₀ he0 hu⟩
        exact real_rim hord hcl h2
      ord := fun x hx y hy hxy => (hord' x hx y hy).2 hxy
      dir := fun a b hab hB => dir hord hhalf .left hab hB }
  have sR : Set2 (Z .right) (Z .left) .right v (fullTurn - e)⁻¹ :=
    { sA := hS _, a0 := hs0 _, a1 := hs1 _, hA := (hrim _).trans hcl, sB := hS _, b1 := hs1 _, τm := hv, γ0 := inv_pos.2 hf0
      at' := by rw [hrpR _ (inv_pos.2 hf0), inv_inv, neg_sub, ← hky', kp_kv hRne]
      bef := fun a ha => hin _ a ⟨ha.1, ha.2.trans hv.2⟩ (by
        obtain ⟨b, hb, e3⟩ := hbR a ha
        rw [e3]; exact hbefo b ⟨hb.1.le, hb.2⟩)
      cov := fun u hu => by
        have hu0 : 0 < u := (inv_pos.2 hf0).trans_le hu
        have h2 : rp .right u ∈ Z.closed := by
          rw [hrpR u hu0]
          exact (hcov _).2 ⟨by linarith [inv_le_of_inv_le₀ hf0 hu], by linarith [inv_pos.2 hu0]⟩
        exact (real_rim hord hcl h2).symm
      ord := fun x hx y hy hxy => (hord' x hx.symm y hy.symm).1 hxy
      dir := fun a b hab hB => dir hord hhalf .right hab hB }
  have hpole : coneProjection pole = cpt 0 := by rw [← kp_zero, ← proj_axis]; simp
  refine ⟨by rw [← kp_kv hLne, hky, proj_axis], ?_, ?_⟩
  · rw [N15_1.trace_part _ ht.1.le ht.2.le le_rfl, sL.tail]
    ext x; constructor
    · rintro ⟨_, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨0, ⟨le_rfl, he0.le⟩, hpole.symm⟩
      · have hu0 : 0 < u := (inv_pos.2 he0).trans_le hu
        exact ⟨u⁻¹, ⟨(inv_pos.2 hu0).le, inv_le_of_inv_le₀ he0 hu⟩, by rw [hrpL u hu0, proj_axis]⟩
    · rintro ⟨w, hw, rfl⟩
      rcases hw.1.eq_or_lt with h2 | h2
      · exact ⟨pole, mem_insert _ _, by rw [← h2, hpole]⟩
      · exact ⟨rp .left w⁻¹, Or.inr ⟨_, inv_anti₀ h2 hw.2, rfl⟩, by rw [hrpL _ (inv_pos.2 h2), inv_inv, proj_axis]⟩
  · rw [N15_1.trace_part _ hv.1.le hv.2.le le_rfl, sR.tail]
    have h00 : cpt fullTurn = cpt 0 := by rw [← cpt_turn 0, zero_add]
    ext x; constructor
    · rintro ⟨_, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨fullTurn, ⟨he1.le, le_rfl⟩, h00.trans hpole.symm⟩
      · have hu0 : 0 < u := (inv_pos.2 hf0).trans_le hu
        exact ⟨-u⁻¹ + fullTurn, ⟨by linarith [inv_le_of_inv_le₀ hf0 hu], by linarith [inv_pos.2 hu0]⟩, by rw [hrpR u hu0, proj_axis, cpt_turn]⟩
    · rintro ⟨w, hw, rfl⟩
      rcases hw.2.eq_or_lt with h2 | h2
      · exact ⟨pole, mem_insert _ _, by rw [h2, hpole, h00]⟩
      · have h3 : 0 < fullTurn - w := sub_pos.2 h2
        exact ⟨rp .right (fullTurn - w)⁻¹, Or.inr ⟨_, inv_anti₀ h3 (by linarith [hw.1]), rfl⟩, by
          rw [hrpR _ (inv_pos.2 h3), inv_inv, proj_axis, neg_sub, ← cpt_turn, sub_add_cancel]⟩

/-- **The third step of 72.9.** Only 72.1 is used. -/
theorem arcStep : ArcStep := by
  intro h72 _
  have h0 := period_pos
  have hp : boundaryConeExample.good := ex_good (r := period (dual 8)/2) (by linarith)
  have hσ : 0 < boundaryConeExample.sourceSeed.σ := N28_4Fin.chi_pos' (Src.dual_pos (K := 8) (by norm_num))
  have hq : boundaryConeExample.sourceSeed.r / boundaryConeExample.sourceSeed.σ = π := by
    rw [src_r hp, div_eq_iff hσ.ne']
    show period (dual 8)/2 = π * chi (dual 8)
    unfold period; ring
  filter_upwards [start_ae h72 hp le_rfl hq] with x ⟨⟨hli, hfi, hocc⟩, ℓ, S, hℓ, gR, gL⟩
  intro Z e t v hC hJ
  exact arcs hocc.1 hli.2.1 hfi ((N61_1.continuous_dilation (k := -1) (by norm_num)).comp_continuousOn hocc.2.1) hℓ gR gL hC hJ

end IGBlueprint.Lib.N72_9FinArc
