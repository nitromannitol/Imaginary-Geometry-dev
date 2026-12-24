import IGBlueprint.Lib.N69_2FinPgmFst
import IGBlueprint.Lib.N69_2FinPgmLft
import IGBlueprint.Lib.N69_2FinResG

/-!
# Node 69.2: `PortGerm`

**`portGerm`**: the bank starts at the source of a later copy as the walk of this copy. The inputs are `N68_1Fin.Inps` and the proved nodes 62.6 and 42.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N65_4Fin (turnAngle joined parentArm)
open IGBlueprint.Lib.N67_1Fin (Pic)
open IGBlueprint.Lib.N69_3Fin (toO toO_cont toO_zero jS jB jG wayO Rule62_6 alphabet_rational copyStep Progs CopyGood)
open IGBlueprint.Lib.N47_2Fin (Open42_2)

variable {K : ℝ} {u : ℂ} {a : Arrival} {i j : ℕ} {Ψ : SphereMap} {S Z : Curve} {l T : ℝ} {φ : ℝ → ℝ} {s : Side} {D : HitBook}

/-- The last angle of the extreme program. -/
theorem last_extreme (G : CopyGood D K u a j (.extreme s)) : (N69_3Fin.rn D K u a j (.extreme s)).state.last = (HitProgram.extreme s).first - π := G.hold

theorem extreme_first (s : Side) : (HitProgram.extreme s).first - π = s.θ := by
  show s.θ + π - π = _; ring

/-- **The bank in the copy `j`**, seen from the outside. -/
theorem bank_copy (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) {Zb : BankPair} (hZs : (Zb s).Simple) (p : Pic (coverOut u) (Zb s) φ) (sp : StrictMonoOn φ (Icc 0 1))
    (hm : (mtV K a j Ψ s).Simple) {κ : ℝ → ℝ} (q : Pic (outF a j Ψ) (wlkV K a j s) κ) (hWc : (wlkV K a j s).trace ⊆ closure half) (hB : BankAt K a j Ψ Zb)
    (hT : T ∈ Icc (0:ℝ) 1) (hr : (Zb s).run T = chtV a j Ψ (pt 0)) :
    ∃ t₀ ∈ Ico 0 (φ T), ((Zb s).map (coverOut u)).part t₀ (φ T) = (wlkV K a j s).map (toO a j) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hB s
  set T₀ := (Zb s).firstTime {chtV a j Ψ pole} with hT₀
  have m0 : T₀ ∈ Icc (0:ℝ) 1 := by
    obtain ⟨t, ht, e⟩ := h1
    exact (N47_4Fin.run_firstTime_mem isClosed_singleton ht (mem_singleton_iff.2 e)).2.1
  obtain ⟨t, ht, e⟩ := h2
  obtain ⟨e1, m1, -, -⟩ := N47_4Fin.run_firstTime_mem (isClosed_singleton (x := chtV a j Ψ (pt 0))) ht (mem_singleton_iff.2 e)
  have e2 : (Zb s).firstTime {chtV a j Ψ (pt 0)} = T := hZs m1 hT ((mem_singleton_iff.1 e1).trans hr.symm)
  have h4 : (wlkV K a j s).map (outF a j Ψ) = (Zb s).part T₀ T := by rw [h4]; unfold Curve.between; rw [e2]
  rw [e2] at h3
  have hlt : T₀ < T := h3.lt_of_ne fun e => by
    have hm' : ((wlkV K a j s).map (outF a j Ψ)).Simple := hm
    rw [h4, ← e] at hm'
    have h5 := N47_3Fin.run_part_zero (Zb s) T₀ T₀
    have h6 := N47_3Fin.run_part_one (Zb s) T₀ T₀
    exact zero_ne_one (hm' ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (h5.trans h6.symm))
  refine ⟨φ T₀, ⟨(p.mem m0).1, sp m0 hT hlt⟩, ?_⟩
  rw [p.part T₀ T m0.1 hlt.le hT.2, ← h4]
  have hc2 : ContinuousOn (coverOut u) ((wlkV K a j s).map (outF a j Ψ)).trace := by
    rw [h4]; exact p.cont.mono (N67_1Fin.part_sub m0.1 hlt.le hT.2)
  rw [N17_2Chart.map_map (N4_1.isCompact_trace _) (N4_1.isCompact_trace _) subset_rfl q.cont (fun x hx => by
    rw [(N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl q.cont).2.2]; exact mem_image_of_mem _ hx) hc2]
  exact N60_4Fin.map_congr fun x hx => mt_out hS hU (hWc hx)

/-- **`PortGerm`.** -/
theorem portGerm (I : N68_1Fin.Inps) (h62 : Rule62_6) (h42 : Open42_2) : PortGerm := by
  intro K w u hK hw hu
  have hkf : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  obtain ⟨D, hD⟩ := exists_book w u
  obtain ⟨E, -, hE⟩ := low_good (w := w) hK hw hu hz
  obtain ⟨C₁, hC₁, G, Q, E₁, hL₁⟩ := N59_1Fin.exists_loaded hkf.1
  obtain ⟨S₀, hS₀, hR, hRd⟩ := N62_8Fin.rigidStep hkf
  have hC := both_carrier hkf.1 hS₀
  filter_upwards [hE, bank_ctx I hK hw hu hz, I.lapRule K hK _ hC₁ w hw u hu, I.lapRule K hK _ hC w hw u hu, jnrStep h62 h42 alphabet_rational D K w u hK hw hu hD,
    copyStep h42 alphabet_rational D K w u hK hw hu hD, low_path hK hw hu, low_smp hK hw hu hS₀, sng_strand (w := w) hK hu hC, lines_ok hK w hC₁]
    with g g2 g3 g6 g7 gJ gG g9 gs g10 gL
  intro hgen l Ψ hS hU i hi s hi0 hB T hT hTr
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hjn : j < (low K w u g).index.natAbs := hi
  have hBj := hB j j.lt_succ_self
  have hLG := g2 _ _ hS
  obtain ⟨hZj, φ, B⟩ := g3 hgen s
  have hti := hLG.tri (j+1) hi
  have htj := hLG.tri j hjn.le
  have hPr : HitProgram.extreme s ∈ Progs rationalAngles := Or.inr ⟨s, rfl⟩
  have hlast := last_extreme (gG l hS j hjn.le _ hPr)
  have hJ := gJ l hS j hjn _ hPr _ hPr hlast
  have h9 := g9 hS.hit (j+1) hi s
  have h8 := gs hS.hit (j+1) hi s
  have h10 := g10 hS.hit
  have h6 := g6 s T
  have h7 := g7 s T
  have hbv : (low K w u g).b.valid := N47_2Fin.outerSteps_valid K w
  have ek : (low K w u g).k = dual K := rfl
  have eb : (low K w u g).b = w.outerSteps K := rfl
  have eh : (low K w u g).h = centeredOut (dual K) g := rfl
  have eθ := hLG.eθ
  rw [show joined (fusedAt K w g u) s = geometricBanks K w u g s from hZj.symm, show parentArm (fusedAt K w g u) s = (geometricBanks K w u g s).map (coverOut u) from by rw [hZj]; rfl] at h6 h7
  rw [← ek] at hR hRd
  rw [← eb, ← eh, ← ek] at gL
  generalize low K w u g = a at *
  set Z := geometricBanks K w u g s with hZdef
  have hz' := hS.slit
  have hg := gap_ne (i := j+1) hz'.mid
  have hgj := gap_ne (i := j) hz'.mid
  have hsv : (stp a (j+1)).valid := stp_valid hz' hbv hg
  have hsvj : (stp a j).valid := stp_valid hz' hbv hgj
  have hx := hS.hit.2
  obtain ⟨κ, q, sq⟩ := mt_clock (Ψ := Ψ) hS hU hti s
  obtain ⟨κj, qj, -⟩ := mt_clock (Ψ := Ψ) hS hU htj s
  obtain ⟨m1, -, -, -, m5, m6⟩ := mt_facts (Ψ := Ψ) hS hU hti s
  obtain ⟨n1, -, -, -, n5, -⟩ := mt_facts (Ψ := Ψ) hS hU htj s
  have hch : halfChord (wlkV K a (j+1) s) := by cases s; exacts [hti.hL, hti.hR]
  have hW0 : (wlkV K a (j+1) s).run 0 = pt 0 := hch.1
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcT := toO_cont hz' hg (i := j+1)
  -- the source
  have hlapS := src_lap hS hU hi0
  have hsrc : chtV a (j+1) Ψ pole = outF a (j+1) Ψ (pt 0) := by
    show _ = chtV a (j+1) Ψ (exchange (pt 0)); rw [N17_2Ends.exchange_pt_zero]
  have hTr' : Z.run T = outF a (j+1) Ψ ((wlkV K a (j+1) s).run 0) := by rw [hW0]; exact hTr.trans hsrc
  have hZ0 : Z.run T ≠ pt 0 := by
    rw [hTr, hlapS]; intro h
    have h1 := congrArg exchange h
    rw [N17_2Ends.exchange_pt_zero] at h1
    have h2 : realPt (fullTurn * lapS a l (j+1)) = pole := (N3_2.exchange_exchange _).symm.trans h1
    exact OnePoint.coe_ne_infty _ h2
  have hT0 : 0 < T := hT.1.lt_of_ne fun e => hZ0 (by rw [← e]; exact B.start)
  have hTo : T ∈ Ioo (0:ℝ) 1 := ⟨hT0, hT.2⟩
  have hTI : T ∈ Icc (0:ℝ) 1 := ⟨hT.1, hT.2.le⟩
  have h0c : pt 0 ∈ closure half := by have := N7_3Fin.realPt_mem 0; unfold realPt at this; rwa [Complex.ofReal_zero] at this
  have hrun : coverOut u (Z.run T) = realPt a.x := by
    rw [hTr, hsrc, mt_out hS hU h0c]; exact toO_zero hz' hi0
  have hφT := B.pic.inner B.strict hTo
  -- the neighbourhood of the source
  obtain ⟨O, hO, hinj⟩ := N59_2Fin.loc_inj hu hZ0
  have hN : O ∩ {x | x ≠ pt 0} ∈ 𝓝 (Z.run T) := inter_mem hO (isOpen_ne.mem_nhds hZ0)
  have hinj' : InjOn (coverOut u) (O ∩ {x | x ≠ pt 0}) := hinj.mono inter_subset_left
  have hh : ∀ x ∈ Icc (0:ℝ) 1, coverOut u (outF a (j+1) Ψ ((wlkV K a (j+1) s).run x)) = toO a (j+1) ((wlkV K a (j+1) s).run x) := fun x hx =>
    mt_out hS hU (m5 (mem_image_of_mem _ hx))
  have hRc : ContinuousOn (toO a (j+1)) (wlkV K a (j+1) s).trace := hcT.mono m5
  have hnt : ∀ p ∈ Ioc (0:ℝ) 1, (((wlkV K a (j+1) s).part 0 p).map (toO a (j+1))).Nontrivial := fun p hp =>
    head_nontrivial m1 q sq (hTr' ▸ hN) hinj' hh hRc hp
  -- it is enough to go on outside
  suffices h : Ahead (Z.map (coverOut u)) ((wlkV K a (j+1) s).map (toO a (j+1))) (φ T) 0 by
    obtain ⟨p, hp, q', hq', e⟩ := lift_head B.simple m1 B.pic B.strict q sq hT hTr' hN hinj' (fun x hx => N59_2Fin.continuousAt_coverOut hu hx.2) hh hRc h
    refine ⟨Z.part T p, N59_1Fin.arc_nontrivial B.simple hT.1 hp.1 hp.2, part_pre Z hp.1.le hp.2 hT.2, ?_⟩
    exact ⟨q', ⟨hq'.1.le, hq'.2⟩, e.symm⟩
  have hpart : (Z.map (coverOut u)).part 0 (φ T) = (Z.part 0 T).map (coverOut u) := by
    have := B.pic.part 0 T le_rfl hT.1 hT.2.le
    rwa [B.pic.zero] at this
  by_cases hex : s = .right ∧ 0 < a.index ∧ j = 0
  · -- the joint without a gap
    obtain ⟨rfl, hpos, rfl⟩ := hex
    have hjs : jS a = .left := N69_3Fin.jS_pos (by omega)
    have hchs : a.chosen = jS a := by rw [hjs]; unfold Arrival.chosen; exact ite_eq_right (by omega)
    obtain ⟨t₀, ht₀, hZS⟩ := B.stem rfl
    have hZt₀ : Z.run t₀ = lapAt l := by
      rw [← hS.finish, ← hZS]; exact (N67_1Fin.run_p1 _ _ _).symm
    have hl1 : lapS a l (0+1) = l := by
      unfold lapS shfV
      rw [ite_eq_right (show ¬ a.index < 0 by omega), ite_eq_right (show ¬ a.index < 0 by omega)]
      push_cast; ring
    obtain rfl : T = t₀ := B.simple hTI ⟨ht₀.1.le, ht₀.2.le⟩ (by rw [hTr, hlapS, hl1, hZt₀])
    have hP : a.stem = (Z.map (coverOut u)).part 0 (φ T) := by rw [hpart, hZS, hS.image]
    obtain ⟨m, σ, ⟨r, S', A, t1, hM, hAh, hSp, -, hL⟩, hlap⟩ := (h7 hTo).2 (φ T) hφT hpart _ hrun
    rw [hTr, hlapS, lapOf_lap] at hlap
    obtain ⟨hσ, htv⟩ := lap_src hS hi0 hi hlap
    subst hσ
    rw [← eh] at hSp hL
    rw [← eb] at hSp
    rw [← ek] at hSp hL hkf h10 h8 h9
    obtain ⟨hlan, b, hb', c, hc, hbc⟩ := meet_ray hz' hφT hP hM hSp.simple hSp.time hSp.real
    have htie := tie_side hz' hS.jump.1 hSp.simple hSp.time hb' hc hbc hSp.real hSp.off hSp.side (hL hlan)
    have hB0 : jB a 0 Side.right.θ = 0 := by
      unfold jB
      rw [hjs]
      simp only [reduceCtorEq, ite_false, Nat.cast_zero, zero_mul, zero_add]
      rw [show Side.right.θ = -(π/2) by simp only [Side.θ, Side.sign]; ring]; ring
    have h1 := port_first (W := wlkV K a (0+1) .right) (s := .right) (j := 0) hz' hkf hbv hx eθ hchs hR hRd hB0 htv rfl h10 htie hSp hlan hb' hc hbc m5 h8 (fun hG => by
      have h := start_line (s := .right) hkf hz' hbv hx eθ h9 (by rw [ek]; exact m6) (by rw [ek]; exact m5) hG hB0.ge
      rw [ek] at h; exact h) hnt
    exact N67_1Fin.ahead_trans (N67_1Fin.len_simple hSp.simple) hSp.time.1.le hAh h1
  · -- the other joints
    have hJ := hJ (fun h => hex ⟨by
      have h1 : s.θ + π = Side.right.θ + π := h.1
      cases s
      · exfalso
        have h2 : Side.left.θ = Side.right.θ := by linarith
        simp only [Side.θ, Side.sign] at h2; linarith [Real.pi_pos]
      · rfl, h.2⟩)
    obtain ⟨m, σ, ⟨r, S', A, t1, hM, hAh, hSp, -, -⟩, hlap⟩ := (h6 hTo).2 (φ T) hφT hpart _ hrun
    rw [hTr, hlapS, lapOf_lap] at hlap
    obtain ⟨hσ, htv⟩ := lap_src hS hi0 hi hlap
    subst hσ
    rw [← eh] at hSp
    rw [← eb] at hSp
    have way_eq : ∀ n, (stp a n).valid → wayO D K u a n (.extreme s) = (wlkV K a n s).map (toO a n) := fun n hn =>
      congrArg (fun c : Curve => c.map (toO a n)) (N69_3Fin.extreme_way hK.1 ek hn s)
    unfold Jnr at hJ
    rw [extreme_first, way_eq _ hsvj, way_eq _ hsv] at hJ
    rw [← ek] at hSp hkf hL₁
    obtain ⟨t₀, ht₀, hX⟩ := bank_copy (Zb := geometricBanks K w u g) hS hU B.simple B.pic B.strict n1 qj n5 hBj hTI (hTr.trans (cls_src hS hU hi).symm)
    have hX : (Z.map (coverOut u)).part t₀ (φ T) = (wlkV K a j s).map (toO a j) := hX
    have hWl : 0 < N1_1.Lc ((wlkV K a j s).map (toO a j)) := by rw [← hX]; exact len_arc B.pic.len ht₀.1 ht₀.2 hφT.2.le
    have hW'l : 0 < N1_1.Lc ((wlkV K a (j+1) s).map (toO a (j+1))) := N36_3.Lc_pos_of_nontrivial (by
      have h2 := hnt 1 ⟨one_pos, le_rfl⟩
      rwa [N1_1.part_zero_one] at h2)
    refine port_core (ψ := s.θ) (i := j) hkf hL₁ hbv hx hS.jump (probe_angle (N47_3Fin.chi_pos' hkf).ne' eθ htv s.θ).symm hWl hW'l ?_ ?_ B.pic.len hφT.2.le ⟨t₀, ht₀, hX⟩ hM hAh hSp
      (gL s (jS a) m) hJ
    · rw [← hX]; refine (N47_3Fin.run_part_one _ _ _).trans ?_
      rw [B.pic.run T hTI]; exact hrun
    · rw [(N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl hRc).1, show (wlkV K a (j+1) s).start = pt 0 from hW0]; exact toO_zero hz' hi0

end IGBlueprint.Lib.N69_2Fin
