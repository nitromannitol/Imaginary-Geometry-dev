import IGBlueprint.Lib.N72_7FinKstLaw

/-!
# Node 72.7, the foot at the critical weight: `StartP`

`startP : StartP`: a pair with its mark at the driver is, near its start, a sample of `Wc`. The charts, the turn `eT` and the clauses of the field and of the path are the ones of
`StartStep`; `flat_right`: on the line right of the root the turn tends to `-2π`. One pole is enough (`-1`), as the only mark is at the start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N72_5Fin (sE sym_sE Vw zt zt_cont mE fr rn)
open IGBlueprint.Lib.N40_2Rep (tw turnA)
open IGBlueprint.Lib.N72_0Fin.Loj (op Fit lc nrm meas_nrm meas_loc meas_W)
open IGBlueprint.Lib.N72_7Fin.Fst
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc cp StartAt StartsAt StartP)
open QuantumZipper (H)

variable {x R y c : ℝ} {b : ℂ → ℝ}

/-- The coordinate at a real point beyond `5/2`, on both sides. -/
theorem zt_far' (hy : |y| < 2 / 5) (h0 : y ≠ 0) : ∃ t : ℝ, |t| ≤ 1 / 2 ∧ zt 0 ((-y⁻¹ : ℝ) : ℂ) = t := by
  obtain ⟨t, h1, -, h2⟩ := real_ee hy.le
  refine ⟨t, h1, ?_⟩
  rw [← h2]
  unfold zt
  have h3 : ((-y⁻¹ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_zero, add_zero]; exact Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero h0))
  rw [N59_2Fin.exchange_of_ne h3]
  congr 2
  push_cast
  rw [add_zero, inv_neg, neg_neg, inv_inv]

/-- **The clause `flat`, right of the root.** -/
theorem flat_right (hR : 0 < R) (hR1 : 8 * R < 1) (lb : Lift (ball 0 1) sE b) (lb0 : ∀ t : ℝ, |t| < 1 → b t = 0) (hy : y ∈ Ioo (0 : ℝ) (2 / 5)) :
    Tendsto (eT x R b) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 (-(2 * π))) := by
  obtain ⟨t, h1, h2⟩ := zt_far' (by rw [abs_of_pos hy.1]; exact hy.2) hy.1.ne'
  have hp : -y⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 hy.1)
  have hH : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z (hz : 0 < z.im) => hz.le
  have c1 : Tendsto (zt 0) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 (t : ℂ)) := by
    rw [← h2]
    exact ((zt_cont (x := 0)) _ (by simp)).mono_left (nhdsWithin_mono _ hH)
  have ht : |t| < 1 := h1.trans_lt (by norm_num)
  have hRt : |R * t| < 1 := by rw [abs_mul, abs_of_pos hR]; nlinarith [abs_nonneg t]
  have mb : ∀ {s : ℝ}, |s| < 1 → (s : ℂ) ∈ ball (0 : ℂ) 1 := fun h => by rwa [mem_ball_zero_iff, Complex.norm_real]
  have c2 : Tendsto (fun z => aT x (R * zt 0 z)) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 0) := by
    have h3 := ((aT_cont x).continuousAt (isOpen_ball.mem_nhds (mb hRt))).tendsto
    rw [aT_real hRt] at h3
    refine h3.comp ?_
    rw [Complex.ofReal_mul]
    exact c1.const_mul _
  have c3 : Tendsto (fun z => b (zt 0 z)) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 0) := by
    have h3 := (lb.1.continuousAt (isOpen_ball.mem_nhds (mb ht))).tendsto
    rw [lb0 t ht] at h3
    exact h3.comp c1
  have c4 : Tendsto (fun z : ℂ => z.arg) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 π) := by
    have h3 := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (z := ((-y⁻¹ : ℝ) : ℂ)) (by simpa using hy.1) (by simp)).tendsto
    rw [Complex.arg_ofReal_of_neg hp] at h3
    exact h3.mono_left (nhdsWithin_mono _ hH)
  have := (c2.sub c3).sub (c4.const_mul 2)
  rw [sub_zero, zero_sub] at this
  exact this

/-- **The clause `here`, right of the root.** -/
theorem here_right {O : Region} (hO : ∀ y ∈ closure half, y ∈ O ↔ ‖mE (fr 0 y)‖ < (2 * rn 0 + 1) / 3) (hy : y ∈ Ioo (0 : ℝ) (2 / 5)) : realPt (-y⁻¹) ∈ O := by
  obtain ⟨t, h1, h2⟩ := zt_far' (by rw [abs_of_pos hy.1]; exact hy.2) hy.1.ne'
  refine (hO _ (N9_8.realPt_mem_closure_half _)).2 ?_
  have h3 : mE (fr 0 (realPt (-y⁻¹))) = zt 0 ((-y⁻¹ : ℝ) : ℂ) := by
    show mE (exchange (translate ((0 : ℝ) : ℂ) (pt _))) = mE (exchange (pt (_ + ((0 : ℝ) : ℂ))))
    rw [N59_2Fin.translate_pt]
  rw [h3, h2, Complex.norm_real, rn0]
  exact h1.trans_lt (by norm_num)

theorem tw_U1 (w c : ℝ) : tw (-w) (.one w w c) = U1 c := by
  show (⟨w + -w, [(w + -w, c, 0)]⟩ : CircleWord) = ⟨0, [(0, c, 0)]⟩
  rw [show w + -w = 0 by ring]

/-- **`StartP`.** -/
theorem startP : StartP := by
  intro p hp hcr 𝒢 h𝒢 δ hδ
  obtain ⟨R, hR, hR1, hRδ⟩ : ∃ R : ℝ, 0 < R ∧ 8 * R < 1 ∧ R < δ :=
    ⟨min (δ / 2) (1 / 10), by positivity, by linarith [min_le_right (δ / 2) (1 / 10 : ℝ)], by linarith [min_le_left (δ / 2) (1 / 10 : ℝ)]⟩
  have hK : 4 < p.K := hp.1.1
  have hK0 : 0 < p.K := by linarith
  have hc : -2 < p.c := N72_3Fin.low hp
  have hpi := Real.pi_gt_three
  have hx : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- a word with a distant mark, for the field only
  have hV : Fit (on (π / 2) p.c) 0 R := on_fit hc hR hR1 ⟨by linarith, by linarith⟩ half_pole.1
  have hlc : lc (on (π / 2) p.c) 0 R p.K (-p.b) p.C = lc (U1 (crit p.K)) 0 R p.K (-p.b) p.C := by
    rw [← hcr]; exact lc_U1 hV (on_total _ _) (on_offset _ _) hc _ _
  obtain ⟨β, lb, lb0⟩ := sym_sE.exists_lift
  obtain ⟨𝒮, f, m1, m2, m3, m4⟩ := exists_set1 (x := 0) (b := -p.b) (C := p.C) hK hR hR1 lb lb0 h𝒢
  have hl : Measurable (lc (U1 (crit p.K)) 0 R p.K (-p.b) p.C) := meas_loc (U1_valid (crit_low hK) hR hR1) (-p.b) p.C
  set Λ : DiskPair → Fld (hCap (2 * R)) := fun u => lc (U1 (crit p.K)) 0 R p.K (-p.b) p.C (nrm p.K p.c (u.2, u.1.W 0)) with hΛ
  have hΛm : Measurable Λ := hl.comp ((meas_nrm p.K p.c).comp (measurable_snd.prodMk ((meas_W 0).comp measurable_fst)))
  refine ⟨R / 200, by positivity, {u | u.1 ∈ N21_3.Cset ∧ Λ u ∈ 𝒮 ∧ f (Λ u) = Fx 0 R u.1}, ?_, fun w => ?_, ?_⟩
  · exact (measurable_fst N21_3.measurableSet_Cset).inter ((hΛm m1).inter (measurableSet_eq_fun (m2.comp hΛm) ((meas_Fx 0 R).comp measurable_fst)))
  · show ∀ᵐ u ∂diskK p.K (-p.b) p.C (.one w w p.c), _
    set U : CircleWord := .one w w p.c with hUd
    have hUl : U.legal := by
      have h := N35_2Fin.one_legal (w := w) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ hc
      rwa [add_zero] at h
    have h1 := m3
    have e0 : tw (-w) U = U1 (crit p.K) := by rw [← hcr]; exact tw_U1 w p.c
    have h1 : ∀ᵐ u ∂diskK p.K (-p.b) p.C (tw (-w) U), lc (U1 (crit p.K)) 0 R p.K (-p.b) p.C u.2 ∈ 𝒮 ∧ f (lc (U1 (crit p.K)) 0 R p.K (-p.b) p.C u.2) = Fx 0 R u.1 := by
      rw [e0]; exact m3
    rw [N72_0Fin.Vis.ker_tw hK0 hUl.1 (N24_2Fin.not_killed_of_legal hUl)] at h1
    have hm : Measurable fun u : DiskPair => (turnA U.data.length (-w) u.1, N36_2Fin.Rad.rot (- -w) (-(-w * (1 + U.total / 2) / √p.K)) u.2) :=
      ((N40_2Rep.measurable_turnA _ _).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
    obtain ⟨ε, hε, he⟩ := N35_2Fin.exists_cls hUl
    have h2 : (diskK p.K (-p.b) p.C U).map Prod.fst = radial p.K (-p.b / √p.K) U := ((N35_2Fin.diskK_spec p.K (-p.b) p.C hK0).2 U hUl.1).1.1
    have h3 := N24_2Fin.ae_rg (μ := -p.b / √p.K) hK0 hε he
    rw [← h2] at h3
    filter_upwards [ae_of_ae_map hm.aemeasurable h1, ae_of_ae_map measurable_fst.aemeasurable h3] with u a1 a2
    have a3 : u.1.W 0 = w := (a2.reg (o := ⟨U, Complex.I, 1, 1⟩) rfl).zero
    have e1 : nrm p.K p.c (u.2, u.1.W 0) = N36_2Fin.Rad.rot (- -w) (-(-w * (1 + U.total / 2) / √p.K)) u.2 := by
      unfold nrm
      rw [a3, show U.total = p.c from Fin.sum_univ_one _, neg_neg, show -(-w * (1 + p.c / 2) / √p.K) = w * ((1 + p.c / 2) / √p.K) by ring]
    refine ⟨a2.gp.cset, ?_, ?_⟩
    · show lc (U1 (crit p.K)) 0 R p.K (-p.b) p.C _ ∈ 𝒮
      rw [e1]; exact a1.1
    · show f (lc (U1 (crit p.K)) 0 R p.K (-p.b) p.C _) = _
      rw [e1, ← Fx_turn U.data.length (-w)]; exact a1.2
  · rintro u ⟨a1, a2, a3⟩
    obtain ⟨r, k, g, G, a4⟩ := m4 _ a2
    have hu := Fx_inv hR hR1 G.reg a1.1 (a3.symm.trans a4)
    obtain ⟨O, o1, o2, o3⟩ := N72_7Fin.exists_amb 0 0
    refine ⟨g, G.mem, mm 0 R, eT 0 R β, Vw 0 0, O, 2 / 5, ?_⟩
    exact
      { ext := mm_ext hR hR1
        inj := mm_inj hR hR1
        sub := mm_sub hR hR1
        small := mm_small hR hR1 hRδ
        zero := mm_zero
        pos := by norm_num
        real := mm_real hR hR1
        near := mm_near hR hR1 hx
        onto := fun c hi hc => mm_onto hR hR1 hx c hi hc
        upper := G.up
        new := fun ε hε => by
          obtain ⟨t, ht, z, hz, e⟩ := G.ray .right ε hε
          refine ⟨t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, z, ?_, e.symm⟩
          have h : 0 < (1 : ℝ) * z := hz
          linarith
        path := fun t ht hs => start_path hR hR1 hx G.reg G.all hu G.cut G.fin G.pre ht hs
        turn := start_turn hR hR1 lb
        flat := fun z hz => flat_right hR hR1 lb lb0 hz
        opn := o1
        win := o2
        here := fun z hz => here_right o3 hz
        field := by
          rw [root_rot hR hR1 hK0 lb]
          exact start_field hR hR1 hK hV (on_total _ _) (on_offset _ _) lb (G.res.trans (congrFun hlc _).symm) G.fld }

end IGBlueprint.Lib.N72_7Fin.Kst
