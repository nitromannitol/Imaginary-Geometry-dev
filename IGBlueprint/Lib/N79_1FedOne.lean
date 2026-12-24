import IGBlueprint.Lib.N79_1FedRun

/-!
# `follows_edge` of node 79.1: one contact

`run_of_cap`: from the contacts of the path of the cap to the contact of the reference line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : PairParameters} {I : AnnularCut} {o : Opening} {x x' δ' T t₁ t₂ r₁ : ℝ} {r : Radial} {s D τ u₀ : ℝ≥0} {A : Curve} {Pt : ℝ≥0 → ℂ}
  {Υ : ℂ → ℂ} {φ : DiskField}

/-- A piece of the path in radial time is a piece of the line. -/
theorem piece_time (hA : A.Simple) (hP : Rp I x r A τ Pt) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hrun : A.run t = pt (Pt u₀)) {a b : ℝ} (ha : 0 < a)
    (h1 : a < u₀) (h2 : u₀ < b) (hb : b < τ) : ∃ a' b' : ℝ, 0 < a' ∧ a' < t ∧ t < b' ∧ b' < 1 ∧
      A.part a' b' = Curve.ofFun fun w => pt (Pt (a + (b - a) * w).toNNReal) := by
  have hτ : (0:ℝ) < τ := by exact_mod_cast hP.pos
  obtain ⟨ψ, k1, k2, k3, k4, k5, -, k6⟩ := N11_1FinFin.clock_exists hP.contI
  rw [← hP.eq] at k6
  have hinj : InjOn ψ (Icc 0 1) := fun y hy z hz e => hP.injI hy hz (by
    show pt (Pt (y.toNNReal * τ)) = pt (Pt (z.toNNReal * τ))
    rw [← k6 y hy, ← k6 z hz, e])
  have hm : StrictMonoOn ψ (Icc 0 1) := fun y hy z hz h => (k1 hy hz h.le).lt_of_ne fun e => h.ne (hinj hy hz e)
  have hu0 : (0:ℝ) < u₀ := ha.trans h1
  have hu : (u₀ : ℝ) < τ := h2.trans hb
  have ma : a / τ ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hτ).2 (by linarith)⟩
  have mu : (u₀ : ℝ) / τ ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hτ).2 (by linarith)⟩
  have mb : b / τ ∈ Icc (0:ℝ) 1 := ⟨by have := hu0.trans h2; positivity, (div_le_one hτ).2 (by linarith)⟩
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : ψ (u₀ / τ) = t := hA (k3 mu) ht (by
    rw [k6 _ mu, hrun]
    show pt (Pt (((u₀ : ℝ) / τ).toNNReal * τ)) = _
    rw [Real.toNNReal_div (by positivity), Real.toNNReal_coe, Real.toNNReal_coe, div_mul_cancel₀ _ hP.pos.ne'])
  refine ⟨ψ (a / τ), ψ (b / τ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← k4]; exact hm m0 ma (by positivity)
  · rw [← e0]; exact hm ma mu (by gcongr)
  · rw [← e0]; exact hm mu mb (by gcongr)
  · rw [← k5]; exact hm mb m1 ((div_lt_one hτ).2 hb)
  · have h12 : a / τ ≤ b / τ := by gcongr; linarith
    have h := part_clock hP.contI k1 k2 k3 (by rw [← hP.eq]; exact k6) ma mb h12
    rw [← hP.eq] at h
    rw [h]
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun w hw => ?_
    show pt (Pt ((a / τ + (b / τ - a / τ) * w).toNNReal * τ)) = pt (Pt _)
    congr 2
    have h5 : 0 ≤ a / τ + (b / τ - a / τ) * w := ma.1.trans (aff_in h12 hw).1
    have h6 : 0 ≤ a + (b - a) * w := ha.le.trans (aff_in (by linarith) hw).1
    rw [← NNReal.coe_inj, NNReal.coe_mul, Real.coe_toNNReal _ h5, Real.coe_toNNReal _ h6]
    field_simp

/-- **One contact.** -/
theorem run_of_cap (hCh : ChartStep) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hr : Rn p I r) (hAs : A.Simple)
    (hP : Rp I x r A τ Pt) (ho : Opn o) (ha : o.a = r.atCut (refWord p I) s) (hcal : o.calibration p.q 0 (refC p) = 0)
    (hreg : N24_1Fin.Reg o (r.rest s)) (hn : NearAll o r s D)
    (hcap : ∀ (x₁ δ : ℝ) (Υ : ℂ → ℂ), IsCht p I r s o Υ x₁ δ → x₁ ≠ 0 → OffT r s (radialCoverInv r.W s (capT o x₁)) →
        ∀ t ∈ Ioo (0:ℝ) 1, capP o (r.rest s) t = x₁ → ∀ m₁ m₂ : ℝ, m₁ < t → t < m₂ → CapRun p I r₁ r s o φ (r.rest s) t m₁ m₂)
    (h1 : s < u₀) (h2 : u₀ < s + D) (h3 : u₀ < τ) (hre : (Pt u₀).re = 0) (hoff : OffT r s (radialCoverTip r.W u₀)) {t : ℝ}
    (htt : t ∈ Icc (0:ℝ) 1) (hrun : A.run t = pt (Pt u₀)) :
    ∃ c ε y a b : ℚ, OkT p I r₁ c ε y ∧ 0 < a ∧ (a : ℝ) < t ∧ t < b ∧ (b : ℝ) < 1 ∧
      (A.part a b).subarc ((rdr p I c ε y (readHalf p I c ε φ)).map rot) := by
  have hA := hr.run.gen
  have hv := ho.valid
  have hz : 0 < o.z.im := by rw [ho.im]; exact one_pos
  have haw : o.a.w = r.W s := by rw [ha]; rfl
  obtain ⟨α, -, -, -, -, -, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  -- the time in the cap
  obtain ⟨T1, T2, T3, -⟩ := hreg.exit_spec hv.2.2.1 ho.rpos
  set T : ℝ≥0 := o.time (r.rest s) with hTd
  have hDT : D < T := lt_of_not_ge fun h => (hn T h).1.ne T3
  obtain ⟨v, rfl⟩ := exists_add_of_le h1.le
  have hv0 : 0 < v := by simpa using h1
  have hvD : v < D := by simpa using h2
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hn v hvD.le
  -- the contact in the cap
  have hreal := edge_val hA hr.cont hr.exp hα hP h3.le hre
  have him : (radialCoverTip (r.rest s).W v).im = 0 := by
    by_contra h
    have h4 := (tip_after hA (s := s) v).2 (b6.lt_of_ne (Ne.symm h))
    rw [hreal, Complex.ofReal_im] at h4
    exact lt_irrefl _ h4
  set x₁ : ℝ := (zP o r s v).re with hx₁
  have hzx : zP o r s v = x₁ := Complex.ext rfl (by simp [b3 him])
  rw [hzx] at b1 b5
  have hstep := tip_step hA (s := s) v
  have hx0 : x₁ ≠ 0 := fun h => by
    have h4 : capT o (0 : ℂ) = r.W s := by
      unfold capT
      rw [(N24_1.opening_log_specs o ho.rpos hv.2.2.1).1.2.1, haw]
      rw [show -Complex.I * ((r.W s : ℂ) * Complex.I) = -(Complex.I * Complex.I) * r.W s by ring, Complex.I_mul_I]; ring
    rw [h, Complex.ofReal_zero, h4] at b5
    have h5 : radialCoverTip r.W (s + v) = radialCoverTip r.W s := by rw [hstep, ← b5]; rfl
    have := hr.inj h5
    exact hv0.ne' (by simpa using this)
  have hoff' : OffT r s (radialCoverInv r.W s (capT o x₁)) := by rw [b5, ← hstep]; exact hoff
  have hxR : |x₁| < o.R := by rwa [Complex.norm_real, Real.norm_eq_abs] at b1
  obtain ⟨Υ, δ, hc⟩ := hCh p I hp hI hs ht r s o hA hv haw (by rw [ha]; rfl) hcal x₁ hxR (cap_real hr hv ha hxR hoff')
  -- the piece in the cap
  have hT0 : (0:ℝ) < T := by exact_mod_cast T1
  have hvT : (v : ℝ) < T := by exact_mod_cast hvD.trans hDT
  have hv0' : (0:ℝ) < v := by exact_mod_cast hv0
  have hcapz : ∀ w : ℝ, capP o (r.rest s) w = zP o r s ((T : ℝ) * w).toNNReal := fun w => rfl
  have htc : capP o (r.rest s) (v / T) = x₁ := by
    rw [hcapz, mul_div_cancel₀ _ hT0.ne', Real.toNNReal_coe, hzx]
  have h3' : (s : ℝ) + v < τ := by exact_mod_cast h3
  obtain ⟨Υ', x', δ', hc', c, ε, y, hy, t₁, t₂, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcap x₁ δ Υ hc hx0 hoff' (v / T)
    ⟨by positivity, (div_lt_one hT0).2 hvT⟩ htc 0 (min (D / T) ((τ - s) / T)) (by positivity)
    (lt_min (by gcongr) (by gcongr; linarith))
  have c1 : (T : ℝ) * t₂ < D := by
    have := a5.trans_le (min_le_left _ _); rwa [lt_div_iff₀' hT0] at this
  have c2 : (s : ℝ) + T * t₂ < τ := by
    have := a5.trans_le (min_le_right _ _); rw [lt_div_iff₀' hT0] at this; linarith
  have c3 : (T : ℝ) * t₁ < v := by rwa [lt_div_iff₀' hT0] at a3
  have c4 : (v : ℝ) < T * t₂ := by rwa [div_lt_iff₀' hT0] at a4
  have h12 : t₁ < t₂ := a3.trans a4
  have hsub : Icc t₁ t₂ ⊆ Icc 0 1 := Icc_subset_Icc a1 a6
  have hcont : ContinuousOn (capP o (r.rest s)) (Icc t₁ t₂) := (capP_facts hv hreg).1.mono hsub
  have hEq := chart_path hI ht hA hz hP hn hc' hT0 a1 h12 c1.le c2.le (fun u hu => (a7 u hu).1) hcont
  -- the piece of the line
  obtain ⟨a', b', d1, d2, d3, d4, d5⟩ := piece_time hAs hP htt hrun (a := s + T * t₁) (b := s + T * t₂)
    (by have := mul_pos hT0 a2; positivity) (by push_cast; linarith) (by push_cast; linarith) c2
  have hγ : ContinuousOn (fun w => pt (Υ' (capP o (r.rest s) (t₁ + (t₂ - t₁) * w)))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (hc'.cht.diff.continuousOn.comp (hcont.comp (by fun_prop) fun w hw => aff_in h12.le hw)
      fun w hw => (a7 _ (aff_in h12.le hw)).1)
  have h7 : A.part a' b' = (Curve.ofFun fun w => pt (Υ' (capP o (r.rest s) (t₁ + (t₂ - t₁) * w)))).map rot := by
    rw [d5, N47_2Fin.map_ofFun hγ N79_1Edge.continuous_rot.continuousOn]
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun w hw => ?_
    have mw := aff_in h12.le hw
    have h8 := hEq mw
    show pt _ = rot (pt _)
    rw [N79_1Edge.rot_pt]
    refine congrArg pt (Eq.trans ?_ h8.symm)
    show Pt _ = Pt _
    congr 1
    have e1 : (s : ℝ) + T * t₁ + (s + T * t₂ - (s + T * t₁)) * w = s + T * (t₁ + (t₂ - t₁) * w) := by ring
    rw [e1, Real.toNNReal_add s.coe_nonneg (mul_nonneg hT0.le (a1.trans mw.1)), Real.toNNReal_coe]
  have h8 : (A.part a' b').subarc ((rdr p I c ε y (readHalf p I c ε φ)).map rot) := by
    rw [h7]; exact N60_1Fin.subarc_map a8 N79_1Edge.continuous_rot.continuousOn
  obtain ⟨a, e1, e2⟩ := exists_rat_btwn d2
  obtain ⟨b, e3, e4⟩ := exists_rat_btwn d3
  exact ⟨c, ε, y, a, b, hy, by exact_mod_cast d1.trans e1, e2, e3, e4.trans d4,
    N63_1Fin.subarc_trans (N79_1Pos.part_subarc _ e1.le (e2.trans e3).le e4.le (d2.trans d3)) h8⟩

end IGBlueprint.Lib.N79_1Fed
