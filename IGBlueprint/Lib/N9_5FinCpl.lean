import IGBlueprint.Lib.N5_3FinChar
import IGBlueprint.Lib.N9_5FinFib
import IGBlueprint.Lib.N5_3FinPair
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N28_4FinPolar
import IGBlueprint.S03
import IGBlueprint.S05

/-!
# Node 9.5, final part: the coupling of the two directions

`coupling`: under the chord coupling for the walls `(a, b)`, re-centering the reversed field by the
frozen difference gives the chord coupling for the walls `(b, a)`, with the reversed chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N9_5Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N7_1F (J)
open IGBlueprint.Lib.N4_5K (offTr gCF)

variable {k a b : ℝ}

/-- The word of the walls `(a, b)`. -/
abbrev wd (k a b : ℝ) : Word := .adjacent (stripWeight k a) (stripWeight k b)

theorem weight_ge (hk : flowing k) (ha : lp k ≤ a) : avoid k ≤ stripWeight k a := by
  have h1 := lam_quarter hk.1
  have h2 := lam_pos hk.1
  have : k / 4 ≤ a / lam k := by rw [le_div_iff₀ h2]; linarith
  unfold avoid stripWeight; linarith

theorem weight_gt (hk : flowing k) (ha : lp k ≤ a) : -2 < stripWeight k a := by
  have h1 := weight_ge hk ha
  have h2 := hk.1
  unfold avoid at h1; linarith

theorem wd_legal (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b) : (wd k a b).legal :=
  N7_1.legal_adj (weight_gt hk ha) (weight_gt hk hb)

theorem ord (hk : flowing k) : ordinary k := ⟨hk.1, hk.2.le⟩

theorem ae_fine (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b) :
    ∀ᵐ c ∂chordal k (wd k a b), Fine c := by
  have hl := wd_legal hk ha hb
  have hw := N5_2.ready_of_legal hl
  have hray : ∀ s : Side, IsOpen s.ray ∧ IsConnected s.ray := fun s => by
    cases s
    · have e : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
      rw [e]; exact ⟨isOpen_Iio, isConnected_Iio⟩
    · have e : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
      rw [e]; exact ⟨isOpen_Ioi, isConnected_Ioi⟩
  have h1 := n5_1 k (wd k a b) .left Side.left.ray (stripWeight k a) (ord hk) hw
    ⟨(hray _).1, (hray _).2, subset_rfl, fun x _ => N7_1.cum_adj_left _ _ (abs_nonneg x)⟩
    (weight_ge hk ha)
  have h2 := n5_1 k (wd k a b) .right Side.right.ray (stripWeight k b) (ord hk) hw
    ⟨(hray _).1, (hray _).2, subset_rfl, fun x _ => N7_1.cum_adj_right _ _ (abs_nonneg x)⟩
    (weight_ge hk hb)
  filter_upwards [N5_3Fin.legal_good (ord hk) hl, h1, h2] with c h3 h4 h5
  exact ⟨h3, fun s => by cases s <;> assumption⟩

theorem exch_exch (c : Curve) : (c.map exchange).map exchange = c := by
  have hu : IsCompact (univ : Set Sph) := isCompact_univ
  have he := N17_2Rev.continuous_exchange.continuousOn (s := univ)
  rw [N17_2Chart.map_map hu hu (subset_univ _) he (mapsTo_univ _ _) he]
  exact (N17_2Chart.map_congr (subset_univ _) fun z _ => N3_2.exchange_exchange z).trans (N1_1.map_id c)

theorem chord_flip (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b) :
    (chordal k (wd k a b)).map changeEnds = chordal k (wd k b a) := by
  have h := (IGBlueprint.n3_2 k _ _ hk (weight_gt hk ha) (weight_gt hk hb)).1
  have hex : Measurable fun c : Curve => c.map exchange :=
    N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hrev : Measurable Curve.rev := by
    have e : Curve.rev = fun c => (changeEnds c).map exchange :=
      funext fun c => (exch_exch c.rev).symm
    rw [e]; exact hex.comp N17_2Rev.measurable_changeEnds
  have e1 : (chordal k (wd k a b)).map changeEnds =
      ((chordal k (wd k a b)).map Curve.rev).map fun c => c.map exchange :=
    (Measure.map_map hex hrev).symm
  have h' : (chordal k (wd k a b)).map Curve.rev = (chordal k (wd k b a)).map fun c => c.map exchange := h
  rw [e1, h']
  refine (Measure.map_map hex hex).trans ?_
  refine Eq.trans (Measure.map_congr (Eventually.of_forall fun c => ?_)) Measure.map_id
  exact exch_exch c

theorem measurable_lift (k : ℝ) : Measurable (lift k) := by
  unfold lift; exact measurable_const.mul (measurable_const.sub Complex.measurable_arg)

theorem ae_fib {P : Measure (Curve × HField)} [IsFiniteMeasure P]
    {Q : Curve × HField → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ c ∂P.map Prod.fst, ∀ᵐ g ∂P.condKernel c, Q (c, g) := by
  have h1 : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  rw [← h1] at h
  exact Measure.ae_ae_of_ae_compProd h

theorem ae_thin (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b) :
    ∀ᵐ c ∂chordal k (wd k a b), dimH (IGBlueprint.H ∩ c.finiteTrace) < 2 ∧
      volume (IGBlueprint.H ∩ c.finiteTrace) = 0 := by
  have hk2 := hk.2
  filter_upwards [(n4_7.1 k (ord hk) _ (N5_2.ready_of_legal (wd_legal hk ha hb))).1] with c h
  refine ⟨h.trans_lt ?_, N28_4Fin.volume_zero_of_dimH (d := 1 + k / 8) (by linarith) h⟩
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

/-- The reversed and re-lifted field is regular. -/
theorem ae_neg (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b) :
    ∀ᵐ x ∂paired k (wd k a b), ∀ s : ℝ, 0 < s →
      NegSobolev s (pullAdd hWin J (fun z => 2 * lift k z) x.2) := by
  have hw := N5_2.ready_of_legal (wd_legal hk ha hb)
  set A := lam k * (1 + stripWeight k b)
  set B := -lam k * (1 + stripWeight k a)
  have hh : ∀ A B : ℝ, InnerProductSpace.HarmonicOnNhd (two A B) hWin := fun A B => (two_ext A B).1
  have hc : ContinuousOn (two A B) (points hWin) := fun z hz =>
    (hh A B z hz).1.continuousAt.continuousWithinAt
  have e1 : (paired k (wd k a b)).map Prod.snd = gffLaw hWin (two A B) :=
    (N37_3.paired_snd hk.1 hw.1).trans (N15_6.gffLaw_congr (mean_adj k _ _))
  have e2 : (gffLaw hWin (two A B)).map (pullAdd hWin J fun z => 2 * lift k z) =
      gffLaw hWin (two (B - π * chi k) (A + π * chi k)) := by
    refine (pull_law N7_1F.hWin_adm N7_1F.hWin_adm J_bij hc (cont_two_lift k)).trans
      (N15_6.gffLaw_congr fun z hz => ?_)
    have hp := Real.pi_pos.ne'
    show two A B (J z) + 2 * lift k z = _
    unfold two lift
    rw [arg_J hz]
    field_simp
    ring
  have h := neg_smooth N7_1F.hWin_adm (hh (B - π * chi k) (A + π * chi k))
  rw [← e2, ← e1] at h
  exact ae_of_ae_map measurable_snd.aemeasurable
    (ae_of_ae_map (meas_pull J_bij (cont_two_lift k)).aemeasurable h)

theorem coupling (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b) :
    ∃ E : Curve → ℂ → ℝ, Measurable (fun x : ℂ × Curve => E x.2 x.1) ∧
      (∀ c z, |E c z| ≤ bd k a b) ∧
      (∀ᵐ c ∂chordal k (wd k a b), ∀ z ∈ points Vstrip, stripToH z ∉ c.finiteTrace →
        E c (stripToH z) = fieldDifference k a b c z) ∧
      Measurable (fun x : Curve × HField => (changeEnds x.1, shf k (E x.1) x.2)) ∧
      (paired k (wd k a b)).map (fun x => (changeEnds x.1, shf k (E x.1) x.2)) =
        paired k (wd k b a) := by
  have hl₁ := wd_legal hk ha hb
  have hl₂ := wd_legal hk hb ha
  have hw₁ := N5_2.ready_of_legal hl₁
  have hw₂ := N5_2.ready_of_legal hl₂
  have := N4_5K.isProb_paired (ord hk) hw₁
  have := N4_5K.isProb_paired (ord hk) hw₂
  obtain ⟨M₁, hM₁, h1⟩ := N5_3Fin.single_char (ord hk) hl₁
  obtain ⟨M₂, hM₂, h2⟩ := N5_3Fin.single_char (ord hk) hl₂
  have hbd : 0 ≤ bd k a b := (abs_nonneg _).trans (diff_le k a b default 0)
  have hce := N17_2Rev.measurable_changeEnds
  set E : Curve → ℂ → ℝ := fun c y =>
    max (-bd k a b) (min (bd k a b) (M₁ c y - 2 * lift k y - M₂ (changeEnds c) (J y))) with hE
  have hEm : Measurable fun x : ℂ × Curve => E x.2 x.1 := by
    have hlift := measurable_lift k
    have h3 : Measurable fun x : ℂ × Curve => M₂ (changeEnds x.2) (J x.1) :=
      hM₂.comp ((meas_J.comp measurable_fst).prodMk (hce.comp measurable_snd))
    exact measurable_const.max (measurable_const.min
      ((hM₁.sub ((hlift.comp measurable_fst).const_mul 2)).sub h3))
  have hEb : ∀ c z, |E c z| ≤ bd k a b := fun c z =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hflip := chord_flip hk ha hb
  have h2' : ∀ᵐ c ∂chordal k (wd k a b), _ := ae_of_ae_map hce.aemeasurable (hflip ▸ h2)
  have hVs := N4_5ZR.ae_Vs_legal (ord hk) hw₁ hl₁
  have hEq : ∀ᵐ c ∂chordal k (wd k a b), ∀ z ∈ points Vstrip, stripToH z ∉ c.finiteTrace →
      M₁ c (stripToH z) - 2 * lift k (stripToH z) - M₂ (changeEnds c) (J (stripToH z)) =
        fieldDifference k a b c z := by
    filter_upwards [ae_fine hk ha hb, h1, h2', hVs] with c hc h3 h4 h5 z hz hzt
    refine field_diff hk.1 hc h3.2.1 h4.2.1 hz ?_
    have h6 : stripToH z ∈ N4_5ZR.Vs (wd k a b) c := by rw [h5]; exact ⟨toH_mem hz, hzt⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 h6
    exact ⟨p, hp.1, hzp⟩
  have hEv : ∀ᵐ c ∂chordal k (wd k a b), ∀ z ∈ points Vstrip, stripToH z ∉ c.finiteTrace →
      E c (stripToH z) = M₁ c (stripToH z) - 2 * lift k (stripToH z) -
        M₂ (changeEnds c) (J (stripToH z)) := by
    filter_upwards [hEq] with c hc z hz hzt
    have h3 := abs_le.1 (diff_le k a b c z)
    show max _ (min _ _) = _
    rw [hc z hz hzt, min_eq_right h3.2, max_eq_right h3.1]
  refine ⟨E, hEm, hEb, ?_, ?_⟩
  · filter_upwards [hEq, hEv] with c h3 h4 z hz hzt
    rw [h4 z hz hzt, h3 z hz hzt]
  have hT : Measurable fun x : Curve × HField => shf k (E x.1) x.2 := by
    refine N25_2.measurable_fld_iff.2 fun Φ => ?_
    have h3 : ∀ x : Curve × HField, shf k (E x.1) x.2 Φ = _ := fun x =>
      shf_apply (hEm.comp (measurable_id.prodMk measurable_const)) (hEb x.1) x.2 Φ
    simp only [h3]
    refine ((N25_2.measurable_eval _).comp measurable_snd).add (Measurable.comp (g := fun c : Curve =>
      ∫ z, (2 * lift k z - E c (J z)) * Φ z) ?_ measurable_fst)
    have h4 : Measurable fun x : Curve × ℂ => (2 * lift k x.2 - E x.1 (J x.2)) * Φ x.2 :=
      ((((measurable_lift k).comp measurable_snd).const_mul 2).sub
        (hEm.comp ((meas_J.comp measurable_snd).prodMk measurable_fst))).mul
        (Φ.continuous.measurable.comp measurable_snd)
    exact h4.stronglyMeasurable.integral_prod_right'.measurable
  have hfst₁ := N4_5ZT.paired_fst hk.1 hw₁.1
  have hfst₂ := N4_5ZT.paired_fst hk.1 hw₂.1
  have r1 := ae_fib (ae_neg hk ha hb)
  have r2 := ae_fib ((n4_7.1 k (ord hk) _ hw₂).2)
  rw [hfst₁] at r1
  rw [hfst₂] at r2
  have r2' : ∀ᵐ c ∂chordal k (wd k a b), _ := ae_of_ae_map hce.aemeasurable (hflip ▸ r2)
  have ht : ∀ᵐ c ∂chordal k (wd k a b), _ :=
    ae_of_ae_map hce.aemeasurable (hflip ▸ ae_thin hk hb ha)
  have hfib : ∀ᵐ c ∂chordal k (wd k a b), ((paired k (wd k a b)).condKernel c).map (shf k (E c)) =
      (paired k (wd k b a)).condKernel (changeEnds c) := by
    filter_upwards [h1, h2', hEv, r1, r2', ht] with c h3 h4 h5 h6 h7 h8
    refine fibre (hEm.comp (measurable_id.prodMk measurable_const)) (hEb c) h3.2.2.2 h4.2.2.2 h4.1
      (fun y hy => ?_) h8.1 h6 h7
    have hy' : y ∈ IGBlueprint.H := hy.1
    have := h5 (fromH y) (fromH_mem hy')
    rw [toH_fromH hy'] at this
    exact this hy.2
  have hΨ : Measurable fun x : Curve × HField => (changeEnds x.1, shf k (E x.1) x.2) :=
    (hce.comp measurable_fst).prodMk hT
  refine ⟨hΨ, ?_⟩
  ext A hA
  rw [Measure.map_apply hΨ hA]
  have d₁ : (paired k (wd k a b)).fst ⊗ₘ (paired k (wd k a b)).condKernel = paired k (wd k a b) :=
    (paired k (wd k a b)).disintegrate _
  have d₂ : (paired k (wd k b a)).fst ⊗ₘ (paired k (wd k b a)).condKernel = paired k (wd k b a) :=
    (paired k (wd k b a)).disintegrate _
  have e₁ : (paired k (wd k a b)).fst = chordal k (wd k a b) := hfst₁
  have e₂ : (paired k (wd k b a)).fst = chordal k (wd k b a) := hfst₂
  rw [e₁] at d₁
  rw [e₂] at d₂
  have f₁ : IsProbabilityMeasure (chordal k (wd k a b)) := by rw [← e₁]; infer_instance
  have f₂ : IsProbabilityMeasure (chordal k (wd k b a)) := by rw [← e₂]; infer_instance
  conv_lhs => rw [← d₁]
  conv_rhs => rw [← d₂]
  rw [Measure.compProd_apply (hΨ hA), Measure.compProd_apply hA, ← hflip,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hce]
  refine lintegral_congr_ae ?_
  filter_upwards [hfib] with c hc
  have hm : Measurable (shf k (E c)) :=
    meas_shf (hEm.comp (measurable_id.prodMk measurable_const)) (hEb c)
  rw [← hc, Measure.map_apply hm (measurable_prodMk_left hA)]
  rfl

end IGBlueprint.Lib.N9_5Fin
