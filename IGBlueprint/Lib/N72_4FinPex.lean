import IGBlueprint.Lib.N72_4FinPexGeo
import IGBlueprint.Lib.N72_4FinMrgPts
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N27_3FinInH
import IGBlueprint.Lib.N27_1FinDsA
import IGBlueprint.Lib.N47_2FinWalFix

/-!
# Node 72.4, part 2 of `Merge`: `PrbExStep`

`law_ac`: the field of the collision disk in turns near a real point `z` in `(j-1, j)`, moved by the period, has a law which is absolutely continuous with respect to
the law of the field of the flat word `adjacent h (-2-h)`, `h = gap/λ - 2`, in the half disc: Cameron and Martin in the disk (`ac_shiftD`) lead to a mean which agrees
on the real line with the one of the word, and then 4.1 applies. `prbExStep`: the statement of part 2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin.Pex

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0)

variable {w z : ℝ} {R : ℝ} {p : ConeProfile} {s : Side} {j : ℕ}

/-- The boundary value, as a sum of functions. -/
theorem aff_hgt (hp : Fit p) (w : ℝ) (s : Side) {j : ℤ} {t : ℝ} (ht' : t ∈ Ioo ((j:ℝ) - 1) j) :
    aff p w s t - (CircleWord.one w w p.c).harmonic p.K p.C (crc w t) = hgt p s j := by
  have hK := hK0 hp
  rw [harm_one, crc_cis, arg_turn ht']
  have hs := Real.sqrt_pos.2 hK
  have e1 : ((w : ℂ) + fullTurn * (t : ℂ)).re = w + fullTurn * t := by simp
  have e2 : ((w : ℂ) + fullTurn * (t : ℂ)).im = 0 := by simp
  have e3 : p.circular.strength p.K = -chi (dual p.K) + (2 + p.c) / (2 * Real.sqrt p.K) := by
    unfold CircleWord.strength; rw [circular_total, chi_neg hK]; ring
  have e4 : p.r = (p.c + 2) * (π / Real.sqrt p.K) := by
    have h0 : lam p.K ≠ 0 := (N17_1Fin.lam_pos hK).ne'
    show _ = (p.r / lam p.K - 2 + 2) * lam p.K
    field_simp; ring
  unfold aff hgt ConeProfile.C
  rw [e1, e2, e3, e4]
  rw [show lam p.K = π / Real.sqrt p.K from rfl]
  unfold fullTurn
  field_simp
  ring

/-- The word which agrees with the flat word in the chart. -/
def cw (k w : ℝ) : CircleWord := .one w w (-2 * chi k - 2)

/-- Its mean. -/
def mm (k w A : ℝ) : ℂ → ℝ := (cw k w).harmonic 1 (A + (w + (-2 * chi k - 2) * w / 2))

theorem mm_eq (k w A : ℝ) (ζ : ℂ) : mm k w A ζ = A + 2 * chi k * (1 - ζ * cis (-w)).arg := by
  unfold mm cw; rw [harm_one, Real.sqrt_one]; ring

theorem harm_cont (a : CircleWord) (q C : ℝ) : ContinuousOn (a.harmonic q C) (points dWin) := by
  rw [N46_1Noise.dpts]; exact fun z hz => (((N21_1.harmonic_harmonic a q C) z hz).1.continuousAt).continuousWithinAt

/-- The mean of the field is moved by a regular summand. -/
theorem law_add {a b : ℂ → ℝ} (ha : ContinuousOn a (points dWin)) (hb : ContinuousOn b (points dWin)) :
    (gffLaw dWin a).map (fun T => T + regular dWin b) = gffLaw dWin fun ζ => a ζ + b ζ := by
  have ha' := ha.locallyIntegrableOn (μ := volume) dWin.isOpen.measurableSet
  have hb' := hb.locallyIntegrableOn (μ := volume) dWin.isOpen.measurableSet
  rw [N21_1Pair.diskGffLaw_eq_map_add ha', N21_1Pair.diskGffLaw_eq_map_add (m := fun ζ => a ζ + b ζ) (ha'.add hb'),
    Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _)]
  congr 1
  funext T
  have h := N4_1.regular_add_sub (V := dWin) (s₁ := fun ζ => a ζ + b ζ) (s₂ := b) (ha.add hb) hb
  simp only [add_sub_cancel_right] at h
  show T + regular dWin a + regular dWin b = _
  rw [add_assoc, h]

/-- The height of the flat word. -/
theorem flat_mean {k g : ℝ} (hk : 0 < k) {y : ℂ} (hy : y ∈ H) :
    (Word.adjacent (g / lam k - 2) (-2 - (g / lam k - 2))).mean k y = lam k - g := by
  have hl := (N9_5Fin.lam_pos hk).ne'
  rw [N9_5Fin.mean_adj k _ _ hy]
  unfold N9_5Fin.two
  field_simp
  ring

/-- **The comparison of the laws.** -/
theorem law_ac (hp : Fit p) (hF : Fits j z R) :
    (gffLaw dWin fun ζ => -(CircleWord.one w w p.c).harmonic p.K p.C ζ).map
        (pullAdd (hCap R) (Fc w z) fun y => aff p w s (y + z) + period (dual p.K)) ≪
      ((Word.adjacent (gap p s j / lam (dual p.K) - 2) (-2 - (gap p s j / lam (dual p.K) - 2))).field (dual p.K)).map (restrictField (hCap R)) := by
  have hk := (flow_dual hp.1.1).1
  set k := dual p.K with hkd
  set m := (CircleWord.one w w p.c).harmonic p.K p.C with hm
  set c₀ := lam k - gap p s j with hc₀
  set A' := c₀ + chi k * (3 * π / 2 + w) + 2 * π * chi k * (j - 1) with hA'
  set m' := mm k w A' with hm'
  have hR := hF.1
  have hR4 := hF.2.1
  -- the mean `m'` on the real line
  have hm0 : ∀ t : ℝ, |t| < 3/2*R → m' (Fc w z t) - chi k * ang w z t = c₀ := fun t ht => by
    have h1 := hF.mem ht
    rw [hm', mm_eq]
    unfold Fc ang
    rw [← Complex.ofReal_add, crc_cis, arg_turn h1, show ((w : ℂ) + fullTurn * ((t + z : ℝ) : ℂ)).re = w + fullTurn * (t + z) by simp, hA']
    unfold fullTurn
    push_cast
    ring
  have hE : ∀ y : ℂ, aff p w s (y + z) + period k + chi k * ang w z y = chi k * (s.θ + π) + period k -
      p.circular.strength p.K * (w + fullTurn * (y.re + z)) - p.b * (fullTurn * y.im) := fun y => by
    unfold aff ang; simp; ring
  set A := chi k * (s.θ + π) + period k - p.circular.strength p.K * (w + fullTurn * z) - (p.C - (w + p.c * w / 2) / √p.K) - A' with hA
  set E := (2 + p.c) / √p.K - 2 * chi k with hEd
  have hsum : ∀ y : ℂ, A + -p.circular.strength p.K * (fullTurn * y.re) + -p.b * (fullTurn * y.im) + E * (1 - Fc w z y * cis (-w)).arg =
      aff p w s (y + z) + period k + chi k * ang w z y - m (Fc w z y) - m' (Fc w z y) := fun y => by
    rw [hE, hm, harm_one, hm', mm_eq, hA, hEd]; ring
  obtain ⟨G, hG, hGc, hG0, hGF⟩ := exists_smooth (w := w) hF A (-p.circular.strength p.K) (-p.b) E fun t ht => by
    have h1 := hsum t
    rw [Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_zero, add_zero] at h1
    have h2 := aff_hgt hp w s (hF.mem ht)
    rw [hgt_gap hp, Complex.ofReal_add] at h2
    have h3 := hm0 t ht
    rw [h1]
    unfold Fc at h3 ⊢
    unfold period
    push_cast at h2
    linarith
  have hmc : ContinuousOn m (points dWin) := harm_cont _ _ _
  have hmc' : ContinuousOn m' (points dWin) := harm_cont _ _ _
  have hGG : ContinuousOn (fun ζ => m ζ + (m' ζ + G ζ)) (points dWin) := hmc.add (hmc'.add hG.continuous.continuousOn)
  -- the change of the mean
  have h1 : (gffLaw dWin fun ζ => -m ζ).map (fun T => T + regular dWin fun ζ => m ζ + (m' ζ + G ζ)) ≪ gffLaw dWin m' := by
    rw [law_add (a := fun ζ => -m ζ) hmc.neg hGG, show (fun ζ => -m ζ + (m ζ + (m' ζ + G ζ))) = m' + G from funext fun ζ => by simp]
    exact N72_0Fin.Loj.ac_shiftD (hmc'.locallyIntegrableOn dWin.isOpen.measurableSet) hG hGc hG0
  have hs : points (hCap R) = halfDisk R := N27_1Q3.points_hCap R
  obtain ⟨-, d1, d2, d3, -⟩ := Fc_bank (w := w) (z := z) hR (by linarith)
  rw [← hs] at d1 d2 d3
  have hac : ContinuousOn (fun y : ℂ => aff p w s (y + z) + period k) (points (hCap R)) :=
    (((aff_cont p w s).comp (continuous_id.add continuous_const)).add continuous_const).continuousOn
  have h2 : pullAdd (hCap R) (Fc w z) (fun y => aff p w s (y + z) + period k) =
      coordField (hCap R) (Fc w z) (ang w z) (chi k) ∘ fun T : DiskField => T + regular dWin fun ζ => m ζ + (m' ζ + G ζ) := by
    funext T
    have := pa_mean d1 d2 d3 hac hGG (-T)
    rw [neg_neg, neg_sub, sub_neg_eq_add, add_comm] at this
    rw [← this]
    refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun y hy => ?_) _
    rw [hs] at hy
    show aff p w s (y + z) + period k - (m (Fc w z y) + (m' (Fc w z y) + G (Fc w z y))) = -chi k * ang w z y
    rw [hGF y hy.1 (mem_ball_zero_iff.1 hy.2), hsum]; ring
  have hcm : Measurable (coordField (hCap R) (Fc w z) (ang w z) (chi k) : DiskField → Fld (hCap R)) :=
    N27_1Fin.coord_meas _ d1 d2 d3 (ang_cont w z).continuousOn
  rw [h2, ← Measure.map_map hcm (N25_2.measurable_add_fld _)]
  refine (h1.map hcm).trans ?_
  -- 4.1
  refine ((N4_1Final.n4_1 k hk).2 (N27_1Q3.corr (3/2*R) R (Fc w z) (ang w z)) dWin _ m'
    (N27_1Q3.corr_fits N21_1Pair.diskWin_admissible hR (by linarith) (Fc_bank (by linarith) (by linarith)) (Fc_lift w z _))
    (N3_2.ordered_adj _ _) (by rw [N46_1Noise.dpts]; exact N21_1.harmonic_harmonic _ _ _) fun x hx => ⟨R/4, by linarith, fun t ht => ?_⟩).1
  have h3 := abs_le.1 (N27_1Q3.contacts_iff.1 hx)
  have h4 : |t| < 3/2*R := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h5 : ContinuousAt (fun y : ℂ => m' (Fc w z y) - chi k * ang w z y - c₀) (t : ℂ) := by
    have e : (fun y : ℂ => m' (Fc w z y) - chi k * ang w z y - c₀) = fun y => A' + 2 * chi k * (1 - Fc w z y * cis (-w)).arg - chi k * ang w z y - c₀ :=
      funext fun y => by rw [hm', mm_eq]
    rw [e]
    have h6 : ContinuousAt (fun y : ℂ => (1 - Fc w z y * cis (-w)).arg) (t : ℂ) :=
      ContinuousAt.comp (f := fun y : ℂ => 1 - Fc w z y * cis (-w)) (Complex.continuousAt_arg (hF.slit (by simp) (by rwa [Complex.norm_real])))
        (continuous_const.sub ((Fc_diff w z).continuous.mul continuous_const)).continuousAt
    exact ((continuousAt_const.add (continuousAt_const.mul h6)).sub (continuousAt_const.mul (ang_cont w z).continuousAt)).sub continuousAt_const
  have h7 := h5.tendsto
  rw [hm0 t h4, sub_self] at h7
  refine (h7.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  show _ = m' (Fc w z y) - chi k * ang w z y - (Word.adjacent _ _).mean k y
  rw [flat_mean hk hy]

/-- The radius of a probe. -/
theorem rad_fits (hz : z ∈ Ioo ((j:ℝ) - 1) j) : Fits j z (rad z) := by
  have h1 : Int.floor z = (j:ℤ) - 1 := Int.floor_eq_iff.2 ⟨by push_cast; exact hz.1.le, by push_cast; linarith [hz.2]⟩
  have h2 : Int.fract z = z - (j - 1) := by unfold Int.fract; rw [h1]; push_cast; ring
  have a1 := min_le_left (Int.fract z) (1 - Int.fract z)
  have a2 := min_le_right (Int.fract z) (1 - Int.fract z)
  have a3 : 0 < min (Int.fract z) (1 - Int.fract z) := lt_min (by rw [h2]; linarith [hz.1]) (by rw [h2]; linarith [hz.2])
  unfold Fits rad
  rw [h2] at *
  push_cast
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The field of a probe as one pull-back. -/
theorem fld_eq (hR : 0 < R) (hR4 : R ≤ 1/4) (g : DiskField) (c : ℝ) :
    coordField (hCap R) (fun y => y + (z : ℂ)) (fun _ => 0) (chi (dual p.K)) (shift (dfl p w g s (hb z R)) c) =
      pullAdd (hCap R) (Fc w z) (fun y => aff p w s (y + z) + c) (-g) := by
  have a1 : InjOn (crc w) (points (hb z R)) := (crc_inj_ball w z).mono fun y hy => by
    rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hy).2.trans_le (by linarith)
  have a2 : MapsTo (crc w) (points (hb z R)) (points dWin) := fun y hy => by rw [N46_1Noise.dpts]; exact crc_H (mem_hb.1 hy).1
  have hac := (aff_cont p w s).continuousOn (s := points (hb z R))
  have h1 : shift (dfl p w g s (hb z R)) c = pullAdd (hb z R) (crc w) (fun y => aff p w s y + c) (-g) := by
    have := N21_2Fin.pullAdd_shift (crc_diff w).differentiableOn a1 a2 hac 0 (-c) (g' := fun y => aff p w s y + c) (fun y _ => (sub_neg_eq_add _ _).symm) (-g)
    rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at this
    exact this.symm
  rw [h1]
  unfold coordField
  have hm : MapsTo (fun y : ℂ => y + z) (points (hCap R)) (points (hb z R)) := fun y hy => by
    rw [N27_1Q3.points_hCap] at hy
    have h0 : 0 < y.im := hy.1
    exact mem_hb.2 ⟨by simpa using h0, by rw [add_sub_cancel_right]; exact mem_ball_zero_iff.1 hy.2⟩
  rw [N4_6FieldCompose.pullAdd_comp (g := fun y : ℂ => y + z) (a := fun y => aff p w s y + c) (b := fun _ => -chi (dual p.K) * 0) (crc_diff w).differentiableOn a1 a2 (hac.add continuousOn_const)
    (differentiable_id.add_const (z : ℂ)).differentiableOn (fun x _ y _ e => add_right_cancel e) hm continuousOn_const]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun y _ => by simp) _

/-- **Part 2 of `Merge`.** -/
theorem prbExStep : Mg.PrbExStep := by
  intro p hp w s j T hj hg hT z hz
  have hK := hK0 hp
  have hk := (flow_dual hp.1.1).1
  have hF := rad_fits hz
  set k := dual p.K with hkd
  set h := gap p s j / lam k - 2 with hh
  have hl : 0 < lam k := N9_5Fin.lam_pos hk
  have hχ : 0 < chi k := by
    rw [hkd, chi_neg hK]
    show 0 < -QuantumZipper.chiC p.K
    have h4 := hp.1.1
    have hs := Real.sqrt_pos.2 hK
    have h3 := Real.mul_self_sqrt hK.le
    unfold QuantumZipper.chiC
    have : 2 / √p.K < √p.K / 2 := by rw [div_lt_div_iff₀ hs two_pos]; linarith
    linarith
  have hlt : gap p s j < 2 * lam k := hg.2.trans (by rw [hkd, lam_dual' hK, ← hkd]; nlinarith [Real.pi_pos])
  have h1 : -2 < h := by have := div_pos hg.1 hl; rw [hh]; linarith
  have h2 : h < 0 := by have := (div_lt_iff₀ hl).2 hlt; rw [hh]; linarith
  have hw : (Word.adjacent h (-2-h)).ready := N37_3.adjacent_ready h1 (by linarith)
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (hCap (rad z))) := LQGMetric.standardBorelSpace_distOn _
  have hP := N4_1.isProbabilityMeasure_paired hk hw.1
  have hne : Nonempty (Curve × HField) := nonempty_of_isProbabilityMeasure (paired k (.adjacent h (-2-h)))
  have hle : hCap (rad z) ≤ hWin := N37_3.inside_le_hWin (N6_3Nest.semiCap_valid hF.1)
  have mr : Measurable (restrictField (hCap (rad z)) : HField → Fld (hCap (rad z))) := N2_3R.measurable_restrictField hle
  have g1 : ∀ᵐ v ∂paired k (.adjacent h (-2-h)), v.1 = jointGraph ((k, Word.adjacent h (-2-h)), v.2) :=
    (N47_2Fin.Wal.jointGraph_spec.2 k _ hk hw.1).2.mono fun _ h => h.symm
  have g2 : ∀ᵐ ξ ∂(paired k (.adjacent h (-2-h))).map (restrictField (hCap (rad z)) ∘ Prod.snd), ∃ v : Curve × HField,
      ((Word.adjacent h (-2-h), v) ∈ T ∧ v.1 = jointGraph ((k, Word.adjacent h (-2-h)), v.2)) ∧ restrictField (hCap (rad z)) v.2 = ξ := by
    refine N27_3Fin.ae_map_ae (mr.comp measurable_snd).aemeasurable ?_
    filter_upwards [hT.2 _ hw, g1] with v a b using ⟨v, ⟨a, b⟩, rfl⟩
  rw [← Measure.map_map mr measurable_snd, N4_1.paired_snd' hk hw.1] at g2
  have g3 := (law_ac (w := w) (s := s) hp hF).ae_le g2
  have ho : (CircleWord.one w w p.c).ordered := by
    have := (N35_2Fin.one_legal (w := w) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ (N72_3Fin.low hp)).1
    rwa [add_zero] at this
  have hsnd : (one p w).map Prod.snd = gffLaw dWin ((CircleWord.one w w p.c).harmonic p.K p.C) :=
    ((N35_2Fin.diskK_spec p.K (-p.b) p.C hK).2 _ ho).1.2
  obtain ⟨-, d1, d2, d3, -⟩ := Fc_bank (w := w) (z := z) hF.1 (by linarith [hF.2.1])
  rw [← N27_1Q3.points_hCap] at d1 d2 d3
  have mp : Measurable (pullAdd (hCap (rad z)) (Fc w z) (fun y => aff p w s (y + z) + period k) : DiskField → _) :=
    N27_1Q8.meas_pull d1 d2 d3 (((aff_cont p w s).comp (continuous_id.add continuous_const)).add continuous_const).continuousOn
  have mn : Measurable fun g : DiskField => -g := LQGMetric.measurable_distOn_iff.2 fun φ => (LQGMetric.measurable_distOn_apply φ).neg
  rw [← N34_5FinDsk.neg_law N21_1Pair.diskWin_admissible (harm_cont _ _ _), ← hsnd] at g3
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map mn.aemeasurable (ae_of_ae_map mp.aemeasurable g3)),
    one_ae_path hp (N56_1Fin.ae_W_zero hK (N72_3Fin.low hp) (x := 0) ⟨le_rfl, by positivity⟩)] with u ⟨v, ⟨a, b⟩, c⟩ hW
  refine ⟨v.1, v.2, hw, a, b, ?_⟩
  rw [hW]
  exact c.trans (fld_eq hF.1 hF.2.1 u.2 _).symm

end IGBlueprint.Lib.N72_4Fin.Pex
