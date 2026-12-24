import IGBlueprint.Lib.N11_4ShkDed
import IGBlueprint.Lib.N11_4ShgLeg
import IGBlueprint.Lib.N6_6Rec

/-! # Node 11.4, the walk stroke by stroke: the dead points of the flank

`down_order`: the second walk goes along the first one from its far end, so it meets the wall at points which come closer and closer to `0`.
`ded_fp`: a point of the flank is dead exactly when the wall of the pass is not positive there. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (wal rdg ded)
open IGBlueprint.Lib.N11_4Sdg (BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Before)
open IGBlueprint.Lib.N11_4Shk (ray_cases ray_mem ray_norm ded_two prior_ev)
open IGBlueprint.Lib.N11_4Shg (fh fh_down Par exists_par)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ}

theorem fp_inj (hx : Middle x) (b : BedOf Φ x y w φ) {r r' : ℝ} (e : fp (sd Φ) φ r = fp (sd Φ) φ r') : r = r' :=
  mul_left_cancel₀ (N7_3Fin.sign_ne (sd Φ)) (N7_3Fin.realPt_inj ((lane_of hx b).inj (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) e))

/-- **The second walk meets the wall in decreasing order.** -/
theorem down_order (hi : Φ.i = false) (hy : Before Φ y) (hx : Middle x) (b : BedOf Φ x y w φ) {r r' ρ ρ' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h0 : 0 < ρ) (h0' : 0 < ρ') (e : fp (sd Φ) φ r = realPt (Φ.s.sign * ρ)) (e' : fp (sd Φ) φ r' = realPt (Φ.s.sign * ρ')) (h : ρ' < ρ) : r < r' := by
  obtain ⟨g, P⟩ := exists_par hy hx b
  obtain ⟨hs, hc, -⟩ := hy hi
  have g1 := P.at_ r hr
  have g2 := P.at_ r' hr'
  rw [fh_down hi, e] at g1
  rw [fh_down hi, e'] at g2
  have hab : ∀ {t : ℝ}, 0 < t → |Φ.s.sign * t| = t := fun ht => by rw [N10_7Fin.abs_sgn, abs_of_pos ht]
  have := N4_5D.times_lt hs hc.1 hc.2.1 (N6_6Rec.rec_of_simple hs hc.1 hc.2.1 hc.2.2)
    (N11_4Rdn.flip_mem ⟨g2.1.1, g2.1.2.le⟩) (N11_4Rdn.flip_mem ⟨g1.1.1, g1.1.2.le⟩) g2.2 g1.2 (by rw [hab h0, hab h0']; exact h)
    (by
      have : Φ.s.sign * ρ' * (Φ.s.sign * ρ) = (Φ.s.sign * Φ.s.sign) * (ρ' * ρ) := by ring
      rw [this, N7_3Fin.sign_sq, one_mul]; positivity)
  exact (P.mono.lt_iff_lt hr hr').1 (by linarith)

/-- The flank returns near a point only from close by. -/
theorem fp_near (hx : Middle x) (b : BedOf Φ x y w φ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q in 𝓝 (fp (sd Φ) φ r), ∀ r', fp (sd Φ) φ r' = q → |r' - r| < ε := by
  have L := lane_of hx b
  have hO : IsOpen (pt '' {z : ℂ | |z.re - (sd Φ).sign * r| < ε}) := by
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt ?_ continuous_const)
    exact (Complex.continuous_re.sub continuous_const).abs
  have hc : IsClosed (φ '' (closure half ∩ (pt '' {z : ℂ | |z.re - (sd Φ).sign * r| < ε})ᶜ)) :=
    ((isClosed_closure.inter hO.isClosed_compl).isCompact.image_of_continuousOn (L.chart.2.mono inter_subset_left)).isClosed
  have hn : fp (sd Φ) φ r ∉ φ '' (closure half ∩ (pt '' {z : ℂ | |z.re - (sd Φ).sign * r| < ε})ᶜ) := by
    rintro ⟨p, ⟨hp, hp'⟩, e⟩
    have := L.inj hp (N7_3Fin.realPt_mem _) e
    refine hp' (this ▸ ⟨(((sd Φ).sign * r : ℝ) : ℂ), ?_, rfl⟩)
    show |(((sd Φ).sign * r : ℝ) : ℂ).re - (sd Φ).sign * r| < ε
    rw [Complex.ofReal_re, sub_self, abs_zero]; exact hε
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with q hq r' e
  by_contra hlt
  refine hq ⟨realPt ((sd Φ).sign * r'), ⟨N7_3Fin.realPt_mem _, ?_⟩, e⟩
  rintro ⟨z, hz, ez⟩
  have ez : z = (((sd Φ).sign * r' : ℝ) : ℂ) := OnePoint.coe_injective ez
  have hz : |z.re - (sd Φ).sign * r| < ε := hz
  rw [ez, Complex.ofReal_re, ← mul_sub, N10_7Fin.abs_sgn] at hz
  exact hlt hz

theorem ray_cont (s : Side) : Continuous fun t : ℝ => realPt (s.sign * t) :=
  OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

/-- **The dead points of the flank are those at which the wall of the pass is not positive.** -/
theorem ded_fp (hp : Φ.p.valid) (hy : Before Φ y) (hx : Middle x) (b : Bd Φ w φ n B x y) {r : ℝ} (hr : 0 < r) : fp (sd Φ) φ r ∈ ded Φ y ↔ w.val r ≤ 0 := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · have h1 := N11_4Sha.read_up hi hp hx b.bed hr
    have h2 : fp (sd Φ) φ r ∈ ded Φ y ↔ rdg Φ (fp (sd Φ) φ r) ≤ -2 := by simp only [ded, hi, ite_true, mem_ofPred_eq]
    rw [h2, h1]; constructor <;> intro h <;> linarith
  have cf := N11_4Sha.fp_cont hx b.bed
  have gt : ∀ᶠ r' in 𝓝[>] r, 0 < r' ∧ r < r' ∧ w.val r = rdg Φ (fp (sd Φ) φ r') + 2 := by
    filter_upwards [self_mem_nhdsWithin, N11_4Sha.right_ev w r, (N11_4Sha.off_pos w r).filter_mono (nhdsWithin_mono r fun q hq => ne_of_gt hq)] with r' h1 h2 h3
    exact ⟨hr.trans h1, h1, by rw [← h2]; exact b.read r' (hr.trans h1) h3⟩
  have rd : ∀ {ρ : ℝ}, 0 < ρ → rdg Φ (realPt (Φ.s.sign * ρ)) + 2 = max 0 (-Φ.u.val ρ) := fun {ρ} h => by
    simp only [rdg, hi, Bool.false_eq_true, ite_false, ray_mem h, ite_true, ray_norm h]; ring
  have off : ∀ {q : Sph}, q ∉ closure Φ.s.physicalRay → rdg Φ q + 2 = 0 := fun {q} h => by
    simp only [rdg, hi, Bool.false_eq_true, ite_false, h]; ring
  by_cases hq : fp (sd Φ) φ r ∈ closure Φ.s.physicalRay
  swap
  · refine iff_of_true ?_ ?_
    · simp only [ded, hi, Bool.false_eq_true, ite_false, mem_ofPred_eq]
      exact fun h => absurd h hq
    · obtain ⟨r', ⟨-, -, h1⟩, h2⟩ := (gt.and ((cf.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hq)).filter_mono nhdsWithin_le_nhds)).exists
      rw [h1, off h2]
  obtain ⟨e0, e1⟩ := N11_4Sha.fp_ends hx b.bed hr
  obtain ⟨ρ, hρ, e⟩ := ((ray_cases hq).resolve_left e0).resolve_left e1
  rw [e, ded_two hi hρ]
  constructor
  · intro h
    by_contra hw
    have hw : 0 < w.val r := not_le.1 hw
    -- just after `r` the flank is on the wall, closer to `0`, where the value is negative
    have key : ∀ᶠ r' in 𝓝[>] r, ∃ t, 0 < t ∧ t < ρ ∧ fp (sd Φ) φ r' = realPt (Φ.s.sign * t) ∧ Φ.u.val t < 0 := by
      filter_upwards [gt] with r' h1
      obtain ⟨h1, h2, h3⟩ := h1
      have h4 : fp (sd Φ) φ r' ∈ closure Φ.s.physicalRay := by
        by_contra h4; rw [off h4] at h3; linarith
      obtain ⟨g0, g1⟩ := N11_4Sha.fp_ends hx b.bed h1
      obtain ⟨t, ht, et⟩ := ((ray_cases h4).resolve_left g0).resolve_left g1
      refine ⟨t, ht, ?_, et, ?_⟩
      · by_contra h5
        rcases (not_lt.1 h5).eq_or_lt with h6 | h6
        · exact h2.ne (fp_inj hx b.bed (by rw [e, et, h6]))
        · exact lt_asymm h2 (down_order hi hy hx b.bed h1.le hr.le ht hρ et e h6)
      · rw [et, rd ht] at h3
        by_contra h5
        rw [max_eq_left (by linarith)] at h3; linarith
    have tn : Tendsto (fun r' => ‖value (fp (sd Φ) φ r')‖) (𝓝[>] r) (𝓝 ρ) := by
      have h1 : ContinuousAt (fun r' => ‖value (fp (sd Φ) φ r')‖) r := by
        have h2 : ContinuousAt (value ∘ fun r' => fp (sd Φ) φ r') r := (N4_5.continuousAt_value e1).comp cf.continuousAt
        exact h2.norm
      have h3 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi r))
      rwa [e, ray_norm hρ] at h3
    have tl : Tendsto (fun r' => ‖value (fp (sd Φ) φ r')‖) (𝓝[>] r) (𝓝[<] ρ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tn, ?_⟩
      filter_upwards [key] with r' h4
      obtain ⟨t, h1, h2, h3, -⟩ := h4
      show ‖value (fp (sd Φ) φ r')‖ < ρ
      rw [h3, ray_norm h1]; exact h2
    have ev : ∀ᶠ r' in 𝓝[>] r, ∃ t, 0 < t ∧ ‖value (fp (sd Φ) φ r')‖ = t ∧ realPt (Φ.s.sign * t) ∈ wal Φ y ∧ Φ.u.val t < 0 := by
      filter_upwards [key, gt] with r' h4 h5
      obtain ⟨t, h1, h2, h3, h4⟩ := h4
      exact ⟨t, h1, by rw [h3, ray_norm h1], h3 ▸ wal_mem hx b.bed h5.1.le, h4⟩
    rcases h with h | h
    · obtain ⟨r', ⟨t, -, h2, -, h3⟩, h4⟩ := (ev.and (tl.eventually (prior_ev Φ.u ρ))).exists
      rw [h2] at h4; linarith
    · obtain ⟨r', ⟨t, -, h2, h3, -⟩, h4⟩ := (ev.and (tl.eventually h)).exists
      rw [h2] at h4; exact h4 h3
  · intro hw
    by_contra hn
    rw [not_or, not_le] at hn
    obtain ⟨h1, h2⟩ := hn
    have h2 : ∃ᶠ t in 𝓝[<] ρ, realPt (Φ.s.sign * t) ∈ wal Φ y := (not_eventually.1 h2).mono fun t h => not_not.1 h
    obtain ⟨c, hc, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 gt
    have hc : r < c := hc
    have h4 := fp_near hx b.bed r (sub_pos.2 hc)
    rw [e] at h4
    replace h4 := (ray_cont Φ.s).continuousAt.eventually h4
    obtain ⟨t, h5, h6, h7, h8, h9⟩ := (h2.and_eventually ((h4.filter_mono nhdsWithin_le_nhds).and
      ((prior_ev Φ.u ρ).and (((lt_mem_nhds hρ).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)))).exists
    have h9 : t < ρ := h9
    -- the point of the wall is a point of the flank
    obtain ⟨g, P⟩ := exists_par hy hx b.bed
    have hm : realPt (Φ.s.sign * t) ∈ fh Φ y '' Ico 0 1 := by
      have f := N11_4Shg.flk hy
      rw [← f.img] at h5
      obtain ⟨u, hu, eu⟩ := h5
      refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun h => ?_⟩, eu⟩
      rw [fh_down hi, h] at eu
      simp only [sub_self] at eu
      rw [show y.run 0 = pt 0 from (hy hi).2.1.1] at eu
      have eu : pt 0 = realPt (Φ.s.sign * t) := eu
      rw [← N7_3Fin.realPt_zero] at eu
      exact h8.ne' ((mul_eq_zero.1 (N7_3Fin.realPt_inj eu).symm).resolve_left (N7_3Fin.sign_ne _))
    obtain ⟨u, hu, eu⟩ := hm
    obtain ⟨r', hr', er⟩ := P.onto u hu
    have e2 : fp (sd Φ) φ r' = realPt (Φ.s.sign * t) := by rw [← (P.at_ r' hr').2, er, eu]
    have h10 := down_order hi hy hx b.bed hr.le hr' hρ h8 e e2 h9
    have h11 := h6 r' e2
    rw [abs_of_pos (by linarith)] at h11
    have h12 := h3 ⟨h10, by linarith⟩
    rw [h12.2.2, e2, rd h8, h7, max_eq_right (by linarith)] at hw
    linarith

end IGBlueprint.Lib.N11_4Shj
