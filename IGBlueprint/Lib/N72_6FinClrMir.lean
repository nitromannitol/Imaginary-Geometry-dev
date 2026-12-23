import IGBlueprint.Lib.N72_6FinClrDefs
import IGBlueprint.Lib.N72_6FinCarFld
import IGBlueprint.Lib.N72_4FinMir
import IGBlueprint.Lib.N63_6FinTpj
import IGBlueprint.Lib.N43_5FinMovC
import IGBlueprint.Lib.N57_2FinTrn
import IGBlueprint.Lib.N43_3FinMirRay
import IGBlueprint.Lib.N44_2FinVlr
import IGBlueprint.Lib.N72_4FinHgt
import IGBlueprint.Lib.N51_2FinChr

/-!
# Node 72.6, `MirRead`: the outward field of a cell under the reflection

`dm`: the reflected cell. `outC_mir`: its outward field is the reflected field. Not random. The constant of `Reflects` is the one which the angles leave over:
`3*period (dual K)/2 = -3π*chi K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Mir

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_6Fin.Fib
open IGBlueprint.Lib.N72_3Fin (flipB)
open IGBlueprint.Lib.N72_5Fin (Reflects)
open IGBlueprint.Lib.N43_3Fin (flip flip_apply mir mir_apply sigma sigma_apply sigma_H mp_sigma emb_sigma int_mir)
open IGBlueprint.Lib.N72_4Fin (mf mf_apply mf_unique ct ct_apply)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell}

/-- The reflected cell. -/
def dm (d : RoundCell) : RoundCell := ⟨mirror ∘ d.f ∘ mirror, fun z w => -d.turn (-star z) (-star w), d.b⟩

theorem star2 (z : ℂ) : -star (-star z) = z := by simp

theorem lc_dm (d : RoundCell) (z : ℂ) : localCoord (dm d).f z = -star (localCoord d.f (-star z)) := N43_3Fin.Mir.lc_mir _ _

theorem turn_star (w : ℂ) : coverTurn (-star w) = star (coverTurn w) := by
  unfold coverTurn
  rw [star_div₀, star_neg, show star Complex.I = -Complex.I from Complex.conj_I, div_neg]
  exact (neg_div _ _).symm

theorem ech_dm (d : RoundCell) (z : ℂ) : ech (dm d) z = star (ech d (-star z)) := by
  unfold ech
  rw [lc_dm, turn_star]; exact (Complex.exp_conj _)

/-- The argument of the reflected cell. -/
theorem arg_dm (hd : DifferentiableOn ℂ (localCoord d.f) H) (hi : InjOn (localCoord d.f) H) (hL : PairLift H (localCoord d.f) d.turn) {z : ℂ} (hz : z ∈ H) :
    (dm d).arg z = -d.arg (-star z) := by
  have h1 := (N57_2Fin.turn_arg hd hi hL).2 _ (sigma_H hz)
  have h2 : Tendsto (fun w : ℂ => -star w) (𝓝[≠] z) (𝓝[≠] (-star z)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_star.neg).tendsto z).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw e
      exact hw (star_injective (neg_injective e))⟩
  exact (h1.comp h2).neg.limUnder_eq

theorem strength_eq (p : ConeProfile) (hc : (N72_3Fin.reflected p).c = p.c) :
    (N72_3Fin.reflected p).circular.strength (N72_3Fin.reflected p).K = p.circular.strength p.K := by
  unfold CircleWord.strength
  rw [N72_4Fin.circular_total, N72_4Fin.circular_total, hc]; rfl

/-- **The added function of the reflected cell.** -/
theorem corr_dm (hK : 0 < p.K) (h : shape p x Z) (hC : C ∈ Z.disks) (hd : Fg Z C d) {z : ℂ} (hz : z ∈ H) :
    corr (N72_3Fin.reflected p) (dm d) (-star z) = 3 * period (dual p.K) / 2 - corr p d z := by
  have hc := cell_cht h hC hd.fits
  have hi : InjOn (localCoord d.f) H := fun y hy z hz e => hc.inj hy hz (congrArg _ e)
  have a1 := arg_dm hc.diff hi (N27_3Fin.pairLift_mono hd.ground.1 subset_closure) (sigma_H hz)
  rw [star2] at a1
  have a2 := lc_dm d (-star z)
  rw [star2] at a2
  have a3 : -(-star z)⁻¹ = -star (-z⁻¹) := by rw [inv_neg, star_neg, star_inv₀]
  have hz' : -z⁻¹ ∈ H := N43_5Fin.ivt_mem hz
  have hs : chi (dual p.K) = -chi p.K := N72_4Fin.chi_neg hK
  unfold corr
  simp only
  rw [a1, a2, turn_star, a3, N43_3Fin.arg_sigma hz, N43_3Fin.arg_sigma hz', N43_3Fin.arg_sigma (hc.maps hz), strength_eq p rfl,
    show (N72_3Fin.reflected p).K = p.K from rfl, show (N72_3Fin.reflected p).b = -p.b from rfl, Complex.star_def, Complex.conj_im, Complex.conj_re]
  unfold period
  rw [hs]; ring

/-- **The outward field of the cell is the reflected field of the reflected cell.** -/
theorem outC_mir (hK : 0 < p.K) {g : DiskField} (hg : Reflects p x g) (h : shape p x Z) (hC : C ∈ Z.disks) (hd : Fg Z C d)
    (h' : shape (N72_3Fin.reflected p) (N72_3Fin.reverseDriver p x.1, g) (flipB Z)) (hC' : C.image mirror ∈ (flipB Z).disks) (hd' : Fg (flipB Z) (C.image mirror) (dm d)) :
    outC p d x = flip (outC (N72_3Fin.reflected p) (dm d) (N72_3Fin.reverseDriver p x.1, g)) := by
  refine ContinuousLinearMap.ext fun φ => Eq.trans ?_ (flip_apply _ _).symm
  rw [Car.outC_ech h hC hd.fits hd.ground.2.1, Car.outC_ech h' hC' hd'.fits hd'.ground.2.1]
  obtain ⟨P, p1, p2, -, p4⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := hWin) (ech_diff h hC hd.fits) (ech_inj h hC hd.fits)
    (fun z hz => by rw [N46_3Fin.dpts]; exact ech_D h hC hd.fits hz) (corr_cont h hC hd.fits hd.ground.2.1)
  obtain ⟨Q, q1, q2, q3, q4⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := hWin) (ech_diff h' hC' hd'.fits) (ech_inj h' hC' hd'.fits)
    (fun z hz => by rw [N46_3Fin.dpts]; exact ech_D h' hC' hd'.fits hz) (corr_cont h' hC' hd'.fits hd'.ground.2.1)
  refine (p2 _ φ).trans (Eq.trans ?_ (congrArg Neg.neg (q2 _ (mir φ))).symm)
  have hv : ∀ z ∈ H, ‖deriv (ech (dm d)) (-star z)‖ = ‖deriv (ech d) z‖ := fun z hz => by
    have e1 : ech (dm d) = fun z => -(-star (ech d (-star z))) := funext fun z => by rw [ech_dm, neg_neg]
    rw [e1, deriv.fun_neg, N43_5Fin.deriv_mirror, norm_neg, norm_star, star2]
  have e0 : ∀ z, ech (dm d) (-star z) = star (ech d z) := fun z => by rw [ech_dm, star2]
  have hQ : ct (Q (mir φ)) = P φ := DFunLike.ext _ _ fun w => by
    rw [ct_apply]
    by_cases hw : w ∈ ech d '' H
    · obtain ⟨z, hz, rfl⟩ := hw
      have k1 := q4 (mir φ) (-star z) (sigma_H hz)
      have k2 := p4 φ z hz
      rw [hv z hz, e0, mir_apply, star2, ← k2] at k1
      have k3 : deriv (ech d) z ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn N1_1.isOpen_H (ech_diff h hC hd.fits) (ech_inj h hC hd.fits) hz
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 k3)) k1
    · refine (image_eq_zero_of_notMem_tsupport fun k => hw ?_).trans (image_eq_zero_of_notMem_tsupport fun k => hw (p1 φ k)).symm
      obtain ⟨z, hz, e⟩ := q1 _ k
      refine ⟨-star z, sigma_H hz, star_injective ?_⟩
      rw [← ech_dm, e]; rfl
  have hi : ∫ z, Q (mir φ) z = ∫ z, φ z := by
    have k1 := q3 (fun _ => 1) (mir φ)
    have k2 := int_mir (fun _ => 1) φ
    simp only [one_mul] at k1 k2
    rw [k1, k2]
  have hc : ∫ z, corr (N72_3Fin.reflected p) (dm d) z * mir φ z = 3 * period (dual p.K) / 2 * (∫ z, φ z) - ∫ z, corr p d z * φ z := by
    have hz0 : ∀ {z}, z ∉ H → φ z = 0 := fun hz => image_eq_zero_of_notMem_tsupport fun k => hz (φ.tsupport_subset k)
    have k0 : Integrable fun z => corr p d z * φ z := by
      refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · exact ((corr_cont h hC hd.fits hd.ground.2.1).continuousAt (N1_1.isOpen_H.mem_nhds (φ.tsupport_subset hz))).mul φ.continuous.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    rw [int_mir, ← integral_const_mul, ← integral_sub ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _) k0]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    by_cases hz : z ∈ H
    · rw [corr_dm hK h hC hd hz]; ring
    · rw [hz0 hz]; ring
  have hG : g (Q (mir φ)) = -x.2 (P φ) + 3 * period (dual p.K) / 2 * ∫ z, φ z := by
    rw [mf_unique hg]; refine (mf_apply _ _ _).trans ?_; rw [hQ, hi]
  rw [hc]
  show -x.2 (P φ) + _ = -(-g (Q (mir φ)) + _)
  rw [hG]; ring

/-- The secants of the reflected bank. -/
theorem sec_dm {W : Curve} (hW : W.trace ⊆ closure half) (h0 : W.run 0 = pt 0) {a : ℝ → ℝ → ℝ} (ha : startingSecants W a) :
    startingSecants (W.map mirror) fun s t => π - a s t := by
  have hr : ∀ t, value ((W.map mirror).run t) = -star (value (W.run t)) := fun t => by
    rw [show (W.map mirror).run t = mirror (W.run t) from by rw [N1_1.map_eq_cmap N1_1.iso_mirror]; exact N1_3.run_cmap N1_1.iso_mirror W t]
    exact N43_3Fin.Mir.value_mirror _
  refine ⟨⟨continuousOn_const.sub ha.1.1, fun q hq => ?_⟩, fun t ht => ?_⟩
  · have h1 := N27_3Fin.argOf_neg (N27_3Fin.argOf_star (ha.1.2 q hq))
    show ArgOf (π - a q.1 q.2) (value ((W.map mirror).run q.2) - value ((W.map mirror).run q.1))
    rw [hr, hr]
    convert h1 using 1
    · ring
    · simp only [Function.comp_apply, star_sub]; ring
  · show π - a 0 t = (value ((W.map mirror).run t)).arg
    rw [hr, ha.2 t ht]
    have h1 : 0 ≤ (value (W.run t)).im := by
      by_cases hp : W.run t = pole
      · rw [hp]; show 0 ≤ (0 : ℂ).im; simp
      · exact N59_2Fin.closure_half_im (z := value (W.run t)) (by rw [N59_2Fin.pt_value hp]; exact hW ⟨_, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
    have h2 : value (W.run t) ≠ 0 := fun e => by
      have h3 := (ha.1.2 (0, t) ⟨⟨le_rfl, one_pos⟩, ⟨ht.1.le, ht.2⟩, ht.1⟩).1
      apply h3
      show value (W.run t) - value (W.run 0) = 0
      rw [e, h0]; exact sub_self _
    rcases h1.lt_or_eq with h3 | h3
    · exact (N43_3Fin.arg_sigma h3).symm
    · have e1 : value (W.run t) = (((value (W.run t)).re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h3])
      have h4 : (value (W.run t)).re ≠ 0 := fun e => h2 (by rw [e1, e]; simp)
      rw [e1, show -star (((value (W.run t)).re : ℝ) : ℂ) = ((-(value (W.run t)).re : ℝ) : ℂ) by simp]
      rcases lt_or_gt_of_ne h4 with h5 | h5
      · rw [Complex.arg_ofReal_of_neg h5, Complex.arg_ofReal_of_nonneg (by linarith)]; ring
      · rw [Complex.arg_ofReal_of_nonneg h5.le, Complex.arg_ofReal_of_neg (by linarith)]; ring

theorem star_cl {z : ℂ} (hz : z ∈ closure H) : -star z ∈ closure H :=
  map_mem_closure (f := fun z : ℂ => -star z) continuous_star.neg hz fun _ h => sigma_H h

theorem ray_neg {s : Side} {y : ℝ} (hy : y ∈ s.ray) : -y ∈ s.opp.ray := by
  have h : 0 < s.sign * y := hy
  show 0 < s.opp.sign * -y
  rw [N6_6.opp_sign]; linarith

theorem mir_real (y : ℝ) : mirror (realPt y) = realPt (-y) := N19_1Rep.mirror_pt y

theorem run_mir (W : Curve) (t : ℝ) : (W.map mirror).run t = mirror (W.run t) := by
  rw [N1_1.map_eq_cmap N1_1.iso_mirror]; exact N1_3.run_cmap N1_1.iso_mirror W t

theorem run_dm {W : Curve} {t y : ℝ} (h : (W.map mirror).run t = (dm d).f (realPt y)) : W.run t = d.f (realPt (-y)) := by
  rw [run_mir] at h
  have h1 := N72_3Fin.M_inj h
  exact h1.trans (congrArg d.f (mir_real y))

/-- The conjugation keeps the unit circle. -/
theorem cj_front {q : Sph} : N72_3Fin.cj q ∈ frontier disc ↔ q ∈ frontier disc := by
  have h1 : N72_3Fin.cj '' frontier disc = frontier disc := by rw [N72_3Fin.cj.image_frontier, N72_3Fin.disc_cj]
  constructor
  · intro h
    rw [← h1] at h
    obtain ⟨w, hw, e⟩ := h
    rwa [← N72_3Fin.cj.injective e]
  · intro h
    rw [← h1]; exact ⟨q, h, rfl⟩

/-- **The reflected cell fits.** -/
theorem fg_dm (h : shape p x Z) (hC : C ∈ Z.disks) (hd : Fg Z C d) : C.image mirror ∈ (flipB Z).disks ∧ Fg (flipB Z) (C.image mirror) (dm d) := by
  have hord := h.2.2.1.1
  have hoff : ∀ C ∈ Z.disks, pole ∉ C.U := fun C hC hp => N17_2Comp.pole_not_mem_half (h.2.2.1.2.2.2 C hC hp)
  have hdk := (N72_3Fin.flip_ordered hord hoff).2.2.1
  have hin : C.image mirror ∈ (flipB Z).disks := by rw [hdk]; exact ⟨C, hC, rfl⟩
  have hfit := hC
  obtain ⟨n1, n2, n3, -⟩ := hfit
  have hcl : ∀ s, (Z s).trace ⊆ closure half := fun s => by
    refine Subset.trans ?_ h.2.2.1.2.2.1
    refine Subset.trans ?_ subset_union_right
    cases s
    · exact subset_union_left
    · exact subset_union_right
  have h0 : ∀ s, (Z s).run 0 = pt 0 := fun s => ((hord.1 s).2.1).trans h.2.1
  have hc := cell_cht h hC hd.fits
  have hi : InjOn (localCoord d.f) H := fun y hy z hz e => hc.inj hy hz (congrArg _ e)
  have hne : ∀ {z w : ℂ}, z ≠ w → -star z ≠ -star w := fun k e => k (star_injective (neg_injective e))
  refine ⟨hin, ⟨N72_3Fin.strip_M (hoff C hC) hd.fits.1, fun s => ?_⟩, ⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩, ?_, fun s => ?_⟩
  · obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (c := Z s.opp) (Φ := mirror) N3_2.continuous_mirror.continuousOn N72_3Fin.M_inj.injOn
    have k1 : ((flipB Z).across (C.image mirror) s).openTrace = mirror '' (Z.across C s.opp).openTrace := (hσ.between_trace (n3 s.opp)).2
    rw [k1, ← hd.fits.2 s.opp]
    show (mirror ∘ d.f ∘ mirror) '' s.physicalRay = mirror '' (d.f '' s.opp.physicalRay)
    rw [image_comp, image_comp, N72_3Fin.ray_M]
  · exact (hd.ground.1.1.comp (f := fun q : ℂ × ℂ => (-star q.1, -star q.2)) (by fun_prop) fun q hq =>
      ⟨star_cl hq.1, star_cl hq.2.1, hne hq.2.2⟩).neg
  · have k1 := N27_3Fin.argOf_star (hd.ground.1.2 _ (star_cl hz) _ (star_cl hw) (hne hzw)).1
    show ArgOf (-d.turn (-star z) (-star w)) _
    convert k1 using 1
    rw [lc_dm, lc_dm, star_div₀, star_sub, star_sub, star_neg, star_neg, star_star, star_star, show -w - -z = -(w - z) by ring, div_neg, ← neg_div]
    congr 1; ring
  · show -d.turn (-star z) (-star w) = -d.turn (-star w) (-star z)
    rw [(hd.ground.1.2 _ (star_cl hz) _ (star_cl hw) (hne hzw)).2]
  · have k1 := N44_2Fin.lift_mir hd.ground.2.1
    have k2 : ∀ z ∈ H, (dm d).arg z = -d.arg (-star z) := fun z hz => arg_dm hc.diff hi (N27_3Fin.pairLift_mono hd.ground.1 subset_closure) hz
    rw [show localCoord (dm d).f = fun w => -star (localCoord d.f (-star w)) from funext (lc_dm d)]
    exact ⟨k1.1.congr k2, fun z hz => by rw [k2 z hz]; exact k1.2 z hz⟩
  · obtain ⟨a, ha, k⟩ := hd.ground.2.2 s.opp
    refine ⟨_, sec_dm (hcl s.opp) (h0 s.opp) ha, fun t ht v hv y hy w hw e1 e2 => ?_⟩
    have k1 := k t ht v hv (-y) (ray_neg hy) (-w) (ray_neg hw) (run_dm e1) (run_dm e2)
    have k2 : ∀ y : ℝ, -star (y : ℂ) = ((-y : ℝ) : ℂ) := fun y => by simp
    show π - a t v = -d.turn (-star (y : ℂ)) (-star (w : ℂ)) + s.select π 0
    rw [k1, k2, k2]
    cases s <;> simp [Side.opp, Side.select]
    ring

/-- **The reflection keeps the values which the banks give.** -/
theorem mirRead : MirRead := fun p hp x g hg Z h h' s t hr C hC d hd y hy e => by
  have hK : 0 < p.K := by linarith [hp.1.1]
  obtain ⟨hC', hd'⟩ := fg_dm h hC hd
  have e' : (flipB Z s.opp).run t = (dm d).f (realPt (-y)) := by
    show ((Z s.opp.opp).map mirror).run t = mirror (d.f (mirror (realPt (-y))))
    rw [show s.opp.opp = s by cases s <;> rfl, run_mir, mir_real, neg_neg, e]
  obtain ⟨r1, r2⟩ := hr _ hC' _ hd' (-y) (ray_neg hy) e'
  have e2 : (dm d).f (realPt (-y)) = mirror (d.f (realPt y)) := by
    show mirror (d.f (mirror (realPt (-y)))) = _
    rw [mir_real, neg_neg]
  have hh : (dm d).f (realPt (-y)) ∈ half ↔ d.f (realPt y) ∈ half := by
    rw [e2]
    exact ⟨fun k => by rw [← N72_3Fin.M_M (d.f (realPt y))]; exact N51_2Fin.mirror_half k, fun k => N51_2Fin.mirror_half k⟩
  have ho := outC_mir hK hg h hC hd h' hC' hd'
  have hq : ∀ {q v : ℝ}, boundaryValue (outC (N72_3Fin.reflected p) (dm d) (N72_3Fin.reverseDriver p x.1, g)) (Ioo (-y - q) (-y + q)) v →
      boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-v) := fun {q v} k => by
    rw [ho]
    exact N63_6Fin.bv_flip (J := Ioo (y - q) (y + q)) (fun u hu => (⟨by linarith [hu.2], by linarith [hu.1]⟩ : -u ∈ Ioo (-y - q) (-y + q))) k
  refine ⟨fun k => ?_, fun k k2 => ?_⟩
  · obtain ⟨q, hq0, k3⟩ := r1 (hh.2 k)
    refine ⟨q, hq0, ?_⟩
    have k4 := hq k3
    rwa [show -(-s.opp.sign * lam (N72_3Fin.reflected p).K + 0) = -s.sign * lam p.K + 0 by
      rw [N6_6.opp_sign]; show -(- -s.sign * lam p.K + 0) = _; ring] at k4
  · have k9 : -y ∉ ConeProfile.cellGenuine (dm d) := fun k3 => k2 <| by
      have k4 := (Homeomorph.neg ℝ).preimage_interior {y : ℝ | coneProjection ((dm d).f (realPt y)) ∈ frontier disc}
      have k5 : y ∈ (Homeomorph.neg ℝ) ⁻¹' interior {y : ℝ | coneProjection ((dm d).f (realPt y)) ∈ frontier disc} := k3
      rw [k4] at k5
      refine interior_mono (fun u hu => ?_) k5
      have k6 : coneProjection ((dm d).f (realPt (-u))) ∈ frontier disc := hu
      have k7 : (dm d).f (realPt (-u)) = mirror (d.f (realPt u)) := by
        show mirror (d.f (mirror (realPt (-u)))) = _
        rw [mir_real, neg_neg]
      rw [k7, cone_mir] at k6
      exact cj_front.1 k6
    obtain ⟨v, q, hq0, k3⟩ := r2 (fun k3 => k (hh.1 k3)) k9
    exact ⟨-v, q, hq0, hq k3⟩

end IGBlueprint.Lib.N72_6Fin.Mir
