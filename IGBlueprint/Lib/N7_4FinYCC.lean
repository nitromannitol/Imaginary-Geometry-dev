import IGBlueprint.Lib.N7_4FinYCA
import IGBlueprint.Lib.N7_4FinBC
import IGBlueprint.Lib.N8_4FinAx
import IGBlueprint.Lib.N42_1FinVisit

/-!
# Node 7.4: the real line under a stage which misses a ray

`op_alive`: if the piece of a stage up to the time `T` misses the ray `d`, all points of this ray are alive.
`op_iso`: the image of the ray `d`, as an increasing homeomorphism `F` of the line. `op_heights`: the heights
at the time `T` on the side `d`, read through `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Drv loc pushed locs realPt_inj realPt_mem sign_ne sign_opp sign_sq)
open IGBlueprint.Lib.N6_4Fin (Al img)
open IGBlueprint.Lib.N8_4Fin (ss)

variable {k : ℝ} {d : Side} {v : Word} {b : Stage} {T : ℝ≥0} {W : ℝ → ℝ} {t : ℝ}

theorem loc_nonneg (h : Drv W t) (d : Side) (m : ℝ) : 0 ≤ d.sign * loc d W t m := by
  have key : ∀ {W : ℝ → ℝ} (_ : Drv W t) (m : ℝ), 0 ≤ loc .right W t m := fun {W} h m => by
    show 0 ≤ InteractingSLE.MartChar.RealFlow.rightImg W m t - W t
    linarith [InteractingSLE.MartChar.RealFlow.le_rightImg h.cont m h.pos.le]
  cases d
  · rw [Drv.loc_left]
    have := key h.neg (-m)
    simp only [Side.sign]
    linarith
  · simpa [Side.sign] using key h m

/-- The images of the points of a ray lie beyond the image of the side of the origin. -/
theorem img_far (h : Drv W t) {r : ℝ} (hr : 0 < r) (ha : Al W t (d.sign * r)) :
    d.sign * loc d W t 0 ≤ d.sign * img W t (d.sign * r) := by
  have h1 : 0 < d.sign * (d.sign * r) := by rw [ss]; exact hr
  exact (h.order h1 ha (by intro e; rw [← e, mul_zero] at h1; exact lt_irrefl _ h1)).2 (by rw [mul_zero]; exact h1)

theorem img_mono (h : Drv W t) {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (ha : Al W t (d.sign * r))
    (ha' : Al W t (d.sign * r')) : d.sign * img W t (d.sign * r) < d.sign * img W t (d.sign * r') :=
  h.mono (by rw [ss]; exact hr) (by rw [ss, ss]; exact hrr) ha ha'

theorem ray_mem {r : ℝ} (hr : 0 < r) : realPt (d.sign * r) ∈ d.physicalRay :=
  ⟨_, by show 0 < d.sign * (d.sign * r); rw [ss]; exact hr, rfl⟩

theorem tend_pt {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) (d : Side) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) :
    Tendsto (fun n => f (realPt (d.sign * u n))) atTop (𝓝 (f (realPt (d.sign * l)))) :=
  (hf _ (realPt_mem _)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨(N8_1Fin.continuous_realPt.tendsto _).comp (h.const_mul _), .of_forall fun _ => realPt_mem _⟩)

/-- **A ray that is not met stays alive.** -/
theorem op_alive (hr : N42_1Fin.Reg v b) (hT : 0 < T) (ht : (T : ℝ≥0∞) ≤ b.life)
    (hoff : Disjoint (b.segment T).trace d.physicalRay) {r : ℝ} (hr0 : 0 < r) :
    Al b.toDrive.realDriver T (d.sign * r) := by
  have hG := hr.geo hT ht
  obtain ⟨W, hWe, hD, h1, -, h3, -, -⟩ := hr.alive hT ht
  rw [← hWe]
  by_contra hcon
  set S : Set ℝ := {r | 0 < r ∧ Al W T (d.sign * r)} with hS
  have hup : ∀ {r r'}, r ∈ S → r ≤ r' → r' ∈ S := fun {r r'} h hh =>
    ⟨h.1.trans_le hh, N42_1Fin.al_up hD (by rw [ss]; exact h.1) (by rw [ss, ss]; exact hh) h.2⟩
  have hbd : ∀ r' ∈ S, r ≤ r' := fun r' h => by
    by_contra hc
    exact hcon (hup h (not_le.1 hc).le).2
  have hne : S.Nonempty := by
    obtain ⟨z, h5, h6, -⟩ := hD.surj (s := d) (m := 0) (y := loc d W T 0 + d.sign * 1) (by simp) (by
      rw [mul_add, ss]; linarith)
    rw [mul_zero] at h5
    exact ⟨d.sign * z, h5, by rw [ss]; exact h6⟩
  set q := sInf S with hq
  have hq0 : 0 < q := hr0.trans_le (le_csInf hne hbd)
  have hqS : q ∉ S := fun h => by
    have hc : ContinuousAt (fun r => d.sign * r) q := (continuous_const.mul continuous_id).continuousAt
    have h5 : ∀ᶠ r in 𝓝 q, Al W T (d.sign * r) :=
      hc.eventually ((N61_1.isOpen_alive hD.cont hD.pos.le).mem_nhds h.2)
    obtain ⟨r', h6, h7⟩ := ((h5.and (lt_mem_nhds hq0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio q)) |>.exists
    exact absurd (csInf_le ⟨r, hbd⟩ (show r' ∈ S from ⟨h6.2, h6.1⟩)) (not_le.2 h7)
  let p : ℕ → ℝ := fun n => q + 1 / ((n : ℝ) + 1)
  have hp : ∀ n, p n ∈ S := fun n => by
    obtain ⟨r', h5, h6⟩ := exists_lt_of_csInf_lt hne (show q < p n by
      show q < q + _
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
    exact hup h5 h6.le
  let u : ℕ → ℝ := fun n => d.sign * img W T (d.sign * p n)
  have hu0 : ∀ n, 0 ≤ u n := fun n => (loc_nonneg hD d 0).trans (img_far hD (hp n).1 (hp n).2)
  have hanti : Antitone u := antitone_nat_of_succ_le fun n =>
    (img_mono hD (hp _).1 (add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)) q)
      (hp _).2 (hp _).2).le
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hu0 n⟩
  set L := ⨅ n, u n with hL
  have hL0 : 0 ≤ L := le_ciInf hu0
  have h6 := tend_pt hlim d hG.cont
  have h7 : ∀ n, b.zipChart T (realPt (d.sign * u n)) = realPt (d.sign * p n) := fun n => by
    show b.zipChart T (realPt (d.sign * (d.sign * _))) = _
    rw [ss]; exact h3 _ (hp n).2
  simp_rw [h7] at h6
  have hpq : Tendsto p atTop (𝓝 q) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add q
    rwa [add_zero] at this
  have h8 : b.zipChart T (realPt (d.sign * L)) = realPt (d.sign * q) :=
    tendsto_nhds_unique h6 (tend_pt hpq d (f := id) continuousOn_id)
  have hray := ray_mem (d := d) hq0
  rcases hL0.eq_or_lt with h9 | h9
  · rw [← h9, mul_zero, N7_3Fin.realPt_zero, hG.tip] at h8
    exact disjoint_left.1 hoff (h8 ▸ N7_3Fin.finish_mem _) hray
  · rcases h1 d (d.sign * L) (by show 0 < d.sign * _; rw [ss]; exact h9) with h10 | ⟨y, -, h10, h11, -⟩
    · exact disjoint_left.1 hoff (h8 ▸ h10) hray
    · have h12 := realPt_inj (h10.symm.trans h8)
      exact hqS ⟨hq0, h12 ▸ h11⟩

/-- **The image of the side of the origin** on a ray that is not met. -/
theorem op_flank (hr : N42_1Fin.Reg v b) (hT : 0 < T) (ht : (T : ℝ≥0∞) ≤ b.life)
    (hoff : Disjoint (b.segment T).trace d.physicalRay) : 0 < d.sign * loc d b.toDrive.realDriver T 0 := by
  have hG := hr.geo hT ht
  obtain ⟨W, hWe, hD, h1, -, h3, -, -⟩ := hr.alive hT ht
  rw [← hWe]
  refine lt_of_le_of_ne (loc_nonneg hD d 0) fun h0 => ?_
  have hs : ∀ n : ℕ, ∃ z, 0 < d.sign * z ∧ Al W T z ∧ img W T z = d.sign * (1 / ((n : ℝ) + 1)) := fun n => by
    obtain ⟨z, h5, h6, h7⟩ := hD.surj (s := d) (m := 0) (y := d.sign * (1 / ((n : ℝ) + 1))) (by simp) (by
      rw [← h0, ss]; positivity)
    rw [mul_zero] at h5
    exact ⟨z, h5, h6, h7⟩
  choose z hz1 hz2 hz3 using hs
  have h6 := tend_pt tendsto_one_div_add_atTop_nhds_zero_nat d hG.cont
  have h7 : ∀ n : ℕ, b.zipChart T (realPt (d.sign * (1 / ((n : ℝ) + 1)))) = realPt (z n) := fun n => by
    rw [← hz3 n]; exact h3 _ (hz2 n)
  simp_rw [h7] at h6
  have h8 := (closed_ray d).mem_of_tendsto h6 (.of_forall fun n => Or.inr ⟨z n, (hz1 n).le, rfl⟩)
  rw [mul_zero, N7_3Fin.realPt_zero, hG.tip] at h8
  have hfin : (b.segment T).finish = pt (b.η T) := by
    rw [N8_2Fin.segment_raw hr.cont, N4_3Rep.finish_ofRaw]
    show pt (b.η ((T : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal) = _
    rw [Icc.coe_one, mul_one, Real.toNNReal_coe]
  rcases h8 with h8 | ⟨y, hy, h8⟩
  · rw [hfin] at h8; exact OnePoint.coe_ne_infty _ h8
  · rcases hy.eq_or_lt with h9 | h9
    · rw [(mul_eq_zero.1 h9.symm).resolve_left (sign_ne d), N7_3Fin.realPt_zero, hfin] at h8
      have h10 : b.η T = b.η 0 := (LiftedFuture.pt_injective h8).trans hr.gen.1.1.symm
      have h11 := hr.inj ht (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ b.life by simp) h10
      exact hT.ne' h11
    · exact disjoint_left.1 hoff (N7_3Fin.finish_mem _) (h8 ▸ ⟨y, h9, rfl⟩)

/-- The increasing homeomorphism `F` describes the images of the points of the ray `d`. -/
structure Iso (d : Side) (b : Stage) (T : ℝ≥0) (F : ℝ ≃o ℝ) : Prop where
  drv : Drv b.toDrive.realDriver T
  pos : 0 < F 0
  loc : ∀ r, 0 ≤ r → loc d b.toDrive.realDriver T (d.sign * r) = d.sign * F r
  al : ∀ r, 0 < r → Al b.toDrive.realDriver T (d.sign * r)
  img : ∀ r, 0 < r → img b.toDrive.realDriver T (d.sign * r) = d.sign * F r
  zip : ∀ r, 0 < r → b.zipChart T (realPt (d.sign * F r)) = realPt (d.sign * r)

/-- **The images of a ray that is not met.** -/
theorem op_iso (hr : N42_1Fin.Reg v b) (hT : 0 < T) (ht : (T : ℝ≥0∞) ≤ b.life)
    (hoff : Disjoint (b.segment T).trace d.physicalRay) : ∃ F, Iso d b T F := by
  have hal := fun {r : ℝ} (h : 0 < r) => op_alive hr hT ht hoff h
  have hfl := op_flank hr hT ht hoff
  obtain ⟨W, hWe, hD, -, -, h3, -, -⟩ := hr.alive hT ht
  rw [← hWe] at hal hfl
  set l := d.sign * loc d W T 0 with hl
  let f : ℝ → ℝ := fun r => if r ≤ 0 then l + r else d.sign * img W T (d.sign * r)
  have f1 : ∀ {r}, r ≤ 0 → f r = l + r := fun h => ite_eq_left h
  have f2 : ∀ {r}, 0 < r → f r = d.sign * img W T (d.sign * r) := fun h => ite_eq_right (not_le.2 h)
  have hgt : ∀ {r}, 0 < r → l < f r := fun {r} h => by
    have h4 : 0 < r / 2 := half_pos h
    rw [f2 h]
    exact (img_far hD h4 (hal h4)).trans_lt (img_mono hD h4 (by linarith) (hal h4) (hal h))
  have hm : StrictMono f := fun r r' h => by
    rcases le_or_gt r' 0 with h4 | h4
    · rw [f1 h4, f1 (h.le.trans h4)]; linarith
    · rcases le_or_gt r 0 with h5 | h5
      · rw [f1 h5]; linarith [hgt h4]
      · rw [f2 h5, f2 h4]; exact img_mono hD h5 h (hal h5) (hal h4)
  have hs : Function.Surjective f := fun q => by
    rcases le_or_gt q l with h | h
    · exact ⟨q - l, by rw [f1 (by linarith)]; ring⟩
    · obtain ⟨z, h5, -, h6⟩ := hD.surj (s := d) (m := 0) (y := d.sign * q) (by simp) (by rw [ss]; exact h)
      rw [mul_zero] at h5
      exact ⟨d.sign * z, by rw [f2 h5, ss, h6, ss]⟩
  have e : ∀ r, hm.orderIsoOfSurjective f hs r = f r := fun r => rfl
  have h2 : ∀ {r}, 0 < r → img W T (d.sign * r) = d.sign * f r := fun h => by rw [f2 h, ss]
  refine ⟨hm.orderIsoOfSurjective f hs, ?_⟩
  refine ⟨hWe ▸ hD, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e, f1 le_rfl, add_zero]; exact hfl
  · intro r h
    rw [e, ← hWe]
    rcases h.eq_or_lt with h | h
    · rw [← h, f1 le_rfl, add_zero, hl, ss, mul_zero]
    · rw [hD.loc_self (by rw [ss]; exact h) (hal h), h2 h]
  · intro r h
    rw [← hWe]; exact hal h
  · intro r h
    rw [e, ← hWe]; exact h2 h
  · intro r h
    rw [e, ← h2 h]; exact h3 _ (hal h)

/-- **The heights on the side `d`.** -/
theorem op_heights {F : ℝ ≃o ℝ} (h : Iso d b T F) (hv : v.ordered) (k : ℝ) : ∃ S : Set ℝ, S.Finite ∧
    ∀ q, 0 < q → d.sign * q ∉ S →
      (∀ r, 0 < r → q = F r →
        (pushed v b.toDrive.realDriver T).heights k (d.sign * q) = v.heights k (d.sign * r)) ∧
      (q < F 0 → (pushed v b.toDrive.realDriver T).heights k (d.sign * q) = d.sign * lam k) := by
  refine ⟨_, (locs v b.toDrive.realDriver T).finite_toSet, fun q hq hS => ⟨fun r hr he => ?_, fun hlt => ?_⟩⟩
  · subst he
    refine h.drv.heights_alive k d v (by rw [ss]; exact hr) (h.al r hr) (h.img r hr) (by rw [ss]; exact hq) hS
      fun m hm he' => hS ?_
    have h9 := N7_3Fin.mem_locs (W := b.toDrive.realDriver) (t := T) hm
    rw [he', h.loc r hr.le] at h9
    exact h9
  · refine h.drv.heights_flank k d v (by rw [ss]; exact hq) hS (fun m hm => N42_1Fin.ordered_side hv hm)
      fun z hz _ he => ?_
    have h1 : z = d.sign * (d.sign * z) := (ss d z).symm
    rw [h1, h.img _ hz] at he
    have h2 : F (d.sign * z) = q := mul_left_cancel₀ (sign_ne d) he
    exact absurd (F.strictMono hz) (not_lt.2 (h2 ▸ hlt.le))

end IGBlueprint.Lib.N7_4Fin
