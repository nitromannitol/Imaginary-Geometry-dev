import IGBlueprint.Lib.N48_3FinCelPat
import IGBlueprint.Lib.N48_2FinKap
import IGBlueprint.Lib.N36_2FinFieLaw

/-!
# Node 48.3, the last clause: the law of the field in a detached component

`bnd_plain`: a mean with the boundary values of the plain field at each point of the line is the plain mean. `cel_law`: on the event `EQ` the field `Fq`
of the component is, given the data of the disk, the piece and the field off the component, a bare field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Reads gfld Ker)
open IGBlueprint.Lib.N34_5Fin hiding rec_ac
open IGBlueprint.Lib.N36_2Fin (prj arl swp)
open IGBlueprint.Lib.N36_2Fin.Fie (rw' bas)
open IGBlueprint.Lib.N48_2Fin
open SupercriticalConformalCovariance (IsConformalBijection)

/-- **A mean with the plain boundary values on the whole line is the plain mean.** -/
theorem bnd_plain {K : ℝ} {S : Set ℂ} {M : HField} (h : Bnd K S M) (hS : H \ S = H) : ∀ w ∈ H, hvalue M w = (plainHeights K).mean w := by
  obtain ⟨s1, ⟨C, hC⟩, s2⟩ : InteractingSLE.IsBoundedHarmonicExtension (plainHeights K).value ((plainHeights K).changes : Set ℝ) (plainHeights K).mean := by
    refine N25_6Fin.mean_spec fun x hx => ?_
    have hx0 : x ≠ 0 := by simpa [plainHeights] using hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · filter_upwards [gt_mem_nhds h] with z hz; simp [plainHeights, h, hz]
    · filter_upwards [lt_mem_nhds h] with z hz; simp [plainHeights, not_lt.2 h.le, not_lt.2 (le_of_lt hz)]
  have hM := (N43_5Fin.harm_hvalue h.opn sdiff_subset h.harm).1
  have hO := h.opn
  rw [hS] at hM hO
  have hl : Lift H (id : ℂ → ℂ) fun _ => 0 := ⟨continuousOn_const, fun w _ => by
    rw [deriv_id]; exact ⟨one_ne_zero, by simp [cis]⟩⟩
  have hc : IsComp (H \ S) H := by
    rw [hS]
    exact ⟨Complex.I, I_H, ((convex_halfSpace_im_gt 0).isPreconnected.connectedComponentIn I_H).symm⟩
  have hw : ∀ w, N43_5Fin.word id (fun _ => 0) 0 M w = hvalue M w := fun w => by unfold N43_5Fin.word; simp
  have key := N43_5Fin.vanish (D := fun z => hvalue M z - (plainHeights K).mean z) (E := {0}) (fun z hz => (hM z hz).sub (s1 z hz)) (finite_singleton _)
    (fun x hx => ?_) (fun x => ⟨1, one_pos, ?_⟩) ⟨1, one_pos, ?_⟩
  · exact fun z hz => sub_eq_zero.1 (key z hz)
  · have h1 := (h.at' hx one_pos fun v hv _ => by rw [hS]; exact hv).sub (plain_lim K hx)
    rwa [sub_self] at h1
  · have h1 := N43_5Fin.word_growth (χ := 0) h.opn hc conf_id hl h.grow x
    have h2 := N43_5Fin.chartBound_add h1 (N43_5Fin.chartBound_smul (N43_5Fin.chartBound_bdd (f := fun w => (plainHeights K).mean (w + x)) (r := 1) (C := C)
      fun z hz => hC _ (N43_5Fin.shift_mem hz x)) (-1))
    convert h2 using 2 with w
    rw [hw]; ring
  · have h1 := N43_5Fin.word_growth_inf (χ := 0) h.opn hc conf_id hl h.grow
    have h2 := N43_5Fin.chartBound_add h1 (N43_5Fin.chartBound_smul (N43_5Fin.chartBound_bdd (f := (plainHeights K).mean ∘ N43_5Fin.ivt) (r := 1) (C := C)
      fun z hz => hC _ (N43_5Fin.ivt_mem hz)) (-1))
    convert h2 using 2 with w
    simp only [comp_apply]; rw [hw]; ring

/-- The character of the plain field. -/
theorem plain_char {K : ℝ} {N : HField} (hN : HarmonicDist N H) (h : ∀ w ∈ H, hvalue N w = (plainHeights K).mean w) (φ : HTest) :
    ∫ T, cis (T φ) ∂(plainHeights K).law = charGaussian (N φ) (greenCov H φ φ) := by
  obtain ⟨g, g1, g2⟩ := hN
  rw [show (plainHeights K).law = gffLaw hWin (plainHeights K).mean from rfl, char_gff (N37_3Cy.locInt_harmH (plain_mean' K).1), g2 φ φ.tsupport_subset]
  congr 1
  congr 1
  funext z
  by_cases hz : z ∈ H
  · rw [← N26_2.hvalue_eq (U := hWin) isOpen_H subset_rfl g1 g2 hz, h z hz]
  · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero]

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The chart and the additive term of the raw field of the component. -/
abbrev psq (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (m a : ℕ) (h : PlaneField) (w : ℂ) : ℂ := prj (lQ K q L R m a h) (q m) w
abbrev btq (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) (h : PlaneField) (w : ℂ) : ℝ :=
  -chi (dual K) * arl (lQ K q L R m a h) w + c₁ K L R i m h

variable (E : Env K G F q L R)
include E

theorem c1_meas (i m : ℕ) : AEMeasurable (c₁ K L R i m) (plaw (sd (dual K))) := by
  have m1 : AEMeasurable (fun h => (R m h).groundIndex) (plaw (sd (dual K))) :=
    N48_1Fin.ground_aem ((E.base i).right m).1.aemeasurable ((E.good m).mono fun h g => ⟨_, g.right.choose, g.world.nR _ N32_3Fin.Good.mem_z, g.right.choose_spec⟩)
  have m2 : AEMeasurable (fun h => (L i h).groundIndex) (plaw (sd (dual K))) :=
    N48_1Fin.ground_aem ((E.base i).left i).1.aemeasurable ((E.good i).mono fun h g => ⟨_, g.left.choose, g.world.nL _ N32_3Fin.Good.mem_z, g.left.choose_spec⟩)
  exact (((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp_aemeasurable ((m1.sub m2).sub_const 1)).mul_const _).add_const _

/-- The disk of the component on the event of its mark. -/
theorem lq_ok (i m a : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), swp (dual K) h ∈ act (dual K) (q a) q m → (lQ K q L R m a h).valid ∧
    IsConformalBijection (psq K q L R m a h) (hWin : Set ℂ) ((lQ K q L R m a h).window (q m) : Set ℂ) ∧ ContinuousOn (btq K q L R i m a h) H ∧
    ∀ T : PlaneField, (lQ K q L R m a h).unsigned (dual K) (q m) (shift T (c₁ K L R i m h)) = pullAdd hWin (psq K q L R m a h) (btq K q L R i m a h) T := by
  filter_upwards [(mp_swp E).quasiMeasurePreserving.ae (E.lens_ok a m)] with h h1 h2
  obtain ⟨hv, hf, -⟩ := h1 h2
  have hin : InjOn (lQ K q L R m a h).project H := fun w hw v hv e => hf.2.injOn hw hv (congrArg (· + q m) e)
  have hc : ContinuousOn (fun w => -chi (dual K) * arl (lQ K q L R m a h) w) H := continuousOn_const.mul (prj_lift (z := 0) hv).1
  refine ⟨hv, hf, hc.add continuousOn_const, fun T => ?_⟩
  rw [N36_2Fin.uns_eq (N17_1Fin.dual_pos' E.pos) hv hin]
  exact pull_shift hf.1 hf.2.injOn hc T _

/-- The field `Fq` in the chart. -/
theorem fq_eq (i m a : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), swp (dual K) h ∈ act (dual K) (q a) q m →
    Fq K q L R m a h = -pullAdd hWin (psq K q L R m a h) (btq K q L R i m a h) (gfld (dual K) (L i) h) := by
  filter_upwards [lq_ok E i m a, E.good m, E.turn m] with h h1 g t h2
  rw [← (h1 h2).2.2.2]
  show -((lQ K q L R m a h).unsigned (dual K) (q m) (wallSection (dual K) (L m) id (swp (dual K) h))) = _
  rw [turn_sec g t]
  show _ = -(lQ K q L R m a h).unsigned (dual K) (q m) (shift (shift h (((L i h).groundIndex : ℝ) * (sd (dual K)).r)) _)
  rw [N25_2Pin.shift_shift, c₁, show period (dual K) = (sd (dual K)).r from (N29_11Fin.sd_r E.flow).symm]
  congr 3
  push_cast; ring

/-- The code of the disk of the component is measurable. -/
theorem lq_code (b i m a : ℕ) : AEMeasurable (fun h => (lQ K q L R m a h).chartCode) (PQ K G b q L R i m a) :=
  (E.code_meas a m).comp_quasiMeasurePreserving ((mp_swp E).quasiMeasurePreserving.restrict fun h (hh : h ∈ EQ K G b q L R i m a) => hh.2.2.1)

variable (hP : Proj K G) {b i : ℕ} (hi : q i = 0) {m a : ℕ}
include hP hi

/-- **The law of the field in a detached component.** -/
theorem cel_law (hq : ∀ a, q a ∈ dyadicSeeds ⊤) : Given (PQ K G b q L R i m a)
    (fun h => (bas (dual K) (q b) q L R i h, AA K G b q L R i m h, Px K G b q L R i m a h)) (Fq K q L R m a) fun _ => Word.bare.field K := by
  obtain ⟨Y, _, Q, M, hQ, hK, hharm⟩ := E.kern i m
  have := E.prob
  have hac := pq_ac (K := K) (G := G) (q := q) (L := L) (R := R) b i m a
  have hD := da_rec (G := G) E b a hQ
  have hO := da_out E hP b hi m a
  have hZ := zd_meas E (i := i) hD
  have hq' := zd_q E (i := i) hD
  have hs : Recovers (PQ K G b q L R i m a) (Zd K L i Q (Da K G b q L R i m a))
      fun h => (bas (dual K) (q b) q L R i h, AA K G b q L R i m h, Px K G b q L R i m a h) := by
    have h1 : Recovers (PE K b q L R i m) (Zd K L i Q (Da K G b q L R i m a)) (bas (dual K) (q b) q L R i) :=
      N30_4Fin.Recovers.pair (rec_ac (N30_4Fin.Recovers.trans hq' (E.wal_i hQ)) (pe_ac' b i m)) (N30_4Fin.Recovers.pair (rd_pst E hQ hD hO) (rd_off E hQ hD hO))
    exact N30_4Fin.Recovers.pair (rec_ac h1 (pq_ac' b i m a)) (N30_4Fin.Recovers.pair (rec_ac (rd_aa E hQ hD hO hq) (pq_ac' b i m a)) (px_rec E hP hi hQ))
  have hE : Known (plaw (sd (dual K))) (readSigma (plaw (sd (dual K))) (Zd K L i Q (Da K G b q L R i m a))) (EQ K G b q L R i m a) :=
    (N32_3Fin.known_iff_recovers hZ).2 (N30_4Fin.Recovers.trans hq' (eq_rec E b a hQ))
  have hcode := lq_code (G := G) E b i m a
  have hEQ : ∀ᵐ h ∂PQ K G b q L R i m a, h ∈ EQ K G b q L R i m a := ae_restrict_mem₀ (eq_null E b i m a)
  have hval : ∀ᵐ h ∂PQ K G b q L R i m a, (lQ K q L R m a h).valid := by
    filter_upwards [hEQ, hac.ae_le (lq_ok E i m a)] with h h1 h2 using (h2 h1.2.2.1).1
  have hstd : N22_1Fin.StdAe (PQ K G b q L R i m a) := by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hac.ae_le h3⟩
  obtain ⟨D₀, d1, d2⟩ := E.det_rec i i m
  have hl : ∀ x ∈ D₀, ∀ y ∈ D₀, rc K F q L R i m x = rc K F q L R i m y → lQ K q L R m a x = lQ K q L R m a y ∧ c₁ K L R i m x = c₁ K L R i m y :=
    fun x hx y hy hxy => by
      obtain ⟨h1, h2, -⟩ := d2 x hx y hy hxy
      refine ⟨?_, by unfold c₁; rw [h2.2]⟩
      show diskAt _ (wal L R m _) _ _ = diskAt _ (wal L R m _) _ _
      rw [h1.2.2]
  have key := law_side (P := plaw (sd (dual K))) (E.gf_meas i) hK hD (da_side E hP b hi m a) hE (eq_null E b i m a)
    (ψ := psq K q L R m a) (β := btq K q L R i m a) ?_ (fun w hw => ?_) (fun w hw => ?_) hs (κ := fun _ => (plainHeights K).law) measurable_const
    (fun _ => N25_2.isProbabilityMeasure_gffLaw N7_1F.hWin_adm (N37_3Cy.locInt_harmH (plain_mean' K).1)) ?_
  · have h1 := N73_1Fin.given_map_right key (φ := fun T : HField => -T) N34_5FinDsk.meas_neg
    rw [N36_2Fin.Fie.law_neg] at h1
    refine RMk.given_congr h1 (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [hEQ, hac.ae_le (fq_eq E i m a)] with h h1 h2 using (h2 h1.2.2.1).symm
  · filter_upwards [lq_ok E i m a] with h h1 hE
    obtain ⟨-, h2, h3, -⟩ := h1 hE.2.2.1
    rw [da_eq hE]; exact ⟨h2, h3⟩
  · exact (N30_4Fin.Recovers.trans (rec_ac hq' hac) (N32_3Fin.Reads.recovers measurable_id measurable_id (fun _ => rfl) hstd (reads_ac hQ hac)
      (prj_meas hcode hval (q m) hw) (hac.ae_le d1) fun x hx y hy hxy => by unfold psq; rw [(hl x hx y hy hxy).1]))
  · exact (N30_4Fin.Recovers.trans (rec_ac hq' hac) (N32_3Fin.Reads.recovers measurable_id measurable_id (fun _ => rfl) hstd (reads_ac hQ hac)
      (((arl_meas hcode hval hw).const_mul _).add ((c1_meas E i m).mono_ac hac)) (hac.ae_le d1) fun x hx y hy hxy => by
        unfold btq; rw [(hl x hx y hy hxy).1, (hl x hx y hy hxy).2]))
  · filter_upwards [lq_ok E i m a, E.bnd₁ hQ hK hharm, da_side E hP b hi m a] with h h1 h2 h3 hE φ
    obtain ⟨hv, hf, -, h5⟩ := h1 hE.2.2.1
    have B := h2 a hE.2.2.1
    rw [h5] at B
    have hS : H \ Sx (lQ K q L R m a h) (q m) (points (off4 F (q i) (q m) h)) = H := by
      refine Subset.antisymm sdiff_subset fun w hw => ⟨hw, not_not.2 ?_⟩
      have h6 := h3.1
      rw [da_eq hE] at h6
      exact h6 (hf.2.mapsTo hw)
    have hN := B.harm
    rw [hS] at hN
    exact plain_char hN (bnd_plain B hS) φ

end IGBlueprint.Lib.N48_3Fin
