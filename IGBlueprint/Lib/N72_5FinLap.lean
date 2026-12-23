import IGBlueprint.Lib.N72_5FinDefs
import IGBlueprint.Lib.N72_3FinRfl
import IGBlueprint.Lib.N72_3FinRec
import IGBlueprint.Lib.N77_2FinLift
import IGBlueprint.Lib.N72_5FinEdg

/-!
# Node 72.5: `LapStep`

The past of a record is the lift of the path (`rec_old`), its embedding is the one of `N72_3Fin.lapStep` (`emb_eq`); the lap is the contact of the
old fill with the lifted domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N72_3Fin.Lap
open IGBlueprint.Lib.N72_3Fin.Pair (lapF)
open IGBlueprint.Lib.N60_4Fin (part_start part_finish part_tr)

variable {p : ConeProfile} {x : DiskPair} {d : ConeCollision}

theorem cone_zero : coneProjection (pt 0) = pt 0 := by rw [cone_eq]; unfold coverDisk; exact ite_eq_left rfl

theorem cone_cu {y : Sph} (hy : y ≠ pt 0) : coneProjection y = pt (Complex.exp (Complex.I * cu y)) := by
  conv_lhs => rw [← dn_cu hy]
  exact cone_dn _

theorem cone_ne {y : Sph} (h : coneProjection y ≠ pt 0) : y ≠ pt 0 := fun e => h (by rw [e, cone_zero])

/-- The time, the chart and the two maps of a record. -/
theorem rec_cut (hd : d.record p x) : d.cut = T p x.1 ∧ d.chart = chartAt x.1 (T p x.1) := by
  have h1 : (d.cut : ℝ≥0∞) = fusionTime p x.1 := hd.1.1
  have h2 : d.cut = T p x.1 := by unfold T; rw [← h1, ENNReal.toNNReal_coe]
  refine ⟨h2, ?_⟩
  obtain ⟨-, -, -, -, h3, -⟩ := hd.1
  rw [h3, h2]; rfl

theorem tip_ne (h : Good p x.1) : x.1.tip (T p x.1) ≠ 0 := by
  have h1 := h.lg_exp 1
  rw [mul_one, Real.toNNReal_coe] at h1
  rw [← h1]; exact Complex.exp_ne_zero _

/-- The values of the embedding at the two ends of the lap lie over the tip. -/
theorem emb_zero (h : Good p x.1) (hd : d.record p x) : coneProjection (d.embed (realPt 0)) = pt (x.1.tip (T p x.1)) ∧
    coneProjection (d.embed (realPt (-1))) = pt (x.1.tip (T p x.1)) := by
  have hc := (rec_cut hd).1
  obtain ⟨-, -, -, -, -, -, -, -, h1, -, h2, -, -, -, h3, -⟩ := hd.1
  have key : ∀ y : ℝ, ConeCollision.raw (realPt y) = pt 1 → coneProjection (d.embed (realPt y)) = pt (x.1.tip (T p x.1)) := fun y hy => by
    have h4 := h3 (N9_8.realPt_mem_closure_half y)
    rw [h2] at h4
    refine h4.trans ?_
    show d.chart (ConeCollision.raw (realPt y)) = _
    rw [hy, h1, hc]
  have r0 : ConeCollision.raw (realPt 0) = pt 1 := by
    show ConeCollision.raw (pt ((0 : ℝ) : ℂ)) = _
    rw [raw_pt]; simp
  refine ⟨key 0 r0, key (-1) ?_⟩
  have := raw_int 0 (-1)
  rw [← r0, ← this]; congr 2; push_cast; ring

/-- **The past of a record is the lift of the path.** -/
theorem rec_old (h : Good p x.1) (hd : d.record p x) : d.old.encloses (old p x.1) ∧ (old p x.1).finish = d.embed (realPt 0) := by
  have hc := (rec_cut hd).1
  have he := (emb_zero h hd).1
  have hs := h.sound
  obtain ⟨-, -, ⟨t, ht, h1, h2, -⟩, h3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h4, -, -, -, h5, -⟩ := hd.1
  have htI : t ∈ unitInterval := ⟨(N4_1.firstTime_mem _ _).1.trans ht.1.le, ht.2.le.trans (N4_1.firstTime_mem _ _).2⟩
  set X := (p.lift x).through {d.lap.start} with hX
  obtain ⟨⟨-, a1, a2, a3, -⟩, a4, -⟩ := lift_spec (r := x.1) ⟨hs.life, hs.valid, hs.zero, hs.cont⟩ hs.gen hs.seed p x.2
  have hst : d.lap.start = d.embed (realPt 0) := by
    rw [h4]
    have hsub : (linePiece 0 (-1)).trace ⊆ closure half := by rw [lapF.1]; rintro _ ⟨y, -, rfl⟩; exact N9_8.realPt_mem_closure_half y
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h6, -⟩ := hd.1
    exact (N7_4Fin.map_facts' (h6.2.mono hsub)).1.trans (congrArg d.embed lapF.2.1)
  have hXs : X.start = pole := by rw [← h2, part_start]; exact a1
  have hXf : X.finish = d.embed (realPt 0) := by rw [← h2, part_finish, h1, hst]
  have hXt : X.trace = (p.lift x).run '' Icc 0 t := by rw [← h2, part_tr _ le_rfl htI.1 htI.2]
  have hl : LiftAt x.1 (T p x.1) X := by
    refine ⟨hXs, ?_, ?_, by rw [h3, hc]⟩
    · rw [hXt]; rintro _ ⟨u, hu, rfl⟩; exact a2 ⟨u, ⟨hu.1, hu.2.trans htI.2⟩, rfl⟩
    · rw [hXt]; rintro ⟨u, hu, e⟩
      have hu0 : u ≠ 0 := fun h0 => by
        rw [h0] at e; exact OnePoint.infty_ne_coe _ ((show (p.lift x).run 0 = pole from a1).symm.trans e)
      by_cases hu1 : u = 1
      · have ht1 : t = 1 := le_antisymm htI.2 (by rw [← hu1]; exact hu.2)
        have h6 : d.embed (realPt 0) = pt 0 := by rw [← hst, ← h1, ht1]; exact a4
        rw [h6, cone_zero] at he
        exact tip_ne h (OnePoint.coe_injective he).symm
      · exact a3 ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne (hu.2.trans htI.2) hu1⟩, e⟩
  have h7 : X = old p x.1 := by
    rw [(h.lift_at _).2 X hl]
    unfold old
    simp only [div_self h.T_pos.ne', one_mul]
  rw [← h7]; exact ⟨h5, hXf⟩

/-- **The embedding of a record.** -/
theorem emb_eq (h : Good p x.1) (hd : d.record p x) {E : SphereMap} {R : Curve} (hE : Old x.1 (T p x.1) E d.old (old p x.1) R) :
    EqOn d.embed E (closure half) := by
  have h0 := (rec_old h hd).2
  have hch := (rec_cut hd).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2, h3, h4, -, h5, -⟩ := hd.1
  have hcov : ∀ y ∈ closure half, coneProjection (d.embed y) = coneProjection (E y) := fun y hy => by
    have a1 := h5 hy
    have a2 := hE.cover hy
    refine a1.trans (Eq.trans ?_ a2.symm)
    rw [h2, hch]; rfl
  have hEn : ∀ z : ℂ, 0 ≤ z.im → E (pt z) ≠ pt 0 ∧ d.embed (pt z) ≠ pt 0 := fun z hz => by
    have hm := N4_5.pt_mem_closure_half hz
    have a1 : E (pt z) ≠ pt 0 := fun e => OnePoint.coe_ne_infty z (hE.inj hm N17_2Chart.pole_mem (e.trans hE.pole.symm))
    refine ⟨a1, cone_ne ?_⟩
    rw [hcov _ hm, cone_cu a1]
    exact fun e => Complex.exp_ne_zero _ (OnePoint.coe_injective e)
  have hsC : IsPreconnected {z : ℂ | 0 ≤ z.im} := (convex_halfSpace_im_ge 0).isPreconnected
  have hint : ∀ z : ℂ, 0 ≤ z.im → ∃ n : ℤ, cu (d.embed (pt z)) = cu (E (pt z)) + 2 * π * n := fun z hz => by
    have a1 := hcov _ (N4_5.pt_mem_closure_half hz)
    rw [cone_cu (hEn z hz).1, cone_cu (hEn z hz).2] at a1
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq (OnePoint.coe_injective a1)
    exact ⟨n, by rw [hn]⟩
  have hcont : ∀ {F : SphereMap}, ContinuousOn F (closure half) → (∀ z : ℂ, 0 ≤ z.im → F (pt z) ≠ pt 0) → ContinuousOn (fun z : ℂ => (cu (F (pt z))).re) {z : ℂ | 0 ≤ z.im} :=
    fun {F} hF hn z hz => Complex.continuous_re.continuousAt.comp_continuousWithinAt (ContinuousAt.comp_continuousWithinAt (f := fun v : ℂ => F (pt v)) (cu_cont (hn z hz))
      ((hF.comp OnePoint.continuous_coe.continuousOn fun v hv => N4_5.pt_mem_closure_half hv) z hz))
  have hD := fun z (hz : 0 ≤ z.im) => zero_of_int hsC (D := fun z => (cu (d.embed (pt z))).re - (cu (E (pt z))).re)
    ((hcont h3.2 fun z hz => (hEn z hz).2).sub (hcont hE.ext.2 fun z hz => (hEn z hz).1)) (fun z hz => by
      obtain ⟨n, hn⟩ := hint z hz
      refine ⟨n, ?_⟩
      simp only [hn, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im]
      simp; ring) (ζ₀ := 0) (by simp) (by
      have a1 : d.embed (pt 0) = E (pt 0) := h0.symm.trans hE.finish
      simp only [a1, sub_self]) (ζ := z) hz
  intro y hy
  by_cases hp : y = pole
  · rw [hp, h4, hE.pole]
  obtain ⟨z, hz, rfl⟩ := cl_im hy hp
  refine cu_inj (hEn z hz).2 (hEn z hz).1 ?_
  obtain ⟨n, hn⟩ := hint z hz
  have a1 := hD z hz
  simp only [hn, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im] at a1
  have a2 : (n : ℝ) = 0 := by
    have : 2 * π * (n : ℝ) = 0 := by simpa using a1
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  rw [hn, show n = 0 by exact_mod_cast a2]; simp

theorem isOpen_disc' : IsOpen disc := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem frontier_disc_eq : frontier disc = pt '' Metric.sphere (0 : ℂ) 1 := by
  rw [frontier, isOpen_disc'.interior_eq, N77_2Fin.closure_disc_eq]
  ext y; constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h1 => h ⟨z, mem_ball_zero_iff.2 h1, rfl⟩)), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    refine ⟨⟨z, mem_closedBall_zero_iff.2 hz1.le, rfl⟩, ?_⟩
    rintro ⟨w, hw, e⟩
    rw [OnePoint.coe_injective e] at hw
    exact (mem_ball_zero_iff.1 hw).ne hz1

/-- The turn covers the circle once. -/
theorem raw_lap : ConeCollision.raw '' (realPt '' Icc (-1) 0) = frontier disc := by
  rw [frontier_disc_eq]
  have hr : ∀ y : ℝ, ConeCollision.raw (realPt y) = pt (Complex.exp ((2 * π * y : ℝ) * Complex.I)) := fun y => by
    show ConeCollision.raw (pt ((y : ℝ) : ℂ)) = _
    rw [raw_pt]; congr 2; unfold fullTurn; push_cast; ring
  ext w; constructor
  · rintro ⟨_, ⟨y, -, rfl⟩, rfl⟩
    rw [hr]; exact ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have hp := Real.pi_pos
    have e1 : Complex.exp ((z.arg : ℝ) * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z; rwa [hz1, Complex.ofReal_one, one_mul] at this
    rcases le_or_gt z.arg 0 with h1 | h1
    · refine ⟨_, ⟨z.arg / (2 * π), ⟨?_, div_nonpos_of_nonpos_of_nonneg h1 (by positivity)⟩, rfl⟩, ?_⟩
      · rw [le_div_iff₀ (by positivity)]; linarith [Complex.neg_pi_lt_arg z]
      · rw [hr, mul_div_cancel₀ _ (by positivity), e1]
    · refine ⟨_, ⟨z.arg / (2 * π) - 1, ⟨by have := div_pos h1 (by positivity : (0 : ℝ) < 2 * π); linarith, ?_⟩, rfl⟩, ?_⟩
      · rw [sub_nonpos, div_le_one (by positivity)]; linarith [Complex.arg_le_pi z]
      · rw [hr, mul_sub, mul_div_cancel₀ _ (by positivity)]
        congr 1
        rw [show ((z.arg - 2 * π * 1 : ℝ) : ℂ) * Complex.I = (z.arg : ℝ) * Complex.I - 2 * π * Complex.I by push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, e1]

/-- **`LapStep`.** -/
theorem lapStep : LapStep := by
  intro p x h d hd
  obtain ⟨hW, -⟩ := rec_old h hd
  obtain ⟨E, R, hE⟩ := N72_3Fin.lapStep p x.1 d.old h hW
  have he := emb_eq h hd hE
  have hch := (rec_cut hd).2
  have hz := (emb_zero h hd).2
  obtain ⟨-, -, -, h3, -, h5, -, -, -, -, h6, h7, -, -, h8, -, -, -, h9, -, -, -, h10, h11, -⟩ := hd.1
  have hsub : (linePiece 0 (-1)).trace ⊆ closure half := by rw [lapF.1]; rintro _ ⟨y, -, rfl⟩; exact N9_8.realPt_mem_closure_half y
  have hm := N7_4Fin.map_facts' (h7.2.mono hsub)
  have hlap : d.lap.trace = E '' (realPt '' Icc (-1) 0) := by
    rw [h9, hm.2.2, lapF.1]; exact image_congr fun y hy => he (by obtain ⟨v, -, rfl⟩ := hy; exact N9_8.realPt_mem_closure_half v)
  have hfill : d.fill = d.old.closed := by rw [h11, h10.2.1]
  have hhalf : d.embed '' half = E '' half := image_congr fun y hy => he (subset_closure hy)
  have hcl : closure (E '' half) = E '' closure half := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hE.ext.2).isClosed) ?_
    exact hE.ext.2.image_closure
  have hcone : coneProjection '' d.lap.trace = d.chart '' frontier disc := by
    rw [hlap, ← raw_lap, image_image, image_image]
    rw [image_image]
    rw [image_image]
    refine image_congr fun y _ => ?_
    rw [hch]; exact hE.cover (N9_8.realPt_mem_closure_half y)
  refine ⟨?_, ?_, ?_, ?_, hch⟩
  · rw [hfill, hhalf, hcl, hE.meet, hlap]
  · rw [hfill, hhalf, disjoint_left]
    rintro _ hy ⟨v, hv, rfl⟩
    have h12 : E v ∈ E '' (realPt '' Icc (-1) 0) := by rw [← hE.meet]; exact ⟨hy, mem_image_of_mem _ (subset_closure hv)⟩
    obtain ⟨_, ⟨y, -, rfl⟩, e⟩ := h12
    have h13 := hE.inj (N9_8.realPt_mem_closure_half y) (subset_closure hv) e
    rw [← h13] at hv
    exact lt_irrefl (0 : ℝ) (by simpa using half_im.1 hv)
  · have ho : IsOpen (d.chart '' disc) := by rw [h5.1.2.2.1.image_eq]; exact h5.1.2.1.1
    have hc2 : closure (d.chart '' disc) = d.chart '' closure disc :=
      Subset.antisymm (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn h5.2).isClosed) h5.2.image_closure
    rw [hcone, frontier, frontier, ho.interior_eq, hc2, isOpen_disc'.interior_eq]
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨mem_image_of_mem _ hv.1, fun h12 => ?_⟩
      have h13 : d.chart v ∈ coneProjection '' d.lap.trace := by rw [hcone, frontier, isOpen_disc'.interior_eq]; exact mem_image_of_mem _ hv
      obtain ⟨u, hu, e⟩ := h13
      rw [hlap, ← hE.meet] at hu
      refine hE.off u hu.1 ?_
      rw [e, ← (rec_cut hd).1, ← h5.1.2.2.1.image_eq]; exact h12
    · rintro ⟨⟨v, hv, rfl⟩, h12⟩
      refine mem_image_of_mem _ ⟨hv, ?_⟩
      exact fun h13 => h12 (mem_image_of_mem _ h13)
  · rw [h9]
    refine (congrArg coneProjection (hm.2.1.trans (congrArg d.embed lapF.2.2))).trans hz

end IGBlueprint.Lib.N72_5Fin
