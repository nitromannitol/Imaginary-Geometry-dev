import IGBlueprint.Lib.N79_1ForPm

/-!
# Node 79.1: the plane line follows short disk rays (taken over)

Text and names of `OP79_1_PartFollow` of the other group (`79.1/PartFollow.lean`), last part, without the imports of open nodes.
Only the name space is changed, `QLines` to `Lib.N79_1ForP`, since `GaLines79` has some of the same names.
-/


section
/-!
# The ray of the rescaled field is the rescaled plane line

`partDisk_all`: `PartDisk` for every good set of parameters. The ray of a disc field is read from the field modulo
constants by the map which reads the plane line; this map commutes with dilations; both facts pass to the field of
the plane line on a disc, whose law is absolutely continuous.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N79_1ForP

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N79_1Plane IGBlueprint.Lib.N79_1Angle

noncomputable section

/-- Adding a multiple of the period does not change the class of a field. -/
theorem reduce_shift_mul {V : Window} (r : ℝ) (v : Fld V) (j : ℤ) :
    reduceField r (shift v (j * r)) = reduceField r v :=
  (Quot.sound ⟨j, rfl⟩).symm

/-- A pullback respects classes modulo the period. -/
theorem reduce_pull_congr {U V : Window} {r : ℝ} (hr : 0 < r) (hUne : (points U).Nonempty) {φ : ℂ → ℂ} {β : ℂ → ℝ}
    (hd : DifferentiableOn ℂ φ (points V)) (hi : InjOn φ (points V)) (hm : MapsTo φ (points V) (points U))
    (hb : ContinuousOn β (points V)) {f g : Fld U} (h : reduceField r f = reduceField r g) :
    reduceField r (pullAdd V φ β f) = reduceField r (pullAdd V φ β g) := by
  have : Fact (points U).Nonempty := ⟨hUne⟩
  obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.1 h
  rw [hj, N21_2.pullAdd_shift_window hd hi hm hb, reduce_shift_mul]

/-- The reading of a disc ray depends on the field only modulo constants. -/
theorem read_congr {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) (c : ℝ) (a z : ℂ) (d e : ℝ)
    (hne : (points (win (ball a e))).Nonempty) {v1 v2 : Fld (win (ball a e))}
    (h : reduceField (sd q).r v1 = reduceField (sd q).r v2) :
    N79_1Angle.read hq hG c a z d e v1 = N79_1Angle.read hq hG c a z d e v2 := by
  have : Fact (points (win (ball a e))).Nonempty := ⟨hne⟩
  obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.1 h
  have h2 : reduceField (sd q).r (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) v2)) =
      reduceField (sd q).r (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) v1)) := by
    rw [N21_2.restrictField_self, N21_2.restrictField_self, hj]
    have h3 : moveField (around (win (ball a e)) z) z c (shift v1 (j * (sd q).r)) =
        shift (moveField (around (win (ball a e)) z) z c v1) (j * (sd q).r) := by
      unfold moveField
      exact N21_2.pullAdd_shift_window (by fun_prop) (add_left_injective z).injOn (mapsTo_around a z e)
        continuousOn_const v1 _
    rw [h3, reduce_shift_mul]
  unfold N79_1Angle.read
  rw [h2]

/-- A dilated line, stopped on leaving the dilated window, is the dilation of the stopped line. -/
theorem seen_dil {e e2 : PlaneRay} {z z' : ℂ} {R : ℝ} (hR : 0 < R) (he : Nice e)
    (h : ∀ t, (R : ℂ) * pos e2 z' t = pos e z (t + Real.log R)) (hz : (R : ℂ) * z' = z)
    {V V' : Window} (hV : ∀ u, u ∈ points V' ↔ (R : ℂ) * u ∈ points V) (h0 : (0 : ℂ) ∈ points V)
    (hb : Bornology.IsBounded (points V)) :
    seen e2 z' (e2.exitTime V') = (seen e z (e.exitTime V)).map (dilation R⁻¹) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hη : ∀ t, e2.η t = ((R⁻¹ : ℝ) : ℂ) * e.η (t + Real.log R) := by
    intro t
    have h1 := h t
    simp only [pos] at h1
    rw [mul_add, hz] at h1
    rw [Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hRc]
    exact add_right_cancel h1
  have hridge := he.ridge 0
  have hpos : pos e 0 = e.η := funext fun t => add_zero _
  have hbot : Tendsto e.η atBot (𝓝 0) := hpos ▸ hridge.bot
  have htop : Tendsto e.η atTop (Bornology.cobounded ℂ) := hpos ▸ hridge.top
  have hcont : Continuous e.η := hpos ▸ hridge.cont
  set S : Set ℝ := {s | e.η s ∉ points V} with hS
  have hne : S.Nonempty := by
    have h1 : ∀ᶠ t in atTop, e.η t ∈ (points V)ᶜ := htop.eventually hb
    exact h1.exists
  have hbdd : BddBelow S := by
    have h1 : ∀ᶠ t in atBot, e.η t ∈ points V := hbot.eventually (V.isOpen.mem_nhds h0)
    obtain ⟨a, ha⟩ := eventually_atBot.1 h1
    refine ⟨a, fun s hs => ?_⟩
    by_contra hlt
    exact hs (ha s (not_le.1 hlt).le)
  have hexit : e2.exitTime V' = e.exitTime V - Real.log R := by
    have h1 : {s | e2.η s ∉ points V'} = OrderIso.subRight (Real.log R) '' S := by
      ext s
      have h2 : e2.η s ∈ points V' ↔ e.η (s + Real.log R) ∈ points V := by
        rw [hV, hη, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]
      constructor
      · intro hs
        exact ⟨s + Real.log R, fun h3 => hs (h2.2 h3), by simp⟩
      · rintro ⟨t, ht, rfl⟩ h3
        apply ht
        have h4 := h2.1 h3
        simpa using h4
    unfold PlaneRay.exitTime
    rw [h1, ← (OrderIso.subRight (Real.log R)).map_csInf' hne hbdd]
    rfl
  set G : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (e.exitTime V + Real.log t) with hGd
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have : G =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        simp only [hGd, if_pos (le_of_lt (mem_Iio.1 hs))]
      exact continuousAt_const.congr this.symm
    · subst ht
      have h0' : G 0 = 0 := by simp only [hGd, if_pos le_rfl]
      rw [ContinuousAt, h0', ← nhdsLE_sup_nhdsGT (0 : ℝ), tendsto_sup]
      constructor
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [hGd, if_pos (mem_Iic.1 hs)]
      · have h1 : Tendsto (fun s : ℝ => e.exitTime V + Real.log s) (𝓝[>] 0) atBot :=
          tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
        refine (hbot.comp h1).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [hGd, if_neg (not_le.2 (mem_Ioi.1 hs)), Function.comp_apply]
    · have : G =ᶠ[𝓝 t] fun s => e.η (e.exitTime V + Real.log s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp only [hGd, if_neg (not_le.2 (mem_Ioi.1 hs))]
      refine ContinuousAt.congr ?_ this.symm
      exact hcont.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log ht.ne'))
  have hptc : Continuous (fun w : ℂ => pt w) := OnePoint.continuous_coe
  have h1 : e.prefixTo (e.exitTime V) = Curve.ofFun (fun t => pt (G t)) := by
    unfold PlaneRay.prefixTo
    congr 1
    funext t
    simp only [hGd]
    split_ifs <;> rfl
  have h2 : e2.prefixTo (e2.exitTime V') = Curve.ofFun (fun t => pt (((R⁻¹ : ℝ) : ℂ) * G t)) := by
    unfold PlaneRay.prefixTo
    congr 1
    funext t
    simp only [hGd]
    split_ifs
    · rw [mul_zero]
    · rw [hη, hexit]
      congr 3
      ring
  have hc1 : Continuous (fun t => pt (G t)) := hptc.comp hG
  have hc2 : Continuous (fun t => pt (((R⁻¹ : ℝ) : ℂ) * G t)) := hptc.comp (continuous_const.mul hG)
  unfold seen
  rw [h1, h2, N5_2.map_ofFun hc2.continuousOn (N5_2.continuous_translate z'),
    N5_2.map_ofFun hc1.continuousOn (N5_2.continuous_translate z),
    N5_2.map_ofFun ((N5_2.continuous_translate z).comp hc1).continuousOn
      (N17_2Rev.continuous_dilation (inv_pos.2 hR))]
  congr 1
  funext t
  show pt (((R⁻¹ : ℝ) : ℂ) * G t + z') = pt (((R⁻¹ : ℝ) : ℂ) * (G t + z))
  congr 1
  rw [mul_add, ← hz, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hR.ne', Complex.ofReal_one, one_mul]

/-- The reading of the plane line commutes with dilations. -/
theorem ae_read_dil {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) {F : WPField (sd q).r → PlaneRay}
    (hF : PlaneVersion (sd q) F) {R : ℝ} (hR : 0 < R) (c z : ℂ) (d e : ℝ) (hz : z ∈ ball c d) (hde : d < e) :
    ∀ᵐ h ∂plaw (sd q),
      N79_1Angle.read hq hG 0 (c / R) (z / R) (d / R) (e / R)
          (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0)
            (code (sd q).r (win (ball c e)) h)) =
        (N79_1Angle.read hq hG 0 c z d e (code (sd q).r (win (ball c e)) h)).map (dilation R⁻¹) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hr := r_pos hq
  have hd : 0 < d := pos_of_mem_ball hz
  have hmem : ∀ (w x : ℂ) (s : ℝ), w ∈ ball (x / R) (s / R) ↔ (R : ℂ) * w ∈ ball x s := by
    intro w x s
    rw [mem_ball_iff_norm, mem_ball_iff_norm, show (R : ℂ) * w - x = (R : ℂ) * (w - x / R) by field_simp,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, lt_div_iff₀' hR]
  have hz' : z / (R : ℂ) ∈ ball (c / R) (d / R) := by
    rw [hmem, mul_div_cancel₀ _ hRc]; exact hz
  have hXne : (points (win (ball c e))).Nonempty := by
    rw [N79_1.points_disc]; exact ⟨z, ball_subset_ball hde.le hz⟩
  have hYne : (points (win (ball (c / R) (e / R)))).Nonempty := by
    rw [N79_1.points_disc]; exact ⟨z / R, ball_subset_ball (by gcongr) hz'⟩
  have h1 := ae_read_plane hq hG hF 0 0 (zero_mul _) hz hde (X := win (ball c e)) hXne le_rfl
  have h2 := ae_read_plane hq hG hF 0 0 (zero_mul _) hz' (show d / R < e / R by gcongr)
    (X := win (ball (c / R) (e / R))) hYne le_rfl
  have h2' := (dilP_law hq (Real.log R)).quasiMeasurePreserving.ae h2
  have h3 := ln_dil hq hF 0 (Real.log R) (z / R)
  have h4 := ae_ray hq hF 0 z
  filter_upwards [h1, h2', h3, h4] with h g1 g2 g3 g4
  have hexp : (Real.exp (Real.log R) : ℂ) = R := by rw [Real.exp_log hR]
  have hzz : (R : ℂ) * (z / R) = z := mul_div_cancel₀ _ hRc
  have hφd : DifferentiableOn ℂ (fun ζ => (R : ℂ) * ζ) (points (win (ball (c / R) (e / R)))) := by fun_prop
  have hφi : InjOn (fun ζ => (R : ℂ) * ζ) (points (win (ball (c / R) (e / R)))) :=
    (mul_right_injective₀ hRc).injOn
  have hrel : reduceField (sd q).r (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0)
        (code (sd q).r (win (ball c e)) h)) =
      reduceField (sd q).r (code (sd q).r (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) := by
    have hm : MapsTo (fun ζ => (R : ℂ) * ζ) (points (win (ball (c / R) (e / R)))) (points (win (ball c e))) := by
      intro w hw
      rw [N79_1.points_disc] at hw ⊢
      exact (hmem w c e).1 hw
    have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
    have : Fact (points (⊤ : Window)).Nonempty := ⟨htop⟩
    have : Fact (points (win (ball c e))).Nonempty := ⟨hXne⟩
    have : Fact (points (win (ball (c / R) (e / R)))).Nonempty := ⟨hYne⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : Test (⊤ : Window), mass φ = 1 := N21_2Fin.exists_mass_one htop
    have eL : reduceField (sd q).r (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0)
          (code (sd q).r (win (ball c e)) h)) =
        reduceField (sd q).r (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0) h) := by
      exact (reduce_pull_congr hr hXne hφd hφi hm continuousOn_const (f := code (sd q).r (win (ball c e)) h)
        (g := restrictField (win (ball c e)) h) (N21_2Fin.reduce_rep hr _)).trans
        (congrArg _ (N27_3.pullAdd_zero_restrict hm le_top hφd hφi h))
    have eR : reduceField (sd q).r (code (sd q).r (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) =
        reduceField (sd q).r (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0) h) := by
      have e0 : reduceField (sd q).r (code (sd q).r (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) =
          reduceField (sd q).r (restrictField (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) :=
        N21_2Fin.reduce_rep hr _
      have e1 : reduceField (sd q).r (restrictField (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) =
          (dil q (Real.log R) (reduceField (sd q).r h)).part (win (ball (c / R) (e / R))) := rfl
      have e2 : dil q (Real.log R) (reduceField (sd q).r h) =
          reduceField (sd q).r (pullAdd ⊤ (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (reduceField (sd q).r h).rep) := by
        have hb : (fun _ : ℂ => -(sd q).b * Real.log R) = fun _ => 0 := by
          funext _
          show -(0 : ℝ) * Real.log R = 0
          rw [neg_zero, zero_mul]
        unfold dil ModField.inChart
        rw [hexp, hb]
      rw [e0, e1, e2, N21_2.part_reduce hr le_top hφ,
        N21_2.restrictField_pullAdd (U := ⊤) (V := ⊤) le_top (by fun_prop) (mul_right_injective₀ hRc).injOn
          (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) continuousOn_const]
      refine reduce_pull_congr hr htop hφd hφi (fun _ _ => show _ ∈ points (⊤ : Window) from trivial)
        continuousOn_const ?_
      exact (N21_2.rep_spec_window hr hφ _).1
    rw [eL, eR]
  rw [read_congr hq hG 0 _ _ _ _ hYne hrel, g2, g1]
  refine seen_dil hR g4 (fun t => ?_) hzz (fun u => ?_) ?_ ?_
  · have := g3 t
    rwa [hexp, hzz] at this
  · rw [N79_1.around_disc, N79_1.around_disc, N79_1.points_disc, N79_1.points_disc, ← sub_div]
    exact hmem u (c - z) d
  · rw [N79_1.around_disc, N79_1.points_disc, mem_ball_iff_norm, zero_sub, norm_neg, norm_sub_rev]
    exact mem_ball_iff_norm.1 hz
  · rw [N79_1.around_disc, N79_1.points_disc]
    exact isBounded_ball

/-- The branch of the force at the origin is harmonic. -/
theorem harmonic_branch {S : Set ℂ} (hS : IsOpen S) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S) (a b : ℝ) :
    Harmonic S (fun ζ => -a * (F ζ).im + b) := by
  intro x hx
  have ha : AnalyticAt ℂ F x := hF.analyticAt (hS.mem_nhds hx)
  have h1 := (ha.harmonicAt_im.const_smul (c := -a)).add (InnerProductSpace.harmonicAt_const b)
  exact h1

/-- A pullback sees the field only on a window which holds the image. -/
theorem pull_restrict {U V Y : Window} (hV : V ≤ U) {φ : ℂ → ℂ} {β : ℂ → ℝ}
    (hd : DifferentiableOn ℂ φ (points Y)) (hi : InjOn φ (points Y)) (hm : MapsTo φ (points Y) (points V))
    (hb : ContinuousOn β (points Y)) (h : Fld U) : pullAdd Y φ β (restrictField V h) = pullAdd Y φ β h := by
  rw [← N21_2.pullAdd_id_restrict hV]
  exact (N4_6FieldCompose.pullAdd_comp (U := U) (V := V) (W := Y) (f := id) (a := fun _ => 0) (g := φ) (b := β)
    differentiableOn_id (injOn_id _) (fun _ hv => hV hv) continuousOn_const hd hi hm hb h).trans
    (N21_2Fin.pullAdd_congr_window h (fun _ _ => rfl) (fun _ _ => zero_add _))

/-- Adding a constant to a field is shifting it. -/
theorem pull_const_shift {U : Window} (c : ℝ) (h : Fld U) :
    pullAdd U (fun z => z) (fun _ => c) h = shift h c := by
  obtain ⟨P, h1, h2, -, h4⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (V := U) (f := fun z => z) (b := fun _ => c)
    differentiable_id.differentiableOn (injOn_id _) (mapsTo_id _) continuousOn_const
  refine N25_2.fld_ext fun φ => ?_
  have e : P φ = φ := by
    ext z
    by_cases hz : z ∈ points U
    · have := h4 φ z hz
      simpa using this
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hz (φ.tsupport_subset ht),
        image_eq_zero_of_notMem_tsupport fun ht => hz ((P φ).tsupport_subset ht)]
  rw [h2, e, N25_2Pin.shift_apply, integral_const_mul]; rfl

/-- A bounded window admits the zero-boundary field. -/
theorem zb_of_subset_ball {V : Window} {ρ : ℝ} (hρ : 0 < ρ) (h : points V ⊆ ball (0 : ℂ) ρ) : ZBAdmissible V := by
  refine N22_1.zbAdmissible_of_disjoint_ball (c := ((ρ + 2 : ℝ) : ℂ)) one_pos (disjoint_left.2 fun y hy h5 => ?_)
  have h6 := h hy
  rw [mem_ball_zero_iff] at h6
  rw [mem_ball, dist_eq_norm] at h5
  have h8 := norm_sub_norm_le ((ρ + 2 : ℝ) : ℂ) y
  rw [norm_sub_rev ((ρ + 2 : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h8
  linarith

/-- The disk ray of the rescaled field is the rescaled exit curve of the plane field, for one branch and one choice of
all the integers. -/
theorem ae_disk_one (p : PairParameters) (hp : p.good) (hq : flowing p.q) (hG : PlaneGraph (sd p.q)) (w : ℂ)
    {R : ℝ} (hR : 0 < R) (c : ℂ) (d e ε : ℝ) (hde : d < e) (heε : e < ε) (hw : w ∈ ball c d)
    (hD : ball (c / R) (ε / R) ⊆ D) (L : ℂ → ℂ) (hL : DifferentiableOn ℂ L (ball c ε)) (s : ℝ) (j : ℤ) :
    ∀ᵐ x ∂entrance (planeSeed p), ∀ ψ : DiskField,
      restrictField (win (ball (c / R) (e / R))) ψ =
        pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ)
          (fun ζ => -(planeSeed p).A * (L ((R : ℂ) * ζ)).im + s + j * (sd p.q).r) x.2.rep →
      N79_1RadialRay.ray p.q 0 0 (win (ball (c / R) (d / R))) (win (ball (c / R) (e / R))) (win (ball (c / R) (ε / R))) (w / R) ψ =
        (rd hq hG w c d e (pullAdd (win (ball c e)) (fun ζ => ζ)
          (fun ζ => -(planeSeed p).A * (L ζ).im + s) x.2.rep)).map (dilation R⁻¹) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hr := r_pos hq
  have hs : (planeSeed p).good := planeSeed_good hp
  have hrp : 0 < (planeSeed p).r := N21_2.seed_r_pos hs
  have : IsProbabilityMeasure (entrance (planeSeed p)) := N24_5.Closed.isProb_entrance hs
  have hd : 0 < d := pos_of_mem_ball hw
  have he : 0 < e := hd.trans hde
  obtain ⟨f, hef, hfε⟩ := exists_between heε
  obtain ⟨g, hfg, hgε⟩ := exists_between hfε
  have hf : 0 < f := he.trans hef
  have hg : 0 < g := hf.trans hfg
  have hFex : ∃ F, PlaneVersion (sd p.q) F :=
    ⟨_, ((N28_4Fin.n28_3_of (@N27_5Closed.n27_5) (@N28_2Proof.n28_2)
      p.q 0 0 ⟨hq.1, hq.2⟩ (N79_1.flow_zero hq)).2.2.2.1).choose_spec⟩
  obtain ⟨F, hF⟩ := hFex
  set β : ℂ → ℝ := fun ζ => -(planeSeed p).A * (L ζ).im + s with hβd
  have hβh : Harmonic (ball c ε) β := harmonic_branch isOpen_ball hL _ _
  have hβc : ContinuousOn β (ball c ε) := N25_2.continuousOn_of_harmonic hβh
  have hmem : ∀ (v x : ℂ) (u : ℝ), v ∈ ball (x / R) (u / R) ↔ (R : ℂ) * v ∈ ball x u := by
    intro v x u
    rw [mem_ball_iff_norm, mem_ball_iff_norm, show (R : ℂ) * v - x = (R : ℂ) * (v - x / R) by field_simp,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, lt_div_iff₀' hR]
  have hz' : w / (R : ℂ) ∈ ball (c / R) (d / R) := by
    rw [hmem, mul_div_cancel₀ _ hRc]; exact hw
  set X : Window := win (ball c e) with hXd
  set Y : Window := win (ball (c / R) (e / R)) with hYd
  have hpX : points X = ball c e := N79_1.points_disc _ _
  have hpY : points Y = ball (c / R) (e / R) := N79_1.points_disc _ _
  have hXne : (points X).Nonempty := by rw [hpX]; exact ⟨w, ball_subset_ball hde.le hw⟩
  have hYne : (points Y).Nonempty := by rw [hpY]; exact ⟨w / R, ball_subset_ball (by gcongr) hz'⟩
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hXε : points X ⊆ ball c ε := by rw [hpX]; exact ball_subset_ball heε.le
  have hφd : DifferentiableOn ℂ (fun ζ => (R : ℂ) * ζ) (points Y) := by fun_prop
  have hφi : InjOn (fun ζ => (R : ℂ) * ζ) (points Y) := (mul_right_injective₀ hRc).injOn
  have hφm : MapsTo (fun ζ => (R : ℂ) * ζ) (points Y) (points X) := by
    intro v hv
    rw [hpY] at hv
    rw [hpX]
    exact (hmem v c e).1 hv
  set βR : ℂ → ℝ := fun ζ => -(planeSeed p).A * (L ((R : ℂ) * ζ)).im + s + j * (sd p.q).r with hβRd
  have hLR : DifferentiableOn ℂ (fun ζ => L ((R : ℂ) * ζ)) (ball (c / R) (ε / R)) :=
    hL.comp (by fun_prop) fun v hv => (hmem v c ε).1 hv
  have hβRh : Harmonic (ball (c / R) (ε / R)) βR := by
    have h := harmonic_branch isOpen_ball hLR (planeSeed p).A (s + j * (sd p.q).r)
    have e1 : βR = fun ζ => -(planeSeed p).A * (L ((R : ℂ) * ζ)).im + (s + j * (sd p.q).r) := by
      funext ζ; rw [hβRd]; ring
    rw [e1]; exact h
  have hYε : points Y ⊆ ball (c / R) (ε / R) := by rw [hpY]; exact ball_subset_ball (by gcongr)
  have hβRc : ContinuousOn βR (points Y) := (N25_2.continuousOn_of_harmonic hβRh).mono hYε
  -- the large zero-boundary window
  set ρ : ℝ := ‖c‖ + ε + ‖c / R‖ + ε / R + 1 with hρ
  have hε : 0 < ε := he.trans heε
  have hρ0 : 0 < ρ := by positivity
  set W : Window := win (ball (0 : ℂ) ρ) with hWd
  have hpW : points W = ball (0 : ℂ) ρ := N79_1.points_disc _ _
  have h0W : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  have hWpr : properData W (fun _ => 0) := N79_1.disc_properData h0W
  have hW : ZBAdmissible W := hWpr.1.2
  have hsubW : ∀ (x : ℂ) (u : ℝ), ‖x‖ + u < ρ → closedBall x u ⊆ ball (0 : ℂ) ρ := by
    intro x u h v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' v x
    linarith
  have hεR : 0 ≤ ε / R := by positivity
  have hρ1 : ‖c‖ + g < ρ := by
    have := norm_nonneg (c / R)
    linarith
  have hρ2 : ‖c / R‖ + ε / R < ρ := by
    have := norm_nonneg c
    linarith
  have hmW : Harmonic (points W) (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  -- a plane field seen in a bounded window is absolutely continuous for the zero-boundary field
  have hlaw : ∀ {Z : Type} [MeasurableSpace Z] (V : Window), (points V).Nonempty → IsCompact (closure (points V)) →
      closure (points V) ⊆ points W → ∀ G : Fld V → Z, Measurable G →
      (entrance (planeSeed p)).map (fun x => G (restrictField V x.2.rep)) ≪
        (gffLaw W 0).map (fun h => G (restrictField V h)) := by
    intro Z _ V hVne hVc hVW G hGm
    have hVW' : V ≤ W := fun v hv => hVW (subset_closure hv)
    have hac := plane_ac (V := V) (W := W) hrp (show Greenian W from ⟨⟨0, by rw [hpW]; exact h0W⟩, hW⟩) hVne hVc hVW
    have hR1 : Measurable (restrictField (U := W) V) := N25_2.measurable_restrictField hVW'
    have hR2 : Measurable (restrictField (U := ⊤) V) := N25_2.measurable_restrictField le_top
    have hrep : Measurable (ModField.rep (U := ⊤) (r := (planeSeed p).r)) := N21_2.measurable_rep hrp
    have e1 : (entrance (planeSeed p)).map (fun x => G (restrictField V x.2.rep)) =
        (((wpField (planeSeed p).r).map ModField.rep).map (restrictField V)).map G := by
      rw [← N24_5.Closed.map_snd_entrance hs, Measure.map_map hrep measurable_snd,
        Measure.map_map hR2 (hrep.comp measurable_snd), Measure.map_map hGm (hR2.comp (hrep.comp measurable_snd))]
      rfl
    have e2 : (gffLaw W 0).map (fun h => G (restrictField V h)) = ((gffLaw W 0).map (restrictField V)).map G := by
      rw [Measure.map_map hGm hR1]
      rfl
    rw [e1, e2]
    exact hac.map hGm
  -- windows between the two discs
  set Xf : Window := win (ball c f) with hXfd
  set Xg : Window := win (ball c g) with hXgd
  have hpXf : points Xf = ball c f := N79_1.points_disc _ _
  have hpXg : points Xg = ball c g := N79_1.points_disc _ _
  have hXXf : insideCompactly X Xf := N79_1.disc_compactly _ he hef
  have hXfXg : insideCompactly Xf Xg := N79_1.disc_compactly _ hf hfg
  have hXle : X ≤ Xg := fun v hv => hXfXg.2 (subset_closure (hXXf.2 (subset_closure hv)))
  have hXgε : points Xg ⊆ ball c ε := by rw [hpXg]; exact ball_subset_ball hgε.le
  -- the field of the plane line has an absolutely continuous class
  set T : PlaneRay × WPField (planeSeed p).r → Fld X := fun x => pullAdd X (fun ζ => ζ) β x.2.rep with hTd
  have hrep : Measurable (ModField.rep (U := ⊤) (r := (planeSeed p).r)) := N21_2.measurable_rep hrp
  have hXmp : Measurable (pullAdd (U := (⊤ : Window)) X (fun ζ => ζ) β) :=
    measurable_pull hXXf differentiableOn_id (injOn_id _) (fun _ _ => show _ ∈ points (⊤ : Window) from trivial)
      (hβc.mono hXε)
  have hTm : Measurable T := hXmp.comp (hrep.comp measurable_snd)
  have hred : Measurable fun x => reduceField (sd p.q).r (restrictField X (T x)) := by
    simp only [N21_2.restrictField_self]
    exact (N21_2Fin.measurable_reduce _).comp hTm
  have hac : (entrance (planeSeed p)).map (fun x => reduceField (sd p.q).r (restrictField X (T x))) ≪
      (wpField (sd p.q).r).map fun f => f.part X := by
    have hXg' : points Xg ⊆ points W := by
      rw [hpXg, hpW]
      exact ball_subset_closedBall.trans (hsubW c g hρ1)
    have hGm : Measurable fun v : Fld Xg => reduceField (sd p.q).r (pullAdd X (fun ζ => ζ) β v) :=
      (N21_2Fin.measurable_reduce _).comp (measurable_pull hXXf differentiableOn_id (injOn_id _)
        (fun v hv => hXfXg.2 (subset_closure hv)) (hβc.mono hXε))
    have hres : ∀ {U : Window}, Xg ≤ U → ∀ h : Fld U,
        pullAdd X (fun ζ => ζ) β (restrictField Xg h) = pullAdd X (fun ζ => ζ) β h := fun hU h =>
      pull_restrict hU differentiableOn_id (injOn_id _) (fun _ hv => hXle hv) (hβc.mono hXε) h
    have hVc : IsCompact (closure (points Xg)) := by
      rw [hpXg, closure_ball c hg.ne']; exact isCompact_closedBall _ _
    have hVW : closure (points Xg) ⊆ points W := by
      rw [hpXg, hpW, closure_ball c hg.ne']; exact hsubW c g hρ1
    have h1 := hlaw Xg (by rw [hpXg]; exact nonempty_ball.2 hg) hVc hVW
      (fun v => reduceField (sd p.q).r (pullAdd X (fun ζ => ζ) β v)) hGm
    have h2 := (red_ac (r := (sd p.q).r) (sd p.q) (good hq) rfl (N := W) (B := Xg) (X := X) (X'' := Xf)
      (m := 0) (β := β) (φ := fun ζ => ζ) hW (zb_of_subset_ball hρ0 (hpW ▸ hXg')) hmW hXXf hXfXg
      hXne differentiableOn_id (injOn_id _) (fun v hv => hXg' hv) (fun v hv => hβh v (hXgε hv))).2
    have e1 : (fun x => reduceField (sd p.q).r (restrictField X (T x))) =
        fun x => reduceField (sd p.q).r (pullAdd X (fun ζ => ζ) β (restrictField Xg x.2.rep)) := by
      funext x
      rw [N21_2.restrictField_self, hres le_top]
    have e2 : (gffLaw W 0).map (fun h => reduceField (sd p.q).r (pullAdd X (fun ζ => ζ) β (restrictField Xg h))) =
        (gffLaw W 0).map fun h => reduceField (sd p.q).r (restrictField X (pullAdd Xg (fun ζ => ζ) β h)) := by
      congr 1
      funext h
      rw [hres (fun v hv => hXg' hv), N21_2.restrictField_pullAdd (U := W) (V := Xg) (W := X) (f := fun ζ => ζ)
        (b := β) hXle differentiableOn_id (injOn_id _) (fun v hv => hXg' hv) (hβc.mono hXgε)]
    rw [e1]
    exact h1.trans (e2 ▸ h2)
  -- the reading of the plane line commutes with the dilation, for this field
  have hplane := ae_read_dil hq hG hF hR c w d e hw hde
  have htrans := ae_transfer (r := (sd p.q).r) hr (B := X) (X := X) hXne (P := entrance (planeSeed p)) (T := T)
    hred.aemeasurable (p := sd p.q) (good hq) rfl hac
    (Q := fun v => N79_1Angle.read hq hG 0 (c / R) (w / R) (d / R) (e / R)
          (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) v) =
        (N79_1Angle.read hq hG 0 c w d e v).map (dilation R⁻¹)) hplane
  -- the reading of the disk ray, for this field
  set Ts : PlaneRay × WPField (planeSeed p).r → Fld Y :=
    fun x => pullAdd Y (fun ζ => (R : ℂ) * ζ) βR x.2.rep with hTsd
  set V' : Window := win (ball (c / R) (d / R)) with hV'd
  set U' : Window := win (ball (c / R) (ε / R)) with hU'd
  have hde' : d / R < e / R := by gcongr
  have heε' : e / R < ε / R := by gcongr
  have hex : ∃ F0, Reads p.q V' Y U' (w / R) F0 := by
    obtain ⟨F0, hF0m, -, hF0⟩ := N79_1.ray_member_of_planeGraph p.q hq hG (c / R) (w / R) hz' hde' heε'
    exact ⟨F0, hF0m, hF0⟩
  have hReads : Reads p.q V' Y U' (w / R) (Classical.epsilon (Reads p.q V' Y U' (w / R))) :=
    Classical.epsilon_spec hex
  have hreads := ae_reads hq hG hz' hde' heε' hReads
  set M : PlaneRay × WPField (planeSeed p).r → Fld (around Y (w / R)) :=
    fun x => moveField (around Y (w / R)) (w / R) 0 (Ts x) with hMd
  have he' : 0 < e / R := by positivity
  have hg' : e / R < g / R := by gcongr; exact hef.trans hfg
  have hg'0 : 0 < g / R := he'.trans hg'
  set Yg : Window := win (ball (c / R) (g / R)) with hYgd
  have hpYg : points Yg = ball (c / R) (g / R) := N79_1.points_disc _ _
  have hYYg : insideCompactly Y Yg := N79_1.disc_compactly _ he' hg'
  have hYgε : points Yg ⊆ ball (c / R) (ε / R) := by rw [hpYg]; exact ball_subset_ball (by gcongr)
  have hXgW : points Xg ⊆ points W := by
    rw [hpXg, hpW]
    exact ball_subset_closedBall.trans (hsubW c g hρ1)
  have hYgX : MapsTo (fun ζ => (R : ℂ) * ζ) (points Yg) (points Xg) := by
    intro v hv
    rw [hpYg] at hv
    rw [hpXg]
    exact (hmem v c g).1 hv
  have hYX : MapsTo (fun ζ => (R : ℂ) * ζ) (points Y) (points Xg) := fun v hv => hYgX (hYYg.2 (subset_closure hv))
  have hmv : Measurable (moveField (U := Y) (around Y (w / R)) (w / R) 0) :=
    N28_2Fin.measurable_moveField (mapsTo_around _ _ _)
  have hMm : Measurable M :=
    hmv.comp ((measurable_pull (N := ⊤) hYYg (by fun_prop) (mul_right_injective₀ hRc).injOn
      (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) hβRc).comp (hrep.comp measurable_snd))
  have hMac : (entrance (planeSeed p)).map M ≪ dataLaw p.q V' Y U' (w / R) := by
    have hGm : Measurable fun v : Fld Xg =>
        moveField (around Y (w / R)) (w / R) 0 (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR v) :=
      hmv.comp (measurable_pull hYYg (by fun_prop) (mul_right_injective₀ hRc).injOn hYgX hβRc)
    have hVc : IsCompact (closure (points Xg)) := by
      rw [hpXg, closure_ball c hg.ne']; exact isCompact_closedBall _ _
    have hVW : closure (points Xg) ⊆ points W := by
      rw [hpXg, hpW, closure_ball c hg.ne']; exact hsubW c g hρ1
    have h1 := hlaw Xg (by rw [hpXg]; exact nonempty_ball.2 hg) hVc hVW
      (fun v => moveField (around Y (w / R)) (w / R) 0 (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR v)) hGm
    have hres : ∀ {U : Window}, Xg ≤ U → ∀ h : Fld U,
        pullAdd Y (fun ζ => (R : ℂ) * ζ) βR (restrictField Xg h) = pullAdd Y (fun ζ => (R : ℂ) * ζ) βR h :=
      fun hU h => pull_restrict hU (by fun_prop) (mul_right_injective₀ hRc).injOn hYX hβRc h
    have h0 := (moved_ac (q := p.q) hq (a := c / R) (z := w / R) (d := d / R) (e := e / R) (ε := ε / R) 0 (N := W)
      hW (m := 0) (β := βR) (φ := fun ζ => (R : ℂ) * ζ) hmW hz' hde' heε' (by fun_prop)
      (mul_right_injective₀ hRc).injOn (fun v hv => by
        rw [hpW]
        exact ball_subset_closedBall.trans (hsubW c ε (by
          have := norm_nonneg (c / R)
          linarith)) ((hmem v c ε).1 hv)) hβRh).2
    have e1 : M = fun x => moveField (around Y (w / R)) (w / R) 0
        (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR (restrictField Xg x.2.rep)) := by
      funext x
      rw [hres le_top]
    have e2 : (fun h : Fld W => moveField (around Y (w / R)) (w / R) 0
          (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR (restrictField Xg h))) =
        fun h => moveField (around Y (w / R)) (w / R) 0 (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR h) := by
      funext h
      rw [hres (fun v hv => hXgW hv)]
    rw [e1]
    exact h1.trans (e2 ▸ h0)
  have hdisk := ae_of_ae_map hMm.aemeasurable (hMac.ae_le hreads)
  filter_upwards [htrans, hdisk] with x h1 h2 ψ hψ
  have hψ' : restrictField Y ψ = Ts x := hψ
  have hray : N79_1RadialRay.ray p.q 0 0 V' Y U' (w / R) ψ = N79_1Angle.read hq hG 0 (c / R) (w / R) (d / R) (e / R) (Ts x) := by
    have hYD : Y ≤ dWin := by
      intro v hv
      change v ∈ points (win (ball (0 : ℂ) 1))
      rw [N79_1.points_disc]
      have hv' : v ∈ points Y := hv
      rw [hpY] at hv'
      exact hD (ball_subset_ball heε'.le hv')
    have h3 : pullAdd Y id (fun ζ => 0 * argAt 0 ζ) ψ = Ts x := by
      rw [← hψ', ← N21_2.pullAdd_id_restrict hYD]
      exact N21_2Fin.pullAdd_congr_window ψ (fun _ _ => rfl) (fun _ _ => zero_mul _)
    unfold N79_1RadialRay.ray N79_1Angle.read
    rw [h3, N21_2.restrictField_self]
    change (Classical.epsilon (Reads p.q V' Y U' (w / R)) (M x)).map _ = _
    rw [h2]
  have hrd : rd hq hG w c d e (T x) = N79_1Angle.read hq hG 0 c w d e (T x) := by
    unfold rd N79_1Angle.read
    rw [N21_2.restrictField_self]
  have : Fact (points X).Nonempty := ⟨hXne⟩
  have h4 : reduceField (sd p.q).r (code (sd p.q).r X (T x)) = reduceField (sd p.q).r (T x) := by
    have e1 := N21_2Fin.reduce_rep (V := X) hr (reduceField (sd p.q).r (restrictField X (T x)))
    rw [N21_2.restrictField_self] at e1
    unfold code
    rw [N21_2.restrictField_self]
    exact e1
  have h5 : reduceField (sd p.q).r (Ts x) =
      reduceField (sd p.q).r (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (code (sd p.q).r X (T x))) := by
    have h6 : reduceField (sd p.q).r (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (code (sd p.q).r X (T x))) =
        reduceField (sd p.q).r (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (T x)) :=
      reduce_pull_congr hr hXne hφd hφi hφm continuousOn_const h4
    have h7 : pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (T x) =
        pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun ζ => β ((R : ℂ) * ζ)) x.2.rep := by
      exact N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := X) (W := Y) (f := fun ζ => ζ) (a := β)
        (g := fun ζ => (R : ℂ) * ζ) (b := fun _ => 0) differentiableOn_id (injOn_id _)
        (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) (hβc.mono hXε) hφd hφi hφm continuousOn_const
        x.2.rep |>.trans (N21_2Fin.pullAdd_congr_window x.2.rep (fun _ _ => rfl) (fun _ _ => add_zero _))
    have h8 : Ts x = shift (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun ζ => β ((R : ℂ) * ζ)) x.2.rep)
        (j * (sd p.q).r) := by
      rw [← pull_const_shift]
      exact (N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := Y) (W := Y) (f := fun ζ => (R : ℂ) * ζ)
        (a := fun ζ => β ((R : ℂ) * ζ)) (g := fun ζ => ζ) (b := fun _ => j * (sd p.q).r) hφd hφi
        (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) (hβc.comp (by fun_prop) fun v hv => hXε (hφm hv))
        differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const x.2.rep).symm
    rw [h6, h7, h8, reduce_shift_mul]
  have h9 : N79_1Angle.read hq hG 0 c w d e (code (sd p.q).r X (T x)) = N79_1Angle.read hq hG 0 c w d e (T x) :=
    read_congr hq hG 0 _ _ _ _ hXne h4
  rw [hray, hrd, read_congr hq hG 0 _ _ _ _ hYne h5, h1, h9]

/-- **The disk ray of the rescaled field is the rescaled exit curve of the plane field.** -/
theorem partDisk_all (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q)) :
    PartDisk p w ⟨hp.1.1, hp.1.2⟩ hG := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  let Lc : ℚ × ℚ → ℚ → ℂ → ℂ := fun c ε => Classical.epsilon fun L =>
    DifferentiableOn ℂ L (ball (ratC c) (ε : ℝ)) ∧ ∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (L z) = z
  have key : ∀ᵐ x ∂entrance (planeSeed p), ∀ (R : ℕ) (c : ℚ × ℚ) (d e ε : ℚ) (i : ℕ) (k m j : ℤ),
      0 < R → (d : ℝ) < e → (e : ℝ) < ε → w i ∈ ball (ratC c) (d : ℝ) →
      ball (ratC c / (R : ℂ)) ((ε : ℝ) / R) ⊆ D → DifferentiableOn ℂ (Lc c ε) (ball (ratC c) (ε : ℝ)) →
      ∀ ψ : DiskField,
        restrictField (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) ψ =
          pullAdd (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) (fun ζ => (R : ℂ) * ζ)
            (fun ζ => -(planeSeed p).A * (Lc c ε ((R : ℂ) * ζ)).im +
              ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi))) + j * (sd p.q).r) x.2.rep →
        N79_1RadialRay.ray p.q 0 0 (win (ball (ratC c / (R : ℂ)) ((d : ℝ) / R)))
            (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) (win (ball (ratC c / (R : ℂ)) ((ε : ℝ) / R)))
            (w i / (R : ℂ)) ψ =
          (rd hq hG (w i) (ratC c) d e (pullAdd (win (ball (ratC c) (e : ℝ))) (fun ζ => ζ)
            (fun ζ => -(planeSeed p).A * (Lc c ε ζ).im +
              ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi)))) x.2.rep)).map
                (dilation ((R : ℝ)⁻¹)) := by
    simp only [ae_all_iff]
    intro R c d e ε i k m j hR hde heε hw hD hL
    have h := ae_disk_one p hp hq hG (w i) (R := (R : ℝ)) (by exact_mod_cast hR) (ratC c) d e ε hde heε hw
      (by simpa only [Complex.ofReal_natCast] using hD) (Lc c ε) hL
      ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi))) j
    simpa only [Complex.ofReal_natCast] using h
  filter_upwards [key] with x hx
  intro R hR c d e ε i hd hde heε hw h0 hD lg m j ψ hlg hexp hψ
  have hdeR : (d : ℝ) < e := by exact_mod_cast hde
  have heεR : (e : ℝ) < ε := by exact_mod_cast heε
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hL := Classical.epsilon_spec (p := fun L : ℂ → ℂ =>
    DifferentiableOn ℂ L (ball (ratC c) (ε : ℝ)) ∧ ∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (L z) = z)
    ⟨lg, hlg, hexp⟩
  change DifferentiableOn ℂ (Lc c ε) _ ∧ ∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (Lc c ε z) = z at hL
  have hwε : w i ∈ ball (ratC c) (ε : ℝ) := ball_subset_ball (hdeR.trans heεR).le hw
  have h1 : ∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (lg z - Lc c ε z) = 1 := by
    intro z hz
    rw [Complex.exp_sub, hexp z hz, hL.2 z hz, div_self]
    rw [← hexp z hz]
    exact Complex.exp_ne_zero _
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (h1 _ hwε)
  have him : ∀ z ∈ ball (ratC c) (ε : ℝ), (lg z).im = (Lc c ε z).im + (k : ℝ) * (2 * Real.pi) := by
    have h2 : ∀ z ∈ ball (ratC c) (ε : ℝ), (lg z - Lc c ε z).im - (k : ℝ) * (2 * Real.pi) = 0 := by
      refine IGBlueprint.Lib.N79_1FollowedTransfer.eq_zero_of_exp (convex_ball _ _).isPreconnected
        (h := fun z => (lg z - Lc c ε z).im - (k : ℝ) * (2 * Real.pi)) ?_ ?_ hwε ?_
      · exact (Complex.continuous_im.comp_continuousOn (hlg.continuousOn.sub hL.1.continuousOn)).sub
          continuousOn_const
      · intro z hz
        have h3 : (lg z - Lc c ε z).re = 0 := by
          have := congrArg norm (h1 z hz)
          rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
          exact this
        have h4 : ((((lg z - Lc c ε z).im - (k : ℝ) * (2 * Real.pi) : ℝ)) : ℂ) * Complex.I =
            (lg z - Lc c ε z) - (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          apply Complex.ext <;> simp [h3]
        rw [h4, Complex.exp_sub, h1 z hz, Complex.exp_int_mul_two_pi_mul_I, div_one]
      · rw [hk]
        simp
    intro z hz
    have := h2 z hz
    rw [Complex.sub_im] at this
    linarith
  have hsub : ball (ratC c) (e : ℝ) ⊆ ball (ratC c) (ε : ℝ) := ball_subset_ball heεR.le
  have hψ' := hψ.trans (N21_2Fin.pullAdd_congr_window x.2.rep
    (V := win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) (g := fun ζ => (R : ℂ) * ζ)
    (b := fun ζ => -(planeSeed p).A * (Lc c ε ((R : ℂ) * ζ)).im +
      ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi))) + j * (sd p.q).r)
    (fun _ _ => rfl) (fun ζ hζ => by
      rw [N79_1.points_disc, mem_ball_iff_norm] at hζ
      have hz : (R : ℂ) * ζ ∈ ball (ratC c) (ε : ℝ) := by
        refine hsub ?_
        rw [mem_ball_iff_norm, show (R : ℂ) * ζ - ratC c = (R : ℂ) * (ζ - ratC c / R) by field_simp,
          norm_mul, Complex.norm_natCast, ← lt_div_iff₀' hR0]
        exact hζ
      change -(planeSeed p).A * (lg ((R : ℂ) * ζ)).im + m * (planeSeed p).r + j * (sd p.q).r = _
      rw [him _ hz]
      ring))
  have hc : cfield p lg m x.2.rep (win (ball (ratC c) (e : ℝ))) =
      pullAdd (win (ball (ratC c) (e : ℝ))) (fun ζ => ζ)
        (fun ζ => -(planeSeed p).A * (Lc c ε ζ).im +
          ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi)))) x.2.rep := by
    refine N21_2Fin.pullAdd_congr_window x.2.rep (fun _ _ => rfl) fun ζ hζ => ?_
    rw [N79_1.points_disc] at hζ
    change -(planeSeed p).A * (lg ζ).im + m * (planeSeed p).r = _
    rw [him _ (hsub hζ)]
    ring
  rw [hc]
  exact hx R c d e ε i k m j hR hdeR heεR hw hD hL.1 ψ hψ'

end

end IGBlueprint.Lib.N79_1ForP
end

section
/-!
# The plane flow line is followed by short disk rays

`partFollow_all`: at every time the plane line is followed near that time by a short ray of the disk field from a
seed of any dense sequence.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric

namespace IGBlueprint.Lib.N79_1ForP

open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- The clause of following, for good parameters, a dense sequence of seeds and the plane graph property. -/
theorem partFollow_all (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q)) (hw : DenseRange w) :
    PartFollow p w :=
  partFollow_of p w hp hG (partMerge_all p w hp hG hw) (partDisk_all p w hp hG)

end IGBlueprint.Lib.N79_1ForP
end
