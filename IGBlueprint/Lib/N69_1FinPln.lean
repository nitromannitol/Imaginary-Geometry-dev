import IGBlueprint.Lib.N69_1FinBk2
import IGBlueprint.Lib.N69_1FinLiv
import IGBlueprint.Lib.N48_1FinSame
import IGBlueprint.Lib.N40_4FinHld

/-!
# Node 69.1: the line of an angle in all gaps of the plane

`dil_field`: the field of the scaled lens is the scaled field. `plnStep`: almost surely, in each gap of the sector and for each scale which puts one of countably
many points on the unit circle, the field of the gap has a given almost sure property, and the line of the angle `θ` in the gap is the path `wayG` of
this field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_7Fin (LiftOK dil)
open IGBlueprint.StrictPlan (line beforeGap follows throughGap)
open IGBlueprint.Lib.N40_4Fin (walls Stm40_4)
open IGBlueprint.Lib.N48_4Fin (sgn)

variable {K r : ℝ} {p : Seed} {l : Lens} {d : Walls}

/-! ### The scaled lens -/

theorem argument_lim (hv : l.valid) {z : ℂ} (hz : z ∈ H) : Tendsto (l.turn z) (𝓝[≠] z) (𝓝 (l.argument z)) := by
  obtain ⟨Θ, hΘ⟩ := N48_1Fin.lens_diag hv
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  rw [N29_7Fin.argument_eq rfl hΘ hz]
  have h1 : Tendsto (fun w => Θ (z, w)) (𝓝[≠] z) (𝓝 (Θ (z, z))) := by
    have hzz : ((z, z) : ℂ × ℂ) ∈ H ×ˢ H := ⟨hz, hz⟩
    have h2 := (hΘ.cont.continuousAt ((ho.prod ho).mem_nhds hzz)).tendsto
    exact (h2.comp (Continuous.prodMk_right z).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with w hw hwH
  exact (hΘ.eq (z, w) ⟨hz, hwH⟩ (Ne.symm hw)).symm

theorem dil_argument (hv : l.valid) (hr : 0 < r) {z : ℂ} (hz : z ∈ H) : (dil l r).argument z = l.argument (r * z) := by
  have h1 := argument_lim hv (dil_maps hr hz)
  have h2 : Tendsto (fun w : ℂ => (r : ℂ) * w) (𝓝[≠] z) (𝓝[≠] ((r : ℂ) * z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((continuous_const_mul (r : ℂ)).tendsto z |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w hw h => hw (dil_inj hr h))
  exact (h1.comp h2).limUnder_eq

theorem comp_sub {G U : Set ℂ} (h : IsComp G U) : U ⊆ G := by
  obtain ⟨z, hz, rfl⟩ := h; exact connectedComponentIn_subset _ _

/-- What is used of the map of a gap. -/
structure Mp (l : Lens) : Prop where
  val : l.valid
  diff : DifferentiableOn ℂ l.project H
  inj : InjOn l.project H

theorem Gd.mp (h : Gd p d) (hl : l.occupied p d) : Mp l := by
  have hL := h.lift hl
  refine ⟨hl.1.1, Complex.differentiable_exp.comp_differentiableOn hL.diff, fun x hx y hy e => ?_⟩
  exact hL.inj (N29_7Fin.H_sub hx) (N29_7Fin.H_sub hy) (h.inj (comp_sub hl.1.2.1 (hL.maps hx)) (comp_sub hl.1.2.1 (hL.maps hy)) e)

theorem dil_field (h : Mp l) (hr : 0 < r) (f : PlaneField) : (dil l r).field p 0 f = dilF r (l.field p 0 f) := by
  have hL := (N34_5FinDsk.lift_conf h.val).1
  have hc : ContinuousOn l.liftMap H := hL.continuousOn
  have e := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) (f := l.project) (g := fun z : ℂ => (r : ℂ) * z)
    (a := fun z => 0*p.σ - (p.A+p.σ)*(l.liftMap z).im - p.b*(l.liftMap z).re - p.σ*l.argument z) (b := fun _ => 0)
    h.diff h.inj (fun _ _ => trivial) (by
      have h1 := (lens_arg2 h.val).1
      have h2 : ContinuousOn (fun z => (l.liftMap z).im) H := Complex.continuous_im.comp_continuousOn hc
      have h3 : ContinuousOn (fun z => (l.liftMap z).re) H := Complex.continuous_re.comp_continuousOn hc
      exact ((continuousOn_const.sub (continuousOn_const.mul h2)).sub (continuousOn_const.mul h3)).sub (continuousOn_const.mul h1))
    (by fun_prop) (dil_inj hr).injOn (dil_maps hr) continuousOn_const f
  show _ = pullAdd hWin _ _ (pullAdd hWin _ _ f)
  rw [e]
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) f
  · show Complex.exp ((dil l r).liftMap z) = Complex.exp (l.liftMap (r * z)); rw [N29_7Fin.liftMap_dil]
  · show _ = _ + (0 : ℝ)
    rw [N29_7Fin.liftMap_dil, dil_argument h.val hr hz, add_zero]

/-! ### The line in one gap -/

/-- The plan of one angle. -/
abbrev one (θ : ℝ) : StrictPlan := ⟨θ, []⟩

theorem one_valid {θ : ℝ} (hθ : θ ∈ strictAngles) : (one θ).valid := ⟨hθ, fun j hj => absurd hj (by simp)⟩

/-- **The piece of the line in a gap is the own path.** -/
theorem one_follows {θ : ℝ} {h : PlaneField} {T : ℕ → OwnTest} (hf : follows (one θ) p l h T) :
    ((gst p.q (l.field p 0 h)).run p.q [(θ, T 0)]).past = l.traversal (line (one θ) p h).packedLine := hf.2.2

theorem trav_finish {θ : ℝ} {h : PlaneField} (hv : l.valid) (hL : ProperLine (line (one θ) p h).pos) (hc : l.crosses (line (one θ) p h).packedLine) :
    (l.traversal (line (one θ) p h).packedLine).finish = pole := by
  obtain ⟨S, S', C⟩ := crs_of hv hL hc
  have h1 := N40_4Fin.piece hv hL C ⟨C.lt, le_rfl⟩
  rw [← C.exit] at h1
  exact h1.finish.trans (N40_4Fin.gam_end hv C)

/-- The scale of a point. -/
def nr (w : ℂ) : Ioi (0 : ℝ) := by classical exact ⟨if w = 0 then 1 else ‖w‖, by
  show (0 : ℝ) < _; split_ifs with h; exacts [one_pos, norm_pos_iff.2 h]⟩

theorem nr_eq {w : ℂ} (hw : w ∈ H) : (nr w : ℝ) = ‖w‖ := by
  classical
  have : w ≠ 0 := fun h => by rw [h] at hw; exact lt_irrefl (0 : ℝ) hw
  exact ite_eq_right this

theorem meas_nr : Measurable nr := by
  classical
  exact (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_norm).subtype_mk

theorem scale_mem {l : Lens} {w w' : ℂ} (hw' : w' ∈ H) : (dil l ‖w'‖).liftMap ((‖w'‖ : ℂ)⁻¹ * w) = l.liftMap w := by
  have h0 : ‖w'‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by rw [h] at hw'; exact lt_irrefl (0 : ℝ) hw'
  rw [N29_7Fin.liftMap_dil, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h0), one_mul]

theorem nm_pos {w : ℂ} (hw : w ∈ H) : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h] at hw; exact lt_irrefl (0 : ℝ) hw

theorem pt_ne {w : ℂ} (hw : w ∈ H) : pt w ≠ pt 0 := fun h => by
  rw [OnePoint.coe_injective h] at hw; exact lt_irrefl (0 : ℝ) hw

/-- The points which refute the statement. -/
def Bad (S : Set ℂ) (N : Set HField) (G : HField → Curve) : Set (Pts × HField × ℂ) :=
  {q | q.1.2.2 ∈ S ∧ (dilF (nr q.1.2.1) q.2.1 ∈ N ∨ (q.1.1.2 = q.2.2 ∧
    pt (((nr q.1.2.1 : ℝ) : ℂ)⁻¹ * q.1.1.1) ∉ (G (dilF (nr q.1.2.1) q.2.1)).trace))}

theorem meas_scaled : Measurable fun q : ℂ × ℂ => pt (((nr q.2 : ℝ) : ℂ)⁻¹ * q.1) := by
  have h : Measurable fun w : ℂ => ((nr w : ℝ) : ℂ)⁻¹ := (Complex.measurable_ofReal.comp (measurable_subtype_coe.comp meas_nr)).inv
  exact OnePoint.continuous_coe.measurable.comp ((h.comp measurable_snd).mul measurable_fst)

theorem meas_scF : Measurable fun q : ℂ × HField => dilF (nr q.1) q.2 := by
  have h : Measurable fun q : ℂ × HField => (q.2, nr q.1) := measurable_snd.prodMk (meas_nr.comp measurable_fst)
  have h2 := measurable_dilF.comp h
  have e : (fun q : HField × Ioi (0 : ℝ) => dilF q.2 q.1) ∘ (fun q : ℂ × HField => (q.2, nr q.1)) = fun q : ℂ × HField => dilF (nr q.1) q.2 :=
    funext fun q => by rw [Function.comp_apply]
  rwa [e] at h2

theorem meas_bad {S : Set ℂ} (hS : S.Countable) {N : Set HField} (hN : MeasurableSet N) {G : HField → Curve} (hG : Measurable G) :
    MeasurableSet (Bad S N G) := by
  have m2 : MeasurableSet {q : ℂ × HField | dilF (nr q.1) q.2 ∈ N} := meas_scF hN
  have m4 : MeasurableSet {q : (ℂ × ℂ) × HField | pt (((nr q.1.2 : ℝ) : ℂ)⁻¹ * q.1.1) ∈ (G (dilF (nr q.1.2) q.2)).trace} :=
    ((meas_scaled.comp measurable_fst).prodMk (hG.comp (meas_scF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
      N43_4Fin.measurableSet_mem_trace
  have p0 : Measurable fun q : Pts × HField × ℂ => q.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have p1 : Measurable fun q : Pts × HField × ℂ => q.1.1.1 := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have p2 : Measurable fun q : Pts × HField × ℂ => q.2.1 := measurable_fst.comp measurable_snd
  have m5 : MeasurableSet {q : Pts × HField × ℂ | q.1.1.2 = q.2.2} :=
    measurableSet_eq_fun (measurable_snd.comp (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_snd)
  have m6 : MeasurableSet {q : Pts × HField × ℂ | q.1.2.2 ∈ S} :=
    (measurable_snd.comp (measurable_snd.comp measurable_fst)) hS.measurableSet
  have a1 := (p0.prodMk p2) m2
  have a2 := ((p1.prodMk p0).prodMk p2) m4
  exact m6.inter (a1.union (m5.inter a2.compl))

/-- What holds in a scaled gap. -/
def GoodAt (l : Lens) (N : Set HField) (G : HField → Curve) : Set (ℂ × HField) :=
  {z | z.2 ∉ N ∧ pull l z.1 ∈ insert (pt 0) (G z.2).trace}

theorem meas_goodAt (hv : l.valid) {N : Set HField} (hN : MeasurableSet N) {G : HField → Curve} (hG : Measurable G) :
    MeasurableSet (GoodAt l N G) := by
  have q1 : MeasurableSet {z : ℂ × HField | pull l z.1 = pt 0} := ((meas_pull hv).comp measurable_fst) (measurableSet_singleton _)
  have q2 : MeasurableSet {z : ℂ × HField | pull l z.1 ∈ (G z.2).trace} :=
    (((meas_pull hv).comp measurable_fst).prodMk (hG.comp measurable_snd)) N43_4Fin.measurableSet_mem_trace
  exact (measurable_snd hN).compl.inter (q1.union q2)

theorem pull_trav {q : Passage} (hv : l.valid) (hL : ProperLine q.pos) (hc : l.crosses q.packedLine) (s : ℝ) :
    pull l (q.pos s) ∈ insert (pt 0) (l.traversal q.packedLine).trace := by
  classical
  by_cases hs : pt (N29_5Fin.pk (q.pos s)) ∈ closure l.room
  · obtain ⟨S, S', C⟩ := crs_of hv hL hc
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt s
    unfold pull
    rw [ite_eq_left hs]
    rw [← N29_5Fin.lineArc_mid ht] at hs ⊢
    exact Or.inr (by rw [C.whole hv hL]; exact ⟨t, (C.mem t (Ioo_subset_Icc_self ht)).1 hs, rfl⟩)
  · unfold pull
    rw [ite_eq_right hs]; exact Or.inl rfl

/-- **One gap, one scale.** -/
theorem one_gap {θ : ℝ} {d : Walls} {J : Measure PlaneField} [IsProbabilityMeasure J] (hl : l.occupied p d) (hgap : HasLawOn J (l.field p 0) (gapHeights p.q).law ∧
      throughGap (one θ) p l J)
    (hL : ∀ᵐ y ∂J, ProperLine (line (one θ) p y).pos ∧ visitsGaps p d (line (one θ) p y).packedLine)
    {z : PlaneField → ℂ} {s : ℝ} (hz : z = fun y => (line (one θ) p y).pos s) (hzm : AEMeasurable z J) {N : Set HField} (hN : MeasurableSet N)
    (hN0 : ∀ᵐ g ∂(gapHeights p.q).law, g ∉ N) {G : HField → Curve} (hG : Measurable G)
    (hGa : ∀ᵐ g ∂(gapHeights p.q).law, ∀ T : OwnTest, ((gst p.q g).run p.q [(θ, T)]).past.finish = pole → ((gst p.q g).run p.q [(θ, T)]).past = G g) :
    ∀ᵐ y ∂J, (z y, l.field p 0 y) ∈ GoodAt l N G := by
  obtain ⟨h1, κ, hκ, h3⟩ := hgap
  have hv := hl.1.1
  refine given_all hκ ((hzm.prodMk h1.1).nullMeasurable (meas_goodAt hv hN hG)) ?_
  filter_upwards [ae_of_ae_map hκ.1 h3, given_fib hκ (q := fun z => ProperLine (line (one θ) p z).pos ∧
    visitsGaps p d (line (one θ) p z).packedLine) hL] with y ⟨⟨b1, b2⟩, T, hT, b3⟩ b4
  have h5 := hN0.and hGa
  rw [← b2] at h5
  filter_upwards [b3, b4, ae_of_ae_map b1 h5] with x c1 c2 c3
  have hc := c2.2.1 _ hl
  have e0 := one_follows c1
  have e1 := c3.2 (T 0) (by rw [e0]; exact trav_finish hv c2.1 hc)
  refine ⟨c3.1, ?_⟩
  show pull l (z x) ∈ insert (pt 0) (G (l.field p 0 x)).trace
  rw [← e1, e0, hz]
  exact pull_trav hv c2.1 hc s

/-- **One gap, all scales.** -/
theorem all_scales {θ : ℝ} {d : Walls} {J : Measure PlaneField} [IsProbabilityMeasure J] (hm : Mp l) (hL0 : LiftOK l) (hl : l.occupied p d)
    (hgap : ∀ l' : Lens, l'.occupied p d → HasLawOn J (l'.field p 0) (gapHeights p.q).law ∧ throughGap (one θ) p l' J)
    (hL : ∀ᵐ y ∂J, ProperLine (line (one θ) p y).pos ∧ visitsGaps p d (line (one θ) p y).packedLine)
    {z : PlaneField → ℂ} {s : ℝ} (hz : z = fun y => (line (one θ) p y).pos s) (hzm : AEMeasurable z J) {S : Set ℂ} (hS : S.Countable)
    {N : Set HField} (hN : MeasurableSet N)
    (hN0 : ∀ᵐ g ∂(gapHeights p.q).law, g ∉ N) {G : HField → Curve} (hG : Measurable G)
    (hGa : ∀ᵐ g ∂(gapHeights p.q).law, ∀ T : OwnTest, ((gst p.q g).run p.q [(θ, T)]).past.finish = pole → ((gst p.q g).run p.q [(θ, T)]).past = G g) :
    ∀ᵐ y ∂J, ∀ w ∈ H, ∀ w' ∈ H, (((w, l.liftMap w), (w', l.liftMap w')), l.field p 0 y, z y) ∉ Bad S N G := by
  have hcount : {w' | w' ∈ H ∧ l.liftMap w' ∈ S}.Countable :=
    MapsTo.countable_of_injOn (f := l.liftMap) (fun w hw => hw.2) (hL0.inj.mono fun w hw => N29_7Fin.H_sub hw.1) hS
  have h1 : ∀ w' ∈ {w' | w' ∈ H ∧ l.liftMap w' ∈ S}, ∀ᵐ y ∂J, (z y, dilF ‖w'‖ (l.field p 0 y)) ∈ GoodAt (dil l ‖w'‖) N G := by
    intro w' hw'
    have hr := nm_pos hw'.1
    have hl' := occupied_dil hr hl
    refine (one_gap hl' (hgap _ hl') hL hz hzm hN hN0 hG hGa).mono fun y hy => ?_
    rwa [dil_field hm hr] at hy
  filter_upwards [(ae_ball_iff hcount).2 h1] with y hy w hw w' hw' hwB
  obtain ⟨b1, b2⟩ := hwB
  obtain ⟨c1, c2⟩ := hy w' ⟨hw', b1⟩
  simp only [nr_eq hw'] at b2
  have hr := nm_pos hw'
  rcases b2 with b2 | ⟨b2, b3⟩
  · exact c1 b2
  · have h2 : ((‖w'‖ : ℂ)⁻¹ * w) ∈ H := by
      have := dil_maps (inv_pos.2 hr) hw
      simpa using this
    have c3 : pull (dil l ‖w'‖) (z y) ∈ insert (pt 0) (G (dilF ‖w'‖ (l.field p 0 y))).trace := c2
    rw [← show l.liftMap w = z y from b2, ← scale_mem (l := l) (w := w) hw', pull_lift (occupied_dil hr hl).1.1 h2] at c3
    exact c3.elim (pt_ne h2) b3

/-- **The line of an angle in all gaps of the sector.** -/
theorem plnStep (h404 : Stm40_4) {θ : ℝ} (hθ : θ ∈ strictAngles) (hp : p.sector K) {S : Set ℂ} (hS : S.Countable)
    {G : HField → Curve} (hG : Measurable G) {Φ : HField → Prop} (hΦ : ∀ᵐ g ∂(gapHeights p.q).law, Φ g)
    (hGa : ∀ᵐ g ∂(gapHeights p.q).law, ∀ T : OwnTest, ((gst p.q g).run p.q [(θ, T)]).past.finish = pole → ((gst p.q g).run p.q [(θ, T)]).past = G g) :
    ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → ∀ w' ∈ H, l.liftMap w' ∈ S →
      Φ (dilF ‖w'‖ (l.field p 0 (sectorField p x))) ∧ ∀ s : ℚ, ∀ w ∈ H, l.liftMap w = (line (one θ) p (sectorField p x)).pos s →
        pt ((‖w'‖ : ℂ)⁻¹ * w) ∈ (G (dilF ‖w'‖ (l.field p 0 (sectorField p x)))).trace := by
  have := prob_wp hp
  have h403 := N40_3Fin.n40_3_rep
  have hu := one_valid hθ
  obtain ⟨-, hvis, J, hJ, hgap⟩ := h404 K p {one θ} hp (countable_singleton _) (by rintro _ rfl; exact hu)
  have hfib : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ᵐ y ∂J d, ProperLine (line (one θ) p y).pos ∧ visitsGaps p d (line (one θ) p y).packedLine :=
    ae_fib hp hJ (q := fun d y => ProperLine (line (one θ) p y).pos ∧ visitsGaps p d (line (one θ) p y).packedLine) (by
      filter_upwards [ae_fct h403 hp hu, hvis] with x a1 a2
      exact ⟨a1.1.line, a2.2 _ rfl⟩)
  have hpr : ∀ᵐ d ∂(wpField p.r).map (walls p), IsProbabilityMeasure (J d) := hJ.2.2.2.1
  obtain ⟨N, hN, hNm, hN1⟩ := exists_measurable_superset_of_null (ae_iff.1 hΦ)
  have hN0 : ∀ᵐ g ∂(gapHeights p.q).law, g ∉ N := measure_eq_zero_iff_ae_notMem.1 hN1
  have key : ∀ s : ℚ, ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → ∀ w ∈ H, ∀ w' ∈ H,
      (((w, l.liftMap w), (w', l.liftMap w')), l.field p 0 (sectorField p x), (line (one θ) p (sectorField p x)).pos s) ∉ Bad S N G := by
    intro s
    have hz := aem_pos h403 hp hu (s : ℝ)
    refine lens_back2 hp hJ hz (meas_bad hS hNm hG) ?_
    have hzJ : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ᵐ y ∂J d, (line (one θ) p y).pos s = hz.mk _ y :=
      ae_fib hp hJ (q := fun _ y => (line (one θ) p y).pos s = hz.mk _ y) (ae_of_ae_map (aem_sector hp) hz.ae_eq_mk)
    filter_upwards [hgap, hfib, hpr, hzJ, ae_gd hp] with d a1 a2 a3 a4 a5 l hl hls
    exact all_scales (Gd.mp a5 hl) (a5.lift hl) hl (fun l' hl' => ⟨(a1.2 l' hl').1, (a1.2 l' hl').2 _ rfl⟩) a2 rfl ⟨_, hz.measurable_mk, a4⟩ hS hNm hN0 hG hGa
  filter_upwards [ae_all_iff.2 key] with x hx l hl hls w' hw' hS'
  constructor
  · by_contra hn
    refine hx 0 l hl hls w' hw' w' hw' ⟨hS', Or.inl ?_⟩
    simp only [nr_eq hw']; exact hN hn
  · intro s w hw he
    by_contra hn
    refine hx s l hl hls w hw w' hw' ⟨hS', Or.inr ⟨he, ?_⟩⟩
    simp only [nr_eq hw']; exact hn

end IGBlueprint.Lib.N69_1Fin
