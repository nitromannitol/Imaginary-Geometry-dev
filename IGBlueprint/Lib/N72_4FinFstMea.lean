import IGBlueprint.Lib.N72_4FinFstLaw
import IGBlueprint.Lib.N27_4FinPock
import IGBlueprint.Lib.N65_1FinArmAvo
import IGBlueprint.Lib.N4_5ConditionalAll

/-!
# Node 72.4, part 5: the field of the pocket as a measurable function

`sca μ r c`: the scale `a` for which the jump `μ` is seen at `-1` from the point over `r`. `exists_sees`: the pocket in this scale. `frdM`: the turned field of the pocket as a
measurable function of the first line and its field. `frd_ae`: for almost every sample of the first line it is the field of a pocket, and its law is that of the chord word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N5_3Fin

variable {k b r μ : ℝ} {c : Curve} {w : Word}

/-- The place of the jump `μ`, in the coordinate where `r` is over `1`. -/
def plc (μ r : ℝ) (c : Curve) : ℝ := ⨆ t : ℚ, if (0:ℝ) < t ∧ (t:ℝ) < 1 ∧ (coordOf (markChart .right r c) (t:ℝ)).re < μ then (t:ℝ) else 0

theorem measurable_plc (μ r : ℝ) : Measurable (plc μ r) := by
  refine Measurable.iSup fun t => ?_
  have h1 : Measurable fun c : Curve => (coordOf (markChart .right r c) ((t:ℝ):ℂ)).re :=
    Complex.measurable_re.comp (measurable_mark_coord .right r measurable_id measurable_const)
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_lt h1 measurable_const))

/-- The curves for which the pocket exists. -/
def Rm (r : ℝ) : Set Curve := {c | Good c ∧ Disjoint c.trace {realPt r}}

theorem measurableSet_rm (r : ℝ) : MeasurableSet (Rm r) := measurableSet_goodCurve.inter (N6_3Fin.measurableSet_miss isClosed_singleton)

theorem argOf_pos {x a : ℝ} (ha : 0 < a) {v : ℂ} (h : ArgOf x v) : ArgOf x ((a:ℂ) * v) := by
  refine ⟨mul_ne_zero (by exact_mod_cast ha.ne') h.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  nth_rw 1 [h.2]; push_cast; ring

/-- The argument in a scaled pocket. -/
theorem arg_sca {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c) (hs : q.side = p.side) {a : ℝ} (ha : 0 < a)
    (h : ∀ z ∈ closure half, q.chart z = p.chart (dilation a z)) {z : ℂ} (hz : z ∈ QuantumZipper.H) : p.arg (a * z) = q.arg z := by
  obtain ⟨f1, f2, f3, -, f5⟩ := N4_5J.pocket_facts hp
  obtain ⟨g1, g2, g3, -, g5⟩ := N4_5J.pocket_facts hq
  have hcp := hp.2.2.2.2.2.2.2.2.2
  have hcq := hq.2.2.2.2.2.2.2.2.2
  have hm : MapsTo (fun z : ℂ => (a:ℂ) * z) QuantumZipper.H QuantumZipper.H := fun z hz => by
    show 0 < ((a:ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos ha hz
  have hco : ContinuousOn (fun z : ℂ => p.arg (a * z)) QuantumZipper.H := f5.comp (by fun_prop) hm
  have hder : ∀ z ∈ QuantumZipper.H, ArgOf (p.arg (a * z)) (deriv (localCoord q.chart) z) := fun z hz => by
    have h1 : localCoord q.chart =ᶠ[𝓝 z] fun y => localCoord p.chart (a * y) := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with y hy
      show value (q.chart (pt y)) = value (p.chart (pt _))
      rw [h _ (N6_1.pt_mem_closure_half' (show (0:ℝ) < y.im from hy).le), PocketExist.dilation_pt]
    rw [h1.deriv_eq, deriv_comp_mul_left, smul_eq_mul]
    exact argOf_pos ha (hcp.1.2 _ (hm hz))
  obtain ⟨x, hx⟩ : ∃ x, x ∈ p.side.ray := ⟨_, mem_base_ray one_pos⟩
  have hax : a * x ∈ p.side.ray := by
    have h1 : 0 < p.side.sign * x := hx
    show 0 < p.side.sign * (a * x); nlinarith
  have t1 : Tendsto (fun z : ℂ => p.arg (a * z)) (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 0) := by
    refine (hcp.2 _ hax).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : ContinuousAt (fun z : ℂ => (a:ℂ) * z) x := by fun_prop
      have h2 := this.tendsto
      rw [← Complex.ofReal_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using hm hy
  have t2 : Tendsto q.arg (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 0) := hcq.2 _ (hs ▸ hx)
  have t3 := t1.sub t2
  rw [sub_zero] at t3
  have hne : (𝓝[QuantumZipper.H] (x:ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [N27_4Fin.closure_upper]; show (0:ℝ) ≤ ((x:ℝ):ℂ).im; simp
  have t4 : Tendsto (fun y : ℂ => p.arg (a * y) - q.arg y) (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 (p.arg (a * z) - q.arg z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact N29_1.arg_lifts_sub_const (convex_halfSpace_im_gt 0).isPreconnected hco g5 (fun t ht => ⟨hder t ht, hcq.1.2 t ht⟩) hz hy
  linarith [tendsto_nhds_unique t4 t3]

/-- The scale. -/
def sca (μ r : ℝ) (c : Curve) : ℝ := 1 - plc μ r c

/-- **The pocket in the scale of the jump.** -/
theorem exists_sees (hc : c ∈ Rm r) (hμ : 0 < μ) (hr : μ < r) : 0 < sca μ r c ∧ ∃ q ρ, Sees r μ c q ρ ∧ ∀ z ∈ QuantumZipper.H,
    coordOf (markChart .right r c) (sca μ r c * z + 1) = qch q ρ z ∧ argObs .right (markChart .right r c) (sca μ r c * z + 1) = qar q ρ z := by
  obtain ⟨hg, hd⟩ := hc
  have hr0 : 0 < r := hμ.trans hr
  have hn : realPt (Side.right.sign * r) ∉ c.trace := by
    show realPt (1 * r) ∉ _; rw [one_mul]; exact disjoint_right.1 hd rfl
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hn
  obtain ⟨hs, hF⟩ := markChart_spec hg hr0 hp
  set F := markChart .right r c with hFd
  obtain ⟨hpo, -, hp1, -⟩ := hp
  have hray : ∀ {z : ℝ}, 0 < z → z ∈ p.side.ray := fun {z} hz => by rw [hs]; show 0 < (1:ℝ) * z; linarith
  have hreal := (N5_2L.pocket_chart hpo).2.2.2.2
  have h1 : p.atReal 1 = r := by
    have h2 : p.chart (realPt 1) = realPt r := by
      have := hp1; rw [hs] at this
      simpa [Side.sign] using this
    show (value (p.chart (realPt 1))).re = r
    rw [h2]; exact Complex.ofReal_re r
  have hco : ∀ {z : ℂ}, 0 ≤ z.im → coordOf F z = localCoord p.chart z := fun {z} hz => by
    rw [coordOf_eq _ hz]
    show value (N3_2.fillChart F (pt z)) = value (p.chart (pt z))
    rw [hF (N6_1.pt_mem_closure_half' hz)]
  have hcr : ∀ {t : ℝ}, 0 < t → (coordOf F (t:ℂ)).re = p.atReal t := fun {t} ht => by rw [hco (by simp)]; rfl
  have hm := N5_2Fin.atReal_mono hpo
  -- the place
  set u := plc μ r c with hu
  have hbd : BddAbove (range fun t : ℚ => if (0:ℝ) < t ∧ (t:ℝ) < 1 ∧ (coordOf F (t:ℝ)).re < μ then (t:ℝ) else 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    show (if _ then _ else _) ≤ (1:ℝ)
    split_ifs with h <;> [exact h.2.1.le; exact zero_le_one]
  have u0 : 0 ≤ u := by
    refine (?_ : (0:ℝ) ≤ _).trans (le_ciSup hbd 0)
    show (0:ℝ) ≤ if _ then _ else _
    split_ifs with h <;> [exact h.1.le; exact le_rfl]
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η, 0 < η ∧ η < 1 ∧ ∀ t, 1 - η < t → t < 1 → μ < p.atReal t := by
    obtain ⟨d, -, hd⟩ := atReal_deriv hpo (hray one_pos)
    have h2 : ∀ᶠ t in 𝓝 (1:ℝ), μ < p.atReal t := hd.continuousAt.eventually (lt_mem_nhds (by rw [h1]; exact hr))
    obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨min η (1/2), lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num), fun t h4 h5 => h3 ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left η (1/2)]
  have u1 : u ≤ 1 - η := by
    refine ciSup_le fun t => ?_
    split_ifs with h
    · by_contra h2
      have h3 := hη t (not_le.1 h2) h.2.1
      rw [← hcr h.1] at h3; exact lt_asymm h3 h.2.2
    · linarith
  have far : ∀ t, 0 < t → t < u → p.atReal t < μ := fun t h2 h3 => by
    obtain ⟨s, hs'⟩ := exists_lt_of_lt_ciSup h3
    split_ifs at hs' with h
    · exact (hm (hray h2) (hray h.1) hs').trans (by rw [← hcr h.1]; exact h.2.2)
    · exact absurd hs' (not_lt.2 h2.le)
  have near : ∀ t, u < t → t < 1 → μ < p.atReal t := fun t h2 h3 => by
    obtain ⟨s, h4, h5⟩ := exists_rat_btwn h2
    have h6 : (0:ℝ) < s := u0.trans_lt h4
    refine lt_of_le_of_lt ?_ (hm (hray h6) (hray (h6.trans h5)) h5)
    by_contra h7
    have h8 := le_ciSup hbd s
    rw [ite_eq_left ⟨h6, h5.trans h3, by rw [hcr h6]; exact not_le.1 h7⟩] at h8
    exact absurd h8 (not_le.2 h4)
  have ha : 0 < sca μ r c := by show 0 < 1 - u; linarith
  set a := sca μ r c with had
  have hau : a = 1 - u := rfl
  obtain ⟨q, hq, hsq, -, hch⟩ := N62_6Fin.Qk.exists_sca hpo ha
  have hat : ∀ t, q.atReal t = p.atReal (a * t) := fun t => by
    show (value (q.chart (realPt t))).re = (value (p.chart (realPt _))).re
    rw [hch _ (N9_8.realPt_mem_closure_half t)]
    congr 3
    show dilation a (pt _) = pt _
    rw [PocketExist.dilation_pt]; push_cast; rfl
  have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  refine ⟨ha, q, a⁻¹, ⟨hq, hsq.trans hs, ?_, by rw [hat, haa, h1], fun t h2 h3 => ?_, fun t h2 h3 => ?_⟩, fun z hz => ?_⟩
  · exact (one_le_inv₀ ha).2 (by linarith)
  · rw [hat]; refine far _ (mul_pos ha h2) ?_
    have := mul_lt_mul_of_pos_left h3 ha
    rw [mul_sub, haa] at this; linarith
  · rw [hat]; refine near _ ?_ ?_
    · have := mul_lt_mul_of_pos_left h2 ha
      rw [mul_sub, haa] at this; linarith
    · have := mul_lt_mul_of_pos_left h3 ha
      rwa [haa] at this
  · have e : (a:ℂ) * z + 1 = a * (z + ((a⁻¹:ℝ):ℂ)) := by
      rw [mul_add, ← Complex.ofReal_mul, haa]; simp
    have hz' : (0:ℝ) < z.im := hz
    have him : z + ((a⁻¹:ℝ):ℂ) ∈ QuantumZipper.H := by show 0 < (z + ((a⁻¹:ℝ):ℂ)).im; simpa using hz'
    have him' : (a:ℂ) * (z + ((a⁻¹:ℝ):ℂ)) ∈ QuantumZipper.H := by
      show 0 < ((a:ℂ) * (z + ((a⁻¹:ℝ):ℂ))).im
      rw [Complex.im_ofReal_mul]; exact mul_pos ha him
    constructor
    · rw [e, hco (show (0:ℝ) < _ from him').le]
      show value (p.chart (pt _)) = value (q.chart (pt _))
      rw [hch _ (N6_1.pt_mem_closure_half' (show (0:ℝ) < _ from him).le), PocketExist.dilation_pt]
    · rw [e]
      have h2 := argObs_eq hpo hF him'
      rw [hs] at h2
      rw [h2]
      exact arg_sca hpo hq hsq ha hch him

/-! ### The measurable function -/

theorem frd_pull {q : Pocket} {ρ : ℝ} (hq : q.ofChord c) (h : HField) :
    DifferentiableOn ℂ (qch q ρ) (points hWin) ∧ InjOn (qch q ρ) (points hWin) ∧ MapsTo (qch q ρ) (points hWin) (points hWin) ∧ ContinuousOn (qar q ρ) (points hWin) ∧
      frd k q ρ b h = pullAdd hWin (qch q ρ) (fun z => -chi k * qar q ρ z + -b) h := by
  obtain ⟨f1, f2, f3, -, f5⟩ := N4_5J.pocket_facts hq
  have hm : MapsTo (fun z : ℂ => z + (ρ : ℂ)) (points hWin) (points hWin) := shift_mapsTo ρ
  have hi : InjOn (fun z : ℂ => z + (ρ : ℂ)) (points hWin) := fun _ _ _ _ h => add_right_cancel h
  have hd : DifferentiableOn ℂ (fun z : ℂ => z + (ρ : ℂ)) (points hWin) := by fun_prop
  have g1 : DifferentiableOn ℂ (qch q ρ) (points hWin) := f1.comp hd hm
  have g2 : InjOn (qch q ρ) (points hWin) := f3.comp hi hm
  have g3 : MapsTo (qch q ρ) (points hWin) (points hWin) := f2.comp hm
  have g4 : ContinuousOn (qar q ρ) (points hWin) := f5.comp hd.continuousOn hm
  refine ⟨g1, g2, g3, g4, ?_⟩
  refine (N21_2.pullAdd_shift_window (U := hWin) (V := hWin) (b := fun z => -chi k * qar q ρ z) g1 g2 g3 (continuousOn_const.mul g4) h (-b)).trans ?_
  have h2 := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) g1 g2 g3
    (g := fun z => -chi k * qar q ρ z) (g' := fun z => -chi k * qar q ρ z + -b) (continuousOn_const.mul g4) 0 b (fun z _ => by ring) h
  rw [N25_2Pin.shift_zero, zero_sub] at h2
  exact h2.symm

theorem measurable_sca (μ r : ℝ) : Measurable (sca μ r) := measurable_const.sub (measurable_plc μ r)

def fchM (μ r : ℝ) (c : Curve) (z : ℂ) : ℂ := if c ∈ Rm r then coordOf (markChart .right r c) (sca μ r c * z + 1) else z
def garM (k b μ r : ℝ) (c : Curve) (z : ℂ) : ℝ := if c ∈ Rm r then -chi k * argObs .right (markChart .right r c) (sca μ r c * z + 1) + -b else 0

/-- **The turned field of the pocket**, as a function of the first line and its field. -/
def frdM (k b μ r : ℝ) (u : Curve × HField) : HField := pullAdd hWin (fchM μ r u.1) (garM k b μ r u.1) u.2

theorem fch_facts (hμ : 0 < μ) (hr : μ < r) (c : Curve) : DifferentiableOn ℂ (fchM μ r c) (points hWin) ∧ InjOn (fchM μ r c) (points hWin) ∧
    MapsTo (fchM μ r c) (points hWin) (points hWin) ∧ ContinuousOn (garM k b μ r c) (points hWin) := by
  by_cases hc : c ∈ Rm r
  · obtain ⟨-, q, ρ, hS, h1⟩ := exists_sees hc hμ hr
    obtain ⟨g1, g2, g3, g4, -⟩ := frd_pull (k := k) (b := b) (ρ := ρ) hS.pock (0 : HField)
    have e1 : EqOn (fchM μ r c) (qch q ρ) (points hWin) := fun z hz => (ite_eq_left hc).trans (h1 z hz).1
    have e2 : EqOn (garM k b μ r c) (fun z => -chi k * qar q ρ z + -b) (points hWin) := fun z hz => (ite_eq_left hc).trans (by rw [(h1 z hz).2])
    exact ⟨g1.congr e1, g2.congr e1.symm, g3.congr e1.symm, ((continuousOn_const.mul g4).add continuousOn_const).congr e2⟩
  · have e1 : fchM μ r c = id := funext fun z => ite_eq_right hc
    have e2 : garM k b μ r c = fun _ => 0 := funext fun z => ite_eq_right hc
    rw [e1, e2]
    exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _, continuousOn_const⟩

section Meas

attribute [local irreducible] coordOf argObs markChart pullAdd sca Rm

theorem measurable_frdM (hμ : 0 < μ) (hr : μ < r) : Measurable (frdM k b μ r) := by
  have hs := measurable_sca μ r
  have hz : ∀ z : ℂ, Measurable fun c => ((sca μ r c : ℝ) : ℂ) * z + 1 := fun z => ((Complex.measurable_ofReal.comp hs).mul_const z).add_const 1
  have h1 : ∀ z, Measurable fun c => fchM μ r c z := fun z =>
    Measurable.ite (measurableSet_rm r) (measurable_mark_coord .right r measurable_id (hz z)) measurable_const
  have h2 : ∀ z, Measurable fun c => garM k b μ r c z := fun z =>
    Measurable.ite (measurableSet_rm r) (((measurable_mark_arg .right r measurable_id (hz z)).const_mul _).add_const _) measurable_const
  have h := N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fchM μ r) (garM k b μ r) (fun c => (fch_facts (k := k) (b := b) hμ hr c).1)
    (fun c => (fch_facts (k := k) (b := b) hμ hr c).2.1) (fun c => (fch_facts (k := k) (b := b) hμ hr c).2.2.1) (fun z _ => h1 z) (fun c => (fch_facts hμ hr c).2.2.2) fun z _ => h2 z
  exact h.comp measurable_swap

end Meas

/-- On a good curve it is the field of a pocket. -/
theorem frdM_eq (hc : c ∈ Rm r) (hμ : 0 < μ) (hr : μ < r) : ∃ q ρ, Sees r μ c q ρ ∧ ∀ h, frdM k b μ r (c, h) = frd k q ρ b h := by
  obtain ⟨-, q, ρ, hS, h1⟩ := exists_sees hc hμ hr
  refine ⟨q, ρ, hS, fun h => ?_⟩
  rw [(frd_pull hS.pock h).2.2.2.2]
  exact N14_1.pullAdd_congrOn (V := hWin) (fun z hz => (ite_eq_left hc).trans (h1 z (show z ∈ points hWin from hz)).1) (fun z hz => (ite_eq_left hc).trans (by rw [(h1 z (show z ∈ points hWin from hz)).2])) h

theorem ae_rm (hk : flowing k) (hw : w.legal) (hr : r ≠ 0) : ∀ᵐ u ∂paired k w, u.1 ∈ Rm r := by
  have h1 := N65_1Fin.ArmS.avoid_ae hk hw hr
  have h2 := N5_3Fin.ae_ready ⟨hk.1, hk.2.le⟩ hw .right
  rw [← N15_6.paired_fst hk.1 hw.1] at h1
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, ae_of_ae_map measurable_fst.aemeasurable (N15_6.paired_fst hk.1 hw.1 ▸ h2)] with u h1 h2
  exact ⟨h2.1, disjoint_singleton_right.2 h1⟩

/-- **The law of the turned field of the pocket.** -/
theorem frdM_law (hk : flowing k) (hb : 0 < b) (hD : Dat k b r μ w) : (paired k w).map (frdM k b μ r) = (one1 (b / lam k - 2)).field k := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hrd := N5_2.ready_of_legal hD.legal
  have hπ : IsProbabilityMeasure (paired k w) := N4_5K.isProb_paired hko hrd
  obtain ⟨K, hK, hKf⟩ := N4_5ConditionalAll.C2 hko hrd
  have hm := measurable_frdM (k := k) (b := b) hD.mu hD.lt
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hK
  have hc : ∀ᵐ c ∂(paired k w).map Prod.fst, c ∈ Rm r :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_rm r)).2 (ae_rm hk hD.legal (hD.mu.trans hD.lt).ne')
  have hP : IsProbabilityMeasure ((paired k w).map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hπ
  have e : paired k w = (paired k w).map Prod.fst ⊗ₘ κ := by rw [← hlaw]; exact Measure.map_id.symm
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hm hS]
  nth_rw 1 [e]
  rw [Measure.compProd_apply (hm hS), lintegral_congr_ae (g := fun _ => (one1 (b / lam k - 2)).field k S), lintegral_const, measure_univ, mul_one]
  filter_upwards [hc, hκK, hKf, hK.2.2.2.1] with c h1 h2 h3 h4
  obtain ⟨q, ρ, hS', h5⟩ := frdM_eq (k := k) (b := b) h1 hD.mu hD.lt
  rw [h2, ← frd_law hk hb hD hS' (h3.1 q ⟨hS'.pock, .inr (.inl hD.legal)⟩)]
  have e2 : frd k q ρ b = fun h => frdM k b μ r (c, h) := funext fun h => (h5 h).symm
  rw [e2, Measure.map_apply (show Measurable fun h => frdM k b μ r (c, h) from hm.comp measurable_prodMk_left) hS]; rfl

/-- **The pocket of the first line, over `r`, is a chord world.** -/
theorem frd_ae (hk : flowing k) (hb : 0 < b) (hD : Dat k b r μ w) {U : TestFamily} (hU : Full k U) :
    ∀ᵐ u ∂paired k w, ∃ q ρ, Sees r μ u.1 q ρ ∧ ∃ e : Curve, (one1 (b / lam k - 2), e, frd k q ρ b u.2) ∈ U ∧ e.run 1 = pole := by
  have hl := N9_5Fin.lam_pos hk.1
  have hh : (one1 (b / lam k - 2)).legal := one1_legal (by linarith [div_pos hb hl])
  have hp : ∀ᵐ u ∂paired k (one1 (b / lam k - 2)), u.1.run 1 = pole := by
    have h0 := N5_3Fin.legal_good (k := k) ⟨hk.1, hk.2.le⟩ hh
    rw [← N15_6.paired_fst hk.1 hh.1] at h0
    exact (ae_of_ae_map measurable_fst.aemeasurable h0).mono fun u hu => hu.2.2.1
  have h1 := ae_graph hk.1 hh.1 ((hU.2 _ (N5_2.ready_of_legal hh)).and hp)
  rw [← frdM_law hk hb hD] at h1
  filter_upwards [ae_of_ae_map (measurable_frdM hD.mu hD.lt).aemeasurable h1, ae_rm hk hD.legal (hD.mu.trans hD.lt).ne'] with u h1 h2
  obtain ⟨q, ρ, hS, h3⟩ := frdM_eq (k := k) (b := b) h2 hD.mu hD.lt
  exact ⟨q, ρ, hS, _, by rw [← h3]; exact h1.1, h1.2⟩

end IGBlueprint.Lib.N72_4Fin.Mg
