import IGBlueprint.Lib.N62_6FinHel
import IGBlueprint.Lib.N43_2FinDsc

/-!
# Node 62.6: the field at a corner, extended to the half-plane

`crnF`: the field of the slit seen from a corner. `Loc`: the records for which its data near the corner `s` are the two heights `cdat`. `corner_ext`: over such records
this field, near the corner, is the restriction of a field on the half-plane with absolutely continuous law with respect to the field with the heights `cdat`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N62_5Fin (slitC Fol fol_law)

variable {k θ : ℝ} {d : Steps} {z : ℂ}

/-- The genuine points are strictly ordered by the chart of the slit. -/
theorem slit_mono {A : Curve} {x : ℝ} {e : Side → ℝ} {p : ℝ} (S : Slit A z x e p) :
    StrictMonoOn (fun v : ℝ => (hf A v).re) (Iic (e .left)) ∧ StrictMonoOn (fun v : ℝ => (hf A v).re) (Ici (e .right)) := by
  have hc : Continuous fun v : ℝ => (hf A v).re :=
    Complex.continuous_re.comp (S.cont.comp_continuous Complex.continuous_ofReal fun v => (Complex.ofReal_im v).ge)
  have he : ∀ v, v = e .left ∨ v = e .right → (hf A v).re = x := fun v hv => by
    have h := (S.corner v).2 hv
    rw [S.f_real] at h
    have h2 : hf A v = (x:ℂ) := OnePoint.coe_injective h
    rw [h2, Complex.ofReal_re]
  have hlt := S.mid.1.trans S.mid.2
  constructor
  · intro u hu v hv huv
    have hu' : u < e .left := huv.trans_le hv
    have hi : InjOn (fun v : ℝ => (hf A v).re) (Icc u (e .left)) := by
      intro a ha b hb hab
      rcases ha.2.eq_or_lt with h1 | h1 <;> rcases hb.2.eq_or_lt with h2 | h2
      · rw [h1, h2]
      · exact absurd (hab.symm.trans (he a (.inl h1))) (S.re_out.1 h2).ne
      · exact absurd (hab.trans (he b (.inl h2))) (S.re_out.1 h1).ne
      · exact S.re_inj (fun h => absurd h.1 (not_le.2 h1)) (fun h => absurd h.1 (not_le.2 h2)) hab
    exact ContinuousOn.strictMonoOn_of_injOn_Icc hu'.le ((S.re_out.1 hu').le.trans (he _ (.inl rfl)).ge) hc.continuousOn hi
      ⟨le_rfl, hu'.le⟩ ⟨huv.le, hv⟩ huv
  · intro u hu v hv huv
    have hv' : e .right < v := lt_of_le_of_lt hu huv
    have hi : InjOn (fun v : ℝ => (hf A v).re) (Icc (e .right) v) := by
      intro a ha b hb hab
      rcases ha.1.eq_or_lt with h1 | h1 <;> rcases hb.1.eq_or_lt with h2 | h2
      · rw [← h1, ← h2]
      · exact absurd (hab.symm.trans (he a (.inr h1.symm))) (S.re_out.2 h2).ne'
      · exact absurd (hab.trans (he b (.inr h2.symm))) (S.re_out.2 h1).ne'
      · exact S.re_inj (fun h => absurd h.2 (not_le.2 h1)) (fun h => absurd h.2 (not_le.2 h2)) hab
    exact ContinuousOn.strictMonoOn_of_injOn_Icc hv'.le ((he _ (.inr rfl)).le.trans (S.re_out.2 hv').le) hc.continuousOn hi
      ⟨hu, huv.le⟩ ⟨hv'.le, le_rfl⟩ huv

/-- The field of the slit seen from the point `p`, without the angle of the ray. -/
def crnF (k θ p : ℝ) (U : HField) : HField := shift (moveField hWin (p : ℂ) 0 U) (-(θ * chi k))

theorem meas_crnF (k θ : ℝ) : Measurable fun q : ℝ × HField => crnF k θ q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × HField => moveField hWin (q.1 : ℂ) 0 q.2 := N62_7Fin.meas_moveF.comp (measurable_snd.prodMk measurable_fst)
  exact (fol_law (two_valid 0 0)).shift (-(θ * chi k)) |>.1.comp h1

/-- Step data in a moved coordinate. -/
def mvS (b : Steps) (p c : ℝ) : Steps := ⟨fun y => b.value (y + p) + c, b.changes.image fun y => y - p⟩

theorem mvS_valid {b : Steps} (hb : b.valid) (p c : ℝ) : (mvS b p c).valid := by
  intro y hy
  have h1 : y + p ∉ b.changes := fun h => hy (Finset.mem_image.2 ⟨y + p, h, by ring⟩)
  have h2 : Tendsto (fun y : ℝ => y + p) (𝓝 y) (𝓝 (y + p)) := (continuous_add_const p).tendsto y
  filter_upwards [h2.eventually (hb _ h1)] with u hu
  show b.value (u + p) + c = b.value (y + p) + c
  rw [hu]

theorem crn_law {b : Steps} (hb : b.valid) (k θ p : ℝ) : b.law.map (crnF k θ p) = (mvS b p (-(θ * chi k))).law := by
  obtain ⟨m1, f1⟩ := (fol_law hb).move p
  obtain ⟨m2, f2⟩ := f1.shift (-(θ * chi k))
  have h := f2.eq (mvS_valid hb p (-(θ * chi k))) finite_empty fun x _ => rfl
  rw [← h, Measure.map_map m2 m1]; rfl

/-- The heights at the corner `s`: `c` on the genuine side and `w` on the wall. -/
def cdat (s : Side) (c w : ℝ) : Steps := s.select (two c w) (two w c)

theorem cdat_valid (s : Side) (c w : ℝ) : (cdat s c w).valid := by cases s <;> exact two_valid _ _

/-- The indices: the index of the landing, a ball around the landing point, and a radius in the slit. -/
abbrev Idx := ℤ × ℚ × ℚ × ℚ

/-- The records which are seen by the index `i`. -/
structure Loc (d : Steps) (Φ : Curve × ℂ → ℂ) (p : Side → Rec → ℝ) (x : Rec → ℝ) (s : Side) (i : Idx) (r : Rec) : Prop where
  idx : r.2.1 = i.1
  flat : Disjoint (ball (i.2.1 : ℝ) i.2.2.1) (d.changes : Set ℝ)
  land : x r ∈ ball (i.2.1 : ℝ) i.2.2.1
  pos : (0:ℝ) < i.2.2.2
  gen : (Φ (r.1, ((p s r + s.sign * i.2.2.2 : ℝ) : ℂ))).re ∈ ball (i.2.1 : ℝ) i.2.2.1
  wall : (i.2.2.2 : ℝ) < s.sign * (p s r - r.2.2)

theorem meas_loc {Φ : Curve × ℂ → ℂ} (hΦ : Measurable Φ) {p : Side → Rec → ℝ} (hp : ∀ s, Measurable (p s)) {x : Rec → ℝ} (hx : Measurable x) (s : Side) (i : Idx) :
    MeasurableSet {r | Loc d Φ p x s i r} := by
  have e : {r | Loc d Φ p x s i r} = {r | r.2.1 = i.1} ∩ ({r | Disjoint (ball (i.2.1 : ℝ) i.2.2.1) (d.changes : Set ℝ)} ∩ ({r | x r ∈ ball (i.2.1 : ℝ) i.2.2.1} ∩
      ({r | (0:ℝ) < i.2.2.2} ∩ ({r | (Φ (r.1, ((p s r + s.sign * i.2.2.2 : ℝ) : ℂ))).re ∈ ball (i.2.1 : ℝ) i.2.2.1} ∩ {r | (i.2.2.2 : ℝ) < s.sign * (p s r - r.2.2)})))) := by
    ext r; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  rw [e]
  refine ((measurable_fst.comp measurable_snd) (measurableSet_singleton _)).inter ((MeasurableSet.const _).inter ((hx measurableSet_ball).inter ((MeasurableSet.const _).inter (.inter ?_ ?_))))
  · exact (Complex.measurable_re.comp (hΦ.comp (measurable_fst.prodMk (Complex.continuous_ofReal.measurable.comp ((hp s).add_const _))))) measurableSet_ball
  · exact measurableSet_lt measurable_const (measurable_const.mul ((hp s).sub (measurable_snd.comp measurable_snd)))

/-- The height of the wall at the corner `s`. -/
def wallH (k θ : ℝ) (n : ℤ) (s : Side) : ℝ := arriveHeight k n s - θ * chi k

variable {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField} {Φ : Curve × ℂ → ℂ}

/-- The data near a corner. -/
theorem near_data (hR : Read k θ d z G ρ p x t Z) (hd : d.valid) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    {h : HField} (hh : h ∈ G) {s : Side} {i : Idx} (hl : Loc d Φ p x s i (ρ h)) {y : ℝ} (hy : |y| < i.2.2.2) (hy0 : y ≠ 0) :
    (mvS (slitC k θ d (ρ h)) (p s (ρ h)) (-(θ * chi k))).value y = (cdat s (d.value i.2.1) (wallH k θ i.1 s)).value y := by
  set a : Arrival := ⟨k,θ,d,z,h⟩ with ha
  have e0 : a.record = ρ h := hR.record h hh
  have S : Slit a.stem z a.x a.port a.seam := (hR.known h hh).slit
  have c1 : a.corners.1 = p .left (ρ h) := hR.port h hh .left
  have c2 : a.corners.2 = p .right (ρ h) := hR.port h hh .right
  have hst : a.stem = (ρ h).1 := congrArg Prod.fst e0
  have hse : a.seam = (ρ h).2.2 := congrArg (fun r : Rec => r.2.2) e0
  have hix : a.index = i.1 := (congrArg (fun r : Rec => r.2.1) e0).trans hl.idx
  have hxa : a.x = x (ρ h) := hR.land h hh
  have hm1 : a.corners.1 < a.seam := S.mid.1
  have hm2 : a.seam < a.corners.2 := S.mid.2
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hgen := hl.gen
  have hland := hl.land
  rw [← hxa] at hland
  have hval : ∀ t : ℝ, (slitC k θ d (ρ h)).value t = if t < a.corners.1 ∨ a.corners.2 < t then d.value (hf a.stem t).re + θ * chi k else
      arriveHeight k i.1 (if t < a.seam then .left else .right) := fun t => by
    rw [← e0]
    show a.slitData.value t = _
    show (if t < a.corners.1 ∨ a.corners.2 < t then d.value (value (a.stem.hydroChart (realPt t))).re + θ * chi k else arriveHeight k a.index _) = _
    rw [S.f_real, hix]; rfl
  have hflat : ∀ u ∈ ball (i.2.1 : ℝ) i.2.2.1, d.value u = d.value i.2.1 := fun u hu => N43_2Fin.value_const hd hl.flat hu
  show (slitC k θ d (ρ h)).value (y + p s (ρ h)) + -(θ * chi k) = _
  rw [hval]
  cases s with
  | right =>
    have hw : (i.2.2.2 : ℝ) < a.corners.2 - a.seam := by have := hl.wall; rw [hse, c2]; simpa [Side.sign] using this
    have hg : (hf a.stem ((a.corners.2 + i.2.2.2 : ℝ) : ℂ)).re ∈ ball (i.2.1 : ℝ) i.2.2.1 := by
      rw [← hst, hΦ _ _ _ _ _ S _ (Complex.ofReal_im _).ge] at hgen
      rw [c2]; simpa [Side.sign] using hgen
    show _ = (if y < 0 then wallH k θ i.1 .right else d.value i.2.1)
    rw [← c2]
    rcases hy0.lt_or_gt with h0 | h0
    · rw [ite_eq_right (by push Not; exact ⟨by linarith, by linarith⟩), ite_eq_right (by linarith), ite_eq_left h0]; rfl
    · rw [ite_eq_left (.inr (by linarith)), ite_eq_right (not_lt.2 h0.le), hflat _ ?_]
      · ring
      · have h3 : a.x < (hf a.stem ((y + a.corners.2 : ℝ) : ℂ)).re := S.re_out.2 (show a.port .right < _ from (by show a.corners.2 < _; linarith))
        have h4 : (hf a.stem ((y + a.corners.2 : ℝ) : ℂ)).re < (hf a.stem ((a.corners.2 + i.2.2.2 : ℝ) : ℂ)).re :=
          (slit_mono S).2 (show a.corners.2 ≤ _ by linarith) (show a.corners.2 ≤ _ by linarith) (by linarith)
        exact (convex_ball _ _).ordConnected.out hland hg ⟨h3.le, h4.le⟩
  | left =>
    have hw : (i.2.2.2 : ℝ) < a.seam - a.corners.1 := by have := hl.wall; rw [hse, c1]; simpa [Side.sign] using this
    have hg : (hf a.stem ((a.corners.1 - i.2.2.2 : ℝ) : ℂ)).re ∈ ball (i.2.1 : ℝ) i.2.2.1 := by
      rw [← hst, hΦ _ _ _ _ _ S _ (Complex.ofReal_im _).ge] at hgen
      rw [c1]; simpa [Side.sign, sub_eq_add_neg] using hgen
    show _ = (if y < 0 then d.value i.2.1 else wallH k θ i.1 .left)
    rw [← c1]
    rcases hy0.lt_or_gt with h0 | h0
    · rw [ite_eq_left (.inl (by linarith)), ite_eq_left h0, hflat _ ?_]
      · ring
      · have h3 : (hf a.stem ((y + a.corners.1 : ℝ) : ℂ)).re < a.x := S.re_out.1 (show _ < a.port .left from (by show _ < a.corners.1; linarith))
        have h4 : (hf a.stem ((a.corners.1 - i.2.2.2 : ℝ) : ℂ)).re < (hf a.stem ((y + a.corners.1 : ℝ) : ℂ)).re :=
          (slit_mono S).1 (show _ ≤ a.corners.1 by linarith) (show _ ≤ a.corners.1 by linarith) (by linarith)
        exact (convex_ball _ _).ordConnected.out hg hland ⟨h4.le, h3.le⟩
    · rw [ite_eq_right (by push Not; exact ⟨by linarith, by linarith⟩), ite_eq_left (by linarith), ite_eq_right (not_lt.2 h0.le)]; rfl

/-- A kernel which is absolutely continuous at almost every sample is so for almost every condition. -/
theorem ae_ac {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {Q : Measure Ω} [IsFiniteMeasure Q]
    {F : Ω → X} {G : Ω → Y} {κ : X → Measure Y} (h : Given Q F G κ) {m : Measure Y} [IsFiniteMeasure m] (hm : ∀ᵐ ω ∂Q, κ (F ω) ≪ m) :
    ∀ᵐ x ∂Q.map F, κ x ≪ m := by
  obtain ⟨κ', h1, h2, -⟩ := N1_1.map_pair_eq_compProd h
  have h3 : MeasurableSet {x | κ' x ≪ m} := Kernel.measurableSet_absolutelyContinuous κ' (Kernel.const X m)
  have h4 : ∀ᵐ x ∂Q.map F, κ' x ≪ m := by
    rw [ae_map_iff h.1 h3]
    filter_upwards [hm, ae_of_ae_map h.1 h2] with ω h5 h6
    rw [h6]; exact h5
  filter_upwards [h2, h4] with x h5 h6
  rw [← h5]; exact h6

/-- The samples seen by the index `i`. -/
def Gam (d : Steps) (Φ : Curve × ℂ → ℂ) (G : Set HField) (ρ : HField → Rec) (p : Side → Rec → ℝ) (x : Rec → ℝ) (s : Side) (i : Idx) : Set HField :=
  G ∩ ρ ⁻¹' {r | Loc d Φ p x s i r}

/-- The law of the extended field. -/
def cLaw (k θ : ℝ) (d : Steps) (s : Side) (i : Idx) : Measure HField := (cdat s (d.value i.2.1) (wallH k θ i.1 s)).law

theorem meas_near (R : ℝ) : Measurable (restrictField (capW R) : HField → Fld (capW R)) := N2_3R.measurable_restrictField (capW_le R)

theorem meas_pq (hp : ∀ s, Measurable (p s)) (s : Side) : Measurable fun q : Rec × HField => ((p s q.1, q.2) : ℝ × HField) :=
  ((hp s).comp measurable_fst).prodMk measurable_snd

theorem meas_crnC (hp : ∀ s, Measurable (p s)) (s : Side) :
    Measurable ((fun q : ℝ × HField => crnF k θ q.1 q.2) ∘ fun q : Rec × HField => ((p s q.1, q.2) : ℝ × HField)) := (meas_crnF k θ).comp (meas_pq hp s)

theorem meas_crnP (hp : ∀ s, Measurable (p s)) (s : Side) : Measurable fun q : Rec × HField => crnF k θ (p s q.1) q.2 := meas_crnC hp s

theorem meas_crnO (k θ p : ℝ) : Measurable ((fun q : ℝ × HField => crnF k θ q.1 q.2) ∘ fun y : HField => ((p, y) : ℝ × HField)) :=
  (meas_crnF k θ).comp (measurable_const.prodMk measurable_id)

theorem meas_crn1 (k θ p : ℝ) : Measurable fun y : HField => crnF k θ p y := meas_crnO k θ p

/-- The field at the corner, near the corner. -/
def cFld (k θ : ℝ) (p : Side → Rec → ℝ) (s : Side) (R : ℝ) : Rec × HField → Fld (capW R) :=
  (restrictField (capW R) : HField → Fld (capW R)) ∘ fun q : Rec × HField => crnF k θ (p s q.1) q.2

theorem meas_cFld (hp : ∀ s, Measurable (p s)) (s : Side) (R : ℝ) : Measurable (cFld k θ p s R) := (meas_near R).comp (meas_crnP hp s)

theorem cFld_law {b : Steps} (hb : b.valid) (r : Rec) (s : Side) (R : ℝ) :
    (b.law.map fun y => cFld k θ p s R (r, y)) = (mvS b (p s r) (-(θ * chi k))).law.map (restrictField (capW R)) := by
  rw [← crn_law hb, Measure.map_map (meas_near R) (meas_crn1 k θ (p s r))]; rfl

theorem corner_given (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hd : d.valid) (hΦm : Measurable Φ)
    (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w) (s : Side) (i : Idx) :
    MeasurableSet (Gam d Φ G ρ p x s i) ∧ Given (d.law.restrict (Gam d Φ G ρ p x s i)) ρ (fun h => cFld k θ p s (i.2.2.2/2) (ρ h, Z h))
        (fun r => (slitC k θ d r).law.map fun y => cFld k θ p s (i.2.2.2/2) (r, y)) ∧
      ∀ᵐ r ∂(d.law.restrict (Gam d Φ G ρ p x s i)).map ρ, ((slitC k θ d r).law.map fun y => cFld k θ p s (i.2.2.2/2) (r, y)) ≪
        (cLaw k θ d s i).map (restrictField (capW (i.2.2.2/2))) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hsb' : StandardBorelSpace (Fld (capW (i.2.2.2/2))) := LQGMetric.standardBorelSpace_distOn _
  have hne : Nonempty HField := ⟨0⟩
  have hne' : Nonempty (Fld (capW (i.2.2.2/2))) := ⟨0⟩
  have hP := N42_1Fin.prob_law hk hd
  have hv := cdat_valid s (d.value i.2.1) (wallH k θ i.1 s)
  have hPν : IsProbabilityMeasure (cLaw k θ d s i) := N42_1Fin.prob_law hk hv
  have hLm := meas_loc (d := d) hΦm hR.mp hR.mx s i
  have hΓ : MeasurableSet (Gam d Φ G ρ p x s i) := hR.ev.inter (hR.mr hLm)
  have hres : Measurable (restrictField (capW (i.2.2.2/2)) : HField → Fld (capW (i.2.2.2/2))) := meas_near _
  have hG1 : Given (d.law.restrict (Gam d Φ G ρ p x s i)) ρ Z fun r => (slitC k θ d r).law := by
    have h := QC.given_on hR.law hLm
    rwa [Measure.restrict_restrict (hR.mr hLm), inter_comm] at h
  have hG2 := N14_1.given_dependent_output hR.mr hG1 (meas_cFld hR.mp s (i.2.2.2/2) (k := k) (θ := θ))
  refine ⟨hΓ, hG2, ?_⟩
  have : IsFiniteMeasure ((cLaw k θ d s i).map (restrictField (capW (i.2.2.2/2)) : HField → Fld (capW (i.2.2.2/2)))) := inferInstance
  refine ae_ac hG2 ?_
  filter_upwards [ae_restrict_mem hΓ] with h hh
  have hl : Loc d Φ p x s i (ρ h) := hh.2
  have hvs : (slitC k θ d (ρ h)).valid := by
    rw [← hR.record h hh.1]
    exact N62_7Fin.slit_valid (a := ⟨k,θ,d,z,h⟩) (hR.known h hh.1).slit hd
  rw [cFld_law hvs]
  have h0 : (0:ℝ) < i.2.2.2 := hl.pos
  exact near_ac hk (mvS_valid hvs _ _) hv (R := i.2.2.2/2) (R' := i.2.2.2) (by linarith) (by linarith) fun y h1 h2 => near_data hR hd hΦ hh.1 hl h1 h2

/-- **The field at a corner, extended to the half-plane.** -/
theorem corner_ext (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hd : d.valid) (hΦm : Measurable Φ)
    (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w) (s : Side) (i : Idx) :
    ∃ K : Kernel HField HField, IsMarkovKernel K ∧
      (d.law ⊗ₘ K).map (fun q => (ρ q.1, q.2)) ≪ ((d.law ⊗ₘ K).map fun q => ρ q.1).prod (cLaw k θ d s i) ∧
      (∀ᵐ h ∂d.law, h ∈ Gam d Φ G ρ p x s i → ∀ᵐ g ∂K h, restrictField (capW (i.2.2.2/2)) g = cFld k θ p s (i.2.2.2/2) (ρ h, Z h)) ∧
      ∀ W E : Set (HField × HField), NullMeasurableSet E (d.law ⊗ₘ K) → (∀ᵐ q ∂d.law ⊗ₘ K, q ∈ W) →
        (∀ r, ∀ᵐ g ∂cLaw k θ d s i, ∀ h ∈ Gam d Φ G ρ p x s i, ρ h = r → (h, g) ∈ W → (h, g) ∈ E) → ∀ᵐ q ∂d.law ⊗ₘ K, q.1 ∈ Gam d Φ G ρ p x s i → q ∈ E := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hsb' : StandardBorelSpace (Fld (capW (i.2.2.2/2))) := LQGMetric.standardBorelSpace_distOn _
  have hne : Nonempty HField := ⟨0⟩
  have hne' : Nonempty (Fld (capW (i.2.2.2/2))) := ⟨0⟩
  have hP := N42_1Fin.prob_law hk hd
  have hPν : IsProbabilityMeasure (cLaw k θ d s i) := N42_1Fin.prob_law hk (cdat_valid _ _ _)
  obtain ⟨hΓ, hG, hac⟩ := corner_given hk hR hd hΦm hΦ s i
  have hres : Measurable (restrictField (capW (i.2.2.2/2)) : HField → Fld (capW (i.2.2.2/2))) := meas_near _
  have hZm : Measurable fun h => cFld k θ p s (i.2.2.2/2) (ρ h, Z h) := (meas_cFld hR.mp s _).comp (hR.mr.prodMk hR.mZ)
  generalize cLaw k θ d s i = ν at hac hPν ⊢
  generalize Gam d Φ G ρ p x s i = Γ at hΓ hG hac ⊢
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := exists_ext (μ := d.law) (ν := ν) hres hR.mr hZm hΓ hG hac
  have hρ1 : Measurable fun q : HField × HField => ρ q.1 := hR.mr.comp measurable_fst
  have hq : (d.law ⊗ₘ K).map (fun q => ρ q.1) = d.law.map ρ := by
    have h1 : (d.law ⊗ₘ K).map Prod.fst = d.law := Measure.fst_compProd _ _
    show (d.law ⊗ₘ K).map (ρ ∘ Prod.fst) = _
    rw [← Measure.map_map hR.mr measurable_fst, h1]
  refine ⟨K, k1, ?_, k3, fun W E hE hW h => k5 W E hE hW (Eventually.of_forall h)⟩
  rw [hq]
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have h1 : ∀ᵐ r ∂d.law.map ρ, ν (Prod.mk r ⁻¹' N) = 0 := (Measure.measure_prod_null hN).1 h0
  have hac1 : (d.law.restrict Γ).map ρ ≪ d.law.map ρ := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map hR.mr
  have h2 := k4 N hN (hac1.ae_le h1)
  have h3 := ae_of_ae_map hR.mr.aemeasurable h1
  rw [Measure.map_apply (hρ1.prodMk measurable_snd) hN, null_compProd ((hρ1.prodMk measurable_snd) hN)]
  filter_upwards [h2, h3] with h h4 h5
  by_cases hh : h ∈ Γ
  · exact h4 hh
  · rw [k2 h hh]; exact h5

end IGBlueprint.Lib.N62_6Fin
