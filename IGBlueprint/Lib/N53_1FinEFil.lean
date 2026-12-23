import IGBlueprint.Lib.N53_1FinECel
import IGBlueprint.Lib.N53_1FinArm
import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.N40_4FinRsd

/-!
# Node 53.1: step `FillStep`

`null_walls`: the images of the two walls have no area. `off_sec`: the clauses at one field (`Fld`). `fillStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (Once)
open IGBlueprint.Lib.N29_5Fin (lt Icc_cases)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift exists_walls_smp)
open IGBlueprint.Lib.N40_3Fin (of_plaw)
open IGBlueprint.Lib.N29_8Fin (nu)
open IGBlueprint.Lib.N29_7Fin (Fine sheet_zero)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N42_4Fin (prob_wp r_pos)

variable {K : ℝ} {G : HGraph} {p : Seed} {g : PlaneField} {S : ℝ → ℂ} {v : ℂ} {z : SeedList}

/-- The physical images of the walls. -/
def wallIm (p : Seed) (d : Walls) : Set ℂ := Complex.exp '' (range (wallLines p d).1.pos ∪ range (wallLines p d).2.pos)

/-- **The walls have no area.** -/
theorem null_walls (hK : narrow K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, volume (wallIm p (sectorWalls p x.rep)) = 0 := by
  have hg := hp.2.2.1
  obtain ⟨γ, e, j, W, hw⟩ := exists_walls_smp hp (3 * π / 2)
  filter_upwards [hw, of_plaw hg W.nice, of_plaw hg (N40_4Fin.vol_walls W), N48_6Fin.realStep K p hK hp] with x a1 a2 a3 a4
  have e1 : (walls p x).1 = (e x.rep 0).sequence := a1.2.1
  have e2 : (walls p x).2 = (nu e j x.rep).sequence := a1.2.2
  have f1 : Fine (e x.rep 0) := (a2 0).2
  have f2 : Fine (nu e j x.rep) := (a2 1).2.addIndex _
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨h1, h2⟩ := a4.shf m
  have hd : walls p x = sectorWalls p (shift x.rep (m * p.r)) := congrArg (sectorWalls p) hm
  refine measure_mono_null ?_ (measure_union_null a3.1 a3.2)
  have c1 : ∀ s, Complex.exp ((wallLines p (sectorWalls p x.rep)).1.pos s) = Complex.exp ((wallLines p (walls p x)).1.pos s) := fun s => by
    rw [hd, h1.pos, Function.comp_apply, exp_deck']
  have c2 : ∀ s, Complex.exp ((wallLines p (sectorWalls p x.rep)).2.pos s) = Complex.exp ((wallLines p (walls p x)).2.pos s) := fun s => by
    rw [hd, h2.pos, Function.comp_apply, exp_deck']
  rintro _ ⟨_, ⟨s, rfl⟩ | ⟨s, rfl⟩, rfl⟩
  · left
    refine ⟨s, ?_⟩
    rw [c1, ← f1.exp]
    show _ = Complex.exp ((sheets p (π / 2) (walls p x).1 0).pos s)
    rw [e1, sheet_zero f1 p]
  · right
    refine ⟨s, ?_⟩
    rw [c2, ← f2.exp]
    show _ = Complex.exp ((sheets p (3 * π / 2) (walls p x).2 0).pos s)
    rw [e2, sheet_zero f2 p]

/-- What is used of one field: a path through the cells. -/
structure Fld (K : ℝ) (G : HGraph) (p : Seed) (g : PlaneField) (S : ℝ → ℂ) : Prop where
  lay : Lay K G p g S
  inj : InjOn Complex.exp (sectorInterior p (sectorWalls p g))
  run : ∃ (T : Set Lens) (φ : Lens → ℝ → ℝ), (∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled) ∧
    Run (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 T (cel K G p g) φ S
  tr : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → (cel K G p g l).trace = closure half

theorem fld_ae (H : Inp K G) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∃ S, Fld K G p x.rep S := by
  filter_upwards [fil_ae H hp] with x a1
  obtain ⟨T, hT, hF⟩ := a1.fam H.narrow
  obtain ⟨φ, S, R⟩ := N48_6Fin.pathStep _ _ _ _ hF
  exact ⟨S, lay_of a1 hT R, a1.shape.2.2.2.1, ⟨T, φ, hT, R⟩, fun l hl hs => (a1.fil l hl hs).2⟩

/-- The path of the visits. -/
theorem fld_path {h : WPField p.r} (F : Fld K G p h.rep S) : (lowInterpolation K G p h.rep).map expPacked = Curve.ofFun (estp S) := by
  have h1 := F.lay.map_eq 0
  rwa [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h1

/-- A finite point other than zero is visited at an inner time. -/
theorem estp_inner {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (e : estp S u = pt v) (hv : v ≠ 0) : u ∈ Ioo (0:ℝ) 1 ∧ Complex.exp (S (lt u)) = v := by
  rcases Icc_cases hu with rfl | rfl | h
  · rw [estp_zero] at e; exact absurd e.symm (OnePoint.coe_ne_infty v)
  · rw [estp_one] at e; exact absurd (OnePoint.coe_injective e).symm hv
  · rw [estp_mid _ h] at e; exact ⟨h, OnePoint.coe_injective e⟩

/-- **A label which is off the walls and visited once in its cell is visited once.** -/
theorem fld_once (F : Fld K G p g S) (hv : v ≠ 0) (ho : Off p v (sectorWalls p g))
    (h : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → ∀ w ∈ H, Complex.exp (l.liftMap w) = v → Once (cel K G p g l) (-w⁻¹))
    (hm : pt v ∈ (Curve.ofFun (estp S)).trace) : Once (Curve.ofFun (estp S)) v := by
  obtain ⟨T, φ, hT, R⟩ := F.run
  obtain ⟨t, ht, e⟩ := hm
  refine ⟨t, ⟨ht, e⟩, fun t' ⟨ht', e'⟩ => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_clocked F.lay.cE
  obtain ⟨u, hu, rfl⟩ := hχ.surj ht
  obtain ⟨u', hu', rfl⟩ := hχ.surj ht'
  rw [hχ.run u hu] at e; rw [hχ.run u' hu'] at e'
  obtain ⟨b1, b2⟩ := estp_inner hu e hv
  obtain ⟨b1', b2'⟩ := estp_inner hu' e' hv
  have h1 := run_one_time R ho (fun l hl => h l (hT l hl).1 (hT l hl).2) b2 b2'
  have h2 := congrArg Real.sigmoid h1
  rw [sig_lt b1, sig_lt b1'] at h2
  rw [h2]

/-- The image of the band is in the interior of the path. -/
theorem fld_band (F : Fld K G p g S) : Complex.exp '' sectorInterior p (sectorWalls p g) ⊆ interior (Curve.ofFun (estp S)).finiteTrace := by
  obtain ⟨T, φ, hT, R⟩ := F.run
  refine interior_maximal ?_ (QuantumZipper.CA.isOpen_image_of_injOn' (open_band R.str.la R.str.lc) Complex.differentiable_exp.differentiableOn F.inj)
  rintro _ ⟨w, hw, rfl⟩
  have h1 := (F.lay.low 0).1.2.2.1
  rw [N48_6Fin.strip_trace (F.lay.sheet 0).1 (F.lay.sheet 0).2.1 (F.lay.sheet 0).2.2, Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h1
  have h2 : packed w ∈ packedSector p (sectorWalls p g) := .inr (.inr ⟨w, ⟨subset_closure hw.1, subset_closure hw.2⟩, rfl⟩)
  rw [← h1] at h2
  obtain ⟨u, hu, e⟩ := h2
  show pt _ ∈ (Curve.ofFun (estp S)).trace
  rw [N5_2.trace_ofFun F.lay.cE]
  refine ⟨u, hu, ?_⟩
  rw [← estp_deck S 0 hu]
  unfold estp
  rw [show pt (stp (fun s => deck 0 (S s)) u) = packed w from e, N29_5Fin.packed_eq, N34_5FinPrj.expPacked_pk]

/-- The rest of the trace is on the walls. -/
theorem fld_rest (F : Fld K G p g S) : (Curve.ofFun (estp S)).finiteTrace \ interior (Curve.ofFun (estp S)).finiteTrace ⊆
    insert 0 (wallIm p (sectorWalls p g)) := by
  rintro x ⟨hx, hx'⟩
  by_cases h0 : x = 0
  · exact .inl h0
  right
  obtain ⟨T, φ, hT, R⟩ := F.run
  have hx : pt x ∈ (Curve.ofFun (estp S)).trace := hx
  rw [N5_2.trace_ofFun F.lay.cE] at hx
  obtain ⟨u, hu, e⟩ := hx
  obtain ⟨b1, b2⟩ := estp_inner hu e h0
  by_contra hn
  have ho : Off p x (sectorWalls p g) := ⟨R.str.la, R.str.lc, F.inj, fun s =>
    ⟨fun h => hn ⟨_, .inl ⟨s, rfl⟩, h⟩, fun h => hn ⟨_, .inr ⟨s, rfl⟩, h⟩⟩⟩
  exact hx' (fld_band F ⟨_, ho.band (run_in_closed R _) b2, b2⟩)

/-- **The clauses at one field.** -/
theorem fld_filling (F : Fld K G p g S) (hz : ∀ i, z i ≠ 0) (ho : ∀ i, Off p (z i) (sectorWalls p g))
    (h1 : ∀ i, pt (z i) ∈ (Curve.ofFun (estp S)).trace → Once (Curve.ofFun (estp S)) (z i))
    (h2 : ∀ᵐ x ∂volume, pt x ∈ (Curve.ofFun (estp S)).trace → Once (Curve.ofFun (estp S)) x)
    (h3 : volume (wallIm p (sectorWalls p g)) = 0) (h4 : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → Thick (cel K G p g l)) :
    (Curve.ofFun (estp S)).cellFilling z := by
  obtain ⟨χ, hχ⟩ := exists_clocked F.lay.cE
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have r0 : (Curve.ofFun (estp S)).run 0 = pole := by rw [← hχ.toClk.zero, hχ.run 0 i0, estp_zero]
  have r1 : (Curve.ofFun (estp S)).run 1 = pt 0 := by rw [← hχ.toClk.one, hχ.run 1 i1, estp_one]
  refine ⟨r0, r1, ?_, ?_, ?_, fun i hi => h1 i (show z i ∈ (Curve.ofFun (estp S)).finiteTrace from interior_subset hi), ?_, fun s t hs hst ht => ?_⟩
  · refine Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2 ⟨i1, r1⟩)
    obtain ⟨u, hu, rfl⟩ := hχ.surj ht.1
    have e := ht.2
    rw [hχ.run u hu] at e
    rcases Icc_cases hu with rfl | rfl | h
    · rw [estp_zero] at e; exact absurd e.symm (OnePoint.coe_ne_infty 0)
    · exact hχ.toClk.one
    · rw [estp_mid _ h] at e; exact absurd (OnePoint.coe_injective e) (Complex.exp_ne_zero _)
  · refine measure_mono_null (fld_rest F) ?_
    rw [insert_eq]; exact measure_union_null (measure_singleton _) h3
  · refine disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ h
    rcases fld_rest F h with h | ⟨_, ⟨s, rfl⟩ | ⟨s, rfl⟩, h⟩
    · exact hz i h
    · exact ((ho i).off s).1 h
    · exact ((ho i).off s).2 h
  · refine (ae_restrict_iff' isOpen_interior.measurableSet).2 ?_
    exact h2.mono fun x hx hm => hx (show x ∈ (Curve.ofFun (estp S)).finiteTrace from interior_subset hm)
  · obtain ⟨T, φ, hT, R⟩ := F.run
    obtain ⟨u, hu, rfl⟩ := hχ.surj ⟨hs, hst.le.trans ht⟩
    obtain ⟨u', hu', rfl⟩ := hχ.surj ⟨hs.trans hst.le, ht⟩
    have huu : u < u' := by
      by_contra h; exact absurd (hχ.mono hu' hu (not_lt.1 h)) (not_le.2 hst)
    obtain ⟨a, a1, a2⟩ := exists_between huu
    obtain ⟨b, b1, b2⟩ := exists_between a2
    have ha : a ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans_lt a1, a2.trans_le hu'.2⟩
    have hb : b ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans b1, b2.trans_le hu'.2⟩
    obtain ⟨O, o1, o2, o3⟩ := run_fat R F.inj (fun l hl => F.tr l (hT l hl).1 (hT l hl).2) (fun l hl => h4 l (hT l hl).1 (hT l hl).2)
      (show lt a < lt b from Real.sigmoid_lt_iff.1 (by rwa [sig_lt ha, sig_lt hb]))
    refine o2.mono (interior_maximal (fun x hx => ?_) o1)
    obtain ⟨y, hy, rfl⟩ := o3 hx
    have hy1 : a < Real.sigmoid y := by rw [← sig_lt ha]; exact Real.sigmoid_lt hy.1
    have hy2 : Real.sigmoid y < b := by rw [← sig_lt hb]; exact Real.sigmoid_lt hy.2
    have hyI : Real.sigmoid y ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (sig_mem y)
    show pt _ ∈ Curve.trace _
    rw [N15_1.trace_part _ (hχ.maps hu).1 hst.le (hχ.maps hu').2]
    refine ⟨χ (Real.sigmoid y), ⟨hχ.mono hu hyI (a1.trans hy1).le, hχ.mono hyI hu' (hy2.trans b2).le⟩, ?_⟩
    rw [hχ.run _ hyI, estp_mid _ (sig_mem y), lt_sig]

/-- **A label is visited at most once.** -/
theorem label_once (H1 : Inp K G) (hp : p.sector K) (hv : v ≠ 0) : ∀ᵐ x ∂wpField p.r,
    pt v ∈ ((lowInterpolation K G p x.rep).map expPacked).trace → Once ((lowInterpolation K G p x.rep).map expPacked) v := by
  filter_upwards [fld_ae H1 hp, off_ae H1.narrow hp hv, once_cells H1 hp v] with x ⟨S, a1⟩ a2 a3
  rw [fld_path a1]
  exact fld_once a1 hv a2.1 a3

/-- **Almost every point is visited at most once**, by Fubini. -/
theorem points_once (H1 : Inp K G) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ᵐ v ∂(volume : Measure ℂ),
    pt v ∈ ((lowInterpolation K G p x.rep).map expPacked).trace → Once ((lowInterpolation K G p x.rep).map expPacked) v := by
  have := prob_wp hp
  have hm : AEMeasurable (fun x : WPField p.r => (lowInterpolation K G p x.rep).map expPacked) (wpField p.r) := by
    refine N56_9Fin.aem_map N36_2Fin.meas_exp (measStep' K G p H1 hp) ?_
    filter_upwards [pathStep' K G p H1 hp] with x ⟨S, a1⟩
    have h1 := (a1.spec 0).2.2.1
    rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h1
    rw [h1]; exact exp_cont.mono (sector_sub p _)
  have hE : MeasurableSet {q : Curve × ℂ | pt q.2 ∈ q.1.trace → Once q.1 q.2} := by
    have h1 : MeasurableSet {q : Curve × ℂ | pt q.2 ∈ q.1.trace} := by
      have h2 := (measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd) : Measurable fun q : Curve × ℂ => (q.1, pt q.2))
        (N36_2Fin.Fub.meas_at 0 1)
      refine h2.congr ?_
      ext q
      constructor
      · rintro ⟨t, -, -, e⟩; exact ⟨t, t.2, by rw [N1_2.run_eq_rep]; exact e⟩
      · rintro ⟨t, ht, e⟩; exact ⟨⟨t, ht⟩, ht.1, ht.2, by rw [← N1_2.run_eq_rep]; exact e⟩
    have h2 : {q : Curve × ℂ | pt q.2 ∈ q.1.trace → Once q.1 q.2} = {q | pt q.2 ∈ q.1.trace}ᶜ ∪ {q | Once q.1 q.2} := by
      ext q; exact imp_iff_not_or
    rw [h2]; exact h1.compl.union N36_2Fin.Fub.meas_once
  have hF : MeasurableSet {q : WPField p.r × ℂ | pt q.2 ∈ (hm.mk _ q.1).trace → Once (hm.mk _ q.1) q.2} :=
    ((hm.measurable_mk.comp measurable_fst).prodMk measurable_snd) hE
  have h1 : ∀ᵐ v ∂(volume : Measure ℂ), ∀ᵐ x ∂wpField p.r, pt v ∈ (hm.mk _ x).trace → Once (hm.mk _ x) v := by
    filter_upwards [(measure_singleton (0:ℂ) : volume _ = 0) |> measure_eq_zero_iff_ae_notMem.1] with v hv
    filter_upwards [label_once H1 hp (v := v) hv, hm.ae_eq_mk] with x a1 a2
    rwa [← a2]
  have h2 := (Measure.ae_ae_comm (μ := wpField p.r) (ν := (volume : Measure ℂ))
    (p := fun x v => pt v ∈ (hm.mk _ x).trace → Once (hm.mk _ x) v) hF).2 h1
  filter_upwards [h2, hm.ae_eq_mk] with x a1 a2
  rwa [a2]

/-- **Step `FillStep`.** -/
theorem fillStep : FillStep := by
  intro K G p z H1 hp hz
  filter_upwards [fld_ae H1 hp, points_once H1 hp, ae_all_iff.2 fun i => label_once (G := G) H1 hp (hz.2 i),
    ae_all_iff.2 fun i => off_ae H1.narrow hp (hz.2 i), null_walls H1.narrow hp, thick_cells H1 hp] with x ⟨S, a1⟩ a2 a3 a4 a5 a6
  show ((lowInterpolation K G p x.rep).map expPacked).cellFilling z
  rw [fld_path a1] at a2 a3 ⊢
  exact fld_filling a1 hz.2 (fun i => (a4 i).1) a3 a2 a5 a6

end IGBlueprint.Lib.N53_1Fin
