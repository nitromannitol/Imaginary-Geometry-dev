import IGBlueprint.Lib.N79_1FstSta
import IGBlueprint.Lib.N79_1FstOne
import IGBlueprint.Lib.N79_1FogTop
import IGBlueprint.Lib.N27_1CapChart

/-!
# Node 79.1, second line: `ForeHeightStep`

Two fields of the disc with `Matches` differ on the punctured disc by a whole multiple of `r`. Both are centred by the word of the gap (`centred_of_joint`,
`Parts`), so the multiple is zero (`exists_centred`): it is enough to read the field of `StartStep`. Its constant is that of the word of the record at the
time 1, which is the word of the lift `i` turned by `whole p k i` turns (`level_one`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob
open IGBlueprint.Lib.N29_1 (cutExteriorField)
open IGBlueprint.Lib.N40_2Rep (redD punctured_le restrict_shift')

variable {p : PairParameters}

/-! ### The turn on the punctured disc -/

theorem turn_punct (c : ℝ) : DifferentiableOn ℂ (fun u => cis c * u) (points punctured) ∧ InjOn (fun u => cis c * u) (points punctured) ∧
    MapsTo (fun u => cis c * u) (points punctured) (points punctured) := by
  have h := N36_2Fin.Rad.bij_turn c
  refine ⟨h.1.mono punctured_le, h.2.injOn.mono punctured_le, fun z hz => ?_⟩
  rw [N24_1.points_punctured] at hz ⊢
  have h1 := h.2.mapsTo (show z ∈ points dWin from by rw [N21_1Pair.points_diskWin]; exact hz.1)
  rw [N21_1Pair.points_diskWin] at h1
  exact ⟨h1, mul_ne_zero (Complex.exp_ne_zero _) hz.2⟩

theorem restr_turn (c a : ℝ) (b : DiskField) : restrictField punctured (pullAdd dWin (fun u => cis c * u) (fun _ => a) b) =
    pullAdd punctured (fun u => cis c * u) (fun _ => a) (restrictField punctured b) := by
  have h := N36_2Fin.Rad.bij_turn c
  obtain ⟨h1, h2, h3⟩ := turn_punct c
  rw [N21_2.restrictField_pullAdd punctured_le h.1 h.2.injOn h.2.mapsTo continuousOn_const,
    N27_1.pullAdd_restrict_input punctured_le h1 h2 h3 continuousOn_const]

/-- A constant in the added function. -/
theorem pullAdd_const {U V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U))
    {g g' : ℂ → ℝ} (hg : ContinuousOn g (points V)) (c : ℝ) (he : ∀ z, g' z = g z + c) (h : Fld U) : pullAdd V f g' h = shift (pullAdd V f g h) c := by
  have := N21_2Fin.pullAdd_shift hd hi hm hg 0 (-c) (g' := g') (fun z _ => by rw [he]; ring) h
  rwa [N25_2Pin.shift_zero, zero_sub, neg_neg] at this

/-- Two fields of the disc differ by a whole multiple of `r`. -/
theorem sheets {v : ℝ} {k : Smp p} {φ φ' : DiskField} (h : Matches p v k φ) (h' : Matches p v k φ') :
    ∃ j : ℤ, restrictField punctured φ = shift (restrictField punctured φ') (j * (ps p).r) := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := h'
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 (hb.trans ha.symm)
  obtain ⟨h1, h2, h3⟩ := turn_punct (rot p v k)
  exact ⟨j, by rw [restr_turn, restr_turn, hj, N21_2.pullAdd_shift_window h1 h2 h3 continuousOn_const]⟩

/-! ### The centre of the given field -/

/-- **The field of the triple is centred by the word of the gap.** -/
theorem centred_of_joint (hp : p.good) {E : Set DiskField} (hE : MeasurableSet E) (hEa : Full E) {v : ℝ} {Y : Smp p → Radial} {φ : Smp p → DiskField}
    (hYm : Measurable Y) (hφm : Measurable φ) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k))
    (hJ : ∀ t : ℝ≥0, JointAt p.q (cst p) (fore p v) ((wpField (ps p).r).map (trip p Y φ)) t) :
    ∀ᵐ k ∂wpField (ps p).r, φ k - fmean p v (gap p k) ∈ E := by
  have i0 := prob_wp hp
  have hT : Measurable (trip p Y φ) := (measurable_gap hp).prodMk (hYm.prodMk hφm)
  have hC : ∀ᵐ k ∂wpField (ps p).r, (trip p Y φ k).2.1 ∈ N21_3.Cset := hY.mono fun k hk => ⟨hk.marked.1.1, hk.marked.1.2.1⟩
  set μ : Measure (ℝ × DiskPair) := (wpField (ps p).r).map (trip p Y φ) with hμ
  have iμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 i0
  have a1 : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 (2 * π) ∧ Marked z.2.1 (fore p v z.1) :=
    ae_push hp hT hC (q := fun z => z.1 ∈ Ioo 0 (2 * π) ∧ Marked z.2.1 (fore p v z.1)) (hY.mono fun k hk => ⟨hk.mem, hk.marked⟩)
  obtain ⟨κ, hκ, hG⟩ := N24_2Fin.exists_givenL_code (P := μ) (S := N21_1Pair.RadialCode × DiskField) (F := Prod.fst) (G := Prod.snd) measurable_fst measurable_snd
    (c := fun y : DiskPair => (N21_1Pair.encodeRadial y.1, y.2)) (d := fun c => (N21_1Pair.decodeRadial c.1, c.2))
    ((N21_1Pair.measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd)
    ((N21_1Pair.measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd)
    (a1.mono fun z hz => Prod.ext (N21_1Pair.decodeRadial_encode ⟨hz.2.1.1, hz.2.1.2.1⟩) rfl)
  set ν : Measure ℝ := μ.map Prod.fst with hνd
  have iν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 iμ
  have hμν : μ = ν ⊗ₘ κ := by
    have h := hG.map_eq
    rwa [show (fun z : ℝ × DiskPair => (z.1, z.2)) = id from rfl, Measure.map_id] at h
  rw [hμν] at a1
  have b0 : ∀ᵐ x ∂ν, x ∈ Ioo 0 (2 * π) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd a1] with x hx
    obtain ⟨y, hy⟩ := hx.exists
    exact hy.1
  have b1 : ∀ᵐ x ∂ν, κ x = diskK p.q 0 (cst p) (fore p v x) :=
    fibre_law hp.1.1 (b0.mono fun x hx => fore_legal hp v hx) (a1.mono fun _ h => h.2) fun m n => hμν ▸ hJ _
  have hS : MeasurableSet {z : ℝ × DiskPair | z.2.2 - fmean p v z.1 ∈ E} :=
    (N25_2.measurable_fld_iff.2 fun ψ => ((N25_2.measurable_eval ψ).comp measurable_snd.snd).sub
      ((N25_2.measurable_eval ψ).comp ((measurable_fmean v).comp measurable_fst)) : Measurable fun z : ℝ × DiskPair => z.2.2 - fmean p v z.1) hE
  have b2 : ∀ᵐ z ∂μ, z.2.2 - fmean p v z.1 ∈ E := by
    rw [hμν, Measure.ae_compProd_iff hS]
    filter_upwards [b0, b1] with x c0 c1
    have hl := (fore_legal hp v c0).1
    have hm : (diskK p.q 0 (cst p) (fore p v x)).map Prod.snd = gffLaw dWin ((fore p v x).harmonic p.q (cst p)) :=
      ((N35_2Fin.diskK_spec p.q 0 (cst p) hp.1.1).2 _ hl).1.2
    have := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible (fore_int (p := p) v x)
    have h2 := hEa (N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible (fore_int (p := p) v x))
    rw [c1]
    rw [← hm] at h2
    exact ae_of_ae_map measurable_snd.aemeasurable h2
  exact ae_of_ae_map hT.aemeasurable b2

/-! ### The field of `StartStep` -/

/-- **The constant before the raise and the turn.** -/
theorem level_b {E : Set DiskField} (hsep : ∀ (b b' H : DiskField) (c : ℝ), b - H ∈ E → b' - H ∈ E →
      restrictField punctured b = shift (restrictField punctured b') c → c = 0) {k : Smp p} {b b₁ : DiskField} {i : ℤ}
    (hred : redD (ps p) b = (one p k).rechart (ps p) 1 k) (hcen : b - regular dWin ((stub p k).2.2.harmonic (ps p).q (ps p).C) ∈ E)
    (hb₁ : cutExteriorField (ps p) (one p k) 1 k.rep = restrictField punctured b₁)
    (hc₁ : b₁ - regular dWin ((((one p k).addIndex i).lifted (ps p).ρ 1).harmonic (ps p).q (ps p).C) ∈ E) :
    restrictField punctured b = shift (cutExteriorField (ps p) (one p k) 1 k.rep) (-(N79_1For.whole p k i * (ps p).r)) := by
  obtain ⟨N, hN⟩ := N79_1For.whole_int k i
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 (show reduceField (ps p).r (cutExteriorField (ps p) (one p k) 1 k.rep) =
    reduceField (ps p).r (restrictField punctured b) from hred.symm)
  set e := one p k with he
  have hU : e.U 1 + i * (2 * π) = fracTurn (e.U 1) + N * (2 * π) := by
    rw [← hN]; unfold N79_1For.whole
    have := Real.pi_ne_zero
    rw [← he]; field_simp; try ring
  have hw : (e.addIndex i).lifted (ps p).ρ 1 = CircleWord.reciprocal (e.w 1 + ((-N : ℤ) : ℝ) * (2 * π)) (e.v 1 + ((-N : ℤ) : ℝ) * (2 * π)) (ps p).ρ := by
    show CircleWord.reciprocal (-(e.U 1 + i * fullTurn)) (-(e.U 1 + i * fullTurn + e.X 1)) (ps p).ρ = _
    have e1 : e.w 1 = -fracTurn (e.U 1) := rfl
    have e2 : e.v 1 = e.w 1 - e.X 1 := rfl
    unfold fullTurn
    rw [hU, e2, e1]
    congr 1 <;> · push_cast; ring
  have hm : ((e.addIndex i).lifted (ps p).ρ 1).harmonic (ps p).q (ps p).C = fun z => (stub p k).2.2.harmonic (ps p).q (ps p).C z + N * (ps p).r := by
    funext z
    rw [hw, harm_period]
    have h1 : (ps p).r = ((ps p).ρ + 2) * lam (ps p).q := rfl
    have h2 : (stub p k).2.2 = CircleWord.reciprocal (e.w 1) (e.v 1) (ps p).ρ := rfl
    rw [h1, h2]; push_cast; ring
  have h2 : shift b₁ (-(N * (ps p).r)) - regular dWin ((stub p k).2.2.harmonic (ps p).q (ps p).C) ∈ E := by
    have h3 : regular dWin ((stub p k).2.2.harmonic (ps p).q (ps p).C) =
        regular dWin (((e.addIndex i).lifted (ps p).ρ 1).harmonic (ps p).q (ps p).C) + regular dWin fun _ => -(N * (ps p).r) := by
      rw [← regular_sum (harm_contOn _ _ _) continuousOn_const, hm]
      congr 1; funext z; ring
    have h4 : shift b₁ (-(N * (ps p).r)) = b₁ + regular dWin fun _ => -(N * (ps p).r) := rfl
    rw [h3, h4, add_sub_add_right_eq_sub]
    exact hc₁
  rw [hb₁] at hj ⊢
  have h5 : restrictField punctured b = shift (restrictField punctured (shift b₁ (-(N * (ps p).r)))) (j * (ps p).r + N * (ps p).r) := by
    rw [hj, restrict_shift', N25_2Pin.shift_shift]; congr 1; ring
  have h6 := hsep _ _ _ _ hcen h2 h5
  rw [hj, hN]; congr 1; linarith

/-- The raise and the turn, in the plane. -/
theorem read_turn {v : ℝ} {k : Smp p} (hg : (one p k).generated) {b : DiskField} {N : ℝ}
    (hb : restrictField punctured b = shift (cutExteriorField (ps p) (one p k) 1 k.rep) (-(N * (ps p).r))) :
    restrictField punctured (turnF ((ps p).r / (2 * π)) p.d (b, rot p v k)) = pullAdd punctured (chart p v k)
        (fun u => p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - N) * (ps p).r) k.rep := by
  obtain ⟨h1, h2, h3⟩ := turn_punct (rot p v k)
  obtain ⟨c1, c2, c3⟩ := N21_2Fin.chart_conf hg 1
  have c4 := N21_2Fin.contOn_chart_back hg (ps p) 1
  have c5 : MapsTo (localCoord ((one p k).inv 1)) (points punctured) (points (⊤ : Window)) := fun _ _ => trivial
  have d1 := c1.comp h1 h3
  have d2 := c2.comp h2 h3
  have d3 := c5.comp h3
  have d4 : ContinuousOn (fun u => -(one p k).chartTerm (ps p) 1 (localCoord ((one p k).inv 1) (cis (rot p v k) * u)) + rot p v k * ((ps p).r / (2 * π))) (points punctured) :=
    (c4.comp h1.continuousOn h3).add continuousOn_const
  have e1 : pullAdd punctured (chart p v k) (fun u => p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - N) * (ps p).r) k.rep =
      shift (pullAdd punctured (fun u => cis (rot p v k) * u) (fun _ => rot p v k * ((ps p).r / (2 * π))) (cutExteriorField (ps p) (one p k) 1 k.rep))
        (p.d - N * (ps p).r) := by
    unfold cutExteriorField
    rw [N4_6FieldCompose.pullAdd_comp c1 c2 c5 c4 h1 h2 h3 continuousOn_const]
    exact pullAdd_const d1 d2 d3 d4 _ (fun u => by unfold chart; ring) _
  rw [e1]
  unfold turnF
  rw [restr_turn, restrict_shift', hb, N25_2Pin.shift_shift, N21_2.pullAdd_shift_window h1 h2 h3 continuousOn_const]
  congr 1; ring

/-- **`ForeHeightStep`.** -/
theorem foreHeightStep : N79_1For.ForeHeightStep := by
  intro p hp v Y φ hYm hφm hY hφ hJ
  have i0 := prob_wp hp
  have hs := ps_good hp
  obtain ⟨E, hE, hEa, hsep⟩ := exists_centred
  obtain ⟨b, φ₁, hP⟩ := exists_parts hp v hE hEa
  have h1 := centred_of_joint hp hE hEa hYm hφm hY hJ
  have h2 : ∀ᵐ k ∂wpField (ps p).r, φ₁ k - fmean p v (gap p k) ∈ E := by
    have h := noise hp hP.starts
    have hz : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points dWin) := continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet
    have h3 := ((N25_2.gff_iff hz).1 h).2.2
    have h4 := hEa h3
    filter_upwards [h4] with k hk
    simpa only [N25_2.regular_zero, sub_zero] using hk
  filter_upwards [h1, h2, hφ, hP.starts.matches', hP.eq, hP.red, hP.cen, N79_1For.ae_one hp (level_one hs hE hEa),
    N79_1For.ae_one hp (N40_2Rep.ae_generated hs)] with k a1 a2 a3 a4 a5 a6 a7 a8 a9 i hi
  obtain ⟨j, hj⟩ := sheets a3 a4
  have h0 := hsep _ _ _ _ a1 a2 hj
  rw [hj, h0, N25_2Pin.shift_zero, a5]
  obtain ⟨b₁, hb₁, hc₁⟩ := a8 i hi
  exact read_turn a9 (level_b hsep a6 a7 hb₁ hc₁)

end IGBlueprint.Lib.N79_1Fst
