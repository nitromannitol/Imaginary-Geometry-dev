import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.Lib.N78_MhdTrn
import IGBlueprint.Lib.N78_ThnSle
import IGBlueprint.S76Quantum
import MoT.S16C3BE
import MoT.Sk16Fib
import MoT.S08S1B

/-!
# 16.C3c, part F: the shore lengths of the cone field plus `u` (no probability)

`shore_weyl`: `d` lists the pieces for the field `h`, `d'` those for `h + u` with the same curve. If the beads of `d` are good (part E), the shore
lengths of `d'` are those of `d` times `e^{γu/2}` at the visit. A piece of `d'` is a piece of `d` in a dilated chart (13.C0, `determined`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C3B

variable {γ : ℝ} {q : Dec ⊤ 1} {d d' : CutData} {u : ℂ → ℝ}

/-- A density read before or after a map. -/
theorem map_dens {ν : Measure ℝ} {g : ℝ → ℝ} (hg : AEMeasurable g ν) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (ν.map g).withDensity f = (ν.withDensity fun x => f (g x)).map g := by
  have e1 := hg.ae_eq_mk
  have e2 : (fun x => f (g x)) =ᵐ[ν] fun x => f (hg.mk g x) := by filter_upwards [e1] with x hx; rw [hx]
  rw [Measure.map_congr e1, Measure.map_congr ((withDensity_absolutelyContinuous ν _).ae_eq e1), withDensity_congr_ae e2]
  ext B hB
  rw [withDensity_apply _ hB, setLIntegral_map hB hf hg.measurable_mk, Measure.map_apply hg.measurable_mk hB,
    withDensity_apply _ (hg.measurable_mk hB)]

/-- The factor `e^{γu/2}` at the visit is a measurable function of the time. -/
theorem meas_visit (hu : ContinuousOn u {0}ᶜ) (c : Curve) :
    Measurable fun t => ENNReal.ofReal (Real.exp (γ / 2 * u (value (c.run t)))) := by
  have : BorelSpace Sph := ⟨rfl⟩
  have h1 : Measurable u := measurable_of_continuousOn_compl_singleton 0 hu
  have h2 : Measurable value := measurable_of_continuousOn_compl_singleton pole (S08S1.continuousOn_value fun h => h rfl)
  exact (((h1.comp (h2.comp (Lib.N17_2Window.continuous_run c).measurable)).const_mul (γ / 2)).exp).ennreal_ofReal

theorem value_ne {p : Sph} (h0 : p ≠ pt 0) (h1 : p ≠ pole) : value p ≠ 0 := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
  exact fun h => h0 (congrArg pt (h : w = 0))

/-- The chart of a piece in finite coordinates, up to the two banks. -/
theorem chart_good (hd : IsSlitCut γ q d) (hg : Sk16.SlitGeometry (q.2 0) d) {m : ℕ} (hm : (d.out m).isSome) :
    ContinuousOn (localCoord (d.piece m).F) {z | 0 ≤ z.im ∧ z ≠ 0} ∧
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0}, localCoord (d.piece m).F z ≠ 0) ∧
      ∀ s : Side, ∀ x > 0, localCoord (d.piece m).F ((s.sign * x : ℝ) : ℂ) = value ((q.2 0).run ((d.piece m).u s x)) := by
  have hv : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0}, (d.piece m).F (pt z) ≠ pt 0 ∧ (d.piece m).F (pt z) ≠ pole := by
    rintro z ⟨h0, h1⟩
    rcases h0.eq_or_lt with h2 | h2
    · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h2.symm)
      have hr : z.re ≠ 0 := fun h => h1 (by rw [hz, h]; rfl)
      obtain ⟨s, x, hx, e⟩ : ∃ s : Side, ∃ x > 0, z.re = s.sign * x := by
        rcases hr.lt_or_gt with h | h
        · exact ⟨.left, -z.re, neg_pos.2 h, by simp [Side.sign]⟩
        · exact ⟨.right, z.re, h, by simp [Side.sign]⟩
      obtain ⟨r1, r2, r3, r4⟩ := Sk16.piece_run hd hm s hx
      have h3 : (d.piece m).F (pt z) = (q.2 0).run ((d.piece m).u s x) := by rw [← r1, realPt, ← e, ← hz]
      have h4 := hg.ends _ ⟨r3.trans r2.1.le, r2.2.le.trans r4⟩
      rw [h3]
      exact ⟨fun h => (r3.trans_lt r2.1).ne' (h4.1.1 h), fun h => (r2.2.trans_le r4).ne (h4.2.1 h)⟩
    · have h3 : (d.piece m).F (pt z) ∈ (d.piece m).U := (Sk16.piece_ext hd hm).1.2.2.1.mapsTo (S13C0.pt_mem.2 h2)
      have h4 := Lib.SphereTopology.isComp_subset (Sk16.piece_comp hd hg hm) h3
      exact ⟨fun h => h4 ⟨0, unitInterval.zero_mem, by rw [h]; exact ((hg.ends 0 unitInterval.zero_mem).1).2 rfl⟩,
        fun h => h4 (h ▸ Sk16.pole_mem_trace hg)⟩
  refine ⟨?_, fun z hz => value_ne (hv z hz).1 (hv z hz).2, fun s x hx => ?_⟩
  · have hcl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => by
      have h1 : z ∈ closure H := by rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; exact hz
      exact map_mem_closure OnePoint.continuous_coe h1 fun w hw => S13C0.pt_mem.2 hw
    exact (S08S1.continuousOn_value (A := {pole}ᶜ) fun h => h rfl).comp
      ((Sk16.piece_ext hd hm).2.comp OnePoint.continuous_coe.continuousOn fun z hz => hcl z hz.1) fun z hz => (hv z hz).2
  · exact congrArg value (Sk16.piece_run hd hm s hx).1

/-- The field of an entry. -/
theorem field_of (hd : IsSlitCut γ q d) {m : ℕ} (hm : (d.out m).isSome) :
    fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) q.1 := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, hr, -, e⟩ := hd.1 m l' g hg
  rw [fieldAt_eq hg, e, (S13C0.single_eq hr).2]

/-- **One bead**: the length of a bank on the time line, for `h` and for `h + u`. -/
theorem bead_weyl (hγ : γ ∈ Ioo 0 2) (hd : IsSlitCut γ q d) (hg : Sk16.SlitGeometry (q.2 0) d) (hu : ContinuousOn u {0}ᶜ)
    (hli : LocallyIntegrable u volume) (hd' : IsSlitCut γ (q.1 + regular ⊤ u, q.2) d') {m m' : ℕ} (hm : (d.out m).isSome)
    (hm' : (d'.out m').isSome) (hG : Good γ (fieldAt d.out m)) (hU : (d.piece m).U = (d'.piece m').U) (s : Side) :
    (bankLen γ (fieldAt d'.out m') s).map ((d'.piece m').u s) =
      ((bankLen γ (fieldAt d.out m) s).map ((d.piece m).u s)).withDensity fun t =>
        ENNReal.ofReal (Real.exp (γ / 2 * u (value ((q.2 0).run t)))) := by
  have hK : pole ∉ planeRegion := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  have hp := (Sk16.piece_of hd hm).1
  have hp' : IsPiece planeRegion (fun _ => q.2 0) (d'.piece m') := (Sk16.piece_of hd' hm').1
  obtain ⟨α, hα, h1, -, h3, -, -⟩ := S13C0.determined (S13C0.goodWalls_slit (c := q.2) hg.once) hp hp' hU hK
  obtain ⟨g1, g2, g3⟩ := chart_good hd hg hm
  have hpU : pole ∉ (d.piece m).U := fun h => Lib.SphereTopology.isComp_subset (Sk16.piece_comp hd hg hm) h (Sk16.pole_mem_trace hg)
  obtain ⟨-, d1, b1⟩ := S13C0.chart_fin (hp.2 .left).1 hpU
  have hf : Conf (localCoord (d.piece m).F) hWin ⊤ := ⟨d1, b1.injOn, fun _ _ => trivial⟩
  set f := localCoord (d.piece m).F with hfdef
  set g := fieldAt d.out m
  have hv : ContinuousOn (fun z => u (f z)) {z | 0 ≤ z.im ∧ z ≠ 0} := hu.comp g1 g2
  have hv' : ContinuousOn (fun z => u (f z)) (points hWin) := hv.mono (subset_union_left.trans edge_sub)
  have hα' := inv_pos.2 hα
  -- the field of the second list is the first one with an addition, dilated
  have e1 : chg γ hWin f (q.1 + regular ⊤ u) = g + regular hWin fun z => u (f z) := by
    obtain ⟨P, -, hP, hI, -⟩ := Lib.N4_6FieldCompose.pullAdd_rule hf.diff hf.inj hf.maps (hf.corr_cont γ)
    rw [show g = chg γ hWin f q.1 from field_of hd hm]
    refine S03S2.fext fun φ => ?_
    unfold chg
    rw [S03S2.add_app, hP, hP, S03S2.add_app, S03S2.reg_apply (hli.locallyIntegrableOn _), hI, S03S2.reg_apply (S03S2.loc_cont hv')]
    ring
  have e2 : fieldAt d'.out m' = chg γ hWin (mulChart (α⁻¹ : ℝ)) (g + regular hWin fun z => u (f z)) := by
    rw [field_of hd' hm', ← e1, chg_comp γ hf (conf_mul_half hα')]
    refine S13C0.chg_congr _ fun z hz => congrArg value ?_
    have hz' : 0 < z.im := hz
    have h5 : ((α⁻¹ : ℝ) : ℂ) * z ∈ H := by
      show 0 < (((α⁻¹ : ℝ) : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_pos hα' hz'
    refine Eq.trans ?_ (h1 _ h5).symm
    show (d'.piece m').F (pt z) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hα.ne', Complex.ofReal_one, one_mul]
  obtain ⟨G1, L1⟩ := hG.add hv
  rw [e2, (G1.dil hγ hα').2 s, L1 s, inv_inv]
  -- both sides on the time line
  have hr : ∀ (p : Piece), IsPiece planeRegion (fun _ => q.2 0) p → ContinuousOn (p.u s) (Ioi 0) := fun p hp => (hp.2 s).2.2.2.2.1
  have hc : ∀ {ν : Measure ℝ} {w : ℝ → ℝ}, ContinuousOn w (Ioi 0) → AEMeasurable w (ν.restrict (Ioi 0)) := fun h => h.aemeasurable measurableSet_Ioi
  have hae : ∀ᵐ x ∂bankLen γ g s, x ∈ Ioi (0 : ℝ) := by unfold bankLen; exact ae_restrict_mem measurableSet_Ioi
  have hu1 : AEMeasurable ((d.piece m).u s) (bankLen γ g s) := hc (hr _ hp)
  rw [map_dens hu1 (meas_visit hu _)]
  have e3 : ((bankLen γ g s).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u (f ((s.sign * x : ℝ) : ℂ))))) =
      (bankLen γ g s).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u (value ((q.2 0).run ((d.piece m).u s x))))) :=
    withDensity_congr_ae (by filter_upwards [hae] with x hx; rw [g3 s x hx])
  rw [e3]
  set ν := (bankLen γ g s).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u (value ((q.2 0).run ((d.piece m).u s x)))))
  have hac : ν ≪ bankLen γ g s := withDensity_absolutelyContinuous _ _
  have h6 : ∀ᵐ x ∂ν, (d'.piece m').u s (α * x) = (d.piece m).u s x := by
    filter_upwards [hac.ae_le hae] with x hx using (h3 s x hx).symm
  have h7 : ∀ᵐ x ∂ν.map (fun x => α * x), x ∈ Ioi (0 : ℝ) := (ae_map_iff (measurable_const_mul α).aemeasurable measurableSet_Ioi).2
    (by filter_upwards [hac.ae_le hae] with x hx using mul_pos hα hx)
  have h8 : AEMeasurable ((d'.piece m').u s) (ν.map fun x => α * x) := by
    rw [← Measure.restrict_eq_self_of_ae_mem h7]; exact hc (hr _ hp')
  rw [AEMeasurable.map_map_of_aemeasurable h8 (measurable_const_mul α).aemeasurable]
  exact Measure.map_congr h6

/-- **16.C3c without probability**: the shore lengths for `h` and `h + u`. -/
theorem shore_weyl (hγ : γ ∈ Ioo 0 2) (hd : IsSlitCut γ q d) (hg : Sk16.SlitGeometry (q.2 0) d)
    (hG : ∀ m, (d.out m).isSome → Good γ (fieldAt d.out m)) (hu : ContinuousOn u {0}ᶜ)
    (hli : LocallyIntegrable u volume) (hd' : IsSlitCut γ (q.1 + regular ⊤ u, q.2) d') (s : Side) :
    shoreLen γ d' s = (shoreLen γ d s).withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * u (value ((q.2 0).run t)))) := by
  have ex : ∀ m : {m // (d.out m).isSome}, ∃ m' : {m // (d'.out m).isSome}, (d'.piece m').U = (d.piece m).U := fun m => by
    obtain ⟨m', h1, -, h2⟩ := hd'.2.2.1 0 0 (q.1 + regular ⊤ u) q.2 rfl _ (Sk16.piece_of hd m.2).1
    exact ⟨⟨m', h1⟩, h2⟩
  have ex' : ∀ m : {m // (d'.out m).isSome}, ∃ m' : {m // (d.out m).isSome}, (d.piece m').U = (d'.piece m).U := fun m => by
    obtain ⟨m', h1, -, h2⟩ := hd.2.2.1 0 0 q.1 q.2 rfl _ (Sk16.piece_of hd' m.2).1
    exact ⟨⟨m', h1⟩, h2⟩
  choose f hf using ex
  choose f' hf' using ex'
  let e : {m // (d.out m).isSome} ≃ {m // (d'.out m).isSome} :=
    { toFun := f
      invFun := f'
      left_inv := fun m => Subtype.ext (hd.2.1 _ _ (f' (f m)).2 m.2
        ((Sk16.piece_of hd (f' (f m)).2).2.trans (Sk16.piece_of hd m.2).2.symm) ((hf' _).trans (hf _)))
      right_inv := fun m => Subtype.ext (hd'.2.1 _ _ (f (f' m)).2 m.2
        ((Sk16.piece_of hd' (f (f' m)).2).2.trans (Sk16.piece_of hd' m.2).2.symm) ((hf _).trans (hf' _))) }
  have aux : ∀ (d : CutData), shoreLen γ d s =
      Measure.sum fun m : {m // (d.out m).isSome} => (bankLen γ (fieldAt d.out m) s).map ((d.piece m).u s) := fun d => by
    ext B hB
    rw [shoreLen, Measure.sum_apply _ hB, Measure.sum_apply _ hB, ← tsum_subtype_eq_of_support_subset (s := {m | (d.out m).isSome}) fun j hj => by
      by_contra hn; exact hj (by simp only [ite_eq_right (show ¬ (d.out j).isSome from hn)]; rfl)]
    exact tsum_congr fun j => by rw [ite_eq_left (show (d.out j).isSome from j.2)]
  rw [aux d', aux d, withDensity_sum]
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB, ← e.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [bead_weyl hγ hd hg hu hli hd' m.2 (e m).2 (hG m m.2) (hf m).symm s]

end MoT.S16C3B
