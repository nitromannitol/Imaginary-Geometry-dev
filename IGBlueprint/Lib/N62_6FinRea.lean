import IGBlueprint.Lib.N62_5FinRec
import IGBlueprint.Lib.N62_5FinLaw
import IGBlueprint.Lib.N62_5FinTop
import IGBlueprint.Lib.N62_1Fin
import IGBlueprint.Lib.N62_7FinCht
import IGBlueprint.Lib.N62_6FinQCTol
import IGBlueprint.Lib.N62_6FinNac

/-!
# Node 62.6: the record of the arrival, read measurably

`exists_chart`: the chart of the slit on the closed half-plane, jointly measurable. `Read`: on an event `G` of all regular landings the record, the corners and the
rational genuine points are measurable functions of a measurable record; `exists_read`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_2Fin (Hyd)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N62_5Fin (slitC)

/-- **The slit chart on the closed half-plane is jointly measurable** in the curve and the point. -/
theorem exists_chart : ∃ Φ : Curve × ℂ → ℂ, Measurable Φ ∧
    ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w := by
  classical
  obtain ⟨Φ, hΦ, he⟩ := N62_5Fin.exists_phi
  let up : ℕ → ℂ → ℂ := fun n w => w + ((1 / ((n:ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hup : ∀ n, Measurable (up n) := fun n => (measurable_id.add_const _)
  let f : ℕ → Curve × ℂ → ℂ := fun n p => Φ (p.1, up n p.2)
  have hfm : ∀ n, Measurable (f n) := fun n => hΦ.comp (measurable_fst.prodMk ((hup n).comp measurable_snd))
  have hE : MeasurableSet {p | ∃ c, Tendsto (fun n => f n p) atTop (𝓝 c)} := MeasureTheory.measurableSet_exists_tendsto hfm
  set E := {p | ∃ c, Tendsto (fun n => f n p) atTop (𝓝 c)} with hEd
  let L : Curve × ℂ → ℂ := fun p => if h : p ∈ E then h.choose else 0
  have hL : Measurable L := by
    refine measurable_of_tendsto_metrizable (f := fun n p => if p ∈ E then f n p else 0) (fun n => Measurable.ite hE (hfm n) measurable_const) ?_
    refine tendsto_pi_nhds.2 fun p => ?_
    by_cases h : p ∈ E
    · simp only [h, ite_true]
      have e : L p = h.choose := dite_eq_left h
      rw [e]; exact h.choose_spec
    · simp only [h, ite_false]
      have e : L p = 0 := dite_eq_right h
      rw [e]; exact tendsto_const_nhds
  refine ⟨L, hL, fun A z x p e S w hw => ?_⟩
  have hn : ∀ n, up n w ∈ H := fun n => by
    show 0 < (w + ((1 / ((n:ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
    have h2 : (((1 / ((n:ℝ) + 1) : ℝ) : ℂ) * Complex.I).im = 1 / ((n:ℝ) + 1) := by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    rw [Complex.add_im, h2]
    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    linarith
  have h1 : Tendsto (fun n => up n w) atTop (𝓝 w) := by
    have h2 : Tendsto (fun n : ℕ => ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0:ℝ):ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 := (h2.mul_const Complex.I).const_add w
    rwa [Complex.ofReal_zero, zero_mul, add_zero] at h3
  have h3 : Tendsto (fun n => f n (A, w)) atTop (𝓝 (hf A w)) := by
    have h4 : Tendsto (fun n => up n w) atTop (𝓝[{v : ℂ | 0 ≤ v.im}] w) := tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => le_of_lt (show 0 < (up n w).im from hn n)⟩
    refine ((S.cont w hw).tendsto.comp h4).congr fun n => ?_
    exact (he A z x p e S _ (hn n)).symm
  have hm : (A, w) ∈ E := ⟨_, h3⟩
  have e1 : L (A, w) = hm.choose := dite_eq_left hm
  rw [e1]; exact tendsto_nhds_unique hm.choose_spec h3

/-- The type of records. -/
abbrev Rec := Curve × ℤ × ℝ

/-- The record, read measurably on an event which contains almost every regular landing. -/
structure Read (k θ : ℝ) (d : Steps) (z : ℂ) (G : Set HField) (ρ : HField → Rec) (p : Side → Rec → ℝ) (x : Rec → ℝ) (t : ℚ → Rec → ℝ) (Z : HField → HField) : Prop where
  ev : MeasurableSet G
  mr : Measurable ρ
  mp : ∀ s, Measurable (p s)
  mx : Measurable x
  mt : ∀ v, Measurable (t v)
  mZ : Measurable Z
  full : ∀ᵐ h ∂d.law, (⟨k,θ,d,z,h⟩ : Arrival).regularHit → h ∈ G
  reg : ∀ h ∈ G, (⟨k,θ,d,z,h⟩ : Arrival).regularHit
  known : ∀ h ∈ G, N62_5Fin.Known ⟨k,θ,d,z,h⟩
  hyd : ∀ h ∈ G, let a : Arrival := ⟨k,θ,d,z,h⟩; Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2
  record : ∀ h ∈ G, (⟨k,θ,d,z,h⟩ : Arrival).record = ρ h
  port : ∀ h ∈ G, ∀ s, (⟨k,θ,d,z,h⟩ : Arrival).port s = p s (ρ h)
  land : ∀ h ∈ G, (⟨k,θ,d,z,h⟩ : Arrival).x = x (ρ h)
  rat : ∀ h ∈ G, ∀ (v : ℚ) (u : ℝ), u ∉ Icc (p .left (ρ h)) (p .right (ρ h)) → (hf (ρ h).1 u).re = v → u = t v (ρ h)
  unz : ∀ h ∈ G, (⟨k,θ,d,z,h⟩ : Arrival).unzipped = Z h
  law : Given (d.law.restrict G) ρ Z fun r => (slitC k θ d r).law

/-- **The record is read measurably.** -/
theorem exists_read {k θ : ℝ} {d : Steps} {z : ℂ} (hk : k ∈ Ioo (2:ℝ) 4) (hd : d.valid) (hz : z ∈ H) : ∃ G ρ p x t Z, Read k θ d z G ρ p x t Z := by
  classical
  have hfl : flowing k := ⟨by linarith [hk.1], hk.2⟩
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have hP := N42_1Fin.prob_law hfl hd
  have hkn : ∀ᵐ h ∂d.law, (⟨k,θ,d,z,h⟩ : Arrival).regularHit → N62_5Fin.Known ⟨k,θ,d,z,h⟩ := by
    have hK : narrow (dual k) := by
      have h0 : 0 < k := hfl.1
      refine ⟨?_, ?_⟩ <;> unfold dual
      · rw [lt_div_iff₀ h0]; linarith [hk.2]
      · rw [div_lt_iff₀ h0]; linarith [hk.1]
    have := N62_5Fin.known_ae N62_1Fin.statement N62_5Fin.seamStep (θ := θ) hK hd hz
    rwa [show dual (dual k) = k by unfold dual; field_simp] at this
  obtain ⟨hN, hG0⟩ := N62_5Fin.lawStep k θ d z hfl hk.1.ne' hd hz hkn
  set reg : Set HField := {h | (⟨k,θ,d,z,h⟩ : Arrival).regularHit} with hreg
  set P := d.law.restrict reg with hPd
  have hrec : AEMeasurable (fun h => (⟨k,θ,d,z,h⟩ : Arrival).record) P := hG0.1
  have hunz : AEMeasurable (fun h => (⟨k,θ,d,z,h⟩ : Arrival).unzipped) P := hG0.2.1
  have hall : ∀ᵐ h ∂P, h ∈ reg ∧ N62_5Fin.Known ⟨k,θ,d,z,h⟩ ∧ (let a : Arrival := ⟨k,θ,d,z,h⟩; Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2) := by
    refine (ae_restrict_iff'₀ hN).2 ?_
    filter_upwards [hkn, N62_2Fin.ae_wlk (θ := θ) hfl hd hz] with h h1 ⟨q, h2⟩ hh
    exact ⟨hh, h1 hh, N62_5Fin.hyd_of hz h2 hh (h1 hh).law.1.2.1⟩
  obtain ⟨G, hG, hGm, hGs⟩ := ((hall.and hrec.ae_eq_mk).and hunz.ae_eq_mk).exists_measurable_mem
  have hrcm : Measurable (hrec.mk _) := hrec.measurable_mk
  have hfull : ∀ᵐ h ∂d.law, h ∈ reg → h ∈ G := (ae_restrict_iff'₀ hN).1 hG
  have hre : ∀ h ∈ G, (⟨k,θ,d,z,h⟩ : Arrival).record = hrec.mk _ h := fun h hh => (hGs h hh).1.2
  let c : HField → Curve := fun h => (hrec.mk _ h).1
  have hc : Measurable c := measurable_fst.comp hrcm
  have hce : ∀ h ∈ G, (⟨k,θ,d,z,h⟩ : Arrival).stem = c h := fun h hh => congrArg Prod.fst (hre h hh)
  let y : HField → ℝ := fun h => (value (c h).finish).re
  have hyc : ∀ h ∈ G, (⟨k,θ,d,z,h⟩ : Arrival).x = y h := fun h hh => by
    show (value (⟨k,θ,d,z,h⟩ : Arrival).stem.finish).re = (value (c h).finish).re
    rw [hce h hh]
  have hSl : ∀ h ∈ G, Slit (c h) z (y h) (⟨k,θ,d,z,h⟩ : Arrival).port (⟨k,θ,d,z,h⟩ : Arrival).seam := fun h hh => by
    have := (hGs h hh).1.1.2.1.slit
    rw [hce h hh, hyc h hh] at this
    exact this
  have hy : Measurable y := N43_3Fin.measurable_re.comp (N43_3Fin.measurable_finish.comp hc)
  obtain ⟨R, hR, hRe⟩ := N62_7Fin.exists_real hGm hc fun h hh => ⟨_, _, _, _, hSl h hh⟩
  obtain ⟨l, r, hl, hr, hlr⟩ := N62_7Fin.exists_corners hGm hR hy (e := fun h => (⟨k,θ,d,z,h⟩ : Arrival).port) (fun h hh => ⟨_, _, hSl h hh⟩) hRe
  have hinj : ∀ h ∈ G, ∀ v v' : ℝ, v ∉ Icc (l h) (r h) → v' ∉ Icc (l h) (r h) → (R (h, v)).re = (R (h, v')).re → v = v' := by
    intro h hh v v' h1 h2 h3
    rw [(hlr h hh).1, (hlr h hh).2] at h1 h2
    rw [hRe h hh, hRe h hh] at h3
    exact (hSl h hh).re_inj h1 h2 h3
  choose t ht htv using fun w : ℝ => N62_7Fin.exists_old hGm hR hl hr hinj w
  let t' : ℚ → HField → ℝ := fun v h => if y h = v then 0 else t v h
  have ht' : ∀ v, Measurable (t' v) := fun v => Measurable.ite (hy (measurableSet_singleton _)) measurable_const (ht _)
  -- what the record knows
  have htr : ∀ h ∈ G, ∀ (v : ℚ) (u : ℝ), u ∉ Icc (l h) (r h) → (hf (c h) u).re = v → u = t' v h := fun h hh v u h1 h2 => by
    have h3 : y h ≠ v := by
      rw [(hlr h hh).1, (hlr h hh).2] at h1
      exact fun h => ((hSl _ hh).out_real h1).1 (h2.trans h.symm)
    show u = if y h = v then 0 else t v h
    rw [ite_eq_right h3]
    exact htv v h hh u h1 (by rw [hRe h hh]; exact h2)
  have hex : ∀ h ∈ G, ∀ v : ℚ, y h ≠ v → ∃ u, u ∉ Icc (l h) (r h) ∧ (hf (c h) u).re = v := fun h hh v hv => by
    have S := hSl h hh
    have e : ∀ u : ℝ, (value ((c h).hydroChart (realPt u))).re = (hf (c h) u).re := fun u => by rw [S.f_real]; rfl
    rcases hv.lt_or_gt with h1 | h1
    · obtain ⟨u, hu, h2⟩ := S.outR.surjOn (show (v:ℝ) ∈ Ioi (y h) from h1)
      refine ⟨u, fun h3 => ?_, (e u).symm.trans h2⟩
      rw [(hlr h hh).2] at h3
      exact absurd h3.2 (not_le.2 hu)
    · obtain ⟨u, hu, h2⟩ := S.outL.surjOn (show (v:ℝ) ∈ Iio (y h) from h1)
      refine ⟨u, fun h3 => ?_, (e u).symm.trans h2⟩
      rw [(hlr h hh).1] at h3
      exact absurd h3.1 (not_le.2 hu)
  have hrecv : Recovers (d.law.restrict G) (hrec.mk _) (fun h => (l h, r h, fun v => t' v h)) := by
    refine N32_3Fin.recovers_std (N26_1Fin.stdAe_std _) hrcm.aemeasurable (hl.prodMk (hr.prodMk (measurable_pi_iff.2 ht'))).aemeasurable (D := G) (ae_restrict_mem hGm) fun h hh h' hh' he => ?_
    have e0 : (⟨k,θ,d,z,h⟩ : Arrival).record = (⟨k,θ,d,z,h'⟩ : Arrival).record := (hre h hh).trans (he.trans (hre h' hh').symm)
    have e1 : c h = c h' := congrArg Prod.fst he
    have e2 : ∀ s, (⟨k,θ,d,z,h⟩ : Arrival).port s = (⟨k,θ,d,z,h'⟩ : Arrival).port s := SameRecord.port_eq ⟨rfl, rfl, rfl, e0⟩
    have el : l h = l h' := by rw [(hlr h hh).1, (hlr h' hh').1, e2]
    have er : r h = r h' := by rw [(hlr h hh).2, (hlr h' hh').2, e2]
    have ey : y h = y h' := by show (value (c h).finish).re = (value (c h').finish).re; rw [e1]
    have et : ∀ v, t' v h = t' v h' := fun v => by
      by_cases hv : y h = v
      · show (if y h = v then 0 else t v h) = if y h' = v then 0 else t v h'
        rw [ite_eq_left hv, ite_eq_left (ey ▸ hv)]
      · obtain ⟨u, h1, h2⟩ := hex h hh v hv
        rw [← htr h hh v u h1 h2]
        exact htr h' hh' v u (by rwa [← el, ← er]) (by rw [← e1]; exact h2)
    rw [el, er]
    exact congrArg (fun q => (l h', r h', q)) (funext et)
  obtain ⟨-, f, hf, hfe⟩ := hrecv
  obtain ⟨G', hG', hGm', hGs'⟩ := (((ae_restrict_iff' hGm).1 hfe)).exists_measurable_mem
  have hsub : G ∩ G' ⊆ G := inter_subset_left
  have hfull' : ∀ᵐ h ∂d.law, h ∈ reg → h ∈ G ∩ G' := by filter_upwards [hfull, hG'] with h h1 h2 h3 using ⟨h1 h3, h2⟩
  refine ⟨G ∩ G', hrec.mk _, fun s ρ => s.select (f ρ).1 (f ρ).2.1, fun ρ => (value ρ.1.finish).re, fun v ρ => (f ρ).2.2 v, hunz.mk _,
    ⟨hGm.inter hGm', hrcm, fun s => ?_, N43_3Fin.measurable_re.comp (N43_3Fin.measurable_finish.comp measurable_fst), fun v => ?_, hunz.measurable_mk, hfull', fun h hh => (hGs h hh.1).1.1.1,
      fun h hh => (hGs h hh.1).1.1.2.1, fun h hh => (hGs h hh.1).1.1.2.2, fun h hh => hre h hh.1, fun h hh s => ?_, fun h hh => hyc h hh.1, fun h hh v u h1 h2 => ?_,
      fun h hh => (hGs h hh.1).2, ?_⟩⟩
  · cases s
    · exact measurable_fst.comp hf
    · exact (measurable_fst.comp measurable_snd).comp hf
  · exact (measurable_pi_apply v).comp ((measurable_snd.comp measurable_snd).comp hf)
  · have e := hGs' h hh.2 hh.1
    cases s
    · show (⟨k,θ,d,z,h⟩ : Arrival).port .left = (f (hrec.mk _ h)).1
      rw [e]; exact (hlr h hh.1).1.symm
    · show (⟨k,θ,d,z,h⟩ : Arrival).port .right = (f (hrec.mk _ h)).2.1
      rw [e]; exact (hlr h hh.1).2.symm
  · have e := hGs' h hh.2 hh.1
    show u = (f (hrec.mk _ h)).2.2 v
    have h1 : u ∉ Icc (f (hrec.mk _ h)).1 (f (hrec.mk _ h)).2.1 := h1
    rw [e] at h1 ⊢
    exact htr h hh.1 v u h1 h2
  · have e : d.law.restrict (G ∩ G') = P := Measure.restrict_congr_set (by
      filter_upwards [hfull'] with h h1
      exact propext ⟨fun hh => (hGs h hh.1).1.1.1, h1⟩)
    rw [e]
    exact RMk.given_congr hG0 hrec.ae_eq_mk hunz.ae_eq_mk

end IGBlueprint.Lib.N62_6Fin
