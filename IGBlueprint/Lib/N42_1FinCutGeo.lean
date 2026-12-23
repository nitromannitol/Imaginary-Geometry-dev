import IGBlueprint.Lib.N42_1FinFine
import IGBlueprint.Lib.LiftedFuture
import InteractingSLE.Spec.Supplement.GW2NuConv

/-!
# Node 42.1: the chart at a finite time of a stage

`Reg.geo`: at every positive finite time `t` up to and including the lifetime of a regular stage, the
zipping chart is a chart of the domain that remains after the segment (`Geo`). The segment touches the
real line at points that move away from `0` on each side.
`Cut.real_val`: the real values of the chart and the points alive at `t`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.StrongMarkov
  InteractingSLE MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)

theorem al_up {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) {s : Side} {x z : ℝ} (hx : 0 < s.sign * x)
    (hxz : s.sign * x ≤ s.sign * z) (ha : Al W t x) : Al W t z := by
  have key : ∀ {W : ℝ → ℝ} (_ : Drv W t) {x z : ℝ} (_ : 0 < x) (_ : x ≤ z) (_ : Al W t x), Al W t z := by
    intro W h x z hx hxz ha
    exact (h.al_iff (hx.trans_le hxz)).2
      (Theorem14.GW2Nu.alive_of_le_point h.cont h.pos.le ((h.al_iff hx).1 ha) hxz)
  cases s
  · exact Drv.al_neg.1 (key h.neg (x := -x) (z := -z) (by simpa [Side.sign] using hx)
      (by simpa [Side.sign] using hxz) (Drv.al_neg.2 ha))
  · exact key h (by simpa [Side.sign] using hx) (by simpa [Side.sign] using hxz) ha

variable {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap}

theorem _root_.IGBlueprint.Lib.N6_4Fin.Cut.drv (h : Cut W t A Z) : Drv W t := ⟨h.cont, h.zero, h.pos⟩

theorem _root_.IGBlueprint.Lib.N6_4Fin.Cut.clos (h : Cut W t A Z) {u : ℝ} {z : ℂ} (he : Z (realPt u) = pt z) :
    z ∈ closure (dom W t) := by
  have := Cut.neBot_H u
  have h1 : Tendsto pt (𝓝[H] (u : ℂ)) (𝓝[closure half] (realPt u)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (u : ℂ)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
  have h2 := (h.chart _ (N7_3Fin.realPt_mem u)).tendsto.comp h1
  rw [he] at h2
  have h3 := (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).tendsto.comp h2
  refine mem_closure_of_tendsto h3 (eventually_nhdsWithin_of_forall fun w hw => ?_)
  show value (Z (pt w)) ∈ _
  rw [h.inv w hw]
  exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.cont h.zero h.pos.le hw

/-- **The value of the chart at a real point off `0`** is a point of the visited set, or a real point
of the same side that is alive. -/
theorem _root_.IGBlueprint.Lib.N6_4Fin.Cut.real_val (h : Cut W t A Z) (h0A : (0 : ℂ) ∈ A) (hinf : Z pole = pole)
    (hmaps : MapsTo Z (closure half) (closure half))
    (hne : ∀ x ∈ closure half, x ∉ half → ∀ z₀ ∈ H, Z x ≠ Z (pt z₀))
    (hpole : ∀ x ∈ closure half, Z x = Z pole → x = pole) {s : Side} {x : ℝ} (hx : x ∈ s.ray) :
    (∃ z ∈ A, Z (realPt x) = pt z) ∨
      ∃ y ∈ s.ray, Z (realPt x) = realPt y ∧ Al W t y ∧ img W t y = x := by
  rcases closed_cases (hmaps (N7_3Fin.realPt_mem x)) with ⟨z, hz, he⟩ | h1 | ⟨y, h1⟩
  · by_cases hA : z ∈ A
    · exact Or.inl ⟨z, hA, he.symm⟩
    · have hd := h.mem_dom_of_closure hz hA (h.clos he.symm)
      have h2 : Z (pt (fwdMap W t z)) = pt z := by
        have h3 : fwdMap W t z ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont h.pos.le hd
        rw [h.inv _ h3, QuantumZipper.RS.fwdMapInv_fwdMap h.cont h.zero h.pos.le hd]
      exact absurd (he.symm.trans h2.symm) (hne _ (N7_3Fin.realPt_mem x) (realPt_not_half x) _
        (QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont h.pos.le hd))
  · rw [← hinf] at h1
    exact absurd (hpole _ (N7_3Fin.realPt_mem x) h1) (realPt_ne_pole x)
  · by_cases hA : (y : ℂ) ∈ A
    · exact Or.inl ⟨y, hA, h1⟩
    · have hy0 : y ≠ 0 := by rintro rfl; exact hA (by simpa using h0A)
      have hal := h.live hy0 hA (h.clos h1)
      have him := h.img_of_zip hal h1
      refine Or.inr ⟨y, ?_, h1, hal, him⟩
      obtain ⟨e, he⟩ := exists_side hy0
      have h2 : 0 < e.sign * img W t y := by
        cases e with
        | right =>
          have := h.img_pos (x := y) (by simpa [Side.ray, Side.sign] using he) hal
          simpa [Side.sign] using this
        | left =>
          have h3 : 0 < img (fun s => -W s) t (-y) := by
            obtain ⟨v, hv⟩ := Drv.al_neg.2 hal
            exact re_fwdMap_pos h.drv.neg.cont h.drv.neg.zero (show 0 < -y by
              have h4 : 0 < (-1 : ℝ) * y := he
              linarith) hv
              ⟨h.pos.le, le_rfl⟩
          rw [h.drv.img_neg] at h3
          simpa [Side.sign] using h3
      rw [him] at h2
      rwa [side_unique (s := s) (s' := e) hx h2]

/-- The real points of the segment of a regular stage move away from `0`. -/
theorem Reg.inc {w : Word} {a : Stage} (h : Reg w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) :
    Inc fun u : ℝ => pt (a.η ((t : ℝ) * u).toNNReal) := by
  intro e s hs u hu hsu x hx y hy h1 h2
  have h1' : a.η ((t : ℝ) * s).toNNReal = x := OnePoint.coe_injective h1
  have h2' : a.η ((t : ℝ) * u).toNNReal = y := OnePoint.coe_injective h2
  set s' := ((t : ℝ) * s).toNNReal
  set u' := ((t : ℝ) * u).toNNReal with hu'
  have hle : s' ≤ u' := Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hsu t.coe_nonneg)
  have hut : u' ≤ t := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hu.2)
  rcases hle.eq_or_lt with h3 | h3
  · rw [h3, h2'] at h1'
    rw [Complex.ofReal_injective h1']
  · have hul : (u' : ℝ≥0∞) ≤ a.life := (ENNReal.coe_le_coe.2 hut).trans ht
    obtain ⟨r, -, h5, h6⟩ := N2_8.exists_record h.gen.1 h.fr.1 h.zero h.inj (bot_le.trans_lt h3) hul
      (by rw [h2', Complex.ofReal_im])
    have h7 := h6 s' h3 (by rw [h1', Complex.ofReal_im])
    rw [h2', Complex.ofReal_re] at h5 h7
    rw [h1', Complex.ofReal_re, side_unique h5 hy] at h7
    rw [abs_ray hx, abs_ray hy]
    exact h7.le

theorem Reg.segment_eq {w : Word} {a : Stage} (h : Reg w a) (t : ℝ≥0) :
    ∃ R : RawCurve, a.segment t = Curve.ofRaw R ∧ ∀ u : unitInterval, R u = pt (a.η ((t : ℝ) * u).toNNReal) :=
  ⟨⟨fun u => pt (a.η ((t : ℝ) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp (h.cont.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)))⟩, N1_2.ofFun_eq_ofRaw fun _ => rfl, fun _ => rfl⟩

/-- **The chart at a finite time.** -/
theorem Reg.geo {w : Word} {a : Stage} (h : Reg w a) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    Geo (a.zipChart t) (a.segment t) := by
  obtain ⟨b, hb, hbW, hbη, hbZ, hbs, -⟩ := h.exists_fine ht0 ht
  have hcut := cut_of hb.good ht0
  have htr := trace_segment hb.good ht0
  obtain ⟨U, -, ⟨⟨⟨-, -, hinj, -⟩, -⟩, h0, hinf⟩⟩ := zipChart_chord hb.good.2.2.1 hb.good.2.2.2 hb.good.1
    hb.good.2.1 ht0
  obtain ⟨R, hR, hRu⟩ := h.segment_eq t
  have hη0 : b.η 0 = 0 := hb.good.1.1.1
  have h0A : (0 : ℂ) ∈ b.η '' Icc 0 t := ⟨0, ⟨le_rfl, bot_le⟩, hη0⟩
  rw [← hbZ, ← hbs]
  set Z := b.zipChart t
  set c := b.segment t with hc
  set A := b.η '' Icc 0 t
  have hd := hcut.drv
  have hup : ∀ z ∈ H, Z (pt z) = pt (fwdMapInv b.toDrive.realDriver t z) := hcut.inv
  have hmap : MapsTo Z half (half \ c.trace) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hup z hz, htr]
    have h1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hcut.cont hcut.zero hcut.pos.le hz
    refine ⟨⟨_, h1.1, rfl⟩, ?_⟩
    rintro ⟨z', hz', he⟩
    rw [OnePoint.coe_injective he] at hz'
    exact (hcut.dom_sub h1).2 hz'
  have hmaps : MapsTo Z (closure half) (closure half) :=
    MapsTo.closure_of_continuousOn (fun _ hz => (hmap hz).1) hcut.chart
  have hval : ∀ {s : Side} {x : ℝ}, x ∈ s.ray → Z (realPt x) ∈ c.trace ∨
      ∃ y ∈ s.ray, Z (realPt x) = realPt y ∧ Al b.toDrive.realDriver t y ∧
        img b.toDrive.realDriver t y = x := fun {s x} hx => by
    rcases hcut.real_val h0A hinf hmaps
      (fun x hx hx' z₀ hz₀ => LiftedFuture.zipChart_ne hb.good ht0 hx hx' hz₀)
      (fun x hx he => LiftedFuture.eq_pole hb.good ht0 hx he) hx with ⟨z, hz, he⟩ | h1
    · exact Or.inl (by rw [htr, he]; exact ⟨z, hz, rfl⟩)
    · exact Or.inr h1
  have hoff : ∀ {y : ℝ}, Al b.toDrive.realDriver t y → realPt y ∉ c.trace := by
    intro y hy
    rw [htr]
    rintro ⟨z, hz, he⟩
    have hz' : z = y := OnePoint.coe_injective he
    exact hcut.hit y (hz' ▸ hz) hy
  have hst : c.start = pt 0 := by
    rw [hbs, hR, N4_3Rep.start_ofRaw, hRu]
    simp [h.gen.1.1]
  refine ⟨hcut.chart, hinf, h0, ?_, hmap, ?_, ?_, ?_, hst, ?_, ?_, ?_, ?_⟩
  · exact hinj.injOn
  · intro s x hx
    rcases hval hx with h1 | ⟨y, hy, h1, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hy, h1⟩
  · intro s x hx x' hlt y he hn
    rcases hval hx with h1 | ⟨y', hy, h1, h2, h3⟩
    · exact absurd (he ▸ h1) hn
    · obtain rfl : y' = y := N7_3Fin.realPt_inj (h1.symm.trans he)
      have hy0 : 0 < s.sign * y' := hy
      obtain ⟨z, h4, h5, h6⟩ := hd.surj (s := s) (m := y') (y := x') hy0.le
        (by rw [hd.loc_self hy0 h2, h3]; exact hlt)
      exact ⟨z, by rw [← h6]; exact hcut.zip h5, hoff h5, h4⟩
  · intro s x hx y he hn z hz hz'
    rcases hval hx with h1 | ⟨y', hy, h1, h2, h3⟩
    · exact absurd (he ▸ h1) hn
    · obtain rfl : y' = y := N7_3Fin.realPt_inj (h1.symm.trans he)
      by_contra hcon
      exact hoff (al_up hd hy (not_lt.1 hcon) h2) hz'
  · rw [htr]
    rintro _ ⟨z, hz, rfl⟩
    rcases (hcut.up z hz).eq_or_lt with h1 | h1
    · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h1])
      rw [h2]
      exact N7_3Fin.realPt_mem _
    · exact subset_closure ⟨z, h1, rfl⟩
  · refine fun _ => ?_
    rw [hbs, hR]
    refine N4_5B.simple_ofRaw fun u v huv => ?_
    rw [hRu, hRu] at huv
    have hle : ∀ u : unitInterval, ((((t : ℝ) * u).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun u =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2
        (mul_le_of_le_one_right t.coe_nonneg u.2.2))).trans ht
    have h1 := h.inj (hle u) (hle v) (OnePoint.coe_injective huv)
    rw [Real.toNNReal_eq_toNNReal_iff (mul_nonneg t.coe_nonneg u.2.1)
      (mul_nonneg t.coe_nonneg v.2.1)] at h1
    exact Subtype.ext (mul_left_cancel₀ (NNReal.coe_pos.2 ht0).ne' h1)
  · rw [hbs, hR]
    exact inc_ofRaw hRu (h.inc ht)
  · rw [htr]
    rintro ⟨z, -, he⟩
    exact OnePoint.coe_ne_infty z he

end IGBlueprint.Lib.N42_1Fin
