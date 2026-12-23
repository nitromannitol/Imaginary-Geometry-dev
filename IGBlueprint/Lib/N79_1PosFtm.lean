import IGBlueprint.Lib.N79_1PosFtmHgt
import IGBlueprint.Lib.N79_1PosFtmLaw
import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N21_3Fixed
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N18_1Fin

/-! # Step 1a of 79.1: `TubeMeanStep`

The mean of the field of the half-plane, read in the band through a tube, is `r = mean ∘ g + χ arg ∘ g`, where `g` is the inverse of the chart. It is
harmonic, has one bound for all cuts and tubes (`heights_bound`, `tub_arg`) and has the heights of the strip at the two true edges. The law is `read_law`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Ftm

open IGBlueprint IGBlueprint.Lib.N79_1Pos.Fld
open IGBlueprint.Lib.N79_1PosLan (Cht cban cht_of)

variable {I : AnnularCut} {m : Bool → ℝ} {j : Bool} {η δ : ℝ} {f : SphereMap}

/-- The inverse coordinate is holomorphic, injective and onto the half-plane. -/
theorem inv_conf (h : Cht I m j δ f) : DifferentiableOn ℂ (localCoord (InverseOn f half)) (band I m j δ) ∧
    InjOn (localCoord (InverseOn f half)) (band I m j δ) ∧ localCoord (InverseOn f half) '' band I m j δ = H := by
  obtain ⟨h1, h2⟩ := inv_spec h
  have hd : DifferentiableOn ℂ (localCoord f) H := fun z hz =>
    (h.chart.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by
      obtain ⟨w, -, e⟩ := h.chart.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
      rw [← e]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hi : InjOn (localCoord f) H := fun z hz w hw e => by rw [← (h2 z hz).2, ← (h2 w hw).2, e]
  have him : localCoord f '' H = band I m j δ :=
    Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact (h2 z hz).1) fun w hw => ⟨_, (h1 w hw).1, (h1 w hw).2.2⟩
  refine ⟨?_, fun w hw u hu e => by rw [← (h1 w hw).2.2, ← (h1 u hu).2.2, e], Subset.antisymm ?_ fun z hz => ⟨_, (h2 z hz).1, (h2 z hz).2⟩⟩
  · have h3 := N11_1FinGeo.inv_diff N4_5.isOpen_QH hd hi
    rw [show localCoord f '' QuantumZipper.H = band I m j δ from him] at h3
    refine h3.congr fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ : w ∈ localCoord f '' H := him ▸ hw
    rw [(h2 z hz).2]
    exact (hi.leftInvOn_invFunOn hz).symm
  · rintro _ ⟨w, hw, rfl⟩; exact (h1 w hw).1

/-- The mean of the reading. -/
def rmean (p : PairParameters) (T : Tube) (w : ℂ) : ℝ :=
  T.word.mean p.q (localCoord (InverseOn T.chart half) w) + chi p.q * T.arg (localCoord (InverseOn T.chart half) w)

variable {p : PairParameters} {T : Tube}

theorem harm_conv {U : Set ℂ} {k : ℂ → ℝ} (hk : InnerProductSpace.HarmonicOnNhd k U) : ContinuousOn k U := fun x hx =>
  (hk x hx).1.continuousAt.continuousWithinAt

theorem arg_harm (hT : T.fits p I m η j) (hC : Cht I m j (2 * η) T.chart) : InnerProductSpace.HarmonicOnNhd T.arg H := by
  refine N4_1.harmonicOnNhd_lift N4_5.isOpen_QH (fun z hz => ?_) hT.2.1
  refine (hC.chart.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ ?_).differentiableWithinAt
  obtain ⟨w, -, e⟩ := hC.chart.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  rw [← e]; exact OnePoint.coe_ne_infty _

theorem rmean_harm (hT : T.fits p I m η j) (hC : Cht I m j (2 * η) T.chart) : Harmonic (band I m j (2 * η)) (rmean p T) := by
  obtain ⟨hd, -, him⟩ := inv_conf hC
  intro w hw
  have hg : AnalyticAt ℂ (localCoord (InverseOn T.chart half)) w := hd.analyticAt ((isOpen_band I m j _).mem_nhds hw)
  have hgH : localCoord (InverseOn T.chart half) w ∈ H := him ▸ mem_image_of_mem _ hw
  have h1 := N21_3.harmonicAt_comp N4_5.isOpen_QH (N4_1.mean_spec' p.q T.word).1 hg hgH
  have h2 := N21_3.harmonicAt_comp N4_5.isOpen_QH (arg_harm hT hC) hg hgH
  exact h1.add (h2.const_smul (c := chi p.q))

/-- **The heights at the two true edges.** -/
theorem rmean_edge (hs : 0 < I.modulus) (hη : 0 < η) (hT : T.fits p I m η j) {E : Set ℝ} (hE : E.Finite)
    (hl : ∀ x ∉ E, (localCoord T.chart x).re = 0 → Tendsto T.arg (𝓝[H] (x : ℂ)) (𝓝 (-(π / 2))))
    (hr : ∀ x ∉ E, (localCoord T.chart x).re = I.modulus → Tendsto T.arg (𝓝[H] (x : ℂ)) (𝓝 (if 0 < x then π / 2 else -(3 * π / 2)))) :
    EdgeData p I m η j (rmean p T) := by
  have hC := cht_of hs hη hT
  have hb : 0 < 2 * η * I.modulus := by positivity
  set X : Set ℝ := E ∪ T.word.breaks ∪ T.word.marks with hX
  have hXf : X.Finite := (hE.union (Finset.finite_toSet _)).union (by rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _)
  -- the limit at a boundary point which is not exceptional
  have key : ∀ w : ℂ, w ∈ cban I m j (2 * η) → w ∉ band I m j (2 * η) → w ≠ (I.modulus : ℂ) + goal I m j * Complex.I →
      w.im ∉ (fun x : ℝ => (localCoord T.chart x).im) '' X → ∃ x : ℝ, x ∉ X ∧ T.chart (realPt x) = pt w ∧ localCoord T.chart x = w ∧
        ∀ L, Tendsto T.arg (𝓝[H] (x : ℂ)) (𝓝 L) →
          Tendsto (rmean p T) (𝓝[band I m j (2 * η)] w) (𝓝 (T.word.heights p.q x + chi p.q * L)) := fun w h1 h2 h3 h4 => by
    obtain ⟨x, hx⟩ := real_param hC h1 h2 h3
    have e : localCoord T.chart x = w := by show value (T.chart (pt x)) = w; rw [hx]; rfl
    have hxX : x ∉ X := fun h => h4 ⟨x, h, by simp only [e]⟩
    refine ⟨x, hxX, hx, e, fun L hL => ?_⟩
    have hg := inv_lim hC.chart.1.2 hC.inj (g := localCoord (InverseOn T.chart half)) (D := band I m j (2 * η))
      (fun u hu => ⟨((inv_spec hC).1 u hu).1, ((inv_spec hC).1 u hu).2.1⟩) (N4_5.pt_mem_closure_half (z := (x : ℂ)) (by simp)) hx
    exact (((N4_1.mean_spec' p.q T.word).2.2 x fun h => hxX (Or.inr h)).comp hg).add ((hL.comp hg).const_mul _)
  refine ⟨(fun x : ℝ => (localCoord T.chart x).im) '' X ∪ (bad I m η j ∪ {goal I m j}), (hXf.image _).union ((bad_fin I m η j).union (finite_singleton _)),
    fun y hy hy2 => ?_, fun y hy hy2 => ?_⟩
  · simp only [mem_union, not_or] at hy
    have e0 : ((y : ℂ) * Complex.I).re = 0 := by simp
    have e1 : ((y : ℂ) * Complex.I).im = y := by simp
    obtain ⟨x, hxX, hx, e, hlim⟩ := key (y * Complex.I) ⟨by rw [e0]; exact ⟨le_rfl, hs.le⟩, by
        show |((y : ℂ) * Complex.I).im - (mark I j + m j * ((y : ℂ) * Complex.I).re)| ≤ _
        rw [e0, e1, mul_zero, add_zero]; exact hy2.le⟩ (fun h => by have := h.1.1; rw [e0] at this; exact lt_irrefl _ this)
      (fun h => by have := congrArg Complex.re h; rw [e0] at this; simp at this; exact hs.ne this) (by rw [e1]; exact hy.1)
    simp only [hX, mem_union, not_or, Finset.mem_coe] at hxX
    have h1 := hlim _ (hl x hxX.1.1 (by rw [e, e0]))
    rw [(hT.2.2.2.2 x hxX.1.2).1 y hx] at h1
    convert h1 using 2; ring
  · simp only [mem_union, not_or, mem_singleton_iff] at hy
    have e0 : ((I.modulus : ℂ) + y * Complex.I).re = I.modulus := by simp
    have e1 : ((I.modulus : ℂ) + y * Complex.I).im = y := by simp
    obtain ⟨x, hxX, hx, e, hlim⟩ := key ((I.modulus : ℂ) + y * Complex.I) ⟨by rw [e0]; exact ⟨hs.le, le_rfl⟩, by
        show |((I.modulus : ℂ) + y * Complex.I).im - (mark I j + m j * ((I.modulus : ℂ) + y * Complex.I).re)| ≤ _
        rw [e0, e1]; exact hy2.le⟩ (fun h => by have := h.1.2; rw [e0] at this; exact lt_irrefl _ this)
      (fun h => hy.2.2 (by have := congrArg Complex.im h; rw [e1] at this; simpa using this)) (by rw [e1]; exact hy.1)
    simp only [hX, mem_union, not_or, Finset.mem_coe] at hxX
    have h1 := hlim _ (hr x hxX.1.1 (by rw [e, e0]))
    obtain ⟨h7, h8⟩ := abs_lt.1 hy2
    rw [(hT.2.2.2.2 x hxX.1.2).2.1 y hx fun h => hy.2.1 ⟨⟨by linarith, by linarith⟩, h⟩] at h1
    convert h1 using 2; ring

/-- **`TubeMeanStep`.** -/
theorem tubeMeanStep : TubeMeanStep := by
  intro p hp M _ hM a b K η m _ _ hη
  have hB : ∀ j : Bool, ∃ B : ℝ, ∀ I, Cut p M a b K η m I → ∀ T : Tube, T.fits p I m η j →
      (∀ w ∈ band I m j (15 / 8 * η), |rmean p T w| ≤ B) ∧ EdgeData p I m η j (rmean p T) := fun j => by
    obtain ⟨D, hD0, hD⟩ := heights_bound (a := a) (b := b) (K := K) (m := m) hM hη j
    obtain ⟨C, hC⟩ := tub_arg m j hη
    refine ⟨D + |chi p.q| * C, fun I hI T hT => ?_⟩
    have hs : 0 < I.modulus := hI.marked.2.2.2.1
    obtain ⟨h1, E, hE, h2, h3⟩ := hC p I hs T hT
    refine ⟨fun w hw => ?_, rmean_edge hs hη hT hE h2 h3⟩
    obtain ⟨h4, -, h5⟩ := (inv_spec (cht_of hs hη hT)).1 w (band_mono hs (by linarith) hw)
    refine (abs_add_le _ _).trans (add_le_add (hD I hI T hT _ h4) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 _ h4 (by rwa [h5])) (abs_nonneg _)
  choose B hB using hB
  refine ⟨max (B false) (B true), fun I hI j T hT => ?_⟩
  have hs : 0 < I.modulus := hI.marked.2.2.2.1
  have hC := cht_of hs hη hT
  obtain ⟨h1, h2⟩ := hB j I hI T hT
  have hq : 0 < p.q := hp.1.1
  have hw : T.word.ordered := hT.2.2.2.1.1
  obtain ⟨g1, g2, g3⟩ := inv_conf hC
  have hpts : points (wide I m η j) = band I m j (2 * η) := band_coe I m j _
  have hH : points hWin = H := rfl
  have hmc : ContinuousOn (T.word.mean p.q) H := harm_conv (N4_1.mean_spec' p.q T.word).1
  have hac : ContinuousOn T.arg H := hT.2.1.1
  have hg : ContinuousOn (fun w => chi p.q * T.arg (localCoord (InverseOn T.chart half) w)) (band I m j (2 * η)) :=
    continuousOn_const.mul (hac.comp g1.continuousOn fun w hw => g3 ▸ mem_image_of_mem _ hw)
  obtain ⟨hmeas, hlaw⟩ := read_law (A := wide I m η j) (V := bandWin I m η j) (band_le hs (by linarith)) (by rw [hpts]; exact g1) (by rw [hpts]; exact g2)
    (by rw [hpts, hH]; exact g3) (by rw [hH]; exact hmc) (by rw [hpts]; exact hg)
  have hmeas' : Measurable (T.read p (bandWin I m η j)) := hmeas
  refine ⟨N18_1Fin.isProb_paired hq hw, hmeas', rmean p T, rmean_harm hT hC, fun w hw => (h1 w hw).trans ?_, h2, ?_⟩
  · cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have e : (paired p.q T.word).map (fun x => T.read p (bandWin I m η j) x.2) =
        ((paired p.q T.word).map Prod.snd).map (T.read p (bandWin I m η j)) := (Measure.map_map hmeas' measurable_snd).symm
    rw [e, N4_1.paired_snd' hq hw]
    exact hlaw

end IGBlueprint.Lib.N79_1Pos.Ftm
