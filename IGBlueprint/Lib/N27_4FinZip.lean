import IGBlueprint.Lib.N27_4FinKit
import IGBlueprint.Lib.N6_4FinStage
import IGBlueprint.Lib.N42_1FinVisit
import IGBlueprint.Lib.N42_1FinState
import IGBlueprint.Lib.N42_1FinCutGeo
import IGBlueprint.Lib.N6_3Arg

/-!
# Node 27.4: the zipper at a landing

`landing_map`: for a regular strand with one weight at the origin on the side opposite to `e`, the
continuous extension of the inverse Loewner map at a new record has all the properties of
`LandingMap`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N42_1Fin
open QuantumZipper (Hbar fwdMapInv logDerivFwd fwdHull)

variable {e : Side} {w : Word} {a : Stage} {t : ℝ≥0}

/-- The extended zipper, as a map of the plane. -/
def zipMap (a : Stage) (t : ℝ≥0) (z : ℂ) : ℂ := value (a.zipChart t (pt z))

/-- The argument of its derivative. -/
def zipArg (a : Stage) (t : ℝ≥0) (z : ℂ) : ℝ := -(logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im

theorem pt_bar {z : ℂ} (hz : z ∈ Hbar) : pt z ∈ closure half := N4_5.pt_mem_closure_half hz

theorem norm_of_pole {X : Type*} {l : Filter X} {g : X → ℂ} (h : Tendsto (fun x => pt (g x)) l (𝓝 pole)) :
    Tendsto (fun x => ‖g x‖) l atTop := by
  have h1 : Tendsto g l (Filter.comap (fun z : ℂ => (z : OnePoint ℂ)) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
    tendsto_comap_iff.2 h
  rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h1
  exact tendsto_norm_cocompact_atTop.comp h1

theorem pole_of_far : Tendsto (fun z : ℂ => pt z) (Bornology.cobounded ℂ) (𝓝 pole) := by
  rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

theorem drv_cont (h : Reg w a) : Continuous a.toDrive.realDriver := h.fr.1.comp continuous_real_toNNReal

theorem drv_zero (h : Reg w a) : a.toDrive.realDriver 0 = 0 := by
  unfold Drive.realDriver
  rw [Real.toNNReal_zero]; exact h.zero

theorem zip_eq (h : Reg w a) (ht : (t : ℝ≥0∞) ≤ a.life) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    zipMap a t z = a.unzip t z := by
  unfold zipMap
  rw [(h.unzip ht).1 z hz]; rfl

theorem zip_lift (h : Reg w a) (ht : (t : ℝ≥0∞) ≤ a.life) :
    Lift QuantumZipper.H (zipMap a t) (zipArg a t) := by
  have hW := drv_cont h
  have hW0 := drv_zero h
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  obtain ⟨-, hd, hm, -⟩ := h.unzip ht
  have hmem : ∀ z ∈ QuantumZipper.H, a.unzip t z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t :=
    fun z hz => QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht0 hz
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := N6_3Arg.continuousAt_logDerivFwd hW ht0 (hmem z hz)
    have h2 : ContinuousAt (a.unzip t) z :=
      (hd z hz).continuousWithinAt.continuousAt (QuantumZipper.isOpen_H.mem_nhds hz)
    exact (Complex.continuous_im.continuousAt.comp (h1.comp h2)).neg.continuousWithinAt
  · have hO := QuantumZipper.isOpen_H.mem_nhds hz
    have h1 : deriv (zipMap a t) z = deriv (a.unzip t) z :=
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hO fun u hu => zip_eq h ht hu)
    have h2 := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW ht0 (hmem z hz)
    have h3 : HasDerivAt (a.unzip t) (deriv (a.unzip t) z) z := ((hd z hz).differentiableAt hO).hasDerivAt
    have h4 := h2.comp z h3
    have h5 : HasDerivAt (QuantumZipper.fwdMap a.toDrive.realDriver t ∘ a.unzip t) 1 z :=
      (hasDerivAt_id z).congr_of_eventuallyEq (Filter.eventually_of_mem hO fun u hu =>
        QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht0 hu)
    have h6 := h4.unique h5
    set L := logDerivFwd a.toDrive.realDriver t (a.unzip t z) with hL
    have h7 : deriv (a.unzip t) z = Complex.exp (-L) := by
      rw [Complex.exp_neg]; exact eq_inv_of_mul_eq_one_right h6
    rw [h1, h7]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [zipArg, ← hL]

theorem trace_eta (h : Reg w a) (ht0 : 0 < t) {z : ℂ} :
    pt z ∈ (a.segment t).trace ↔ z ∈ a.η '' Icc 0 t := by
  obtain ⟨R, hR, hRu⟩ := h.segment_eq t
  have ht' : (0 : ℝ) < t := ht0
  constructor
  · intro hz
    rw [hR, N19_2.trace_ofRaw] at hz
    obtain ⟨u, hu⟩ := hz
    rw [hRu] at hu
    refine ⟨((t : ℝ) * u).toNNReal, ⟨bot_le, ?_⟩, OnePoint.coe_injective hu⟩
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right ht'.le u.2.2
  · rintro ⟨r, hr, rfl⟩
    exact mem_segment h t hr.2

theorem zip_ne_pole (hg : N42_1Fin.Geo (a.zipChart t) (a.segment t)) {z : ℂ} (hz : z ∈ Hbar) :
    a.zipChart t (pt z) ≠ pole := by
  rcases (show (0 : ℝ) ≤ z.im from hz).lt_or_eq with h1 | h1
  · intro h2
    have h3 := (hg.up ⟨z, h1, rfl⟩).1
    rw [h2] at h3
    exact pole_not_half h3
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext rfl (by rw [← h1, Complex.ofReal_im])⟩
    by_cases hx : x = 0
    · subst hx
      rw [Complex.ofReal_zero, hg.tip]
      exact fun h2 => hg.fin (h2 ▸ finish_mem _)
    · obtain ⟨s, hs⟩ := exists_side hx
      rcases hg.bd s x hs with h2 | ⟨y, -, h2⟩
      · intro h3
        rw [show pt (x : ℂ) = realPt x from rfl] at h3
        exact hg.fin (h3 ▸ h2)
      · rw [show pt (x : ℂ) = realPt x from rfl, h2]
        exact realPt_ne_pole y

theorem pt_zip (hg : N42_1Fin.Geo (a.zipChart t) (a.segment t)) {z : ℂ} (hz : z ∈ Hbar) :
    pt (zipMap a t z) = a.zipChart t (pt z) := by
  have h1 := zip_ne_pole hg hz
  unfold zipMap
  induction h2 : a.zipChart t (pt z) using OnePoint.rec with
  | infty => exact absurd h2 h1
  | coe y => rfl

/-- The extended zipper is a plate. -/
theorem zip_plate (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    Plate (zipMap a t) (zipArg a t) := by
  have hg := h.geo ht0 ht
  obtain ⟨-, hd, hm, hi⟩ := h.unzip ht
  refine ⟨?_, ?_, ?_, ?_, ?_, zip_lift h ht⟩
  · intro z hz
    have h1 : ContinuousWithinAt (fun z => a.zipChart t (pt z)) Hbar z :=
      (hg.cont _ (pt_bar hz)).comp OnePoint.continuous_coe.continuousWithinAt fun u hu => pt_bar hu
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => a.zipChart t (pt z))
      (N4_5.continuousAt_value (zip_ne_pole hg hz)) h1
  · exact hd.congr fun z hz => zip_eq h ht hz
  · intro z hz z' hz' he
    rw [zip_eq h ht hz, zip_eq h ht hz'] at he
    exact hi hz hz' he
  · intro z hz
    rw [zip_eq h ht hz]; exact hm hz
  · have h1 : Tendsto (fun z : ℂ => a.zipChart t (pt z)) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) (𝓝 pole) := by
      have h2 : Tendsto (a.zipChart t) (𝓝[closure half] pole) (𝓝 pole) := by
        have h3 := (hg.cont pole N4_5.pole_mem_closure_half).tendsto
        rwa [hg.inf] at h3
      refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact pole_of_far.mono_left inf_le_left
      · exact Filter.mem_inf_of_right fun z hz => pt_bar hz
    have h2 : Tendsto (fun z : ℂ => pt (zipMap a t z)) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) (𝓝 pole) :=
      h1.congr' (Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz => (pt_zip hg hz).symm))
    exact norm_of_pole h2

/-- Real points either go to the trace or to real points of the same side. -/
theorem zip_bd (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (s : Side) {x : ℝ} (hx : x ∈ s.ray) :
    zipMap a t x ∈ a.η '' Icc 0 t ∨ ∃ y ∈ s.ray, zipMap a t x = y := by
  have hg := h.geo ht0 ht
  have h1 := pt_zip hg (real_mem_Hbar x)
  rcases hg.bd s x hx with h2 | ⟨y, hy, h2⟩
  · left
    rw [show realPt x = pt (x : ℂ) from rfl, ← h1] at h2
    exact (trace_eta h ht0).1 h2
  · right
    rw [show realPt x = pt (x : ℂ) from rfl, ← h1] at h2
    exact ⟨y, hy, OnePoint.coe_injective h2⟩

/-- Far away the zipper is real on the line and its argument is small. -/
theorem zip_tame (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (e : Side) :
    FarTame e (zipMap a t) (zipArg a t) := by
  intro δ hδ
  have hW := drv_cont h
  have hW0 := drv_zero h
  have ht' : (0 : ℝ) < t := ht0
  have hp := zip_plate h ht0 ht
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn h.cont.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hW.continuousOn
  set B := max C (max (2 * (24 * M + 8 * √(t : ℝ))) (max 1 (8 * t / δ + 1))) with hB
  have h1 := hp.far.eventually (eventually_gt_atTop B)
  rw [Filter.eventually_inf_principal, ← comap_norm_atTop, Filter.eventually_comap] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  have hbig : ∀ z ∈ Hbar, R < ‖z‖ → B < ‖zipMap a t z‖ := fun z hz hzR => hR _ hzR.le z rfl hz
  refine ⟨max R 0, fun x hx => ?_⟩
  have hxR : R < x := (le_max_left _ _).trans_lt hx
  have hx0 : 0 < x := (le_max_right _ _).trans_lt hx
  have hn : ‖((e.sign * x : ℝ) : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, side_abs, abs_of_pos hx0]
  refine ⟨?_, ?_⟩
  · have h2 : ∀ᶠ y : ℝ in 𝓝 (e.sign * x), max R 0 < |y| := by
      refine continuous_abs.continuousAt.eventually (lt_mem_nhds ?_)
      rw [side_abs, abs_of_pos hx0]; exact hx
    filter_upwards [h2] with y hy
    have hy0 : y ≠ 0 := abs_pos.1 ((le_max_right _ _).trans_lt hy)
    obtain ⟨s, hs⟩ := exists_side hy0
    rcases zip_bd h ht0 ht s hs with ⟨r, hr, h3⟩ | ⟨y', -, h3⟩
    · have h4 := hbig y (real_mem_Hbar y) (by
        rw [Complex.norm_real]; exact (le_max_left _ _).trans_lt hy)
      rw [← h3] at h4
      exact absurd (hC r hr) (not_le.2 ((le_max_left _ _).trans_lt h4))
    · rw [h3, Complex.ofReal_im]
  · have h2 : ∀ᶠ z : ℂ in 𝓝 ((e.sign * x : ℝ) : ℂ), R < ‖z‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds (by
        show R < ‖((e.sign * x : ℝ) : ℂ)‖
        rw [hn]; exact hxR))
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hzH
    have h3 := hbig z (show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hzH).le) hz
    rw [zip_eq h ht hzH] at h3
    have h4 := N6_3Arg.norm_logDerivFwd_le_far hW hW0 ht' (fun s hs => hM s hs)
      (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht'.le hzH)
      (((le_max_left _ _).trans (le_max_right _ _)).trans h3.le)
    have h5 : max 1 (8 * t / δ + 1) < ‖a.unzip t z‖ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h3
    have h6 : 1 < ‖a.unzip t z‖ := (le_max_left _ _).trans_lt h5
    have h7 : 8 * t / δ < ‖a.unzip t z‖ := by linarith [(le_max_right _ _).trans_lt h5]
    have h8 : 8 * t / ‖a.unzip t z‖ ^ 2 < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at h7
      nlinarith
    show |-(logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im| < δ
    rw [abs_neg]
    exact ((Complex.abs_im_le_norm _).trans h4).trans_lt h8

/-- **The zipper at a landing.** -/
theorem landing_map (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hr : NewRecord a e.opp t) :
    LandingMap e (zipMap a t) (zipArg a t) a.η t |(a.η t).re| := by
  have hg := h.geo ht0 ht
  obtain ⟨y₁, hy₁, hre, habs⟩ := mem_opp_ray hr.2.1
  have htip : a.η t = ((-(e.sign * |(a.η t).re|) : ℝ) : ℂ) := by
    rw [habs, ← hre]
    exact Complex.ext rfl (by rw [hr.1, Complex.ofReal_im])
  have hsign : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
  refine ⟨zip_plate h ht0 ht, fun z hz hm => ?_, ?_, ⟨abs_nonneg _, htip⟩, fun x hx => ?_, fun x hx => ?_,
    fun τ hτ y hy he => ?_, zip_tame h ht0 ht e⟩
  · have h1 := (hg.up (x := pt z) ⟨z, hz, rfl⟩).2
    rw [← pt_zip hg (show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hz).le)] at h1
    exact h1 ((trace_eta h ht0).2 hm)
  · have h1 := pt_zip hg (z := 0) (by simpa using real_mem_Hbar 0)
    rw [hg.tip] at h1
    obtain ⟨b, hb, hbW, hbη, hbZ, hbs, -⟩ := h.exists_fine ht0 ht
    rw [← hbs, N6_4Fin.finish_segment hb.good ht0, hbη t le_rfl] at h1
    exact OnePoint.coe_injective h1
  · have hx' : -(e.sign * x) ∈ e.opp.ray := opp_ray_of hx
    rcases zip_bd h ht0 ht e.opp hx' with h1 | ⟨y, hy, h1⟩
    · exact Or.inl h1
    · by_cases h2 : realPt y ∈ (a.segment t).trace
      · left
        rw [h1]; exact (trace_eta h ht0).1 h2
      · right
        obtain ⟨y', hy', rfl, habs'⟩ := mem_opp_ray hy
        refine ⟨y', ?_, h1⟩
        have h3 := hg.far e.opp _ hx' (-(e.sign * y')) (by
          rw [show realPt (-(e.sign * x)) = pt ((-(e.sign * x) : ℝ) : ℂ) from rfl,
            ← pt_zip hg (real_mem_Hbar _), h1]; rfl) h2 (a.η t).re hr.2.1 (by
          have h4 := mem_segment h t le_rfl
          rw [show a.η t = (((a.η t).re : ℝ) : ℂ) from
            Complex.ext rfl (by rw [hr.1, Complex.ofReal_im])] at h4
          exact h4)
        rw [hre, habs] at *
        rw [hsign] at h3
        have h5 := side_sq e
        nlinarith
  · rcases zip_bd h ht0 ht e (ray_of hx) with h1 | ⟨y, hy, h1⟩
    · exact Or.inl h1
    · obtain ⟨y', hy', rfl, -⟩ := mem_ray hy
      exact Or.inr ⟨y', hy', h1⟩
  · rcases hτ.lt_or_eq with h1 | h1
    · exfalso
      have h2 := hr.2.2 τ h1 (by rw [he, Complex.ofReal_im])
      rw [he, Complex.ofReal_re, hsign, hre] at h2
      rw [habs] at hy
      have h5 := side_sq e
      nlinarith
    · exact h1

end IGBlueprint.Lib.N27_4Fin
