import IGBlueprint.Lib.N80_3FinCfdArm
import IGBlueprint.Lib.N80_3FinCfdInv
import IGBlueprint.Lib.N79_1PosStaCut

/-!
# Node 80.3, the field in the collar: the strip over the disk of the ray

`arm_cover`: the disk coordinate of the ray is a covering of its image by the strip, with the section `stripPoint`. `stripMean`: the mean of
the field of the cut in the disk of the ray, read in the strip; it is harmonic and has the period of the strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open N77_4Cht (openStrip Equiv')
open Edg Clk Col

local notation "per" => N77_4Cht.period

variable {I : AnnularCut} {e : PlaneRay} {A L : ℂ → ℂ} {p : PairParameters}

/-- The mean in the disk of the ray, read in the strip. -/
def stripMean (p : PairParameters) (I : AnnularCut) (e : PlaneRay) (w : ℂ) : ℝ :=
  I.regularMean p w - AnnularCut.γ p * w.im + chi p.q * armTurn I e w - AnnularCut.γ p * (armLift I e w).im

/-- The disk coordinate of the ray along the strip. -/
def armDisk (I : AnnularCut) (e : PlaneRay) (w : ℂ) : ℂ := gq e I.time (Pl I w)

theorem turn_per (hm : 1 ≤ I.modulus) (a : Arm I e A L) {w : ℂ} (hw : w ∈ openStrip I.modulus) : (L (w + per)).im = (L w).im := by
  have hs : ∀ w ∈ openStrip I.modulus, w + per ∈ openStrip I.modulus := fun w hw => by simpa using strip_add 1 hw
  obtain ⟨k, hk⟩ := log_const hm (c := fun w => L (w + per) - L w) ((a.dif.comp (by fun_prop) hs).sub a.dif) fun w hw => by
    have h1 : (fun z => A (z + per)) =ᶠ[𝓝 w] fun z => A z + per := by
      filter_upwards [(isOpen_strip I.modulus).mem_nhds hw] with z hz using a.uni.equi z hz
    have h2 : deriv A (w + per) = deriv A w := by
      rw [← deriv_comp_add_const, h1.deriv_eq, deriv_add_const]
    rw [exp_sub, a.log _ (hs w hw), a.log w hw, h2]
    exact div_self (deriv_ne a.uni hw)
  have := near_edge hm 0
  have h3 : Tendsto (fun w : ℂ => w + per) (𝓝[openStrip I.modulus] (((0 : ℝ) : ℂ) * Complex.I))
      (𝓝[openStrip I.modulus] (((2 * π : ℝ) : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have e : (((2 * π : ℝ) : ℂ) * Complex.I) = ((0 : ℝ) : ℂ) * Complex.I + per := by rw [per_eq]; push_cast; ring
      rw [e]
      exact ((by fun_prop : Continuous fun w : ℂ => w + per).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using hs w hw
  have h4 : Tendsto (fun w => L (w + per) - L w) (𝓝[openStrip I.modulus] (((0 : ℝ) : ℂ) * Complex.I)) (𝓝 (k * per)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (hk z hz).symm)
  have h5 := congrArg Complex.im (tendsto_nhds_unique (((a.lim (2 * π)).comp h3).sub (a.lim 0)) h4)
  have h6 := congrArg Complex.im (hk w hw)
  rw [← h5] at h6
  simp only [sub_im, ofReal_im, sub_self] at h6
  linarith

theorem deck_per (w : ℂ) : deck 1 w = w + per := by simp [deck, N77_4Cht.period]

theorem per_im : (per : ℂ).im = 2 * π := by rw [N77_4Cht.period_im]

theorem stripMean_per (hI : I.marked) (hm : 1 ≤ I.modulus) (a : Arm I e A L) {w : ℂ} (hw : w ∈ openStrip I.modulus) :
    stripMean p I e (w + per) = stripMean p I e w := by
  have hw' : w + per ∈ openStrip I.modulus := by simpa using strip_add 1 hw
  have h1 : I.regularMean p (w + per) = I.regularMean p w := by
    rw [← deck_per]; exact (N79_1PosSta.mean_spec p hI).2.1 w hw
  have h2 : A (w + per) = A w + per := a.uni.equi w hw
  unfold stripMean
  rw [a.lift _ hw', a.lift _ hw, a.turn _ hw', a.turn _ hw, turn_per hm a hw, h1, h2]
  simp only [add_im, neg_im, per_im]
  ring

theorem stripMean_int (hI : I.marked) (hm : 1 ≤ I.modulus) (a : Arm I e A L) {w : ℂ} (hw : w ∈ openStrip I.modulus) (k : ℤ) :
    stripMean p I e (w + k * per) = stripMean p I e w := by
  classical
  set g : ℂ → ℝ := fun w => if w ∈ openStrip I.modulus then stripMean p I e w else 0 with hg
  have hp : Periodic g per := fun w => by
    by_cases h : w ∈ openStrip I.modulus
    · have h' : w + per ∈ openStrip I.modulus := by simpa using strip_add 1 h
      simp only [hg, ite_eq_left h, ite_eq_left h', stripMean_per hI hm a h]
    · have h' : w + per ∉ openStrip I.modulus := fun h' => h (by
        have := strip_add (-1) h'
        simpa using this)
      simp only [hg, ite_eq_right h, ite_eq_right h']
  have h1 := hp.int_mul k w
  simpa only [hg, ite_eq_left hw, ite_eq_left (strip_add k hw)] using h1

theorem stripMean_harm (hI : I.marked) (a : Arm I e A L) : InnerProductSpace.HarmonicOnNhd (stripMean p I e) (openStrip I.modulus) := by
  have ho := isOpen_strip I.modulus
  have h1 : InnerProductSpace.HarmonicOnNhd (I.regularMean p) (openStrip I.modulus) := (N79_1PosSta.mean_spec p hI).1
  have h2 : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => w.im) (openStrip I.modulus) := fun z _ => by
    have h : InnerProductSpace.HarmonicAt (fun w : ℂ => (w : ℂ).im) z := analyticAt_id.harmonicAt_im
    exact h
  have h3 : InnerProductSpace.HarmonicOnNhd (fun w => (L w).im) (openStrip I.modulus) := fun z hz =>
    (a.dif.analyticAt (ho.mem_nhds hz)).harmonicAt_im
  have h4 : InnerProductSpace.HarmonicOnNhd (fun w => (A w).im) (openStrip I.modulus) := fun z hz =>
    (a.uni.dif.analyticAt (ho.mem_nhds hz)).harmonicAt_im
  have h5 : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => chi p.q * π - AnnularCut.γ p * (e.w I.time + bdry I.modulus A I.driver))
      (openStrip I.modulus) := fun z _ => InnerProductSpace.harmonicAt_const _
  have h6 := (((h1.sub (h2.const_smul (c := AnnularCut.γ p))).add (h3.const_smul (c := chi p.q))).add
    (h4.const_smul (c := AnnularCut.γ p))).add h5
  intro z hz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (h6 z hz)
  filter_upwards [ho.mem_nhds hz] with w hw
  show I.regularMean p w - AnnularCut.γ p • w.im + chi p.q • (L w).im + AnnularCut.γ p • (A w).im + _ = _
  unfold stripMean
  rw [a.lift w hw, a.turn w hw]
  simp only [smul_eq_mul, add_im, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero]
  ring

/-- The section takes a point over `armDisk w`. -/
theorem strip_spec (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) {w : ℂ} (hw : w ∈ openStrip I.modulus) :
    stripPoint I e (armDisk I e w) ∈ openStrip I.modulus ∧ Pl I (stripPoint I e (armDisk I e w)) = Pl I w ∧
      localCoord (e.inv I.time) (armDisk I e w) = Pl I w := by
  have h1 := (gq_spec he _ (Pl_ext hI he hst hw)).2.1
  have h2 : ∃ w', w' ∈ I.openStrip ∧ I.logPoint w' = e.inv I.time (pt (armDisk I e w)) :=
    ⟨w, hw, by rw [armDisk, h1, (pt_Pl hI hw).1]⟩
  have h3 : stripPoint I e (armDisk I e w) ∈ I.openStrip ∧ I.logPoint (stripPoint I e (armDisk I e w)) = e.inv I.time (pt (armDisk I e w)) := by
    unfold stripPoint; exact Classical.epsilon_spec h2
  refine ⟨h3.1, ?_, ?_⟩
  · unfold Pl; rw [h3.2, armDisk, h1]; rfl
  · show value (e.inv I.time (pt (armDisk I e w))) = _
    rw [armDisk, h1]; rfl

theorem arm_cover (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) :
    N79_2.Cover I.modulus (armDisk I e) (stripPoint I e) := by
  refine ⟨?_, fun w _ => ?_, fun w hw w' hw' h => ?_, ?_, ?_⟩
  · exact (dif_gq he _).comp (dif_Pl hI) fun w hw => Pl_ext hI he hst hw
  · rw [show w + ((2 * π : ℝ) : ℂ) * Complex.I = w + per by rw [per_eq]]
    unfold armDisk; rw [Pl_per]
  · have h1 := (gq_spec he _ (Pl_ext hI he hst hw)).2.1
    have h2 := (gq_spec he _ (Pl_ext hI he hst hw')).2.1
    have h3 : Pl I w = Pl I w' := OnePoint.coe_injective (h1.symm.trans (Eq.trans (congrArg (fun v => e.inv I.time (pt v)) h) h2))
    obtain ⟨k, hk⟩ := sep_Pl hI hw hw' h3
    exact ⟨k, by rw [hk, per_eq]; push_cast; ring⟩
  · rintro _ ⟨w, hw, rfl⟩; exact (strip_spec hI he hst hw).1
  · rintro _ ⟨w, hw, rfl⟩
    show gq e I.time (Pl I _) = _
    rw [(strip_spec hI he hst hw).2.1]; rfl

/-- The coordinate of the ray inverts its chart in the region. -/
theorem gq_inv (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) {z : ℂ} (hz : ‖z‖ < 1)
    (hr : e.inv I.time (pt z) ∈ I.region) : ∃ w ∈ openStrip I.modulus, armDisk I e w = z := by
  have h1 : pt (value (e.inv I.time (pt z))) = e.inv I.time (pt z) := value_ne (region_ne_pole hI.1 hr.1)
  obtain ⟨w, hw, h2⟩ := surj_Pl hI (p := value (e.inv I.time (pt z))) (by rw [h1]; exact hr)
  refine ⟨w, hw, ?_⟩
  have h3 := gq_spec he _ (Pl_ext hI he hst hw)
  have h4 : e.inv I.time (pt (armDisk I e w)) = e.inv I.time (pt z) := by rw [armDisk, h3.2.1, h2, h1]
  exact OnePoint.coe_injective ((rec_disk he I.time).1.1.2.2.1.injOn (N77_4Cht.mem_disc.2 h3.1) (N77_4Cht.mem_disc.2 (mem_ball_zero_iff.2 hz)) h4)

end IGBlueprint.Lib.N80_3Fin.Cfd
