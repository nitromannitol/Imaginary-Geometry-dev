import MoT.S03A5I
import MoT.S03A5J
import MoT.S03A5K
import MoT.S03A2M
import MoT.S03A5E

/-!
# A5, part L: no atoms and full support, in the cells

`GA`, `GE`: the good event with `Thin` and positive mass of open sets; it holds for the zero boundary field on a disk and for the mixed
field on a half-disk, and it is kept by continuous additions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real

namespace MoT.S03A5

open MoT.Anc MoT.S03F1 MoT.S03A1B MoT.S03A2 MoT.S03A1A
open MoT.S03A12 (potL cont_bulk cont_edge)
open MoT.S03S2 (domGFF_iff domMixed_iff gff_iff_zb)

variable {γ : ℝ} {U : Window} {g : ℂ → ℂ → ℝ} {μ : Measure (Fld U)} {J : Set ℝ}

/-- A positive continuous factor does not change the null sets. -/
theorem wd_zero {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : IsOpen A) {m : Measure X}
    (hm : m Aᶜ = 0) {w : X → ℝ} (hw : ContinuousOn w A) (B : Set X) :
    m.withDensity (fun x => ENNReal.ofReal (Real.exp (w x))) B = 0 ↔ m B = 0 := by
  have h1 : m.restrict A = m := Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hm |>.mono fun x hx => not_not.1 hx)
  have h2 : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (w x))) m := by
    rw [← h1]; exact (hw.rexp.aemeasurable hA.measurableSet).ennreal_ofReal
  rw [withDensity_apply_eq_zero' h2]
  have e : {x : X | ENNReal.ofReal (Real.exp (w x)) ≠ 0} = univ :=
    eq_univ_of_forall fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [e, univ_inter]

/-! ## Area -/

def GA (γ : ℝ) {U : Window} (h : Fld U) : Prop :=
  AreaGood γ h ∧ Thin (points U) (TopologicalSpace.denseSeq ℂ) (qArea γ h) ∧
    ∀ B ⊆ points U, IsOpen B → B.Nonempty → 0 < qArea γ h B

theorem GA.add {h : Fld U} (H : GA γ h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : GA γ (h + regular U u) := by
  obtain ⟨h1, h2, h3⟩ := H
  obtain ⟨a1, a2⟩ := area_weyl h1 hu
  have hw : ContinuousOn (fun z => γ * u z) (points U) := continuousOn_const.mul hu
  refine ⟨a1, ?_, fun B hB hBo hBn => ?_⟩
  · rw [a2]; exact h2.weyl U.isOpen hw.rexp
  · rw [a2, pos_iff_ne_zero, Ne, wd_zero U.isOpen h1.lim.1 hw]
    exact (h3 B hB hBo hBn).ne'

theorem good_area (hγ : γ ∈ Ioo 0 2) (hg : Cont2 g (points U)) (H : IsGaussField U (bulkKer g) μ) (hG : ∀ᵐ h ∂μ, AreaGood γ h) :
    ∀ᵐ h ∂μ, GA γ h := by
  have hK := kit_area hγ hg H
  have hM := lim_area hG
  have hMm : Measurable (qArea γ : Fld U → Measure ℂ) := ((S03A2M.choice_borel γ).1 U).1
  have hR : ContinuousOn (fun z => Real.exp (γ ^ 2 * g z z / 2)) (points U) :=
    ((continuousOn_const.mul (ContinuousOn.comp (g := fun p : ℂ × ℂ => g p.1 p.2) hg (f := fun z => (z, z)) (by fun_prop)
      fun z hz => ⟨hz, hz⟩)).div_const 2).rexp
  have hc : ∀ φ : Test U, ContinuousOn (potL (lk 0 (sg g)) φ) (points U) := fun φ => by
    rw [lk_zero]; exact cont_bulk (sg_cont hg) φ
  have t1 := hK.thin dens_area_meas dens_area_nonneg Real.pi_pos (fun x r hr => by
    rw [Complex.volume_closedBall, mul_comm π, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hr |>.symm]
    refine le_of_eq (congrArg₂ _ (by simp) ?_)
    rw [← ENNReal.ofReal_coe_nnreal]; rfl) hM hMm.aemeasurable (TopologicalSpace.denseSeq ℂ)
  have t2 := full_support (σ := 0) (ν := volume) (A := points U) (R := fun z => Real.exp (γ ^ 2 * g z z / 2)) (fun _ => Real.exp_pos _)
    (hR.aemeasurable U.isOpen.measurableSet) hg (by rw [lk_zero]; exact isGauss_id.2 H) hc hMm
    (fun B hB hBm => hK.mean_eq dens_area_meas dens_area_nonneg hR hM hMm.aemeasurable hB hBm)
    (fun φ c => hG.mono fun h hh B _ _ => by
      have hu : ContinuousOn (fun z => c * potL (lk 0 (sg g)) φ z) (points U) := continuousOn_const.mul (hc φ)
      rw [(area_weyl hh hu).2]
      exact wd_zero U.isOpen hh.lim.1 (continuousOn_const.mul hu) B)
  filter_upwards [hG, t1, t2] with h h1 h2 h3 using ⟨h1, h2, h3⟩

theorem cont_zbg {z₀ : ℂ} {r : ℝ} {S : Set ℂ} (hS : ∀ z ∈ S, ‖z - z₀‖ < r) : Cont2 (zbg z₀ r) S :=
  cont_log (f := fun p : ℂ × ℂ => (r : ℂ) ^ 2 - (p.1 - z₀) * star (p.2 - z₀))
    (continuous_const.sub ((continuous_fst.sub continuous_const).mul (continuous_star.comp (continuous_snd.sub continuous_const))))
    (fun _ hp => ball_ne (hS _ hp.1) (hS _ hp.2)) _

theorem cell_area (hγ : γ ∈ Ioo 0 2) {z : ℂ} {r : ℝ} {μ : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) μ) :
    ∀ᵐ h ∂μ, GA γ h := by
  have : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
  refine dom_event (A := points (ballW z r)) (E := id) (Good := fun h => GA γ h) (ballW z r).isOpen.measurableSet subset_rfl
    subset_closure measurable_id (fun h u hu hh => hh.add hu) (fun Ω _ P Z hZ => ?_) (domGFF_iff.1 H)
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 hZ
  have hz' : LQGMetric.IsZeroBoundaryGFF (S03F2.ballWin z r) id (P.map Z) := S03F2.zb_of_map_eq hz measurable_id Measure.map_id
  have hk : zbK z r = bulkKer fun a b => -zbg z r a b := by
    funext a b; rw [zbK_eq]; unfold bulkKer; ring
  have h1 : IsGaussField (ballW z r) (bulkKer fun a b => -zbg z r a b) (P.map Z) := by
    rw [← hk]; exact isGauss_id.1 (zb_gauss hz')
  have h2 := good_area hγ (g := fun a b => -zbg z r a b) (cont_zbg fun a ha => mem_ballWin.1 ha).neg h1
    (((fields_area hγ).1 z r _ hz').mono fun ω hω => hω.good)
  exact ae_of_ae_map hz.measurable.aemeasurable h2

/-! ## Length -/

def GE (γ : ℝ) {U : Window} (J : Set ℝ) (h : Fld U) : Prop :=
  EdgeEvent γ J h ∧ Thin J (TopologicalSpace.denseSeq ℝ) (edgeLen γ J h) ∧ ∀ B ⊆ J, IsOpen B → B.Nonempty → 0 < edgeLen γ J h B

theorem on_edge {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) (c : ℝ) : ContinuousOn (fun x : ℝ => c * u x) J :=
  continuousOn_const.mul (hu.comp Complex.continuous_ofReal.continuousOn fun _ hx => Or.inr (mem_image_of_mem _ hx))

theorem GE.add (hJ : FlatEdge U J) {h : Fld U} (H : GE γ J h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) :
    GE γ J (h + regular U u) := by
  obtain ⟨h1, h2, h3⟩ := H
  obtain ⟨a1, a2⟩ := edge_weyl hJ h1 hu
  have hw := on_edge hu (γ / 2)
  refine ⟨a1, ?_, fun B hB hBo hBn => ?_⟩
  · rw [a2]; exact h2.weyl hJ.1 hw.rexp
  · rw [a2, pos_iff_ne_zero, Ne, wd_zero hJ.1 h1.lim.1 hw]
    exact (h3 B hB hBo hBn).ne'

theorem good_edge (hγ : γ ∈ Ioo 0 2) (hJ : FlatEdge U J) (hg : Cont2 g (points U ∪ onLine J)) (H : IsGaussField U (edgeKer g) μ)
    (hG : ∀ᵐ h ∂μ, EdgeEvent γ J h) : ∀ᵐ h ∂μ, GE γ J h := by
  have hK := kit_edge hγ hJ hg H
  have hM := lim_edge hG
  have hMm : Measurable (edgeLen γ J : Fld U → Measure ℝ) := ((S03A2M.choice_borel γ).2 U J hJ).1
  have hR : ContinuousOn (fun x : ℝ => Real.exp ((γ / 2) ^ 2 * g x x / 2)) J :=
    ((continuousOn_const.mul (ContinuousOn.comp (g := fun p : ℂ × ℂ => g p.1 p.2) hg (f := fun x : ℝ => ((x : ℂ), (x : ℂ)))
      (by fun_prop) fun x hx => ⟨Or.inr (mem_image_of_mem _ hx), Or.inr (mem_image_of_mem _ hx)⟩)).div_const 2).rexp
  have hc : ∀ φ : Test U, ContinuousOn (potL (lk 1 (sg g)) φ) (points U ∪ onLine J) := fun φ => by
    rw [lk_one]; exact cont_edge subset_union_left (sg_cont hg) φ
  have t1 := hK.thin dens_edge_meas dens_edge_nonneg two_pos (fun x r hr => by rw [Real.volume_closedBall, Real.rpow_one])
    hM hMm.aemeasurable (TopologicalSpace.denseSeq ℝ)
  have t2 := full_support (σ := 1) (ν := volume) (A := J) (R := fun x : ℝ => Real.exp ((γ / 2) ^ 2 * g x x / 2))
    (fun _ => Real.exp_pos _) (hR.aemeasurable hJ.1.measurableSet) (hg.mono (prod_mono subset_union_left subset_union_left))
    (by rw [lk_one]; exact isGauss_id.2 H) (fun φ => (hc φ).mono subset_union_left) hMm
    (fun B hB hBm => hK.mean_eq dens_edge_meas dens_edge_nonneg hR hM hMm.aemeasurable hB hBm)
    (fun φ c => hG.mono fun h hh B _ _ => by
      have hu : ContinuousOn (fun z => c * potL (lk 1 (sg g)) φ z) (points U ∪ onLine J) := continuousOn_const.mul (hc φ)
      rw [(edge_weyl hJ hh hu).2]
      exact wd_zero hJ.1 hh.lim.1 (on_edge hu (γ / 2)) B)
  filter_upwards [hG, t1, t2] with h h1 h2 h3 using ⟨h1, h2, h3⟩

theorem line_mem {x r t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) : ‖(t : ℂ) - x‖ < r := by
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem cell_edge (hγ : γ ∈ Ioo 0 2) {x r : ℝ} {μ : Measure (Fld (halfBallW x r))} (H : DomMixed x r μ) :
    ∀ᵐ h ∂μ, GE γ (Ioo (x - r) (x + r)) h := by
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have : LocallyCompactSpace (halfA x r) := (Metric.isOpen_ball.isLocallyClosed.inter hcl.isLocallyClosed).locallyCompactSpace
  have hB : points (halfBallW x r) ⊆ halfA x r := fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩
  have hle : halfBallW x r ≤ ballW x r := fun z hz => hz.1
  have hs : MapsTo star (points (ballW x r)) (points (ballW x r)) := fun z hz => by
    refine mem_ball_iff_norm.2 ?_
    rw [norm_star_sub_real]; exact mem_ball_iff_norm.1 hz
  have hE := S03F1.measurable_evenFld hs hle
  have hA : points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r)) ⊆ halfA x r := by
    refine union_subset hB ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨mem_ball_iff_norm.2 (line_mem ht), by simp⟩
  have hin : ∀ z ∈ points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r)), ‖z - x‖ < r := fun z hz => mem_ball_iff_norm.1 (hA hz).1
  refine dom_event (A := halfA x r) (Good := fun h => GE γ (Ioo (x - r) (x + r)) h) (Metric.isOpen_ball.measurableSet.inter hcl.measurableSet)
    hB (halfA_closure x r) hE (fun h u hu hh => hh.add (flat_half x r) (hu.mono hA)) (fun Ω _ P Z hZ => ?_) (domMixed_iff.1 H)
  have hz := (gff_iff_zb.1 hZ).2
  have hEm : Measurable fun ω => S03F1.evenFld (halfBallW x r) (Z ω) := hE.comp hz.measurable
  have hmx : S03F2.IsMixed x r (P.map fun ω => S03F1.evenFld (halfBallW x r) (Z ω)) id := ⟨measurable_id, Ω, _, P, Z, hz, Measure.map_id⟩
  set gg : ℂ → ℂ → ℝ := fun a b => -zbg x r a b - zbg x r a (star b) with hgg
  have hk : (fun a b => zbK x r a b + zbK x r a (star b)) = edgeKer gg := by
    funext a b; rw [zbK_eq, zbK_eq]; unfold edgeKer kerH; rw [hgg]; ring
  have h1 : IsGaussField (halfBallW x r) (edgeKer gg) (P.map fun ω => S03F1.evenFld (halfBallW x r) (Z ω)) := by
    rw [← hk]; exact isGauss_id.1 (mixed_gauss hmx)
  have hcg : Cont2 gg (points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r))) := by
    have k1 : Cont2 (zbg x r) (Metric.ball (x : ℂ) r) := cont_zbg fun z hz => mem_ball_iff_norm.1 hz
    refine (k1.mono (prod_mono (fun z hz => mem_ball_iff_norm.2 (hin z hz)) fun z hz => mem_ball_iff_norm.2 (hin z hz))).neg.sub
      (ContinuousOn.comp (g := fun p : ℂ × ℂ => zbg x r p.1 p.2) k1 (f := fun p : ℂ × ℂ => (p.1, star p.2))
        (continuous_fst.prodMk (continuous_star.comp continuous_snd)).continuousOn fun p hp =>
          ⟨mem_ball_iff_norm.2 (hin _ hp.1), mem_ball_iff_norm.2 (by rw [norm_star_sub_real]; exact hin _ hp.2)⟩)
  exact ae_of_ae_map hEm.aemeasurable (good_edge hγ (flat_half x r) hcg h1 ((fields_edge hγ).2.1 x r id hmx).1)

end MoT.S03A5
