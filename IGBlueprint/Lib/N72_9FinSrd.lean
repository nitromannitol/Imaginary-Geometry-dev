import IGBlueprint.Lib.N72_9FinSrc
import IGBlueprint.S72ConeData
import IGBlueprint.Lib.N43_1FinHalf
import IGBlueprint.Lib.N26_3FinCap
import IGBlueprint.Lib.N40_2RepWord
import IGBlueprint.Lib.N43_2FinAsm

/-!
# Node 72.9 (adapted copy of a file of node 72.0, ig24): the source ray of the disk field is a function of the field

`ray_known_of`: the maximal ray of any good seed in a proper domain is a function of the field, if the plane ray is one modulo its
period (28.3) and compact connected sets have positive capacity in the domain. `cps_disk`: this holds in the disk seen from any of
its points. `sourceVersion`: the source ray of a good profile with `0 < r`, that is `-2 < c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_9Fin.Src

open IGBlueprint IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N25_1Fin (ExitLaws exitLaws_of)
open IGBlueprint.Lib.N28_2Fin (measurable_moveField around_maps)

/-! ### The seed -/

theorem dual_pos {K : ℝ} (hK : 4 < K) : 0 < dual K ∧ dual K < 4 := by
  unfold dual
  have h0 : 0 < K := by linarith
  exact ⟨by positivity, by rw [div_lt_iff₀ h0]; linarith⟩

theorem lam_dual_pos {K : ℝ} (hK : 4 < K) : 0 < lam (dual K) :=
  div_pos Real.pi_pos (Real.sqrt_pos.2 (dual_pos hK).1)

/-- **The seed of the source ray is one of a flow line exactly for `0 < r`.** -/
theorem seed_good_iff {p : ConeProfile} (hK : 4 < p.K) : p.sourceSeed.good ↔ 0 < p.r := by
  have hl := lam_dual_pos hK
  show (0 < dual p.K ∧ -2 < p.r/lam (dual p.K)-2) ↔ _
  constructor
  · rintro ⟨-, h⟩
    have h1 : 0 < p.r/lam (dual p.K) := by linarith
    exact (div_pos_iff_of_pos_right hl).1 h1
  · intro h
    have h1 : 0 < p.r/lam (dual p.K) := div_pos h hl
    exact ⟨(dual_pos hK).1, by linarith⟩

/-- `0 < r` says that the total weight is above `-2`. -/
theorem r_pos_iff {p : ConeProfile} (hK : 4 < p.K) : 0 < p.r ↔ -2 < p.c := by
  have hl : 0 < lam p.K := div_pos Real.pi_pos (Real.sqrt_pos.2 (by linarith))
  show _ ↔ -2 < p.r/lam p.K-2
  rw [← div_pos_iff_of_pos_right hl]
  constructor <;> intro h <;> linarith

/-- The hypothesis of 72.0 and 72.1 gives it. -/
theorem r_pos_of_a₀ {p : ConeProfile} (hK : 4 < p.K) (h : p.a₀ ≤ p.r) : 0 < p.r := by
  refine lt_of_lt_of_le ?_ h
  have h0 : 0 < dual p.K := (dual_pos hK).1
  have h1 : dual p.K < 4 := (dual_pos hK).2
  have h2 : 0 < Real.sqrt (dual p.K) := Real.sqrt_pos.2 h0
  have h3 : Real.sqrt (dual p.K) < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    exact Real.sqrt_lt_sqrt h0.le h1
  have h4 : 0 < chi (dual p.K) := by
    show 0 < 2/Real.sqrt (dual p.K)-Real.sqrt (dual p.K)/2
    have : 1 < 2 / Real.sqrt (dual p.K) := by rw [lt_div_iff₀ h2]; linarith
    linarith
  have hp := Real.pi_pos
  show 0 < 2*π*chi (dual p.K)/2
  positivity

/-- **A maximal ray is a function of the field.** -/
theorem maximal_known {p : Seed} (hp : p.good) (hF : ∃ F, PlaneVersion p F) {W : Window} {m : ℂ → ℝ} (hW : properData W m)
    (hcap : Cps W) :
    ∃ G : Fld W → Ray, Measurable G ∧ HasLawOn (gffLaw W m) (fun y => (G y, y)) (maximal p W m) := by
  have hE : ExitLaws p W m := exitLaws_of N22_1Fin.n22_1_of hp hW
  have h1 : ∀ n, ∃ g : Fld W → RayPath, Measurable g ∧
      ∀ᵐ x ∂exitJoint p m (exhauster W n) W, g x.2 = rayCode x.1 := fun n =>
    exit_known hp hF hW hcap (hE.ex.1 n).1
  choose g hg hge using h1
  have h2 : ∀ n, ∀ᵐ y ∂maximal p W m, rayDecode (g n y.2) = y.1 n := fun n => by
    have a1 := hge n
    have a2 := ae_good (hE.pres _ (hE.ex.1 n).1)
    rw [← (hE.max.2.2 n).2] at a1 a2
    filter_upwards [ae_of_ae_map (hE.max.2.2 n).1 a1, ae_of_ae_map (hE.max.2.2 n).1 a2] with y b1 b2
    rw [b1]; exact rayDecode_rayCode b2
  let G : Fld W → Ray := fun y n => rayDecode (g n y)
  have hG : Measurable G := measurable_pi_iff.2 fun n => measurable_rayDecode.comp (hg n)
  have hG' : Measurable fun y : Fld W => (G y, y) := hG.prodMk measurable_id
  refine ⟨G, hG, hG'.aemeasurable, ?_⟩
  have hsnd : (maximal p W m).map Prod.snd = gffLaw W m := by
    have b1 := (hE.max.2.2 0).2
    have b2 := gff_map_eq hW (hE.pres _ (hE.ex.1 0).1).1
    rw [← b1, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hE.max.2.2 0).1] at b2
    exact b2
  rw [← hsnd, Measure.map_map hG' measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := maximal p W m)]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 h2] with y hy
  exact Prod.ext (funext hy) rfl

/-- **The ray of a good seed in a proper domain is a function of the field.** -/
theorem ray_known_of {p : Seed} (hp : p.good) (hF : ∃ F, PlaneVersion p F) {V : Window} (hV : Greenian V) (hVt : V ≠ ⊤)
    (hVc : IsConnected (points V)) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {z : ℂ} (hz : z ∈ points V)
    (hcap : Cps (around V z)) (φ : ℝ) :
    ∃ F : Fld V → Ray, Measurable F ∧ RaySample (.proper V m) p (gffLaw V m) z φ id F := by
  obtain ⟨G, hG, hl⟩ := maximal_known hp hF (N30_2Around.properData_around (φ * p.σ) hV hVt hVc hm hz) hcap
  have hmv : Measurable (moveField (around V z) z (φ * p.σ) : Fld V → Fld (around V z)) := measurable_moveField around_maps
  refine ⟨fun y => G (moveField (around V z) z (φ * p.σ) y), hG.comp hmv, hz, (hG.comp hmv).aemeasurable, ?_⟩
  refine (ite_eq_right (show (Background.proper V m).U ≠ ⊤ from hVt)).mpr ?_
  have h1 : Measurable fun y : Fld V => (G (moveField (around V z) z (φ * p.σ) y), moveField (around V z) z (φ * p.σ) y) :=
    (hG.comp hmv).prodMk hmv
  refine ⟨h1.aemeasurable, ?_⟩
  have h2 : (gffLaw V m).map (moveField (around V z) z (φ * p.σ)) = gffLaw (around V z) fun w => m (w + z) + φ * p.σ :=
    N28_2Fin.moveField_law hV fun w hw => (hm w hw).1.continuousAt.continuousWithinAt
  have h3 := hl.2
  have hG' : Measurable fun y : Fld (around V z) => (G y, y) := hG.prodMk measurable_id
  rw [← h2, Measure.map_map hG' hmv] at h3
  exact h3

theorem dist_dir (b c : ℂ) (t : ℝ) (hc : ‖c‖ = 1) :
    ‖b - c‖ ^ 2 - ‖b + (t : ℝ) * c - c‖ ^ 2 = t * (2 - inner ℝ c (b + (t : ℝ) * c + b)) := by
  have h1 : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc]; norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, Complex.inner]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
  linear_combination (2 * t) * h1

/-- **Compact connected sets in the disk, seen from any point, have positive capacity.** -/
theorem cps_disk {W : Window} {z : ℂ} (hW : points W = {w | w + z ∈ D}) : Cps W := by
  intro K hK hKc hKW ⟨u, hu, v, hv, huv⟩
  have hD : ∀ w ∈ K, ‖w + z‖ < 1 := fun w hw => by
    have h1 := hKW hw
    rw [hW] at h1
    exact mem_ball_zero_iff.1 h1
  have h0 : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  -- the point of the circle in the direction of the two points
  set c : ℂ := (u - v) / (‖u - v‖ : ℝ) with hc
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_real, norm_norm, div_self h0.ne']
  have hlt : ‖u - (c - z)‖ < ‖v - (c - z)‖ := by
    have e1 : ‖v - (c - z)‖ ^ 2 - ‖u - (c - z)‖ ^ 2 = ‖u - v‖ * (2 - inner ℝ c ((u + z) + (v + z))) := by
      have e4 : ((‖u - v‖ : ℝ) : ℂ) * c = u - v := by
        rw [hc]; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')
      have e5 := dist_dir (v + z) c ‖u - v‖ hc1
      rw [show v + z + (‖u - v‖ : ℝ) * c = u + z by rw [e4]; ring] at e5
      rw [show v - (c - z) = v + z - c by ring, show u - (c - z) = u + z - c by ring]
      exact e5
    have e2 : inner ℝ c ((u + z) + (v + z)) < 2 := by
      calc inner ℝ c ((u + z) + (v + z)) ≤ ‖c‖ * ‖(u + z) + (v + z)‖ := real_inner_le_norm _ _
        _ < 2 := by rw [hc1, one_mul]; exact (norm_add_le _ _).trans_lt (by linarith [hD u hu, hD v hv])
    have e3 : 0 < ‖v - (c - z)‖ ^ 2 - ‖u - (c - z)‖ ^ 2 := e1 ▸ mul_pos h0 (by linarith)
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have ha : 0 < ‖u - (c - z)‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have h1 : u + z = c := by linear_combination h
    have h2 := hD u hu
    rw [h1, hc1] at h2
    exact lt_irrefl _ h2
  have h1 := N26_3Fin.log_le_capacity hK hKW (c := c - z) ha hlt.le (fun r hr => by
      have h2 := hKc.intermediate_value hu hv (f := fun w => ‖w - (c - z)‖) (by fun_prop) ⟨hr.1.le, hr.2.le⟩
      obtain ⟨w, hw, h3⟩ := h2
      exact ⟨w, mem_sphere_iff_norm.2 h3, hw⟩) fun r hr => by
    have hr0 : 0 < r := ha.trans hr.1
    refine ⟨c - z + r * c, ?_, ?_⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, hc1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    · rw [hW]
      intro h2
      have h3 : ‖c - z + r * c + z‖ < 1 := mem_ball_zero_iff.1 h2
      rw [show c - z + r * c + z = ((1 + r : ℝ) : ℂ) * c by push_cast; ring, norm_mul, hc1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at h3
      linarith
  have h2 : 0 < Real.log (‖v - (c - z)‖ / ‖u - (c - z)‖) := Real.log_pos ((one_lt_div ha).2 hlt)
  have h3 : 0 < 16 * π ^ 2 := by positivity
  exact pos_of_mul_pos_right (h2.trans_le h1) h3.le

/-! ### The disk field -/

theorem source_harmonic (p : ConeProfile) : Harmonic (points dWin) p.sourceMean := by
  rw [N40_2Rep.points_dWin]
  exact (N21_1.harmonic_harmonic p.circular p.K p.C).neg

/-- Every seed of a flow line of weight `ρ > -2` has a plane ray which is a function of the field modulo its period (28.3). -/
theorem plane_version {k ρ b : ℝ} (hk : flowing k) (hρ : -2 < ρ) : ∃ F, PlaneVersion ⟨k, ρ, b⟩ F := by
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hpi := Real.pi_pos
  have hf : 0 < fullTurn := by unfold fullTurn; positivity
  set α : ℝ := (ρ - 2 + k) * lam k / fullTurn with hα
  have e1 : Seed.flow k α b = ⟨k, ρ, b⟩ := by
    unfold Seed.flow
    congr 1
    rw [hα]; field_simp; ring
  have e2 : chi k * fullTurn = (4 - k) * lam k := by
    have h1 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.1.le
    show (2/Real.sqrt k-Real.sqrt k/2) * (2 * π) = (4 - k) * (π / Real.sqrt k)
    field_simp
    rw [h1]; ring
  have h1 : -chi k < α := by
    rw [hα, lt_div_iff₀ hf, neg_mul, e2]
    nlinarith
  rw [← e1]
  exact (N43_2Fin.frozen28_3 k α b hk h1).2.2.2.1

/-- **The source ray, for either sign of the pole.** -/
theorem source_known {p : ConeProfile} (hK : 4 < p.K) (hr : 0 < p.r) (b θ : ℝ) :
    ∃ F : DiskField → Ray, Measurable F ∧ RaySample (.proper dWin p.sourceMean) ⟨dual p.K, p.r/lam (dual p.K)-2, b⟩
      (gffLaw dWin p.sourceMean) 0 θ id F := by
  have hρ : -2 < p.r/lam (dual p.K)-2 := ((seed_good_iff hK).2 hr).2
  have hd := N26_4Fin.disk_data
  have ht : (dWin : Window) ≠ ⊤ := hd.2.2.2.1
  refine ray_known_of (p := ⟨dual p.K, p.r/lam (dual p.K)-2, b⟩) ⟨(dual_pos hK).1, hρ⟩ (plane_version (dual_pos hK) hρ)
    N40_2Rep.greenian_dWin ht hd.2.1 (source_harmonic p) hd.2.2.1 (cps_disk (z := 0) ?_) θ
  rw [N25_6Fin.points_around ht, N40_2Rep.points_dWin]

/-- **The source ray of the disk field, with its sheet, is a function of the field.** -/
theorem sourceVersion {p : ConeProfile} (hp : p.good) (hr : 0 < p.r) (θ : ℝ) : p.SourceVersion θ (p.sourceRay θ) :=
  Classical.epsilon_spec (source_known hp.1 hr (-p.b) θ)

/-- The same under the hypothesis `-2 < c` of 72.2 and 72.11. -/
theorem sourceVersion_of_c {p : ConeProfile} (hp : p.good) (hc : -2 < p.c) (θ : ℝ) : p.SourceVersion θ (p.sourceRay θ) :=
  sourceVersion hp ((r_pos_iff hp.1).2 hc) θ

/-- The same under the hypothesis `P/2 ≤ r` of 72.0 and 72.1. -/
theorem sourceVersion_of_a₀ {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) (θ : ℝ) : p.SourceVersion θ (p.sourceRay θ) :=
  sourceVersion hp (r_pos_of_a₀ hp.1 hr) θ

end IGBlueprint.Lib.N72_9Fin.Src
