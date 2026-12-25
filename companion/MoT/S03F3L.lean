import MoT.S03F3J
import MoT.S03F3K

/-!
# F3, part L: the radial part

`Sys.mean`: the radial path is the average over the sections. `Sys.radial`: the decomposition of the pinned
field, for any random field with that law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F3
open S03F1

/-- A kernel `K0` whose potentials on the sections `σ x` are `-v log max(|z|, e^x)`, and its lateral part `K`. -/
structure Rad (U : Window) (v : ℝ) (K0 K : ℂ → ℂ → ℝ) (σ : ℝ → Measure ℂ) : Prop where
  ker : Ker U K0
  good : ∀ x, Good U K0 (σ x)
  lat : ∀ z w, K z w = K0 z w + v * Real.log (max ‖z‖ ‖w‖)
  pot : ∀ x z, pot K0 (σ x) z = -(v * Real.log (max ‖z‖ (Real.exp x)))
  norm : ∀ x, ∀ᵐ w ∂σ x, ‖w‖ = Real.exp x
  pin : ∀ z w, pinKer K0 (σ 0) z w = K0 z w + v * (Real.posLog ‖z‖ + Real.posLog ‖w‖)

theorem rad_plane : Rad ⊤ 1 kerC latC circAt where
  ker := ker_kerC ⊤
  good x := good_of_pin .plane (circAt_isPin x)
  lat z w := by unfold latC kerC; ring
  pot := pot_circAt
  norm := norm_circAt
  pin z w := by
    have : circAt 0 = circ := by unfold circAt circ; rw [Real.exp_zero]
    rw [this, pinKer_circ]; ring

theorem rad_half : Rad hWin 2 kerH latH semiAt where
  ker := ker_kerH hWin
  good x := good_of_pin .half (semiAt_isPin x)
  lat z w := by unfold latH kerH; ring
  pot := pot_semiAt
  norm := norm_semiAt
  pin z w := by
    have : semiAt 0 = semi := by unfold semiAt semi; rw [Real.exp_zero]
    rw [this, pinKer_semi]

theorem continuous_posLogn : Continuous fun z : ℂ => Real.posLog ‖z‖ := Real.continuous_posLog.comp continuous_norm

section Series
variable {ι : Type} [Countable ι] {e : ι → ℕ × Bool} {v : ℝ} {U : Window} {K0 K : ℂ → ℂ → ℝ} {σ : ℝ → Measure ℂ}

omit [Countable ι] in
theorem Rad.pot_self (D : Rad U v K0 K σ) (x : ℝ) : ∫ u, S03F1.pot K0 (σ x) u ∂σ x = -(v * x) := by
  have := (D.good x).prob
  rw [integral_congr_ae (g := fun _ => -(v * x))
    ((D.norm x).mono fun u hu => by dsimp only; rw [D.pot, hu, max_self, Real.log_exp])]
  simp

omit [Countable ι] in
/-- `K` plus the covariance of the radial part is the pinned kernel. -/
theorem Rad.sum (D : Rad U v K0 K σ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    K0 z w + v * (Real.posLog ‖z‖ + Real.posLog ‖w‖) =
      K z w + covB v (Real.log ‖z‖) (Real.log ‖w‖) := by
  rw [D.lat, covB_log v (norm_pos_iff.2 hz) (norm_pos_iff.2 hw)]; ring

/-- The variance of `(h, ρ) - X(x)`. -/
theorem Rad.var (D : Rad U v K0 K σ) (S : Sys e v U K) (ρ : Test U) (hρ : ∫ z, ρ z = 1) (x : ℝ) :
    pair K ρ ρ + ((∫ z, ∫ w, covB v (Real.log ‖z‖) (Real.log ‖w‖) * ρ z * ρ w) -
      2 * (∫ z, covB v (Real.log ‖z‖) x * ρ z) + covB v x x) =
    pair K0 ρ ρ - 2 * (∫ z, ρ z * S03F1.pot K0 (σ x) z) - v * x := by
  obtain ⟨M, R, hR⟩ := test_bdf ρ
  have H := gpath_rad S.pos.le
  have i1 := H.int_cov (ν := (volume : Measure ℂ)) measurable_logn hR.meas hR.log_int
  have i2 := (S.ser_int hR).2.2
  set L : ℝ := ∫ z, ρ z * Real.posLog ‖z‖ with hL
  have iL := integrable_mul_cont ρ continuous_posLogn
  have iP := integrable_mul_cont ρ (D.good x).cont
  have e1 : pair K ρ ρ + ∫ z, ∫ w, covB v (Real.log ‖z‖) (Real.log ‖w‖) * ρ z * ρ w =
      pair K0 ρ ρ + 2 * v * L := by
    have h1 := pair_pin D.ker ρ (p := fun z => -(v * Real.posLog ‖z‖)) 0
      ((iL.const_mul (-v)).congr (Eventually.of_forall fun z => by ring))
    have h2 : ∫ z, ρ z * -(v * Real.posLog ‖z‖) = -(v * L) := by
      rw [hL, ← integral_const_mul, ← integral_neg]; congr 1; funext z; ring
    rw [hρ, h2] at h1
    have h3 : pair (fun z w => K0 z w - -(v * Real.posLog ‖z‖) - -(v * Real.posLog ‖w‖) + 0) ρ ρ =
        pair K ρ ρ + ∫ z, ∫ w, covB v (Real.log ‖z‖) (Real.log ‖w‖) * ρ z * ρ w := by
      have e2 : (fun p : ℂ × ℂ => K p.1 p.2 * ρ p.1 * ρ p.2 +
          covB v (Real.log ‖p.1‖) (Real.log ‖p.2‖) * ρ p.1 * ρ p.2) =ᵐ[volume.prod volume]
          fun p => (K0 p.1 p.2 - -(v * Real.posLog ‖p.1‖) - -(v * Real.posLog ‖p.2‖) + 0) * ρ p.1 * ρ p.2 := by
        filter_upwards [ae_off] with p hp
        have := D.sum hp.1 hp.2.1
        linear_combination (-(ρ p.1 * ρ p.2)) * this
      have i3 := (i2.add i1).congr e2
      unfold pair
      rw [← integral_prod _ i1, ← integral_prod _ i2, ← integral_prod _ i3, ← integral_add i2 i1]
      exact (integral_congr_ae e2).symm
    rw [← h3, h1]; ring
  have e2 : ∫ z, covB v (Real.log ‖z‖) x * ρ z =
      v * L + v * Real.posLog (Real.exp x) + ∫ z, ρ z * S03F1.pot K0 (σ x) z := by
    have h1 : ∀ᵐ z : ℂ, covB v (Real.log ‖z‖) x * ρ z = (v * (ρ z * Real.posLog ‖z‖) +
        v * Real.posLog (Real.exp x) * ρ z) + ρ z * S03F1.pot K0 (σ x) z := by
      filter_upwards [ae_nz] with z hz
      have := covB_log v (norm_pos_iff.2 hz) (Real.exp_pos x)
      rw [Real.log_exp] at this
      rw [this, D.pot]; ring
    have j1 : Integrable fun z => v * (ρ z * Real.posLog ‖z‖) := iL.const_mul v
    have j2 : Integrable fun z => v * Real.posLog (Real.exp x) * ρ z := (integrable_test ρ).const_mul _
    have j3 : Integrable fun z => v * (ρ z * Real.posLog ‖z‖) + v * Real.posLog (Real.exp x) * ρ z := j1.add j2
    rw [integral_congr_ae h1, integral_add j3 iP, integral_add j1 j2, integral_const_mul, integral_const_mul, hρ, mul_one]
  have e3 : covB v x x = v * (2 * Real.posLog (Real.exp x) - x) := by
    have := covB_log v (Real.exp_pos x) (Real.exp_pos x)
    rw [Real.log_exp, max_self, Real.log_exp] at this
    rw [this]; ring
  rw [e2, e3]; linear_combination e1

theorem Sys.mean (S : Sys e v U K) (D : Rad U v K0 K σ) {T : (ι → C(ℝ, ℝ)) → Fld U} (hT : IsSyn e v T)
    {r : C(ℝ, ℝ) → Fld U} (hr : IsRad v r) (x : ℝ) :
    IsMean K0 ((radLaw v).prod (mlaw e v)) (fun p => T p.2 + r p.1) (σ x) fun p => p.1 x := by
  have H := gpath_rad S.pos.le
  have hP := H.prob
  have G := S.gauss_syn hT.1 (hT.2.mono fun a h => h.2.2)
  have mx : Measurable fun p : C(ℝ, ℝ) × (ι → C(ℝ, ℝ)) => p.1 x := (measurable_coord x).comp measurable_fst
  refine ⟨mx.aemeasurable, fun ρ hρ => ?_⟩
  set W : ℕ → ℝ := fun n => pair K0 (ρ n) (ρ n) - 2 * (∫ z, ρ n z * S03F1.pot K0 (σ x) z) - v * x with hW
  set Q : ℕ → C(ℝ, ℝ) × (ι → C(ℝ, ℝ)) → ℝ := fun n p => (T p.2 + r p.1) (ρ n) - p.1 x with hQ
  have mQ : ∀ n, Measurable (Q n) := fun n =>
    ((((measurable_eval (ρ n)).comp hT.1).comp measurable_snd).add
      (((measurable_eval (ρ n)).comp hr.1).comp measurable_fst)).sub mx
  have hchar : ∀ n t, ∫ p, cis (t * Q n p) ∂(radLaw v).prod (mlaw e v) = charGaussian 0 (t ^ 2 * W n) := by
    intro n t
    obtain ⟨M, R, hR⟩ := test_bdf (ρ n)
    have e1 : ∀ p : C(ℝ, ℝ) × (ι → C(ℝ, ℝ)), cis (t * Q n p) =
        cis (t * (r p.1 (ρ n) - p.1 x)) * cis (T p.2 (t • ρ n)) := fun p => by
      rw [← cis_add, map_smul]
      congr 1
      show t * (T p.2 (ρ n) + r p.1 (ρ n) - p.1 x) = _ + t * T p.2 (ρ n)
      ring
    have e2 : ∫ X, cis (t * (r X (ρ n) - X x)) ∂radLaw v =
        ∫ X : C(ℝ, ℝ), cis (t * ((∫ z, X (Real.log ‖z‖) * ρ n z) - X x)) ∂radLaw v :=
      integral_congr_ae (hr.2.mono fun X hX => by dsimp only; rw [hX.2.2 (ρ n)])
    have e3 : pair K ⇑(t • ρ n) ⇑(t • ρ n) = t ^ 2 * pair K (ρ n) (ρ n) := by
      unfold pair
      rw [← integral_const_mul]
      congr 1; funext z
      rw [← integral_const_mul]
      congr 1; funext w
      show K z w * (t * ρ n z) * (t * ρ n w) = _
      ring
    simp only [e1]
    rw [integral_prod_mul (fun X : C(ℝ, ℝ) => cis (t * (r X (ρ n) - X x))) (fun a => cis (T a (t • ρ n))), e2,
      char_shift H hR x t (hr.2.mono fun X hX => hR.integrable_mul (hX.1 R)), G.char, e3, charGaussian_mul, ← mul_add,
      add_comm, D.var S (ρ n) (hρ.mass n) x]
  have hW0 : Tendsto W atTop (𝓝 0) := by
    have hG := D.good x
    have := hG.prob
    have h1 := (hρ.pair_lim D.ker hG hρ).comp diag_tendsto
    rw [D.pot_self] at h1
    have h2 : Tendsto (fun n => ∫ z, ρ n z * S03F1.pot K0 (σ x) z) atTop (𝓝 (-(v * x))) := by
      rw [← D.pot_self x]
      simp only [fun n => swap_pot D.ker.symm hG (ρ n)]
      obtain ⟨B, hB⟩ := hG.bdd
      have hi : ∀ n, Integrable (fun u => potT K0 (ρ n) u) (σ x) := fun n => by
        refine (hG.mix (ρ n)).integral_prod_right.congr (Eventually.of_forall fun u => ?_)
        exact integral_congr_ae (Eventually.of_forall fun z => by simp only; rw [D.ker.symm])
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hρ.lim B) (ε / 2) (by positivity))
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, ← integral_sub (hi n) (integrable_pot hG), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := ε / 2) ?_).trans_lt (by simp; linarith)
      filter_upwards [hB] with u hu
      have := (hN n hn u (by simpa using hu)).le
      rwa [dist_comm] at this
    have h3 := (h1.sub (h2.const_mul 2)).sub_const (v * x)
    rw [show -(v * x) - 2 * -(v * x) - v * x = 0 by ring] at h3
    exact h3
  have hmom : ∀ n, eLpNorm (Q n) 2 ((radLaw v).prod (mlaw e v)) = ENNReal.ofReal √(W n) := fun n => by
    obtain ⟨h1, h2⟩ := law_of_char (mQ n).aemeasurable (hchar n)
    have h3 := moments_of_law (mQ n).aemeasurable h1 h2
    rw [eLpNorm_two h3.1, h3.2.2]
  have h4 := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp hW0
  have h5 : Tendsto (fun n => eLpNorm (Q n) 2 ((radLaw v).prod (mlaw e v))) atTop (𝓝 0) := by
    simp only [hmom]
    simpa [Function.comp_def] using h4
  exact h5

/-- The decomposition into radial and lateral part. -/
theorem Sys.radial (S : Sys e v U K) (D : Rad U v K0 K σ) : ∃ R : Fld U → C(ℝ, ℝ), Measurable R ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U}, IsGauss U (pinKer K0 (σ 0)) P h →
      HasLawOn P (fun o => (R (h o), h o - radFld U (R (h o)))) ((radLaw v).prod (gaussField U K)) ∧
      ∀ x, IsMean K0 P h (σ x) fun o => R (h o) x := by
  obtain ⟨T, mT, hT⟩ := S.exists_syn
  obtain ⟨r, mr, hr⟩ := exists_rad S.pos.le U
  obtain ⟨Z, mZ, hZ⟩ := S.recover mT hT mr hr
  have hP := (gpath_rad S.pos.le).prob
  set F : C(ℝ, ℝ) × (ι → C(ℝ, ℝ)) → Fld U := fun p => T p.2 + r p.1 with hF
  have mF : Measurable F := Lib.N2_3R.measurable_fld_iff.2 fun ψ =>
    (((measurable_eval ψ).comp mT).comp measurable_snd).add (((measurable_eval ψ).comp mr).comp measurable_fst)
  have hlaw := (S.pinned S.pos.le (K' := pinKer K0 (σ 0)) (fun z w hz hw => by rw [D.pin, D.sum hz hw])
    ⟨mT, hT⟩ ⟨mr, hr⟩).map_eq
  have hlat := (S.gauss_syn mT (hT.mono fun a h => h.2.2)).map_eq
  have mR : Measurable fun Y => (Z Y).1 := measurable_fst.comp mZ
  refine ⟨fun Y => (Z Y).1, mR, fun {Ω} _ {P} {h} hh => ?_⟩
  have hPh : P.map h = ((radLaw v).prod (mlaw e v)).map F := hh.map_eq.trans hlaw.symm
  set A' : Fld U → C(ℝ, ℝ) × Fld U := fun Y => ((Z Y).1, Y - r (Z Y).1) with hA'
  have msub : Measurable fun Y : Fld U => Y - r (Z Y).1 := Lib.N2_3R.measurable_fld_iff.2 fun ψ =>
    (measurable_eval ψ).sub (((measurable_eval ψ).comp mr).comp mR)
  have mA' : Measurable A' := mR.prodMk msub
  constructor
  · obtain ⟨B, hB, mB, hBF⟩ := (hr.mono fun X hX => hX.2.1).exists_measurable_mem
    have h1 : ∀ᵐ Y ∂P.map h, (Z Y).1 ∈ B := by
      rw [hPh]
      refine (ae_map_iff mF.aemeasurable (mR mB)).2 ?_
      filter_upwards [hZ, Measure.quasiMeasurePreserving_fst.ae hB] with p hp hpB
      show (Z (F p)).1 ∈ B
      rw [show Z (F p) = p from hp]; exact hpB
    have h2 : (fun o => A' (h o)) =ᵐ[P] fun o => ((Z (h o)).1, h o - radFld U (Z (h o)).1) := by
      filter_upwards [ae_of_ae_map hh.meas h1] with o ho
      rw [hA']; dsimp only; rw [hBF _ ho]
    refine ⟨(mA'.comp_aemeasurable hh.meas).congr h2, ?_⟩
    rw [← Measure.map_congr h2]
    refine (AEMeasurable.map_map_of_aemeasurable mA'.aemeasurable hh.meas).symm.trans ?_
    rw [hPh, Measure.map_map mA' mF, ← hlat]
    have h3 : (A' ∘ F) =ᵐ[(radLaw v).prod (mlaw e v)] Prod.map id T := by
      filter_upwards [hZ] with p hp
      show ((Z (F p)).1, F p - r (Z (F p)).1) = (p.1, T p.2)
      rw [show Z (F p) = p from hp, hF]; simp
    rw [Measure.map_congr h3, ← Measure.map_prod_map _ _ measurable_id mT, Measure.map_id]
  · intro x
    have hm := S.mean D ⟨mT, hT⟩ ⟨mr, hr⟩ x
    refine ⟨((measurable_coord x).comp mR).comp_aemeasurable hh.meas, fun ρ hρ => ?_⟩
    refine (hm.lim ρ hρ).congr fun n => ?_
    have m1 : Measurable fun Y : Fld U => Y (ρ n) - (Z Y).1 x :=
      (measurable_eval (ρ n)).sub ((measurable_coord x).comp mR)
    have h1 := eLpNorm_map_measure (p := 2) (f := h) (μ := P) m1.aestronglyMeasurable hh.meas
    have h2 := eLpNorm_map_measure (p := 2) (f := F) (μ := (radLaw v).prod (mlaw e v)) m1.aestronglyMeasurable
      mF.aemeasurable
    refine Eq.trans ?_ (h2.symm.trans ((congrArg (fun μ => eLpNorm _ 2 μ) hPh.symm).trans h1))
    refine eLpNorm_congr_ae ?_
    filter_upwards [hZ] with p hp
    show F p (ρ n) - p.1 x = F p (ρ n) - (Z (F p)).1 x
    rw [show Z (F p) = p from hp]

end Series

end MoT.S03F3
