import IGBlueprint.Lib.N29_16FinMap
import IGBlueprint.Lib.N30_1FinPlane

/-!
# Node 29.16: opposite heights

The ordinary rays of angles `φ` and `φ + π` from one seed have no common arc (`ae_opp`, from 29.1).
Hence two continuations whose heights differ by half a period do not start together (`not_starts`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_16Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

theorem nf_rep {r : ℝ} (hr : 0 < r) (w : ℂ) (c d : ℝ) (g : PlaneField) :
    nf r 0 d (nf r w c g).rep = nf r w (c + d) g := by
  obtain ⟨m, hm⟩ := rep_nf hr w c g
  rw [hm]
  have h1 : moveField (⊤ : Window) 0 d (shift (moveField ⊤ w c g) (m * r)) =
      shift (moveField ⊤ w (c + d) g) (m * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top 0), N25_2Pin.shift_apply,
      moveField_apply (maps_top w), moveField_apply (maps_top w), mass_bk]
    have : bk 0 (maps_top 0) φ = φ := by ext w; rw [bk_apply, sub_zero]
    rw [this]; ring
  show reduceField r _ = reduceField r _
  rw [h1, reduce_shift_int]

section Plane

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- **Opposite rays from one seed have no common arc.** -/
theorem ae_opp (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (φ : ℝ) (w : ℂ) :
    ∀ᵐ g ∂plaw (sd k), ∀ s t, ¬Germ (ln F φ w g) (ln F (φ + π) w g) s t := by
  have hr := N21_2.seed_r_pos (good hk)
  have hσ : 0 < (sd k).σ := chi_pos' hk
  have h2 : π < (sd k).r / (sd k).σ := by
    rw [lt_div_iff₀ hσ, sd_r hk]
    show π * chi k < 2 * π * chi k
    nlinarith [mul_pos Real.pi_pos (chi_pos' hk)]
  have h1 := N30_1Fin.ae_conic h27 h28 (good hk) (show (sd k).q < 4 from hk.2) hF le_rfl Real.pi_pos h2
  rw [← law_rep_nf (good hk) w (φ * (sd k).σ)] at h1
  have h3 := ae_of_ae_map ((N21_2.measurable_rep hr).comp (measurable_nf _ _ _)).aemeasurable h1
  filter_upwards [h3] with g hg s t hgm
  refine (hg s t).1 ?_
  have e1 : N30_1Fin.rp F 0 0 (nf (sd k).r w (φ * (sd k).σ) g).rep = ray F φ w g := by
    unfold N30_1Fin.rp ray
    rw [nf_rep hr, zero_mul, add_zero]
  have e2 : N30_1Fin.rp F 0 π (nf (sd k).r w (φ * (sd k).σ) g).rep = ray F (φ + π) w g := by
    unfold N30_1Fin.rp ray
    rw [nf_rep hr, add_mul]
  dsimp only [Function.comp_apply]
  rw [e1, e2]
  have e3 : ∀ e : PlaneRay, (fun r => pos e w r + -w) = pos e 0 := fun e => by
    funext r; unfold pos; ring
  have h4 := (hgm.add (-w)).co
  unfold ln at h4
  rwa [e3, e3] at h4

end Plane

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ φ' v v' : ℝ} {u₀ : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

theorem not_starts (hv : φ * (sd p.q).σ = v) (hv' : φ' * (sd p.q).σ = v')
    (hU : Complex.exp u₀ ∈ points U)
    (hh : ∀ L : Lab, L.ok U → ∃ g, ((Gd hk hG F φ (Complex.exp u₀) g ∧ Gr F φ (Complex.exp u₀) g) ∧
      (Gd hk hG F φ' (Complex.exp u₀) g ∧ Gr F φ' (Complex.exp u₀) g) ∧
      ∀ s t, ¬Germ (ln F φ (Complex.exp u₀) g) (ln F φ' (Complex.exp u₀) g) s t) ∧
      Fits p.q p h L g)
    {a b : OffRay} (ha : a.continuation p u₀ v h) (hb : b.continuation p u₀ v' h) :
    ¬a.startsTogether b := by
  rintro ⟨s, t, hs, ht, hst⟩
  obtain ⟨d, l, hd, hin, hl0, hl, hlog, -⟩ := exists_travel hU (c := u₀) rfl
  obtain ⟨s₀, hs₀, ea⟩ := ha.2.1 d hd hin l hl0 hl hlog
  obtain ⟨t₀, ht₀, eb⟩ := hb.2.1 d hd hin l hl0 hl hlog
  obtain ⟨q, ρ, rfl, hρ, hok⟩ := allowed_cases hd
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC q) (2 * (ρ : ℝ)) := by
    have := (hok 0).notMem
    simpa [cl] using this
  obtain ⟨N, hN⟩ := exists_label (q := ratC q) (ρ := 2 * (ρ : ℝ)) (by linarith) h0 hl0 hl
  obtain ⟨g, ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5⟩, hf⟩ := hh _ (hok N)
  set w := Complex.exp u₀ with hw
  -- both readings are initial arcs of the two ordinary rays
  obtain ⟨T, eT⟩ : ∃ T, a.front s₀ = arc (ini w (ln F φ w g) T) 0 1 :=
    ⟨_, ea.trans ((read_eq (i := 0) hk hv hρ hf g2 hin hN).trans (exit_arc (g1.rd 0).nice _ _))⟩
  obtain ⟨T', eT'⟩ : ∃ T, b.front t₀ = arc (ini w (ln F φ' w g) T) 0 1 :=
    ⟨_, eb.trans ((read_eq (i := 0) hk hv' hρ hf g4 hin hN).trans (exit_arc (g3.rd 0).nice _ _))⟩
  have ra : Ridge (ln F φ w g) w := (g1.rd 0).ridge
  have rb : Ridge (ln F φ' w g) w := (g3.rd 0).ridge
  have ca : Continuous a.pos := Complex.continuous_exp.comp ha.1.1
  have cb : Continuous b.pos := Complex.continuous_exp.comp hb.1.1
  have la : ∀ {B : ℝ}, ∀ q ∈ Ioo 0 B, LocArc a.pos q := fun q hq => locArc_of (ha.1.2.2.2.1 q hq.1)
  have lb : ∀ {B : ℝ}, ∀ q ∈ Ioo 0 B, LocArc b.pos q := fun q hq => locArc_of (hb.1.2.2.2.1 q hq.1)
  obtain ⟨τ, τ0, -, hτ⟩ := fol_of_arcs one_pos hs₀ (ini_continuous ra T).continuousOn
    (fun q hq => ini_arc ra hq.1) ca.continuousOn la eT.symm
  obtain ⟨ς, ς0, -, hς⟩ := fol_of_arcs hs ht ca.continuousOn la cb.continuousOn lb hst
  obtain ⟨κ, κ0, -, hκ⟩ := fol_of_arcs ht₀ one_pos cb.continuousOn lb
    (ini_continuous rb T').continuousOn (fun q hq => ini_arc rb hq.1) eT'
  -- a small time
  obtain ⟨x, hx, -, hx2⟩ := hς.short hs (half_pos ht₀)
  obtain ⟨y, hy, hy1, hy2⟩ := hτ.short one_pos (ε := min (x / 2) (1 / 2))
    (lt_min (half_pos hx.1) one_half_pos)
  rw [ς0] at hx2; rw [τ0] at hy2
  have y1 : y < 1 := by linarith [min_le_right (x / 2) (1 / 2)]
  have y2 : τ y < x := by linarith [min_le_left (x / 2) (1 / 2), hx.1]
  have y3 : 0 < τ y := by rw [← τ0]; exact hτ.mono ⟨le_rfl, zero_le_one⟩ ⟨hy.1.le, hy.2⟩ hy.1
  have hys : τ y ∈ Icc 0 s := ⟨y3.le, y2.le.trans hx.2⟩
  have y4 : 0 < ς (τ y) := by rw [← ς0]; exact hς.mono ⟨le_rfl, hs.le⟩ hys y3
  have y5 : ς (τ y) < t₀ := by
    have := hς.mono hys ⟨hx.1.le, hx.2⟩ y2
    linarith
  have y6 : 0 < κ (ς (τ y)) := by rw [← κ0]; exact hκ.mono ⟨le_rfl, ht₀.le⟩ ⟨y4.le, y5.le⟩ y4
  exact g5 _ _ ((N29_11Fin.Germ.symm (germ_ini hy.1)).trans ((germ_of_fol hτ ⟨hy.1, y1⟩).trans
    ((germ_of_fol hς ⟨y3, y2.trans_le hx.2⟩).trans
      ((germ_of_fol hκ ⟨y4, y5⟩).trans (germ_ini y6)))))

end IGBlueprint.Lib.N29_16Fin
