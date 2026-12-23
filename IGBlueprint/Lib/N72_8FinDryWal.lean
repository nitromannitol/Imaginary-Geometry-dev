import IGBlueprint.Lib.N72_8FinDryDefs
import IGBlueprint.Lib.N72_8FinWlrCor

/-!
# Node 72.8, `DiskRay`: `WallPic`

The walls of the disk at the first full turn are the images of the wall lines of the plane, for the explicit map `pl`. The proof is that of `Wlr.wall_data`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Dry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0 Root)
open IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N72_3Fin.Cfg (sc sc_back)
open IGBlueprint.Lib.N55_1Fin (wa wc)
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open IGBlueprint.Lib.N40_2Rep (turnA measurable_turnA turnA_turnA)

variable {p : ConeProfile}

/-- **The walls at the first full turn**, with the map to the plane. ADAPTED COPY of `Wlr.wall_data`. -/
theorem wall_pic {f : PlaneField} {e : PlaneRay} (he : e.generated) (hR : Rfs p.K p.c (wa (srcP p) f) (wc (srcP p) f) e)
    {t : ℝ} (hX : e.X t = fullTurn) (hN : Nr (e.inward t)) {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber} (hRt : Root p.K (p.r = p.a₀) (e.inward t) Y Z q V) (σ : Side) :
    ∃ ω : ℝ → ℝ, ContinuousOn ω (Ioo 0 1) ∧ StrictMonoOn ω (Ioo 0 1) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, ∀ z ∈ H, (Z σ).run v = pt z → (xc e t ((e.inward t).W 0) z)⁻¹ = Complex.exp ((σ.select (wc (srcP p) f) (wa (srcP p) f)).pos (ω v)) := by
  obtain ⟨T', j, S, h8, R, hs⟩ := hR
  set w : ℝ → ℝ := fun s => -e.U s + j*fullTurn with hw
  have hgap : w t - (-e.V t + j*fullTurn) = fullTurn := by
    show -e.U t + j*fullTurn - (-(e.U t + e.X t) + j*fullTurn) = _; rw [hX]; ring
  obtain ⟨n, hn⟩ := inward_drv_at e j t
  have hb : ∀ s, Bornology.IsBounded ((e.logInward j).regionAt s) := by
    obtain ⟨⟨-, -, -⟩, -, hc⟩ := hs
    exact (hc.resolve_left fun h1 => absurd hgap ((h1.2 t).2.2).ne).1.1
  obtain ⟨x₀, y₀, y₁, h⟩ := (N72_3Fin.Cfg.exists_cg S R hs hgap ⟨n, hn⟩ hN).exists_cx
  obtain ⟨t₁, q, h⟩ := h.exists_cy
  obtain ⟨Y, V, h'⟩ := h.root_data h8 hN
  have hΦ : ∀ z, (Ec (e.logInward j) w t ∘ sc) (tn z) = Ec (e.logInward j) w t z := fun z => by
    show Ec _ _ _ (sc (z * _)) = _; rw [sc_back]
  have hW0 : (e.inward t).W 0 = w t + fullTurn * n := by
    rw [hn]; show w (t + ((0:ℝ≥0) : ℝ)) + _ = _; rw [NNReal.coe_zero, add_zero]
  have hHl : ∀ z ∈ H, (tn z).re < 0 := fun z hz => by
    rw [tn_re]; exact neg_neg_of_pos (mul_pos N72_3Fin.Cfg.ft_pos hz)
  have hΦ' : ∀ z ∈ H, Complex.exp ((Ec (e.logInward j) w t ∘ sc) (tn z)) = (xc e t ((e.inward t).W 0) z)⁻¹ := fun z hz => by
    have hz0 : z ∈ Hc := show 0 ≤ z.im from le_of_lt hz
    have h1 := ec_exp R hb t hz0
    have hA : An (w t) z = crc ((e.inward t).W 0) z := by
      unfold An crc
      rw [hW0, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-n, by unfold fullTurn; push_cast; ring⟩
    rw [N56_4Fin.f_eq he R t (subset_closure (hA ▸ crc_H hz)), hA] at h1
    show Complex.exp ((Ec (e.logInward j) w t ∘ sc) (tn z)) = _
    rw [hΦ]
    have h2 := congrArg value h1
    rw [N59_2Fin.value_pt, IGBlueprint.Lib.N24_5Ray.value_invert] at h2
    exact h2
  have hA := hN.gen
  obtain ⟨e1, e2⟩ := Run.root_uniq hRt (whole_of hA hN.lim rfl) hA h'
  subst e1 e2
  obtain ⟨ω, w1, w2, w3⟩ := wall_near h σ
  refine ⟨ω, w1, w2, fun v hv z hz hv' => ?_⟩
  obtain ⟨-, y, -, a1, a2⟩ := w3 v hv
  rw [← hΦ' z hz, OnePoint.coe_injective (hv'.symm.trans a1), a2]

/-- **`WallPic`**, from the law of the strip path. -/
theorem wallPic (hS : StripLaw) : WallPic := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := src_facts hp
  have hin := inw_of hS h4
  have hq := N46_3Fin.ext_good h4
  have hR := rf_ae hS (μ := p.b / Real.sqrt p.K) hp.1.1 (N72_3Fin.crit_le hp) hp.2.2 h4
  obtain ⟨-, -, -, -, -, -, -, hX, -, -⟩ := hin
  have hpr := N42_4Fin.prob_wp h4
  have hr0 : 0 < (srcP p).r := N21_2.seed_r_pos h4.2.2.1
  have hrq : 0 < ((srcP p).exteriorSeed p.K).r := N21_2.seed_r_pos hq
  obtain ⟨hcpl, -, -, -⟩ := N24_1Fin.isEntrance_entrance hq hq.1
  have hf1 : (entrance ((srcP p).exteriorSeed p.K)).map Prod.fst = ((srcP p).exteriorSeed p.K).rayLaw := hcpl.1
  have hf2 : (entrance ((srcP p).exteriorSeed p.K)).map Prod.snd = wpField ((srcP p).exteriorSeed p.K).r := hcpl.2
  have hG : ∀ᵐ x ∂entrance ((srcP p).exteriorSeed p.K), x.1 ∈ N22_1Fin.Good ∧ x.1.generated := by
    have := (N22_1Fin.ae_rayLaw_starts hq).mono fun e he => (⟨he.1.1, he.2.1⟩ : e ∈ N22_1Fin.Good ∧ e.generated)
    rw [← hf1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have hG' := hG
  rw [← hX.2] at hG'
  have hG'' := ae_of_ae_map hX.1 hG'
  have hsnd : HasLawOn (wpField (srcP p).r) (fun x => invertedField ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r x.rep))
      (wpField ((srcP p).exteriorSeed p.K).r) := by
    refine ⟨measurable_snd.comp_aemeasurable hX.1, ?_⟩
    rw [← hf2, ← hX.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hX.1]; rfl
  have hI := N48_4Fin.ae_pair _ hrq hsnd
  filter_upwards [hR, hG''] with x k1 k3 u t a Y Z q V hRt σ
  have e0 : u.1 = (ry p x).inward t := a.path
  have hN : Nr ((ry p x).inward t) := e0 ▸ a.near
  have hRt' : Root p.K (p.r = p.a₀) ((ry p x).inward t) Y Z q V := e0 ▸ hRt
  obtain ⟨ω, w1, w2, w3⟩ := wall_pic (p := p) k3.2 k1 a.turn hN hRt' σ
  refine ⟨ω, w1, w2, fun v hv w hw h => ?_⟩
  show (xc (ry p x) t (u.1.W 0) w)⁻¹ = _
  rw [e0]; exact w3 v hv w hw h

end IGBlueprint.Lib.N72_8Fin.Dry
