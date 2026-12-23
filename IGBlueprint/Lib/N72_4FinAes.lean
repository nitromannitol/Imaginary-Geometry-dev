import IGBlueprint.Lib.N72_4FinRfs
import IGBlueprint.Lib.N72_4FinRun
import IGBlueprint.Lib.N72_4FinRtd
import IGBlueprint.Lib.N46_3FinEnd

/-!
# Node 72.4: `SeenStep` is proved

`frd_of`: the field of the disk in the logarithm. `seen_one`: the property for one field. `plSeen`: for the law of the plane ray and its field. `seenStep`: the
step, from the law of the strip path (`StripLaw`, the input of 72.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0 Root)
open IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N72_3Fin.Cfg (sc sc_back Yl)
open IGBlueprint.Lib.N55_1Fin (wa wc)
open IGBlueprint.Lib.N45_1Fin (drv)

/-- The driver of the inward path at the cut `s`. -/
theorem inward_drv_at (e : PlaneRay) (j : ℤ) (s : ℝ) : ∃ n : ℤ, (e.inward s).W = fun t => drv (fun s => -e.U s + j*fullTurn) s t + fullTurn * n := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, e.w s + e.U s = fullTurn * n := by
    have h : cis (e.U s) = cis (cis (e.U s)).arg := N45_1Fin.eq_cis_arg (N34_5FinDsk.norm_cis _)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((N45_1Fin.cis_eq _).trans (h.trans (N45_1Fin.cis_eq _).symm))
    refine ⟨n, ?_⟩
    have h5 : (e.U s : ℂ) = (cis (e.U s)).arg + n * (2 * π) := by
      have : Complex.I * (e.U s : ℂ) = Complex.I * ((cis (e.U s)).arg + n * (2 * π)) := by rw [hn]; ring
      exact mul_left_cancel₀ Complex.I_ne_zero this
    have h6 : e.U s = (cis (e.U s)).arg + n * (2 * π) := by exact_mod_cast h5
    show -(cis (e.U s)).arg + e.U s = 2 * π * n
    linarith
  refine ⟨n - j, funext fun t => ?_⟩
  show e.w s - (e.U (s + t) - e.U s) = -e.U (s + t) + j*fullTurn + fullTurn * ((n - j : ℤ) : ℝ)
  push_cast
  linarith

variable {p : ConeProfile}

/-- **The field of the disk in the logarithm.** -/
theorem frd_of (hp : Fit p) {e : PlaneRay} (he : e.generated) {f : PlaneField} {s : ℝ} {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) {θ : ℝ}
    (hΦ : ∀ z ∈ H, Complex.exp (Φ z) = (xc e s θ z)⁻¹)
    (hx : inversionPair ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r f).rep
      (Classical.epsilon (inversionPair ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r f).rep)))
    {g : DiskField} (hg : reduceField ((srcP p).exteriorSeed p.K).r (restrictField punctured g) =
      e.rechart ((srcP p).exteriorSeed p.K) s (invertedField ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r f))) :
    Frd p (srcP p) f Φ θ g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := src_facts hp
  have hK := hK0 hp
  set q := (srcP p).exteriorSeed p.K with hq
  have hr : 0 < q.r := N21_2.seed_r_pos (N46_3Fin.ext_good h4)
  have hrr : q.r = p.r := (N46_3Fin.ext_r h4).trans h5
  have hσ : q.σ = -chi (dual p.K) := by
    show chi q.q = _; rw [h1, chi_neg hK]; ring
  have hσp : (srcP p).σ = chi (dual p.K) := rfl
  have hqA : q.a - q.σ = p.r / fullTurn := by
    show 2 * q.σ + (q.r / fullTurn - q.σ) - q.σ = _; rw [hrr]; ring
  have hpA : chi (srcP p).q + (srcP p).A = p.r / fullTurn := by
    show chi (srcP p).q + ((srcP p).r / fullTurn - chi (srcP p).q) = _; rw [h5]; ring
  have hpb : (srcP p).b = -p.b := by
    show -(p.b / Real.sqrt p.K) * Real.sqrt p.K = -p.b
    have := (Real.sqrt_pos.2 hK).ne'
    field_simp
  have hst : chi (dual p.K) + p.circular.strength p.K = p.r / fullTurn := by
    have e3 : p.circular.strength p.K = -chi (dual p.K) + (2 + p.c) / (2 * Real.sqrt p.K) := by
      unfold CircleWord.strength; rw [circular_total, chi_neg hK]; ring
    have hl : lam p.K = π / Real.sqrt p.K := rfl
    have hs := (Real.sqrt_pos.2 hK).ne'
    rw [e3, ← h5, show (srcP p).r = (p.c + 2) * lam p.K from N55_1Fin.par_r hp.1.1, hl]
    unfold fullTurn; field_simp; ring
  intro V hV hi hc
  obtain ⟨α, a1, a2⟩ := field_read (q := q) (θ := θ) he hV hi hr hx hg hc (hd.mono hV) fun z hz => hΦ z (hV hz)
  refine ⟨α, a1, fun σ => ?_⟩
  obtain ⟨c, hc'⟩ := a2 (chi (dual p.K) * (σ.θ + π) - chi (dual p.K) * (π/2 + θ) - p.circular.strength p.K * θ)
  refine ⟨c, ?_⟩
  refine Eq.trans (N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) fun z _ => ?_) (hc'.trans (congrArg (fun F => shift F c) (N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) fun z _ => ?_)))
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, Complex.mul_re, Complex.mul_im]
    rw [hqA, h3, ← hst]; ring
  · rw [hqA, h3, hσ, hpA, hpb]; rfl

/-- **The property for one field.** -/
theorem seen_one (hp : Fit p) {T : GatePair → Set HField} {f : PlaneField} {e : PlaneRay} (he : e.generated)
    (hR : Rfs p.K p.c (wa (srcP p) f) (wc (srcP p) f) e) (hC : Ctp (srcP p) T f (wa (srcP p) f) (wc (srcP p) f) (gap p))
    (hx : inversionPair ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r f).rep
      (Classical.epsilon (inversionPair ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r f).rep)))
    {t : ℝ} (hX : e.X t = fullTurn) (hN : Nr (e.inward t)) {g : DiskField}
    (hg : reduceField ((srcP p).exteriorSeed p.K).r (restrictField punctured g) =
      e.rechart ((srcP p).exteriorSeed p.K) t (invertedField ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r f))) :
    SeenW p T (e.inward t, g) := by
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
  have hF : Frd p (srcP p) f (fun z => (Ec (e.logInward j) w t ∘ sc) (tn z)) ((e.inward t).W 0) g := by
    refine frd_of hp he ?_ (fun z hz => ?_) hx hg
    · refine (h.hol.comp (f := tn) (by unfold tn; fun_prop) fun z hz => ?_)
      show (tn z).re < 0
      rw [tn_re]; exact neg_neg_of_pos (mul_pos N72_3Fin.Cfg.ft_pos hz)
    · have hz0 : z ∈ Hc := show 0 ≤ z.im from le_of_lt hz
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
  intro Y' Z' q'' V' hR' σ i hi hgp u hu x hxi hux
  have hA := hN.gen
  obtain ⟨e1, e2⟩ := Run.root_uniq hR' (whole_of hA hN.lim rfl) hA h'
  subst e1 e2
  obtain ⟨h1, h2⟩ := det_seen h hC hF σ i hi hgp hu hxi hux
  refine ⟨h1.trans_le ?_, h2⟩
  show 2 * lam (dual p.K) - π * chi (dual p.K) ≤ _
  rw [lam_dual' (hK0 hp)]; linarith

/-- **The contacts at the first full turn of the plane ray are seen.** -/
theorem plSeen (hS : StripLaw) : PlSeen := by
  intro p hp T hT
  obtain ⟨-, -, -, h4, h5⟩ := src_facts hp
  have hin := inw_of hS h4
  have hq := N46_3Fin.ext_good h4
  have hR := rf_ae hS (μ := p.b / Real.sqrt p.K) hp.1.1 (N72_3Fin.crit_le hp) hp.2.2 h4
  have hC := ctp_ae hp T hT
  obtain ⟨-, -, -, -, -, -, -, hX, -, -⟩ := hin
  have hpr := N42_4Fin.prob_wp h4
  have hr0 : 0 < (srcP p).r := N21_2.seed_r_pos h4.2.2.1
  have hrq : 0 < ((srcP p).exteriorSeed p.K).r := N21_2.seed_r_pos hq
  have hE := N24_1Fin.isEntrance_entrance hq hq.1
  obtain ⟨hcpl, -, -, -⟩ := hE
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
  let A : PlanePair ((srcP p).exteriorSeed p.K) → Prop := (fun y : PlanePair ((srcP p).exteriorSeed p.K) => ∀ t, 0 ≤ t →
      y.1.X t = fullTurn → (∀ s, 0 ≤ s → s < t → y.1.X s ≠ fullTurn) → Nr (y.1.inward t) → ∀ g : DiskField,
      reduceField ((srcP p).exteriorSeed p.K).r (restrictField punctured g) = y.1.rechart ((srcP p).exteriorSeed p.K) t y.2 → SeenW p T (y.1.inward t, g))
  have key : ∀ᵐ x ∂wpField (srcP p).r, A (planeVersion ((srcP p).exteriorSeed p.K) (exteriorCoordinate (srcP p) p.K x), exteriorCoordinate (srcP p) p.K x) := by
    filter_upwards [hR, hC, hG'', hI] with x k1 k2 k3 k4 t _ ht _ hN g hg
    exact seen_one hp k3.2 k1 k2 k4 ht hN hg
  have h3 := N27_3Fin.ae_map_std' (p := A) (N40_4Fin.stdAe_wp hr0) hX.1 (hX.2 ▸ N22_1Fin.stdAe_plane hq (hG.mono fun _ h => h.1)) key
  rw [hX.2] at h3
  exact h3

/-- **A visited wall has a small gap.** -/
theorem gapUp (hS : StripLaw) : ∀ p, Fit p → ∀ w, ∀ᵐ u ∂one p w, ∀ d, Fut p u d → ∀ s j, 1 ≤ j → 0 < gap p s j →
    (d.trueVisits s j).Nonempty → gap p s j < 2 * lam p.K := by
  intro p hp w
  filter_upwards [seenC_of (plSeen hS) p hp w (fun _ => univ) fun _ _ => Eventually.of_forall fun _ => trivial] with u h1 d hd s j hj hg ⟨t, ht0, x, hx, hxt⟩
  exact (h1 _ _ _ _ (root_u hd) s j hj hg t ht0 x hx hxt.symm).1

/-- **`SeenStep` from the law of the strip path.** -/
theorem seenStep (hS : StripLaw) : SeenStep := seenStep_of (seenC_of (plSeen hS))

end IGBlueprint.Lib.N72_4Fin
