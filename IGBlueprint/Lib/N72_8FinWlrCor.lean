import IGBlueprint.Lib.N72_4FinAes
import IGBlueprint.Lib.N72_8FinSlrFld

/-!
# Node 72.8: from the walls of the plane to the walls of the disk

The common core of `Slr.WallRide` and of the part `DiskRay` of `WallMeet`. `Wdt`: the walls of the disk are the images of the lines `wa`, `wc` of the plane by the inverse of ONE map
`z ↦ exp (Φ z)`, and `Frd` gives the field. `wall_data`: this holds at the first full turn of the ray (not random; the proof is that of `N72_4Fin.seen_one`). `one_of_plane`: a property
of the pair in the disk which does not see a turn and which follows from `Wdt` for almost every field of the plane holds almost surely for `one p w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Wlr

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

/-- **The walls of the pair `u` of the disk come from the lines of the field `f` of the plane.** The left wall is a piece of `wc`, the right wall a piece of `wa`. -/
def Wdt (p : ConeProfile) (f : PlaneField) (u : DiskPair) : Prop :=
  ∀ (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber), Root p.K (p.r = p.a₀) u.1 Y Z q V → ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ H ∧ InjOn Φ H ∧ Frd p (srcP p) f Φ (u.1.W 0) u.2 ∧
    ∀ σ : Side, ∃ ω : ℝ → ℝ, ContinuousOn ω (Ioo 0 1) ∧ StrictMonoOn ω (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ z : ℂ, 0 ≤ z.im ∧ (Z σ).run t = pt z ∧ Φ z = (σ.select (wc (srcP p) f) (wa (srcP p) f)).pos (ω t)

/-- **The walls at the first full turn**, for one field. -/
theorem wall_data (hp : Fit p) {f : PlaneField} {e : PlaneRay} (he : e.generated) (hR : Rfs p.K p.c (wa (srcP p) f) (wc (srcP p) f) e)
    (hx : inversionPair ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r f).rep
      (Classical.epsilon (inversionPair ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r f).rep)))
    {t : ℝ} (hX : e.X t = fullTurn) (hN : Nr (e.inward t)) {g : DiskField}
    (hg : reduceField ((srcP p).exteriorSeed p.K).r (restrictField punctured g) =
      e.rechart ((srcP p).exteriorSeed p.K) t (invertedField ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r f))) :
    Wdt p f (e.inward t, g) := by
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
  have hd : DifferentiableOn ℂ (fun z => (Ec (e.logInward j) w t ∘ sc) (tn z)) H :=
    h.hol.comp (f := tn) (by unfold tn; fun_prop) fun z hz => hHl z hz
  have hF : Frd p (srcP p) f (fun z => (Ec (e.logInward j) w t ∘ sc) (tn z)) ((e.inward t).W 0) g := by
    refine frd_of hp he hd (fun z hz => ?_) hx hg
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
  intro Y' Z' q'' V' hR'
  have hA := hN.gen
  obtain ⟨e1, e2⟩ := Run.root_uniq hR' (whole_of hA hN.lim rfl) hA h'
  subst e1 e2
  refine ⟨_, hd, fun z hz z' hz' e' => ?_, hF, fun σ => ?_⟩
  · exact mul_right_cancel₀ N72_3Fin.Cfg.ci_ne (h.inj _ (hHl z hz) _ (hHl z' hz').le e')
  · obtain ⟨ω, w1, w2, w3⟩ := wall_near h σ
    exact ⟨ω, w1, w2, fun u hu => (w3 u hu).2⟩

/-- **From the plane to the disk.** `Q` is a property of the pair in the disk which does not see a turn. -/
theorem one_of_plane (hS : StripLaw) (hp : Fit p) {Q : DiskPair → Prop}
    (hQ : ∀ (r r' : Radial) (g : DiskField) (θ d : ℝ), AllGen r.W → Tendsto r.tip atTop (𝓝 0) → r'.W = (fun t => θ + r.W t) → Q (r, g) → Q (r', rot (-θ) d g))
    (h : ∀ᵐ x ∂wpField (srcP p).r, ∀ u : DiskPair, Nr u.1 → Wdt p x.rep u → Q u) (w : ℝ) : ∀ᵐ u ∂one p w, Q u := by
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
  -- at the first full turn of the ray of the plane
  let A : PlanePair ((srcP p).exteriorSeed p.K) → Prop := (fun y : PlanePair ((srcP p).exteriorSeed p.K) => ∀ t, 0 ≤ t →
      y.1.X t = fullTurn → (∀ s, 0 ≤ s → s < t → y.1.X s ≠ fullTurn) → Nr (y.1.inward t) → ∀ g : DiskField,
      reduceField ((srcP p).exteriorSeed p.K).r (restrictField punctured g) = y.1.rechart ((srcP p).exteriorSeed p.K) t y.2 → Q (y.1.inward t, g))
  have key : ∀ᵐ x ∂wpField (srcP p).r, A (planeVersion ((srcP p).exteriorSeed p.K) (exteriorCoordinate (srcP p) p.K x), exteriorCoordinate (srcP p) p.K x) := by
    filter_upwards [hR, h, hG'', hI] with x k1 k2 k3 k4 t _ ht _ hN g hg
    exact k2 _ hN (wall_data hp k3.2 k1 k4 ht hN hg)
  have hpl := N27_3Fin.ae_map_std' (p := A) (N40_4Fin.stdAe_wp hr0) hX.1 (hX.2 ▸ N22_1Fin.stdAe_plane hq (hG.mono fun _ h => h.1)) key
  rw [hX.2] at hpl
  -- in the disk, for one start
  set q := (srcP p).exteriorSeed p.K with hqd
  have hc := N72_3Fin.low hp
  have hK := hK0 hp
  obtain ⟨w₀, hw⟩ := disk_of_plane (q := q) hq (by rw [h2, h1]; exact hp.2.2)
    (A := fun r m => ∀ g : DiskField, reduceField q.r (restrictField punctured g) = m → Nr r → Q (r, g))
    (hpl.mono fun x hx t h1 h2 h3 g hg hN => hx t h1 h2 h3 hN g hg)
  rw [h1, h2, h3] at hw
  -- the turn to the start `w`
  obtain ⟨d, hd⟩ := one_rot hK hc (-p.b) q.C p.C w₀ w
  have hN : ∀ᵐ u ∂one p w, Nr u.1 := one_ae_path hp (nearStep p.K p.c _ w hp.1.1 (N72_3Fin.crit_le hp) hp.2.2)
  unfold one at hN ⊢
  rw [hd] at hN ⊢
  have hm : AEMeasurable (fun x : DiskPair => (pth (w - w₀) x.1, rot (-(w - w₀)) d x.2)) (diskK p.K (-p.b) q.C (.reciprocal w₀ (w₀ - 2 * π) p.c)) := by
    exact (Measurable.prodMk (((N20_1R.measurable_Sh _).comp (measurable_turnA 1 _)).comp measurable_fst) ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)).aemeasurable
  set F := fun x : DiskPair => (pth (w - w₀) x.1, rot (-(w - w₀)) d x.2) with hF
  set μ₀ := diskK p.K (-p.b) q.C (.reciprocal w₀ (w₀ - 2 * π) p.c)
  set F' := fun x : DiskPair => (turnA 1 (-(w - w₀)) (N20_1R.Sh (-(2 * π)) x.1), rot (w - w₀) (-d) x.2) with hF'
  have hFF : ∀ x, F' (F x) = x := fun x => by
    refine Prod.ext ?_ (N36_2Fin.Rad.rot_rot _ _ _)
    show turnA 1 (-(w - w₀)) (N20_1R.Sh (-(2 * π)) (N20_1R.Sh (2 * π) (turnA 1 (w - w₀) x.1))) = x.1
    rw [N20_1R.Sh_Sh, turnA_turnA, add_neg_cancel]
    exact N40_2Rep.turnA_zero _
  have hm' : Measurable F' := by
    refine Measurable.prodMk (((measurable_turnA 1 _).comp (N20_1R.measurable_Sh _)).comp measurable_fst) ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
  have e : (μ₀.map F).map F' = μ₀ := by
    rw [AEMeasurable.map_map_of_aemeasurable hm'.aemeasurable hm]
    rw [show F' ∘ F = id from funext hFF, Measure.map_id]
  have hw' : ∀ᵐ y ∂(μ₀.map F).map F', Nr y.1 → Q y := by
    rw [e]; exact hw.mono fun y hy => hy y.2 rfl
  filter_upwards [ae_of_ae_map hm'.aemeasurable hw', hN] with y h6 h7
  have hW : y.1.W = fun t => (w - w₀) + (F' y).1.W t := funext fun t => by
    show _ = (w - w₀) + (y.1.W t + -(w - w₀)); ring
  have hW' : (F' y).1.W = fun t => -(w - w₀) + y.1.W t := funext fun t => add_comm _ _
  have hA : AllGen (F' y).1.W := by rw [hW']; exact N68_3Fin.allGen_turn h7.gen _
  have hl := (h7.turn h7.gen hA hW' : Nr (F' y).1)
  have h8 := hQ (F' y).1 y.1 (F' y).2 (w - w₀) d hA hl.lim hW (h6 hl)
  have e2 : rot (-(w - w₀)) d (F' y).2 = y.2 := by
    have := N36_2Fin.Rad.rot_rot (-(w - w₀)) (-d) y.2
    rwa [neg_neg, neg_neg] at this
  rw [e2] at h8
  exact h8

end IGBlueprint.Lib.N72_8Fin.Wlr
