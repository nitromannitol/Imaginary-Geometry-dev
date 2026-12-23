import IGBlueprint.Lib.N72_0FinLtc
import IGBlueprint.Lib.N72_0FinJrl

/-!
# Node 72.0: the lines of the field at a late time

`past_on`: a chart which is a function of the path up to the time `T` brings the line of minus the later field to the line of the image field. `turn_on`: the turn by
the driver at `T`. `chart_on`: the inverse chart at `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Ltc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N21_1Pair (RadialCode)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_0Fin.Vis
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N72_0Fin.Loj (nrm meas_nrm)
open IGBlueprint.Lib.N72_0Fin.Cov (Twist cor)
open IGBlueprint.Lib.N24_3Fin (Ch fldI meanI)
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)

theorem meas_neg : Measurable fun T : DiskField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg

variable {K C : ℝ} {p : Seed} {a : CircleWord} {T : ℝ≥0}

/-- The later pair. -/
abbrev Lt (K : ℝ) (p : Seed) (a : CircleWord) (T : ℝ≥0) (x : DiskPair) : DiskPair := Rm (a.strength K) (chi K) p.b T x

theorem harm_data (a : CircleWord) (K C : ℝ) : properData dWin fun w => -a.harmonic K C w := by
  have h0 := N26_4Fin.disk_data
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, by rw [pD]; exact (N21_1.harmonic_harmonic a K C).neg⟩

theorem rg_ae (hp : p.sector K) (ha : a.legal) : ∀ᵐ x ∂diskK K p.b C a, x.1 ∈ N21_3.Cset ∧ x.1.life = ⊤ ∧ AllGen x.1.W := by
  have hK : 0 < K := by linarith [hp.1]
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have hL := N35_2Fin.diskK_spec K p.b C hK
  have h1 := ae_pair (hL.2 a ha.1).1.1 (ae_rg (μ := p.b / √K) hK hε hcl)
  have h2 := ae_pair (hL.2 a ha.1).1.1 (all_gen (μ := p.b / √K) hK ha)
  filter_upwards [h1, h2] with x x1 x2 using ⟨x1.gp.cset, x1.gp.life, x2⟩

/-- **A chart which is a function of the past.** -/
theorem past_on (hp : p.sector K) (ha : a.legal) {D : RadialCode → Dat} (hm : ∀ z, (D z).m = fun w => -(wd a T z).harmonic K C w)
    (hG : ∀ᵐ x ∂diskK K p.b C a, (D (cod T x.1)).Good dWin) {θ : ℝ} {B₁ O₁ B₂ O₂ : Window} {G : DiskPair → Fld O₂} (hGm : Measurable G)
    (hr : ∀ᵐ x ∂diskK K p.b C a, O₂ ≤ (D (cod T x.1)).V → G x = restrictField O₂ ((D (cod T x.1)).image p (-(Lt K p a T x).2)))
    (h1 : Ob (.proper dWin 0) 0 B₁ O₁) (hB : closure (points B₁) ⊆ Metric.ball 0 1) {c₁ : Fld O₁ → RayPath} {c₂ : Fld O₂ → RayPath}
    (hc₁ : Reads p θ B₁ O₁ c₁) (hl₁ : ∀ φ, Ln p B₁ (rayDecode (c₁ φ))) (hc₂ : Reads p θ B₂ O₂ c₂) (hl₂ : ∀ φ, Ln p B₂ (rayDecode (c₂ φ)))
    (hE : ∀ v : ℂ, v.re < 0 → Measurable fun z => (D z).E v) :
    ∀ᵐ x ∂diskK K p.b C a, Ob (.proper (D (cod T x.1)).V ((D (cod T x.1)).mean p)) 0 B₂ O₂ →
      On (D (cod T x.1)).E (rayDecode (c₁ (restrictField O₁ (-(Lt K p a T x).2)))).tipLog (rayDecode (c₂ (G x))).tipLog
        ((rayDecode (c₁ (restrictField O₁ (-(Lt K p a T x).2)))).exitTime B₁) ((rayDecode (c₂ (G x))).exitTime B₂) := by
  have hK : 0 < K := by linarith [hp.1]
  have hg := hp.2.2.1
  have hq : flowing p.q := ⟨hg.1, N40_2Rep.sector_q_lt hp⟩
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have hL := N35_2Fin.diskK_spec K p.b C hK
  obtain ⟨K₀, hK₀, hKe⟩ := exists_fibre hL.1
  set P := diskK K p.b C a with hP
  have hpr : IsProbabilityMeasure P := hL.1.2 a ha.1
  have hR : ∀ᵐ x ∂P, Rg K (p.b / √K) a ε a x.1 := ae_pair (hL.2 a ha.1).1.1 (ae_rg (μ := p.b / √K) hK hε hcl)
  have hGv := (givenL_disk hL ha.1 hKe (hR.mono fun _ h => h.gp) T).given
  -- the law of minus the later field
  have g1 : Given P (fun x => cod T x.1) (fun x => -(Lt K p a T x).2) fun z => gffLaw dWin (D z).m := by
    have k1 := N29_2.given_comp_output hGv (meas_neg.comp measurable_snd)
    refine N20_0.given_kernel_congr k1 ?_
    have hord : ∀ᵐ z ∂P.map fun x => cod T x.1, (wd a T z).ordered := by
      have hs := N24_2Fin.stdAe_pair (hR.mono fun _ h => h.gp.cset)
      refine ae_map_of_ae' (P := P) (f := fun x : DiskPair => cod T x.1) (p := fun z => (wd a T z).ordered) ((measurable_cod T).comp measurable_fst) hs (stdAe_std _) ?_
      filter_upwards [hR] with x hx
      show (wd a T (cod T x.1)).ordered
      rw [wd_cod hx.gp.cset hx.gp.life]; exact hx.gp.atCut_ordered T
    filter_upwards [hord] with z hz
    show (K₀ (wd a T z)).map _ = _
    rw [hKe _ hz, hm z, ← Measure.map_map meas_neg measurable_snd, (hL.2 _ hz).1.2]
    exact N34_5FinDsk.neg_law (harm_data a K C).1.2 (by rw [pD]; exact fun w hw => (N21_1.harmonic_harmonic _ K C w hw).1.continuousAt.continuousWithinAt)
  -- go over to the codes
  have hJp : IsProbabilityMeasure (P.map pc) := (Measure.isProbabilityMeasure_map_iff measurable_pc.aemeasurable).2 hpr
  have hback : ∀ᵐ x ∂P, pd (pc x) = x := hR.mono fun x hx => pd_pc hx.gp.cset
  have hneΩ : Nonempty (RadialCode × DiskField) := ⟨pc (⟨0, 0, 0⟩, 0)⟩
  have hZ : Measurable fun y : RadialCode × DiskField => cod T (pd y).1 := ((measurable_cod T).comp measurable_fst).comp measurable_pd
  have hΦ : Measurable fun y : RadialCode × DiskField => -(Lt K p a T (pd y)).2 := (meas_neg.comp (measurable_snd.comp (measurable_Rm _ _ _ _))).comp measurable_pd
  have g2 : Given (P.map pc) (fun y => cod T (pd y).1) (fun y => -(Lt K p a T (pd y)).2) fun z => gffLaw dWin (D z).m := by
    refine N21_1Pair.given_map_of_comp_ae measurable_pc hZ.aemeasurable hΦ.aemeasurable ?_
    refine N37_3K0.given_congrK0 (hback.mono fun x hx => ?_) (hback.mono fun x hx => ?_) g1
    · show cod T (pd (pc x)).1 = _; rw [hx]
    · show -(Lt K p a T (pd (pc x))).2 = _; rw [hx]
  have tr : ∀ {A : DiskPair → Prop}, (∀ᵐ x ∂P, A x) → ∀ᵐ y ∂P.map pc, A (pd y) := fun {A} h => by
    refine ae_map_of_ae' (p := fun y => A (pd y)) measurable_pc (stdAe_pair (hR.mono fun _ h => h.gp.cset)) (stdAe_std _) ?_
    filter_upwards [h, hback] with x x1 x2; rw [x2]; exact x1
  have hD : ∀ᵐ z ∂(P.map pc).map fun y => cod T (pd y).1, (D z).Good dWin :=
    ae_map_of_ae' (p := fun z => (D z).Good dWin) hZ (stdAe_std _) (stdAe_std _) (tr (A := fun x => (D (cod T x.1)).Good dWin) hG)
  have key := rand_on (P := P.map pc) hg hq (θ := θ) (U := dWin) (B₁ := B₁) (O₁ := O₁) (B₂ := B₂) (O₂ := O₂) (by rw [pD]; exact subset_rfl) hZ hΦ
    (hGm.comp measurable_pd) (D := D) g2 hD
    (tr (A := fun x => O₂ ≤ (D (cod T x.1)).V → G x = restrictField O₂ ((D (cod T x.1)).image p (-(Lt K p a T x).2))) hr) h1 hB hc₁ hl₁ hc₂ hl₂
    fun v hv => ((hE v hv).comp hZ).aemeasurable
  filter_upwards [ae_of_ae_map measurable_pc.aemeasurable key, hback] with x x1 x2
  simp only [Function.comp_apply, x2] at x1
  exact x1

/-- **The turn by the driver at the time `T`.** -/
theorem turn_on (hp : p.sector K) (ha : a.legal) (ht : a.total = (p.exteriorSeed K).ρ) {θ : ℝ} {V O : Window} (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O)
    (hV : closure (points V) ⊆ Metric.ball 0 1) {c : Fld O → RayPath} (hc : Reads p θ V O c) (hl : ∀ φ, Ln p V (rayDecode (c φ))) :
    ∀ᵐ x ∂diskK K p.b C a, On (trn (-(x.1.W T))) (rayDecode (c (restrictField O (-(Lt K p a T x).2)))).tipLog
      (rayDecode (c (restrictField O (-(nrm K a.total ((Lt K p a T x).2, x.1.W T)))))).tipLog
      ((rayDecode (c (restrictField O (-(Lt K p a T x).2)))).exitTime V) ((rayDecode (c (restrictField O (-(nrm K a.total ((Lt K p a T x).2, x.1.W T)))))).exitTime V) := by
  have hK : 0 < K := by linarith [hp.1]
  have hR := (rg_ae (C := C) hp ha)
  let D : RadialCode → Dat := fun z => tdat (-(wd a T z).w) fun w => -(wd a T z).harmonic K C w
  have hwm : Measurable fun z : RadialCode => (wd a T z).w := RMk.measurable_cw.comp (measurable_wd a T)
  have hWT : Measurable fun x : DiskPair => x.1.W T := (LbFin.measurable_W_apply _).comp measurable_fst
  have key := past_on (C := C) (T := T) hp ha (D := D) (fun _ => rfl) (ae_of_all _ fun x => tdat_good _ (harm_data _ _ _)) (G := fun x => restrictField O (-(nrm K a.total ((Lt K p a T x).2, x.1.W T))))
    ((N25_2.measurable_restrictField (hO 0).le).comp (meas_neg.comp ((meas_nrm K a.total).comp ((measurable_snd.comp (measurable_Rm _ _ _ _)).prodMk hWT)))) ?_
    (hO 0) hV hc hl hc hl fun v _ => ?_
  · filter_upwards [key, hR] with x x1 x2
    have e : (wd a T (cod T x.1)).w = x.1.W T := by rw [wd_cod x2.1 x2.2.1]; rfl
    have x3 := x1 (hO _)
    change On (trn (-(wd a T (cod T x.1)).w)) _ _ _ _ at x3
    rwa [e] at x3
  · filter_upwards [hR] with x x2 _
    have e : (wd a T (cod T x.1)).w = x.1.W T := by rw [wd_cod x2.1 x2.2.1]; rfl
    show _ = restrictField O (fldI dWin (fun z => cis (-(-(wd a T (cod T x.1)).w)) * z)
      (cor p (tdat (-(wd a T (cod T x.1)).w) 0).a (tdat (-(wd a T (cod T x.1)).w) 0).ℓ (tdat (-(wd a T (cod T x.1)).w) 0).g) 1 (-(Lt K p a T x).2))
    rw [e]
    set w := x.1.W T
    congr 1
    have hD := tdat_good (-w) (harm_data a K C)
    have h1 : (1 + a.total / 2) / √K * w = w * p.r / fullTurn := by
      have := turn_const hp w 0 0
      rw [one_total] at this
      rw [ht, ← this]; ring
    unfold fldI
    rw [show (fun z => -1 * cor p (tdat (-w) 0).a (tdat (-w) 0).ℓ (tdat (-w) 0).g z) = fun _ => -(w * p.r / fullTurn) by funext z; rw [tcor]; ring]
    have hg0 : Ch (points dWin) (points dWin) (fun z => cis (-w) * z) (fun z => cis (-(-w)) * z) (fun _ => -(-w)) := hD.ch
    have h5 := N34_5FinDsk.pull_neg (U := dWin) (V := dWin) (b := fun _ => -(w * p.r / fullTurn)) hg0.gd hg0.gbij.injOn hg0.gbij.mapsTo continuousOn_const (Lt K p a T x).2
    rw [h5]
    simp only [neg_neg]
    unfold Loj.nrm rot
    rw [show (x.1.W T) * ((1 + a.total / 2) / √K) = w * p.r / fullTurn by rw [← h1]; ring]
  · show Measurable fun z : RadialCode => v + ((-(wd a T z).w : ℝ) : ℂ) * Complex.I
    exact measurable_const.add ((Complex.continuous_ofReal.measurable.comp hwm.neg).mul_const _)

/-- **The inverse chart at the time `T`.** -/
theorem chart_on (hp : p.sector K) (ha : a.legal) (ht : a.total = (p.exteriorSeed K).ρ) {θ : ℝ} {V O B₂ O₂ : Window} (hO : Ob (.proper dWin 0) 0 V O)
    (hV : closure (points V) ⊆ Metric.ball 0 1) (hO₂ : O₂ ≤ dWin) (h2 : ∀ (U : Window) (m : ℂ → ℝ), insideCompactly O₂ U → Ob (.proper U m) 0 B₂ O₂)
    {c : Fld O → RayPath} (hc : Reads p θ V O c) (hl : ∀ φ, Ln p V (rayDecode (c φ)))
    {c₂ : Fld O₂ → RayPath} (hc₂ : Reads p θ B₂ O₂ c₂) (hl₂ : ∀ φ, Ln p B₂ (rayDecode (c₂ φ))) :
    ∀ᵐ x ∂diskK K p.b C a, insideCompactly O₂ (Us x.1.W T) → On (dat (Us x.1.W T) T (Fs x.1.W T) 0).E (rayDecode (c (restrictField O (-(Lt K p a T x).2)))).tipLog
      (rayDecode (c₂ (restrictField O₂ (-x.2)))).tipLog
      ((rayDecode (c (restrictField O (-(Lt K p a T x).2)))).exitTime V) ((rayDecode (c₂ (restrictField O₂ (-x.2)))).exitTime B₂) := by
  have hR := (rg_ae (C := C) hp ha)
  let Dt : RadialCode → Dat := fun z => dat (Us (N21_1Pair.decodeRadial z).W T) T (Fs (N21_1Pair.decodeRadial z).W T) fun w => -(wd a T z).harmonic K C w
  have hDx : ∀ {x : DiskPair}, x.1 ∈ N21_3.Cset → x.1.life = ⊤ → Dt (cod T x.1) = dat (Us x.1.W T) T (Fs x.1.W T) fun w => -(wd a T (cod T x.1)).harmonic K C w := fun {x} h1 h2 => by
    have e : N21_1Pair.decodeRadial (cod T x.1) = stp T x.1 := decode_cod h1 h2 T
    have e1 : ∀ t ≤ T, cis ((stp T x.1).W t) = cis (x.1.W t) := fun t ht => by rw [stp_W ht]
    obtain ⟨g1, -, g3, -⟩ := N20_0.radial_geometry_prefix_of_cis e1 T le_rfl
    show dat (Us (N21_1Pair.decodeRadial (cod T x.1)).W T) T (Fs (N21_1Pair.decodeRadial (cod T x.1)).W T) _ = _
    rw [e, show Us (stp T x.1).W T = Us x.1.W T by unfold Us; rw [g1], show Fs (stp T x.1).W T = Fs x.1.W T by unfold Fs; rw [g3]]
  have key := past_on (C := C) (T := T) hp ha (D := Dt) (fun _ => rfl) ?_ (G := fun x => restrictField O₂ (-x.2))
    ((N25_2.measurable_restrictField hO₂).comp (meas_neg.comp measurable_snd)) ?_ hO hV hc hl hc₂ hl₂ fun v hv => ?_
  · filter_upwards [key, hR] with x x1 x2 x3
    rw [hDx x2.1 x2.2.1] at x1
    exact x1 (h2 _ _ x3)
  · filter_upwards [hR] with x x2
    rw [hDx x2.1 x2.2.1]
    exact dat_good (norm_inv x2.2.2) (harm_data _ _ _)
  · filter_upwards [hR] with x x2 x3
    rw [hDx x2.1 x2.2.1] at x3 ⊢
    have hU : Us x.1.W T ≤ dWin := fun z hz => by
      have h1 : z ∈ points (Us x.1.W T) := hz
      rw [pts_Us x2.2.2] at h1
      show z ∈ points dWin
      rw [pD]; exact dom_sub x2.2.2 h1
    have h3 := dom_image (p := p) (m := fun w => -(wd a T (cod T x.1)).harmonic K C w) (norm_inv (T := T) x2.2.2) hU x.2
    rw [Lt, Rm_eq _ _ _ _ x2.1, rech_eq hp rfl ht, h3]
    exact (N21_2Fin.restrict_restrict x3 hU (-x.2)).symm
  · have hvD : Complex.exp v ∈ D := by
      show _ ∈ ball (0:ℂ) 1
      rw [mem_ball_zero_iff, Complex.norm_exp]; exact (Real.exp_lt_exp.2 hv).trans_eq Real.exp_zero
    have h1 := N21_2Fin.measurable_logFam N21_2Fin.measurable_quotFam hvD fun ω => N21_2Fin.quotLog_eq ω hvD
    have h3 := h1.comp (f := fun z : RadialCode => (T, N21_1Pair.decodeRadial z)) (measurable_const.prodMk N21_1Pair.measurable_decodeRadial)
    refine measurable_const.add ?_
    have e : (fun z : RadialCode => (Dt z).ℓ (Complex.exp v)) = (fun ω : ℝ≥0 × Radial => logRatio D ((radC ω.2).inv ω.1) (-(ω.1 : ℝ)) (Complex.exp v)) ∘
        fun z : RadialCode => (T, N21_1Pair.decodeRadial z) := funext fun z => by
      show logRatio D _ _ _ = logRatio D ((radC (N21_1Pair.decodeRadial z)).inv T) _ _
      rw [radC_of_mem (decode_cset z)]; rfl
    rw [e]; exact h3

end IGBlueprint.Lib.N72_0Fin.Ltc
