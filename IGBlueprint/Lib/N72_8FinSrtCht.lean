import IGBlueprint.Lib.N72_8FinSrtPst
import IGBlueprint.Lib.N72_0FinJro

/-!
# Node 72.8, `StartStep`: the lines of the field at the full fusion

`chart_fuse`, `turn_fuse`: the lemmas `chart_on` and `turn_on` of 72.0 at the time of the full fusion (ADAPTED COPIES, there the time is fixed). `win_same`: the lines of
one field read in two windows are the same near the source.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Srt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N21_1Pair (RadialCode decodeRadial measurable_decodeRadial)
open IGBlueprint.Lib.N72_0Fin.Vis
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N72_0Fin.Ltc
open IGBlueprint.Lib.N72_0Fin.Loj (nrm meas_nrm)
open IGBlueprint.Lib.N72_0Fin.Cov (Twist cor)
open IGBlueprint.Lib.N24_3Fin (Ch fldI meanI)
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)

variable {K C : ℝ} {p : Seed} {a : CircleWord}

/-- The mean of the field in the domain at the full fusion. -/
def mn (K : ℝ) (C : ℝ) (a : CircleWord) (z : ℝ≥0 × RadialCode) : ℂ → ℝ := (CircleWord.one (wat z) (wat z) a.total).harmonic K (a.fusedConstant K C)

/-- Minus the field in the domain at the full fusion is a free field, given the past. -/
theorem fld_given (hp : p.sector K) (ha : a.legal) (hρ : -2 < a.total) (hρ' : a.total < avoid K) :
    Given (diskK K p.b C a) (rcd a) (fun x => -fld K p a x) fun z => gffLaw dWin fun w => -mn K C a z w := by
  have hK : 0 < K := by linarith [hp.1]
  obtain ⟨F, -, hG⟩ := exists_fus (C := C) hp ha hρ hρ'
  refine N20_0.given_kernel_congr (N29_2.given_comp_output hG (T := fun y : DiskPair => -y.2) (meas_neg.comp measurable_snd)) (ae_of_all _ fun z => ?_)
  show (diskK K p.b _ (.one (wat z) (wat z) a.total)).map _ = _
  have h1 := ((N35_2Fin.diskK_spec K p.b (a.fusedConstant K C) hK).2 _ (one_ord hρ (wat z)).1).1.2
  have h2 : (diskK K p.b (a.fusedConstant K C) (.one (wat z) (wat z) a.total)).map (fun y : DiskPair => -y.2) =
      ((diskK K p.b (a.fusedConstant K C) (.one (wat z) (wat z) a.total)).map Prod.snd).map fun T => -T := (Measure.map_map meas_neg measurable_snd).symm
  rw [h2, h1]
  exact N34_5FinDsk.neg_law (harm_data a K C).1.2 (by rw [pD]; exact fun w hw => (N21_1.harmonic_harmonic _ K _ w hw).1.continuousAt.continuousWithinAt)

theorem std_of (hp : p.sector K) (ha : a.legal) : StdAe (diskK K p.b C a) := stdAe_pair ((rg_ae hp ha).mono fun _ h => h.1)

theorem prob_of (hp : p.sector K) (ha : a.legal) : IsProbabilityMeasure (diskK K p.b C a) :=
  (N35_2Fin.diskK_spec K p.b C (by linarith [hp.1])).1.2 a ha.1

/-- **The inverse chart at the full fusion.** -/
theorem chart_fuse (hp : p.sector K) (ha : a.legal) (ht : a.total = (p.exteriorSeed K).ρ) (hρ : -2 < a.total) (hρ' : a.total < avoid K) {θ : ℝ} {V O B₂ O₂ : Window}
    (hO : Ob (.proper dWin 0) 0 V O) (hV : closure (points V) ⊆ Metric.ball 0 1) (hO₂ : O₂ ≤ dWin)
    (h2 : ∀ (U : Window) (m : ℂ → ℝ), insideCompactly O₂ U → Ob (.proper U m) 0 B₂ O₂)
    {c : Fld O → RayPath} (hc : Reads p θ V O c) (hl : ∀ φ, Ln p V (rayDecode (c φ)))
    {c₂ : Fld O₂ → RayPath} (hc₂ : Reads p θ B₂ O₂ c₂) (hl₂ : ∀ φ, Ln p B₂ (rayDecode (c₂ φ))) :
    ∀ᵐ x ∂diskK K p.b C a, insideCompactly O₂ (Us x.1.W (x.1.fuseTime a)) →
      On (dat (Us x.1.W (x.1.fuseTime a)) (x.1.fuseTime a) (Fs x.1.W (x.1.fuseTime a)) 0).E (rayDecode (c (restrictField O (-fld K p a x)))).tipLog
        (rayDecode (c₂ (restrictField O₂ (-x.2)))).tipLog
        ((rayDecode (c (restrictField O (-fld K p a x)))).exitTime V) ((rayDecode (c₂ (restrictField O₂ (-x.2)))).exitTime B₂) := by
  have hR := (rg_ae (C := C) hp ha)
  have hP := prob_of (C := C) hp ha
  have hg := hp.2.2.1
  have hq : flowing p.q := ⟨hg.1, N40_2Rep.sector_q_lt hp⟩
  have : Nonempty (ℝ≥0 × RadialCode) := ⟨rcd a (⟨0, 0, 0⟩, 0)⟩
  let Dt : ℝ≥0 × RadialCode → Dat := fun z => dat (Us (decodeRadial z.2).W z.1) z.1 (Fs (decodeRadial z.2).W z.1) fun w => -mn K C a z w
  have hDx : ∀ {x : DiskPair}, x.1 ∈ N21_3.Cset → x.1.life = ⊤ → Dt (rcd a x) =
      dat (Us x.1.W (x.1.fuseTime a)) (x.1.fuseTime a) (Fs x.1.W (x.1.fuseTime a)) fun w => -mn K C a (rcd a x) w := fun {x} h1 h2 => by
    set T := x.1.fuseTime a with hT
    have e : decodeRadial (cod T x.1) = stp T x.1 := decode_cod h1 h2 T
    have e1 : ∀ t ≤ T, cis ((stp T x.1).W t) = cis (x.1.W t) := fun t ht => by rw [stp_W ht]
    obtain ⟨g1, -, g3, -⟩ := N20_0.radial_geometry_prefix_of_cis e1 T le_rfl
    show dat (Us (decodeRadial (cod T x.1)).W T) T (Fs (decodeRadial (cod T x.1)).W T) _ = _
    rw [e, show Us (stp T x.1).W T = Us x.1.W T by unfold Us; rw [g1], show Fs (stp T x.1).W T = Fs x.1.W T by unfold Fs; rw [g3]]
  have hmn : ∀ z, properData dWin fun w => -mn K C a z w := fun z => harm_data _ _ _
  have key := rand_std (P := diskK K p.b C a) (std_of hp ha) hg hq (Z := rcd a) (Φ := fun x => -fld K p a x) (G := fun x => restrictField O₂ (-x.2))
    ((N25_2.measurable_restrictField hO₂).comp (meas_neg.comp measurable_snd)).aemeasurable (D := Dt) (fld_given hp ha hρ hρ') ?_ ?_ hO hV hc hl hc₂ hl₂ fun v hv => ?_
  · filter_upwards [key, hR] with x x1 x2 x3
    rw [hDx x2.1 x2.2.1] at x1
    exact x1 (h2 _ _ x3)
  · filter_upwards [hR] with x x2
    rw [hDx x2.1 x2.2.1]
    exact dat_good (norm_inv x2.2.2) (hmn _)
  · filter_upwards [hR] with x x2 x3
    rw [hDx x2.1 x2.2.1] at x3 ⊢
    set T := x.1.fuseTime a with hT
    have hU : Us x.1.W T ≤ dWin := fun z hz => by
      have h1 : z ∈ points (Us x.1.W T) := hz
      rw [pts_Us x2.2.2] at h1
      show z ∈ points dWin
      rw [pD]; exact dom_sub x2.2.2 h1
    have h3 := dom_image (p := p) (m := fun w => -mn K C a (rcd a x) w) (norm_inv (T := T) x2.2.2) hU x.2
    have h4 : fld K p a x = pullAdd dWin (localCoord (Fs x.1.W T)) (tm p (Fs x.1.W T) T) x.2 := rech_eq hp rfl ht x.2
    rw [h4, h3]
    exact (N21_2Fin.restrict_restrict x3 hU (-x.2)).symm
  · have hvD : Complex.exp v ∈ D := by
      show _ ∈ ball (0:ℂ) 1
      rw [mem_ball_zero_iff, Complex.norm_exp]; exact (Real.exp_lt_exp.2 hv).trans_eq Real.exp_zero
    have h1 := N21_2Fin.measurable_logFam N21_2Fin.measurable_quotFam hvD fun ω => N21_2Fin.quotLog_eq ω hvD
    have h3 := h1.comp (f := fun z : ℝ≥0 × RadialCode => (z.1, decodeRadial z.2)) (measurable_fst.prodMk (measurable_decodeRadial.comp measurable_snd))
    refine measurable_const.add ?_
    have e : (fun z : ℝ≥0 × RadialCode => (Dt z).ℓ (Complex.exp v)) = (fun ω : ℝ≥0 × Radial => logRatio D ((radC ω.2).inv ω.1) (-(ω.1 : ℝ)) (Complex.exp v)) ∘
        fun z : ℝ≥0 × RadialCode => (z.1, decodeRadial z.2) := funext fun z => by
      show logRatio D _ _ _ = logRatio D ((radC (decodeRadial z.2)).inv z.1) _ _
      rw [radC_of_mem (decode_cset z.2)]; rfl
    rw [e]; exact h3

/-- **The turn by the driver at the full fusion.** -/
theorem turn_fuse (hp : p.sector K) (ha : a.legal) (ht : a.total = (p.exteriorSeed K).ρ) (hρ : -2 < a.total) (hρ' : a.total < avoid K) {θ : ℝ} {V O : Window}
    (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O)
    (hV : closure (points V) ⊆ Metric.ball 0 1) {c : Fld O → RayPath} (hc : Reads p θ V O c) (hl : ∀ φ, Ln p V (rayDecode (c φ))) :
    ∀ᵐ x ∂diskK K p.b C a, On (trn (-(x.1.W (x.1.fuseTime a)))) (rayDecode (c (restrictField O (-fld K p a x)))).tipLog
      (rayDecode (c (restrictField O (-(nrm K a.total (fld K p a x, x.1.W (x.1.fuseTime a))))))).tipLog
      ((rayDecode (c (restrictField O (-fld K p a x)))).exitTime V)
      ((rayDecode (c (restrictField O (-(nrm K a.total (fld K p a x, x.1.W (x.1.fuseTime a))))))).exitTime V) := by
  have hK : 0 < K := by linarith [hp.1]
  have hR := (rg_ae (C := C) hp ha)
  have hP := prob_of (C := C) hp ha
  have hg := hp.2.2.1
  have hq : flowing p.q := ⟨hg.1, N40_2Rep.sector_q_lt hp⟩
  have : Nonempty (ℝ≥0 × RadialCode) := ⟨rcd a (⟨0, 0, 0⟩, 0)⟩
  let D : ℝ≥0 × RadialCode → Dat := fun z => tdat (-wat z) fun w => -mn K C a z w
  have hf := fld_given (C := C) hp ha hρ hρ'
  have hW : AEMeasurable (fun x : DiskPair => x.1.W (x.1.fuseTime a)) (diskK K p.b C a) :=
    (wat_meas.comp_aemeasurable hf.1).congr (hR.mono fun x hx => wat_rcd hx.1 hx.2.1)
  have hF : AEMeasurable (fun x : DiskPair => fld K p a x) (diskK K p.b C a) := (meas_neg.comp_aemeasurable hf.2.1).congr (ae_of_all _ fun x => neg_neg _)
  have hmn : ∀ z, properData dWin fun w => -mn K C a z w := fun z => harm_data _ _ _
  have key := rand_std (P := diskK K p.b C a) (std_of hp ha) hg hq (Z := rcd a) (Φ := fun x => -fld K p a x)
    (G := fun x => restrictField O (-(nrm K a.total (fld K p a x, x.1.W (x.1.fuseTime a)))))
    ((N25_2.measurable_restrictField (hO 0).le).comp_aemeasurable (meas_neg.comp_aemeasurable ((meas_nrm K a.total).comp_aemeasurable (hF.prodMk hW)))) (D := D) hf
    (ae_of_all _ fun x => tdat_good _ (hmn _)) ?_ (hO 0) hV hc hl hc hl fun v _ => ?_
  · filter_upwards [key, hR] with x x1 x2
    have x3 := x1 (hO _)
    change On (trn (-(wat (rcd a x)))) _ _ _ _ at x3
    rwa [wat_rcd x2.1 x2.2.1] at x3
  · filter_upwards [hR] with x x2 _
    show _ = restrictField O (fldI dWin (fun z => cis (-(-(wat (rcd a x)))) * z)
      (cor p (tdat (-(wat (rcd a x))) 0).a (tdat (-(wat (rcd a x))) 0).ℓ (tdat (-(wat (rcd a x))) 0).g) 1 (-fld K p a x))
    rw [wat_rcd x2.1 x2.2.1]
    set w := x.1.W (x.1.fuseTime a)
    congr 1
    have hD := tdat_good (-w) (harm_data a K C)
    have h1 : (1 + a.total / 2) / √K * w = w * p.r / fullTurn := by
      have := turn_const hp w 0 0
      rw [one_total] at this
      rw [ht, ← this]; ring
    unfold fldI
    rw [show (fun z => -1 * cor p (tdat (-w) 0).a (tdat (-w) 0).ℓ (tdat (-w) 0).g z) = fun _ => -(w * p.r / fullTurn) by funext z; rw [tcor]; ring]
    have hg0 : Ch (points dWin) (points dWin) (fun z => cis (-w) * z) (fun z => cis (-(-w)) * z) (fun _ => -(-w)) := hD.ch
    have h5 := N34_5FinDsk.pull_neg (U := dWin) (V := dWin) (b := fun _ => -(w * p.r / fullTurn)) hg0.gd hg0.gbij.injOn hg0.gbij.mapsTo continuousOn_const (fld K p a x)
    rw [h5]
    simp only [neg_neg]
    unfold N72_0Fin.Loj.nrm rot
    rw [show w * ((1 + a.total / 2) / √K) = w * p.r / fullTurn by rw [← h1]; ring]
  · show Measurable fun z : ℝ≥0 × RadialCode => v + ((-(wat z) : ℝ) : ℂ) * Complex.I
    exact measurable_const.add ((Complex.continuous_ofReal.measurable.comp wat_meas.neg).mul_const _)

/-- **Two windows read the same line.** -/
theorem win_same (hp : p.sector K) (ha : a.legal) {θ : ℝ} {V O V' O' : Window} (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O) (hV : closure (points V) ⊆ Metric.ball 0 1)
    (hO' : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V' O') {c : Fld O → RayPath} (hc : Reads p θ V O c) (hl : ∀ φ, Ln p V (rayDecode (c φ)))
    {c' : Fld O' → RayPath} (hc' : Reads p θ V' O' c') (hl' : ∀ φ, Ln p V' (rayDecode (c' φ))) :
    ∀ᵐ x ∂diskK K p.b C a, Same (LSet c' V' (restrictField O' (-x.2))) (LSet c V (restrictField O (-x.2))) := by
  have hK : 0 < K := by linarith [hp.1]
  have hg := hp.2.2.1
  have hq : flowing p.q := ⟨hg.1, N40_2Rep.sector_q_lt hp⟩
  have hU := harm_data a K C
  have hlaw : (diskK K p.b C a).map (fun y => -y.2) = gffLaw dWin fun z => -a.harmonic K C z := by
    have h1 := ((N35_2Fin.diskK_spec K p.b C hK).2 a ha.1).1.2
    rw [← N34_5FinDsk.neg_law hU.1.2 (by rw [pD]; exact fun z hz => (N21_1.harmonic_harmonic a K C z hz).1.continuousAt.continuousWithinAt), ← h1,
      Measure.map_map meas_neg measurable_snd]; rfl
  have h0 := mov_fixed hg hq θ (ch_id 0) hU (tw_id 0) (hO _) (hO' _) hc hc'
  rw [← hlaw] at h0
  filter_upwards [ae_of_ae_map (meas_neg.comp measurable_snd).aemeasurable h0] with x h1
  have h2 : fldI dWin (fun z => z) (cor p (fun _ => -(fullTurn * (0 : ℤ))) (fun _ => ((fullTurn * (0 : ℤ) : ℝ) : ℂ) * Complex.I) (fun z => z)) 1 (-x.2) = -x.2 := by
    have h3 := N27_5Fin.add_regular (U := dWin) (O := dWin) le_rfl (g := fun _ => (0 : ℝ)) continuousOn_const (-x.2)
    rw [N28_2Fin.restrict_self] at h3
    have h4 : regular dWin (fun _ => (0 : ℝ)) = 0 := N25_2.fld_ext fun φ => by rw [N25_2.regular_apply (locallyIntegrableOn_const _)]; simp
    rw [h4, add_zero] at h3
    refine Eq.trans ?_ h3.symm
    show pullAdd dWin (fun z => z) (fun w => -1 * cor p _ _ _ w) (-x.2) = _
    congr 1; funext w; rw [cor_id]; simp
  change Moved _ _ (rayDecode (c' (restrictField O' (fldI dWin (fun z => z) (cor p (fun _ => -(fullTurn * (0 : ℤ)))
    (fun _ => ((fullTurn * (0 : ℤ) : ℝ) : ℂ) * Complex.I) (fun z => z)) 1 (-x.2))))) _ ((rayDecode (c' (restrictField O' (fldI dWin (fun z => z)
    (cor p (fun _ => -(fullTurn * (0 : ℤ))) (fun _ => ((fullTurn * (0 : ℤ) : ℝ) : ℂ) * Complex.I) (fun z => z)) 1 (-x.2))))).exitTime V') at h1
  rw [h2] at h1
  have h5 : On id (rayDecode (c (restrictField O (-x.2)))).tipLog (rayDecode (c' (restrictField O' (-x.2)))).tipLog
      ((rayDecode (c (restrictField O (-x.2)))).exitTime V) ((rayDecode (c' (restrictField O' (-x.2)))).exitTime V') := by
    obtain ⟨t₀, h5, h6⟩ := h1
    refine ⟨t₀, h5, fun t ht => ?_⟩
    obtain ⟨s, hs, e⟩ := h6 t ht
    exact ⟨s, hs, e.trans (by simp)⟩
  have hid : Li id := ⟨⟨continuousOn_id, fun M => ⟨M, fun v hv => hv⟩⟩, injOn_id _, fun R => ⟨R, fun v _ hv => hv⟩⟩
  have h6 := on_same hid (hl _).lin (fun t ht => (hl _).neg (hO 0).zero hV ht) (hl' _).lin h5
  rwa [image_id] at h6

end IGBlueprint.Lib.N72_8Fin.Srt
