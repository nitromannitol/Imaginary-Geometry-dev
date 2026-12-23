import IGBlueprint.Lib.N72_8FinSrtOne
import IGBlueprint.Lib.N72_8FinAsm

/-!
# Node 72.8: `StartStep`

`one_germ`: the germs of the banks for one mark at the driver at `0`, from the survey of 72.0 (`OneMark`), the banks of one mark at a positive gap and the full fusion.
`null_one`: with the banks of the path it gives one Borel null set. `later_wish`: so at the full fusion of any legal word with the right total weight and the right constant.
`fuse_germ`: the germs of the banks for each such word below the threshold. `startStep`: **each bank begins with an arc of its source ray**, for `c < avoid K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Srt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair (RadialCode decodeAngle decodeAngle_enc)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_0Fin.Vis
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N72_0Fin.Ltc
open IGBlueprint.Lib.N72_0Fin.Loj (nrm meas_nrm)
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open IGBlueprint.Lib.N40_2Rep (tw turnA measurable_turnA)
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_0Fin.Bas (prf prf_c prf_good)

variable {K C : ℝ} {p : Seed} {a : CircleWord}

/-- From the path to the pair. -/
theorem bnk_disk (hp : p.sector K) (ha : a.legal) (h : ∀ᵐ r ∂radial K (p.b / √K) a, Bnk r.W) : ∀ᵐ y ∂diskK K p.b C a, AllGen y.1.W ∧ ∃ Z, Is Z (liftC y.1) := by
  rw [← ((N35_2Fin.diskK_spec K p.b C (by linarith [hp.1])).2 _ ha.1).1.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem whole_disk (hp : p.sector K) (ha : a.legal) : ∀ᵐ y ∂diskK K p.b C a, Whole y.1 := by
  have h := N72_5Fin.ae_whole (μ := p.b / √K) (by linarith [hp.1]) ha
  rw [← ((N35_2Fin.diskK_spec K p.b C (by linarith [hp.1])).2 _ ha.1).1.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem ob_n (n : ℕ) (m : ℂ → ℝ) : Ob (.proper dWin m) 0 (sB n) (sO n) := s_ob n (b := .proper dWin m) (sO_disk n)

/-- **The germs of the banks for the mark at the driver.** -/
theorem one_germ (hp : p.sector K) (H : OneMark K p) (hρ : -2 < (p.exteriorSeed K).ρ) (hρ' : (p.exteriorSeed K).ρ < avoid K)
    (hB : ∀ g ∈ Ioo 0 (2 * π), Banked (prf K p.b (p.exteriorSeed K).ρ g)) {c : (n : ℕ) → Side → Fld (sO n) → RayPath}
    (hc : ∀ n s, Reads p (s.θ+π) (sB n) (sO n) (c n s)) (hl : ∀ n s φ, Ln p (sB n) (rayDecode (c n s φ))) :
    ∀ᵐ y ∂diskK K p.b (kp K p) (.one 0 0 (p.exteriorSeed K).ρ), Germ (sB 0) (sO 0) (c 0) y.1 (-y.2) := by
  have hf : (0 : ℝ) < fullTurn := Real.two_pi_pos
  obtain ⟨v, hv, hG⟩ := one_mark_at hp H (ob_n 0) (sB_ball 0) (hc 0) (hl 0) le_rfl hf le_rfl 0
  rw [zero_sub] at hv
  have hv1 : v + 2 * π ∈ Ioo 0 (2 * π) := by
    have h2 := hv.2; unfold fullTurn at h2
    constructor <;> linarith [hv.1]
  have hlg : (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ).legal := N28_2P3.one_legal hρ ⟨by linarith [hv1.1], by linarith [hv1.2]⟩
  have h3 := banks_gap hp.1 p.b hρ hv1 (hB _ hv1)
  rw [show v + 2 * π - 2 * π = v by ring] at h3
  have ht := one_total 0 v (p.exteriorSeed K).ρ
  obtain ⟨w, hw⟩ := later_germ hp hlg ht (by rw [ht]; exact hρ) (by rw [ht]; exact hρ') hc hl hG (by
    filter_upwards [whole_disk hp hlg, bnk_disk hp hlg h3] with x x1 x2 using ⟨x1, x2.2⟩)
  have hk : (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ).fusedConstant K ((p.exteriorSeed K).C + (p.exteriorSeed K).P) = kp K p := kap_one v
  rw [hk, ht] at hw
  have e : tw w (.one 0 0 (p.exteriorSeed K).ρ) = .one w w (p.exteriorSeed K).ρ := by
    show (⟨0 + w, [(0 + w, (p.exteriorSeed K).ρ, 0)]⟩ : CircleWord) = _
    rw [zero_add]; rfl
  exact germ_tw hp (ob_n 0) (sB_ball 0) (hc 0) (hl 0) (one_ord hρ 0) w (by rw [e]; exact one_ord hρ w) (N35_2Fin.one_total 0 0 _) (by rw [e]; exact hw)

/-- **One null set** (ADAPTED COPY of `null_set` of 72.0). -/
theorem null_one {ρ κ : ℝ} (hp : p.sector K) (hρ : -2 < ρ) {V O : Window} {c : Side → Fld O → RayPath} (hOD : O ≤ dWin)
    (hG : ∀ᵐ y ∂diskK K p.b κ (.one 0 0 ρ), Germ V O c y.1 (-y.2)) (hB : ∀ᵐ r ∂radial K (p.b / √K) (.one 0 0 ρ), Bnk r.W) :
    ∃ N : Set (PCode × Fld O), MeasurableSet N ∧ (∀ W ψ, Continuous W → (enc W, ψ) ∉ N → Wish V O c W ψ) ∧
      ∀ᵐ y ∂diskK K p.b κ (.one 0 0 ρ), (enc y.1.W, restrictField O y.2) ∉ N := by
  have hlg := one_ord hρ 0
  let B : Set (PCode × Fld O) := {z | ¬Wish V O c (decodeAngle z.1) z.2}
  let m : DiskPair → PCode × Fld O := fun y => (enc y.1.W, restrictField O y.2)
  have hm : Measurable m := (OneStrong.measurable_enc.comp ((Measurable.of_eval fun t => LbFin.measurable_W_apply t).comp measurable_fst)).prodMk
    ((N25_2.measurable_restrictField hOD).comp measurable_snd)
  set P := diskK K p.b κ (.one 0 0 ρ) with hP
  have hpr : IsProbabilityMeasure P := prob_of hp hlg
  have h5 := rg_ae (p := p) (C := κ) hp hlg
  have i2 : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have h6 : ∀ᵐ z ∂P.map m, Wish V O c (decodeAngle z.1) z.2 := by
    refine ae_map_of_ae' (p := fun z => Wish V O c (decodeAngle z.1) z.2) hm (std_of hp hlg) (N24_2Fin.stdAe_std _) ?_
    filter_upwards [hG, bnk_disk hp hlg hB, h5] with y y1 y2 y3
    show Wish V O c (decodeAngle (enc y.1.W)) (restrictField O y.2)
    rw [decodeAngle_enc y3.1.1]
    intro r hr hA
    have e : liftC r = liftC y.1 := lift_add (c := 0) y2.1 (by rw [hr]; exact hA) (by rw [hr]; simp)
    rw [e]
    refine ⟨y2.2, fun Z hZ s => ?_⟩
    have h7 := y1 Z hZ s
    rw [restrict_neg hOD] at h7
    have h8 : N72_0Fin.Vis.bk r Z s = N72_0Fin.Vis.bk y.1 Z s := by unfold N72_0Fin.Vis.bk; rw [hr]
    rw [h8]; exact h7
  refine ⟨toMeasurable (P.map m) B, measurableSet_toMeasurable _ _, fun W ψ hW h => ?_, ?_⟩
  · have h3 : Wish V O c (decodeAngle (enc W)) ψ := not_not.1 fun h' => h (subset_toMeasurable _ _ h')
    rwa [decodeAngle_enc hW] at h3
  · have h7 : (P.map m) (toMeasurable (P.map m) B) = 0 := by rw [measure_toMeasurable]; exact h6
    exact ae_of_ae_map hm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h7)

/-- **The turned later pair at the full fusion avoids the null set.** -/
theorem later_off (hp : p.sector K) (ha : a.legal) (hρ : -2 < a.total) (hρ' : a.total < avoid K) {O : Window} (hOD : O ≤ dWin) {N : Set (PCode × Fld O)} (hN : MeasurableSet N)
    (h0 : ∀ᵐ y ∂diskK K p.b (a.fusedConstant K C) (.one 0 0 a.total), (enc y.1.W, restrictField O y.2) ∉ N) :
    ∀ᵐ x ∂diskK K p.b C a, (enc (tr0 x.1 (x.1.fuseTime a)).W, restrictField O (nrm K a.total (fld K p a x, x.1.W (x.1.fuseTime a)))) ∉ N := by
  have hK : 0 < K := by linarith [hp.1]
  have hP := prob_of (C := C) hp ha
  obtain ⟨F, hF, hg⟩ := exists_fus (C := C) hp ha hρ hρ'
  let Ψ : (ℝ≥0 × RadialCode) × DiskPair → PCode × Fld O := fun z => (enc fun t => z.2.1.W t + -(wat z.1), restrictField O (nrm K a.total (z.2.2, wat z.1)))
  have hΨ : Measurable Ψ := by
    refine Measurable.prodMk (OneStrong.measurable_enc.comp (Measurable.of_eval fun t => ?_)) ?_
    · exact ((LbFin.measurable_W_apply t).comp measurable_snd.fst).add (wat_meas.comp measurable_fst).neg
    · exact (N25_2.measurable_restrictField hOD).comp ((meas_nrm K a.total).comp (measurable_snd.snd.prodMk (wat_meas.comp measurable_fst)))
  have h1 := N72_3Fin.giv_out hg (hΨ hN) (R := univ) fun z _ => by
    set w := wat z with hw
    have hlg := one_ord hρ w
    have e : tw (-w) (.one w w a.total) = .one 0 0 a.total := by
      show (⟨w + -w, [(w + -w, a.total, 0)]⟩ : CircleWord) = _
      rw [add_neg_cancel]; rfl
    have hker := ker_tw (β := p.b) (C := a.fusedConstant K C) (c := -w) hK hlg.1 (N24_2Fin.not_killed_of_legal hlg)
    rw [e, N35_2Fin.one_total, neg_neg] at hker
    have hΘ : Measurable fun x : DiskPair => (turnA (CircleWord.one w w a.total).data.length (-w) x.1, rot w (-(-w * (1 + a.total / 2) / Real.sqrt K)) x.2) :=
      ((measurable_turnA _ _).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
    rw [hker] at h0
    filter_upwards [ae_of_ae_map hΘ.aemeasurable h0] with y y1 y2
    refine y1 ?_
    have e2 : nrm K a.total (y.2, w) = rot w (-(-w * (1 + a.total / 2) / Real.sqrt K)) y.2 := by
      show rot w (w * ((1 + a.total / 2) / √K)) y.2 = _
      congr 1; ring
    have y3 : (enc fun t => y.1.W t + -w, restrictField O (nrm K a.total (y.2, w))) ∈ N := y2
    rw [e2] at y3
    exact y3
  filter_upwards [h1, hF, rg_ae (C := C) hp ha] with x x1 x2 x3 hx
  refine x1 (mem_univ _) ?_
  show (enc fun t => (F x.1).W t + -(wat (rcd a x)), restrictField O (nrm K a.total (fld K p a x, wat (rcd a x)))) ∈ N
  rw [wat_rcd x3.1 x3.2.1, x2]
  exact hx

/-- **The germs of the banks below the threshold.** -/
theorem fuse_germ (hp : p.sector K) (ha : a.legal) (ht : a.total = (p.exteriorSeed K).ρ) (hρ : -2 < a.total) (hρ' : a.total < avoid K)
    {c : (n : ℕ) → Side → Fld (sO n) → RayPath} (hc : ∀ n s, Reads p (s.θ+π) (sB n) (sO n) (c n s)) (hl : ∀ n s φ, Ln p (sB n) (rayDecode (c n s φ)))
    (hG : ∀ᵐ y ∂diskK K p.b (a.fusedConstant K C) (.one 0 0 a.total), Germ (sB 0) (sO 0) (c 0) y.1 (-y.2))
    (hB : ∀ᵐ r ∂radial K (p.b / √K) (.one 0 0 a.total), Bnk r.W) : ∀ᵐ x ∂diskK K p.b C a, ∃ n, Germ (sB n) (sO n) (c n) x.1 (-x.2) := by
  obtain ⟨N, hN1, hN2, hN3⟩ := null_one hp hρ (ob_n 0 0).le hG hB
  have x3 : ∀ n, ∀ s : Side, ∀ᵐ x ∂diskK K p.b C a, _ := fun n s => chart_fuse hp ha ht hρ hρ' (ob_n 0 0) (sB_ball 0) (ob_n n 0).le
    (fun U m h => s_ob n (b := .proper U m) h) (hc 0 s) (hl 0 s) (hc n s) (hl n s)
  have x2 : ∀ s : Side, ∀ᵐ x ∂diskK K p.b C a, _ := fun s => turn_fuse hp ha ht hρ hρ' (ob_n 0) (sB_ball 0) (hc 0 s) (hl 0 s)
  filter_upwards [later_off hp ha hρ hρ' (ob_n 0 0).le hN1 hN3, ae_all_iff.2 x2, ae_all_iff.2 fun n => ae_all_iff.2 (x3 n), rg_ae (C := C) hp ha, whole_disk hp ha]
    with x y1 y2 y3 y4 hw
  have hA := y4.2.2
  set T := x.1.fuseTime a with hT
  obtain ⟨n, hn⟩ := sO_low (U := Us x.1.W T) (by
    rw [pts_Us hA]
    have h5 := (hA.gen0 T).2.2.1.mapsTo (show (0 : ℂ) ∈ D by simp [D])
    rwa [IGBlueprint.Lib.radialInv_zero (cont_on hA)] at h5)
  refine ⟨n, ?_⟩
  have hA' : AllGen (x.1.rest T).W := N28_1Fin.allGen_shift hA _
  have hA0 : AllGen (tr0 x.1 T).W := by
    have := N68_3Fin.allGen_turn hA' (-(x.1.W T))
    rwa [show (fun s => -(x.1.W T) + (x.1.rest T).W s) = (tr0 x.1 T).W from funext fun s => neg_add_eq_sub _ _] at this
  have z1 := hN2 (tr0 x.1 T).W _ hA0.cont y1
  exact germ_det (T := T) hw hA hA' hA0 (ob_n 0) (sB_ball 0) (hl 0) (hl n) (ψ := restrictField (sO 0) (-(nrm K a.total (fld K p a x, x.1.W T)))) (by
    rw [restrict_neg (ob_n 0 0).le, neg_neg]; exact z1) y2 fun s => y3 n s hn

/-- **`StartStep`** from the survey with one mark and the banks of the marked paths. -/
theorem start_of (H : ∀ (K : ℝ) (q : Seed), q.sector K → OneMark K q) (hB : ∀ P : ConeProfile, Fit P → Banked P) : StartStep := by
  intro P hP
  obtain ⟨hp, hr, hc'⟩ := id hP
  have hc := N72_3Fin.low hP
  have hs := N72_0Fin.seed_sector hp hr
  have eρ := N72_0Fin.seed_ρ hp
  have hq : flowing (N72_0FinSrc.sourceSeed P).q := ⟨hs.2.2.1.1, N40_2Rep.sector_q_lt hs⟩
  have hr' : P.a₀ ≤ (P.c + 2) * lam P.K := by
    have hl : lam P.K ≠ 0 := (N17_1Fin.lam_pos (by linarith [hp.1])).ne'
    have : (P.c + 2) * lam P.K = P.r := by
      show (P.r / lam P.K - 2 + 2) * lam P.K = _
      rw [sub_add_cancel, div_mul_cancel₀ _ hl]
    rw [this]; exact hr
  choose c h1 h2 using fun (n : ℕ) (s : Side) => exists_nice hs.2.2.1 hq (s.θ+π) (ob_n n 0)
  have ht : (N72_2Fin.markedWord P).total = ((N72_0FinSrc.sourceSeed P).exteriorSeed P.K).ρ := by rw [N72_2Fin.marked_total, eρ]
  have htc := N72_2Fin.marked_total P
  have hk : (N72_2Fin.markedWord P).fusedConstant P.K P.C = N72_0Fin.Ltc.kp P.K (N72_0FinSrc.sourceSeed P) := N72_0Fin.kap_eq hp
  have g1 := one_germ hs (H _ _ hs) (by rw [eρ]; exact hc) (by rw [eρ]; exact hc') (fun g hg => by
    rw [eρ]
    refine hB _ ⟨prf_good hp.1 hc hg, hr', ?_⟩
    rw [prf_c hp.1]; exact hc') h1 h2
  have g2 := banks_zero hp.1 (N72_0FinSrc.sourceSeed P).b hc (hB _ ⟨prz_good hp.1 hc, hr', by rw [prz_c hp.1]; exact hc'⟩)
  have g3 := fuse_germ (C := P.C) hs (N72_2Fin.marked_legal hp hc) ht (by rw [htc]; exact hc) (by rw [htc]; exact hc') h1 h2 (by rw [hk, ht]; exact g1) (by
    rw [htc]; exact g2)
  filter_upwards [g3, fine_ae hp hc, hB P hP, read_of hp hr h1] with x ⟨n, hn⟩ x2 x3 x4
  exact starts_of_germ x2.1 x2.2.1 x2.2.2 (is_of_shape x2 x3) (fun n s φ => (h2 n s φ).lin) x4 hn

end IGBlueprint.Lib.N72_8Fin.Srt

namespace IGBlueprint.Lib.N72_8Fin

/-- **Each bank begins with an arc of its source ray**, for `c < avoid K`: `StartStep` of 72.8 from the ground inputs of 72.3. -/
theorem startStep (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : StartStep :=
  Srt.start_of (fun _ _ hq => N72_0Fin.Vis.one_mark h2 (N53_1Fin.n53_1_corrected_end hs h2 h3 h4 h35).1 (N53_3Fin.n53_3_all hs h2 h3 h4 h35)
    (N44_3Fin.n44_3_of h25 (N44_2Fin.n44_2_of h25 h35)) hs h46 hq) fun _ hP => shape_ae hs h2 h3 h4 h25 h35 h42 h46 hP.1 hP.2.1

end IGBlueprint.Lib.N72_8Fin
