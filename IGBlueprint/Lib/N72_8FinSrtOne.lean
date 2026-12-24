import IGBlueprint.Lib.N72_8FinSrtCht
import IGBlueprint.Lib.N72_8FinSrtBan

/-!
# Node 72.8, `StartStep`: the germ of the banks when the mark is at the driver

`back_det`: if the banks of the path are the lines of the field near the start, so are the banks of the later path for its own field (not random). `later_germ`: so at the
full fusion of a word whose germs are known; by the strong Markov property (35.2) this gives the germs for the word with one mark at the driver, for one position of the
driver. `germ_tw`: the statement is kept by a turn (ADAPTED COPY of `germ_turn` of 72.0, for all legal words of the right total weight).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Srt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_0Fin.Vis
open IGBlueprint.Lib.N72_0Fin.Car
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N72_0Fin.Ltc
open IGBlueprint.Lib.N72_0Fin.Cov (Twist cor)
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open IGBlueprint.Lib.N40_2Rep (tw turnA measurable_turnA)

variable {K C : ℝ} {p : Seed} {a : CircleWord} {r : Radial} {T : ℝ≥0}

/-- **From the banks of the path to the banks of the later path.** -/
theorem back_det (hw : Whole r) (hA : AllGen r.W) {V O : Window} {c : Side → Fld O → RayPath}
    (hO : Ob (.proper dWin 0) 0 V O) (hV : closure (points V) ⊆ Metric.ball 0 1) (hl : ∀ s φ, Ln p V (rayDecode (c s φ)))
    {B₂ O₂ : Window} {c₂ : Side → Fld O₂ → RayPath} (hl₂ : ∀ s φ, Ln p B₂ (rayDecode (c₂ s φ)))
    {φ : Fld O} {φ₂ : DiskField} (hG : Germ B₂ O₂ c₂ r φ₂) (hZ : ∃ Z, Is Z (liftC r))
    (hc : ∀ s, On (dat (Us r.W T) T (Fs r.W T) 0).E (rayDecode (c s φ)).tipLog (rayDecode (c₂ s (restrictField O₂ φ₂))).tipLog
      ((rayDecode (c s φ)).exitTime V) ((rayDecode (c₂ s (restrictField O₂ φ₂))).exitTime B₂)) :
    ∀ Z', Is Z' (liftC (r.rest T)) → ∀ s, Same (N72_0Fin.Vis.bk (r.rest T) Z' s) (LSet (c s) V φ) := by
  intro Z' hZ' s
  obtain ⟨Z, hZ⟩ := hZ
  have hA' : AllGen (r.rest T).W := N28_1Fin.allGen_shift hA _
  have S : Aft r T (r.rest T) Z' := ⟨⟨0, fun t => (add_zero _).symm⟩, N61_2Fin.whole_rest hw hA T, hA', hZ'⟩
  have h1 := bk_carry (m := 0) hw hA rfl S hZ s
  have hn := fun t ht => (hl s φ).neg hO.zero hV (s := t) ht
  have hE : Li (dat (Us r.W T) T (Fs r.W T) 0).E := (dat_good (norm_inv (T := T) hA) N26_4Fin.disk_data).li (by rw [pD]; exact subset_rfl)
  have h5 := on_same hE (hl s φ).lin hn (hl₂ s _).lin (hc s)
  have h2 := (h5.symm.trans (hG Z hZ s).symm).trans h1
  refine germ_of hE ?_ h2 (by rintro _ ⟨t, ht, rfl⟩; exact hn t ht)
  refine ⟨0, fun v hv => ⟨fun h => ⟨hv, v, ⟨h, hv⟩, rfl⟩, ?_⟩⟩
  rintro ⟨-, u, hu, e⟩
  rw [← hE.inj hu.2 hv e]; exact hu.1

/-- What holds for the second variable of a disintegration holds in almost all fibres. -/
theorem fib_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {J : X → Measure Y}
    (h : Given P F G J) {N : Set Y} (hN : MeasurableSet N) (h0 : ∀ᵐ ω ∂P, G ω ∉ N) : ∀ᵐ ω ∂P, ∀ᵐ y ∂J (F ω), y ∉ N := by
  have h1 := h.2.2.2.2 univ N MeasurableSet.univ hN
  have h2 : P {ω | F ω ∈ univ ∧ G ω ∈ N} = 0 := by
    have : ∀ᵐ ω ∂P, ω ∉ {ω | F ω ∈ univ ∧ G ω ∈ N} := h0.mono fun ω h h' => h h'.2
    exact measure_eq_zero_iff_ae_notMem.2 this
  rw [h2, preimage_univ, Measure.restrict_univ] at h1
  have hm : AEMeasurable (fun ω => J (F ω) N) P := (Measure.measurable_coe hN).comp_aemeasurable (h.2.2.1.comp_aemeasurable h.1)
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h1.symm] with ω hω using measure_eq_zero_iff_ae_notMem.1 hω

/-- The path at the rational times. -/
def cdq (r : Radial) : ℚ → ℝ := fun s => r.W (s : ℝ).toNNReal

theorem cdq_meas : Measurable cdq := measurable_pi_iff.2 fun _ => LbFin.measurable_W_apply _

theorem gen_disk (hp : p.sector K) (ha : a.legal) : ∀ᵐ y ∂diskK K p.b C a, AllGen y.1.W := by
  have hK : 0 < K := by linarith [hp.1]
  have h := all_gen (μ := p.b / √K) hK ha
  rw [← ((N35_2Fin.diskK_spec K p.b C hK).2 _ ha.1).1.1] at h; exact ae_of_ae_map measurable_fst.aemeasurable h

/-- **The germs at the full fusion.** `c`: readings of the two source rays in the windows `sB n`. -/
theorem later_germ (hp : p.sector K) (ha : a.legal) (ht : a.total = (p.exteriorSeed K).ρ) (hρ : -2 < a.total) (hρ' : a.total < avoid K)
    {c : (n : ℕ) → Side → Fld (sO n) → RayPath} (hc : ∀ n s, Reads p (s.θ+π) (sB n) (sO n) (c n s)) (hl : ∀ n s φ, Ln p (sB n) (rayDecode (c n s φ)))
    (hG : ∀ᵐ x ∂diskK K p.b C a, Germ (sB 0) (sO 0) (c 0) x.1 (-x.2)) (hB : ∀ᵐ x ∂diskK K p.b C a, Whole x.1 ∧ ∃ Z, Is Z (liftC x.1)) :
    ∃ w : ℝ, ∀ᵐ y ∂diskK K p.b (a.fusedConstant K C) (.one w w a.total), Germ (sB 0) (sO 0) (c 0) y.1 (-y.2) := by
  have hK : 0 < K := by linarith [hp.1]
  have hP := prob_of (C := C) hp ha
  have i1 : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have hO : ∀ n (m : ℂ → ℝ), Ob (.proper dWin m) 0 (sB n) (sO n) := fun n m => s_ob n (b := .proper dWin m) (sO_disk n)
  obtain ⟨F, hF, hg⟩ := exists_fus (C := C) hp ha hρ hρ'
  have x3 : ∀ n, ∀ s : Side, ∀ᵐ x ∂diskK K p.b C a, _ := fun n s => chart_fuse hp ha ht hρ hρ' (hO 0 0) (sB_ball 0) (hO n 0).le
    (fun U m h => s_ob n (b := .proper U m) h) (hc 0 s) (hl 0 s) (hc n s) (hl n s)
  have x4 : ∀ n, ∀ s : Side, ∀ᵐ x ∂diskK K p.b C a, _ := fun n s => win_same (C := C) hp ha (hO 0) (sB_ball 0) (hO n) (hc 0 s) (hl 0 s) (hc n s) (hl n s)
  -- the statement about the coded pair
  let A : (ℚ → ℝ) × DiskField → Prop := fun z => ∀ r : Radial, AllGen r.W → cdq r = z.1 → Germ (sB 0) (sO 0) (c 0) r (-z.2)
  let G' : DiskPair → (ℚ → ℝ) × DiskField := fun x => (cdq (F x.1), fld K p a x)
  have hA1 : ∀ᵐ x ∂diskK K p.b C a, A (G' x) := by
    filter_upwards [hF, hG, hB, gen_disk hp ha, ae_all_iff.2 fun n => ae_all_iff.2 (x3 n), ae_all_iff.2 fun n => ae_all_iff.2 (x4 n)] with x y1 y2 y3 y4 y5 y6 r hr e
    set T := x.1.fuseTime a with hT
    obtain ⟨n, hn⟩ := sO_low (U := Us x.1.W T) (by
      rw [pts_Us y4]
      have h5 := (y4.gen0 T).2.2.1.mapsTo (show (0 : ℂ) ∈ D by simp [D])
      rwa [IGBlueprint.Lib.radialInv_zero (cont_on y4)] at h5)
    have hGn : Germ (sB n) (sO n) (c n) x.1 (-x.2) := fun Z hZ s => (y2 Z hZ s).trans (y6 n s).symm
    have h1 := back_det (T := T) y3.1 y4 (hO 0 0) (sB_ball 0) (hl 0) (hl n) hGn y3.2 fun s => y5 n s hn
    have hA' : AllGen (x.1.rest T).W := N28_1Fin.allGen_shift y4 _
    have hW : r.W = (x.1.rest T).W := by
      rw [← y1]
      exact W_of_cd hr.cont (by rw [y1]; exact hA'.cont) fun s => congrFun e s
    intro Z hZ s
    have e1 : liftC (x.1.rest T) = liftC r := (lift_add (c := 0) hA' hr (by rw [hW]; simp)).symm
    have h2 := h1 Z (by rw [e1]; exact hZ) s
    have e2 : N72_0Fin.Vis.bk r Z s = N72_0Fin.Vis.bk (x.1.rest T) Z s := by unfold N72_0Fin.Vis.bk; rw [hW]
    rw [e2]; exact h2
  have hcm : Measurable fun y : DiskPair => (cdq y.1, y.2) := (cdq_meas.comp measurable_fst).prodMk measurable_snd
  have hg' := N29_2.given_comp_output hg hcm
  have hGm : AEMeasurable G' (diskK K p.b C a) := hg'.2.1
  have hA2 : ∀ᵐ z ∂(diskK K p.b C a).map G', A z := by
    rw [Measure.map_congr hGm.ae_eq_mk]
    refine ae_map_of_ae' (p := A) hGm.measurable_mk (std_of hp ha) (N24_2Fin.stdAe_std _) ?_
    filter_upwards [hA1, hGm.ae_eq_mk] with x x1 x2
    rwa [← x2]
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hA2)
  have h5 := fib_ae hg' hNm (ae_of_ae_map hGm (measure_eq_zero_iff_ae_notMem.1 hN0))
  obtain ⟨x, hx⟩ := h5.exists
  refine ⟨wat (rcd a x), ?_⟩
  filter_upwards [ae_of_ae_map hcm.aemeasurable hx, gen_disk (C := a.fusedConstant K C) hp (one_ord hρ (wat (rcd a x)))] with y y1 y2
  have h6 : A (cdq y.1, y.2) := by by_contra h; exact y1 (hN h)
  exact h6 y.1 y2 rfl

/-- **The germs are kept by a turn.** -/
theorem germ_tw (hp : p.sector K) {V O : Window} {c : Side → Fld O → RayPath} (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O)
    (hV : closure (points V) ⊆ Metric.ball 0 1) (hc : ∀ s, Reads p (s.θ+π) V O (c s)) (hl : ∀ s φ, Ln p V (rayDecode (c s φ)))
    (ha : a.legal) (ϑ : ℝ) (ha' : (tw ϑ a).legal) (ht : a.total = (p.exteriorSeed K).ρ) (h : ∀ᵐ y ∂diskK K p.b C (tw ϑ a), Germ V O c y.1 (-y.2)) :
    ∀ᵐ y ∂diskK K p.b C a, Germ V O c y.1 (-y.2) := by
  have hK : 0 < K := by linarith [hp.1]
  have hg := hp.2.2.1
  have hq : flowing p.q := ⟨hg.1, N40_2Rep.sector_q_lt hp⟩
  have hker := ker_tw (β := p.b) (C := C) (c := ϑ) hK ha.1 (N24_2Fin.not_killed_of_legal ha)
  have htc : ϑ * (1 + a.total / 2) / Real.sqrt K = ϑ * p.r / fullTurn := by
    have := turn_const hp ϑ 0 0
    rwa [one_total, ← ht] at this
  rw [htc] at hker
  set d := -(ϑ * p.r / fullTurn) with hd
  have hΨ : Measurable fun x : DiskPair => (turnA a.data.length ϑ x.1, rot (-ϑ) d x.2) :=
    ((measurable_turnA _ _).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
  have hsp := (N35_2Fin.diskK_spec K p.b C hK).2
  have g1 := gen_disk (C := C) hp ha'
  have g2 := gen_disk (C := C) hp ha
  rw [hker] at h g1
  have hm := harm_data a K C
  have hlaw : (diskK K p.b C a).map (fun y => -y.2) = gffLaw dWin fun z => -a.harmonic K C z := by
    have h1 := (hsp _ ha.1).1.2
    rw [← N34_5FinDsk.neg_law N26_4Fin.disk_data.1.2 (by rw [pD]; exact fun z hz => (N21_1.harmonic_harmonic a K C z hz).1.continuousAt.continuousWithinAt), ← h1,
      Measure.map_map meas_neg measurable_snd]; rfl
  have hD := tdat_good ϑ hm
  have mv : ∀ᵐ y ∂diskK K p.b C a, ∀ s : Side, On (trn ϑ) (rayDecode (c s (restrictField O (-y.2)))).tipLog
      (rayDecode (c s (restrictField O (fldI dWin (fun z => cis (-ϑ) * z) (cor p (tdat ϑ 0).a (tdat ϑ 0).ℓ (tdat ϑ 0).g) 1 (-y.2))))).tipLog
      ((rayDecode (c s (restrictField O (-y.2)))).exitTime V)
      ((rayDecode (c s (restrictField O (fldI dWin (fun z => cis (-ϑ) * z) (cor p (tdat ϑ 0).a (tdat ϑ 0).ℓ (tdat ϑ 0).g) 1 (-y.2))))).exitTime V) := by
    refine ae_all_iff.2 fun s => ?_
    have h1 := mov_fixed hg hq (s.θ+π) hD.ch hD.pr hD.tw (hO _) (hO _) (hc s) (hc s)
    change ∀ᵐ φ ∂gffLaw dWin (fun z => -a.harmonic K C z), _ at h1
    rw [← hlaw] at h1
    exact ae_of_ae_map (meas_neg.comp measurable_snd).aemeasurable h1
  filter_upwards [ae_of_ae_map hΨ.aemeasurable h, ae_of_ae_map hΨ.aemeasurable g1, g2, mv] with y y1 y2 y3 y4 Z hZ s
  have hW : (turnA a.data.length ϑ y.1).W = fun t => y.1.W t + ϑ := rfl
  have h1 := y1 Z (by rw [lift_add y3 y2 hW]; exact hZ) s
  have hfld : -(rot (-ϑ) d y.2) = fldI dWin (fun z => cis (-ϑ) * z) (cor p (tdat ϑ 0).a (tdat ϑ 0).ℓ (tdat ϑ 0).g) 1 (-y.2) := by
    unfold fldI
    rw [show (fun z => -1 * cor p (tdat ϑ 0).a (tdat ϑ 0).ℓ (tdat ϑ 0).g z) = fun _ => -d by funext z; rw [tcor]; ring]
    have hg0 : Ch (points dWin) (points dWin) (fun z => cis ϑ * z) (fun z => cis (-ϑ) * z) (fun _ => -ϑ) := hD.ch
    have h5 := N34_5FinDsk.pull_neg (U := dWin) (V := dWin) (b := fun _ => -d) hg0.gd hg0.gbij.injOn hg0.gbij.mapsTo continuousOn_const y.2
    simp only [neg_neg] at h5
    exact h5.symm
  change Same (N72_0Fin.Vis.bk _ Z s) (LSet (c s) V (restrictField O (-(rot (-ϑ) d y.2)))) at h1
  rw [hfld] at h1
  have hE : Li (trn ϑ) := (tdat_good ϑ hm).li (by rw [pD]; exact subset_rfl)
  have h2 := on_same hE (hl s _).lin (fun t ht => (hl s _).neg (hO 0).zero hV ht) (hl s _).lin (y4 s)
  obtain ⟨R, hR⟩ := h1.trans h2
  refine ⟨R, fun u hu => ?_⟩
  have hre : (trn ϑ u).re = u.re := by simp [trn]
  rw [← bk_turn hW, hR _ (by rwa [hre])]
  constructor
  · rintro ⟨u', hu', e⟩; rwa [← show u' = u from add_right_cancel e]
  · exact fun h => ⟨u, h, rfl⟩

end IGBlueprint.Lib.N72_8Fin.Srt
