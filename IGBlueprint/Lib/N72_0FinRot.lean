import IGBlueprint.Lib.N72_0FinSrv
import IGBlueprint.Lib.N61_3FinKer
import IGBlueprint.Lib.N40_2CorNice

/-!
# Node 72.0: turns of the disk

`all_gen`: the paths of a legal word are generated from each time on. `germ_turn`: the statement about the banks is kept when the word is turned.
`one_mark_at`: a word with one mark, with a given start, and with its mark in a given open interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Vis

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)
open IGBlueprint.Lib.N23_1
open IGBlueprint.Lib.N57_2Fin (liftC lc liftF Is wp)
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N72_0Fin.Cov (Twist cor)
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N36_2Fin.Rad (Turns kernel_image rot mk poisson_mk)
open IGBlueprint.Lib.N40_2Rep (tw turnA measurable_turnA radial_tw innovation_turnA ordered_tw killed_tw sum_tw v_tw ρ_tw)

/-- **The path of a legal word is generated from each time on.** -/
theorem all_gen {q μ : ℝ} (hq : 0 < q) {b : CircleWord} (hb : b.legal) : ∀ᵐ r ∂radial q μ b, AllGen r.W := by
  obtain ⟨ε', hε', hcl'⟩ := N35_2Fin.exists_cls hb
  filter_upwards [N24_2Fin.ae_rg (μ := μ) hq hε' hcl', N21_1Pair.ae_radialValidityEvent (μ := μ) hq hb.1] with r h1 h2
  exact N40_2Cor.allGen_of_event h1.good.life ⟨h1.good.contW, h1.good.contV⟩ h2

theorem cover_add {W W' : Angle} {c : ℝ} (hA : AllGen W) (hA' : AllGen W') (hW : W' = fun s => W s + c) (t : ℝ≥0) :
    radialCoverTip W' t = radialCoverTip W t + c := by
  have hp : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hW' : W' = fun s => c + W s := by rw [hW]; funext s; exact add_comm _ _
  have h2 : ∀ t, ∃ n : ℤ, (radialCoverTip W' t - radialCoverTip W t - c) / (2 * π) = n := fun t => by
    have h1 : Complex.exp (Complex.I * radialCoverTip W' t) = Complex.exp (Complex.I * (radialCoverTip W t + c)) := by
      have h3 := N20_1.radialTip_rotate hA.cont (hA.gen0 t) c (hW' ▸ hA'.gen0 t)
      rw [← hW'] at h3
      rw [radialCoverTip_exp hA'.cont (hA'.gen0 t), h3, ← radialCoverTip_exp hA.cont (hA.gen0 t), mul_add, Complex.exp_add, mul_comm (Complex.exp _)]
      unfold cis; rw [mul_comm (c:ℂ)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    rw [div_eq_iff hp]
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hn
  choose n hn using h2
  have hc : Continuous fun t => (radialCoverTip W' t - radialCoverTip W t - c) / (2 * π) :=
    (((continuous_coverTip hA').sub (continuous_coverTip hA)).sub continuous_const).div_const _
  have h3 : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun t => ((n t : ℤ) : ℝ)) = fun t => ((radialCoverTip W' t - radialCoverTip W t - c) / (2 * π)).re := by
      funext t; rw [hn t]; simp
    show Continuous fun t => ((n t : ℤ) : ℝ)
    rw [this]; exact Complex.continuous_re.comp hc
  have h4 : n t = n 0 := PreconnectedSpace.constant inferInstance h3
  have h5 := hn 0
  have h6 := hn t
  rw [radialCoverTip_zero hA'.cont (hA'.gen0 0), radialCoverTip_zero hA.cont (hA.gen0 0), hW] at h5
  have h7 : ((n 0 : ℤ) : ℂ) = 0 := by rw [← h5]; push_cast; simp
  rw [h4, h7, div_eq_zero_iff] at h6
  rcases h6 with h6 | h6
  · linear_combination h6
  · exact absurd h6 hp

theorem lift_add {r r' : Radial} {c : ℝ} (hA : AllGen r.W) (hA' : AllGen r'.W) (hW : r'.W = fun s => r.W s + c) : liftC r' = liftC r := by
  have h : lc r' = lc r := by
    funext t; show radialCoverTip r'.W t - r'.W 0 = radialCoverTip r.W t - r.W 0
    rw [cover_add hA hA' hW, hW]; push_cast; ring
  unfold liftC liftF; rw [h]

/-- The turned map of logarithms. -/
def trn (c : ℝ) (v : ℂ) : ℂ := v + (c : ℂ) * Complex.I

theorem bk_turn {r r' : Radial} {c : ℝ} (hW : r'.W = fun s => r.W s + c) (Z : BankPair) (s : Side) (v : ℂ) :
    trn c v ∈ bk r' Z s ↔ v ∈ bk r Z s := by
  show wp (-Complex.I * trn c v - r'.W 0) ∈ (Z s).trace ↔ wp (-Complex.I * v - r.W 0) ∈ (Z s).trace
  rw [show -Complex.I * trn c v - r'.W 0 = -Complex.I * v - r.W 0 by
    rw [hW]; unfold trn; push_cast; linear_combination (-(c:ℂ)) * Complex.I_sq]

/-- The harmonic function of a turned word. -/
theorem harm_tw {q : ℝ} (a : CircleWord) (C c : ℝ) (z : ℂ) :
    (tw c a).harmonic q C z = a.harmonic q C (cis (-c) * z) + -(c * (1 + a.total / 2) / Real.sqrt q) := by
  have e : ∀ x, z * cis (-(x + c)) = cis (-c) * z * cis (-x) := fun x => by rw [neg_add, cis_add]; ring
  unfold CircleWord.harmonic
  rw [sum_tw _ (fun i => a.ρ i * a.v i + a.ρ i * c) fun i => by rw [v_tw, ρ_tw]; ring,
    sum_tw _ (fun i => a.ρ i / Real.sqrt q * (1 - cis (-c) * z * cis (-a.v i)).arg) fun i => by rw [v_tw, ρ_tw, e], Finset.sum_add_distrib,
    ← Finset.sum_mul]
  show C - (a.w + c + _) / _ - 2 / _ * (1 - z * cis (-(a.w + c))).arg - _ = _
  rw [e, show ∑ i, a.ρ i = a.total from rfl]
  ring

/-- **The turned path and the turned field.** -/
theorem ker_tw {q β C c : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) :
    diskK q β C (tw c a) = (diskK q β C a).map fun x => (turnA a.data.length c x.1, rot (-c) (-(c * (1 + a.total / 2) / Real.sqrt q)) x.2) :=
  kernel_image hq ha hk (ordered_tw.2 ha) (fun h => hk (killed_tw.1 h)) (N61_3Fin.turns_turnA hq ha c) fun z _ => harm_tw a C c z

/-- The turn as a datum of rays. -/
def tdat (c : ℝ) (m : ℂ → ℝ) : Dat := ⟨dWin, fun z => cis c * z, fun z => cis (-c) * z, fun _ => -c, fun _ => (c : ℂ) * Complex.I, m⟩

theorem tdat_good (c : ℝ) {m : ℂ → ℝ} (hm : properData dWin m) : (tdat c m).Good dWin := by
  have hs : SC (points dWin) := ⟨id, by rw [pD]; exact ⟨differentiableOn_id, bijOn_id _⟩⟩
  have h1 : ∀ x : ℝ, cis (-x) * cis x = 1 := fun x => by rw [← N25_1Fin.cis_add, neg_add_cancel]; simp [cis]
  have hmap : ∀ x : ℝ, MapsTo (fun z => cis x * z) (Metric.ball (0:ℂ) 1) (Metric.ball 0 1) := fun x z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, norm_cis, one_mul]
  have hinv : InvOn (fun z => cis (-c) * z) (fun z => cis c * z) (Metric.ball (0:ℂ) 1) (Metric.ball 0 1) :=
    ⟨fun z _ => by show cis (-c) * (cis c * z) = z; rw [← mul_assoc, h1, one_mul],
      fun z _ => by show cis c * (cis (-c) * z) = z; rw [← mul_assoc, mul_comm (cis c), h1, one_mul]⟩
  refine ⟨⟨hs, hs, by rw [pD]; exact Metric.mem_ball_self one_pos, mul_zero _, (differentiable_id.const_mul _).differentiableOn, ?_, ?_, continuousOn_const,
    fun z _ => ?_⟩, ⟨differentiableOn_const _, fun z _ => ?_, by simp [tdat]⟩, hm⟩
  · show BijOn _ (points dWin) (points dWin); rw [pD]; exact hinv.bijOn (hmap c) (hmap (-c))
  · show InvOn _ _ (points dWin) (points dWin); rw [pD]; exact hinv
  · show ArgOf (-c) (deriv (fun z => cis (-c) * z) z)
    rw [show deriv (fun z : ℂ => cis (-c) * z) z = cis (-c) by simp]
    have h2 := N21_2Fin.argOf_exp_im_copy (((-c : ℝ) : ℂ) * Complex.I)
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
    exact h2
  · show z * Complex.exp ((c:ℂ) * Complex.I) = cis c * z
    rw [mul_comm]; rfl

theorem tcor (p : Seed) (c : ℝ) (w : ℂ) : cor p (tdat c 0).a (tdat c 0).ℓ (tdat c 0).g w = -(c * p.r / fullTurn) := by
  have h : p.A = p.r / fullTurn - p.σ := rfl
  show p.σ * (-c) - p.A * ((c:ℂ) * Complex.I).im - p.b * ((c:ℂ) * Complex.I).re = _
  rw [h, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re, Complex.I_im]
  ring

theorem turn_const {K : ℝ} {p : Seed} (hp : p.sector K) (c w v : ℝ) :
    c * (1 + (CircleWord.reciprocal w v (p.exteriorSeed K).ρ).total / 2) / Real.sqrt K = c * p.r / fullTurn := by
  have hK : 0 < K := by linarith [hp.1]
  have h1 : (p.exteriorSeed K).r = p.r := N46_3Fin.ext_r hp
  have h2 : (p.exteriorSeed K).r = ((p.exteriorSeed K).ρ + 2) * (π / Real.sqrt K) := rfl
  have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  have hpi := Real.pi_ne_zero
  rw [← h1, h2, one_total]
  unfold fullTurn
  field_simp
  ring

/-- **The statement about the banks is kept by a turn.** -/
theorem germ_turn {K : ℝ} {p : Seed} (hp : p.sector K) {V O : Window} {c : Side → Fld O → RayPath} (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O)
    (hV : closure (points V) ⊆ Metric.ball 0 1) (hc : ∀ s, Reads p (s.θ+π) V O (c s)) (hl : ∀ s φ, Ln p V (rayDecode (c s φ)))
    {C w v : ℝ} (ϑ : ℝ) (hgap : w - v ∈ Icc 0 fullTurn)
    (h : ∀ᵐ y ∂diskK K p.b C (CircleWord.reciprocal (w + ϑ) (v + ϑ) (p.exteriorSeed K).ρ), Germ V O c y.1 (-y.2)) :
    ∀ᵐ y ∂diskK K p.b C (CircleWord.reciprocal w v (p.exteriorSeed K).ρ), Germ V O c y.1 (-y.2) := by
  have hK : 0 < K := by linarith [hp.1]
  have hg := hp.2.2.1
  have hq : flowing p.q := ⟨hg.1, N40_2Rep.sector_q_lt hp⟩
  have hρ := (N46_3Fin.ext_good hp).2
  set ρ := (p.exteriorSeed K).ρ with hρd
  set b := CircleWord.reciprocal w v ρ with hb
  have hf : fullTurn = 2 * π := rfl
  have hleg : b.legal := N28_2P3.one_legal hρ (by rw [hf] at hgap; constructor <;> linarith [hgap.1, hgap.2])
  have hleg' : (tw ϑ b).legal := N28_2P3.one_legal (w := w + ϑ) (v := v + ϑ) hρ (by rw [hf] at hgap; constructor <;> linarith [hgap.1, hgap.2])
  have hker := ker_tw (β := p.b) (C := C) (c := ϑ) hK hleg.1 (N24_2Fin.not_killed_of_legal hleg)
  have e0 : CircleWord.reciprocal (w + ϑ) (v + ϑ) ρ = tw ϑ b := rfl
  rw [turn_const hp] at hker
  set d := -(ϑ * p.r / fullTurn) with hd
  have hΨ : Measurable fun x : DiskPair => (turnA b.data.length ϑ x.1, rot (-ϑ) d x.2) :=
    ((measurable_turnA _ _).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
  rw [e0] at h
  have hsp := (N35_2Fin.diskK_spec K p.b C hK).2
  have g1 : ∀ᵐ y ∂diskK K p.b C (tw ϑ b), AllGen y.1.W := by
    have := all_gen (μ := p.b / Real.sqrt K) hK hleg'
    rw [← (hsp _ hleg'.1).1.1] at this; exact ae_of_ae_map measurable_fst.aemeasurable this
  have g2 : ∀ᵐ y ∂diskK K p.b C b, AllGen y.1.W := by
    have := all_gen (μ := p.b / Real.sqrt K) hK hleg
    rw [← (hsp _ hleg.1).1.1] at this; exact ae_of_ae_map measurable_fst.aemeasurable this
  rw [hker] at h g1
  -- the mean of minus the field
  have hm : properData dWin fun z => -b.harmonic K C z := by
    have h0 := N26_4Fin.disk_data
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, by rw [pD]; exact (N21_1.harmonic_harmonic b K C).neg⟩
  have hlaw : (diskK K p.b C b).map (fun y => -y.2) = gffLaw dWin fun z => -b.harmonic K C z := by
    have h1 := (hsp _ hleg.1).1.2
    have hn : Measurable fun T : DiskField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
    rw [← N34_5FinDsk.neg_law N26_4Fin.disk_data.1.2 (by rw [pD]; exact fun z hz => (N21_1.harmonic_harmonic b K C z hz).1.continuousAt.continuousWithinAt), ← h1,
      Measure.map_map hn measurable_snd]; rfl
  have hnm : Measurable fun T : DiskField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  have hD := tdat_good ϑ hm
  have mv : ∀ᵐ y ∂diskK K p.b C b, ∀ s : Side, On (trn ϑ) (rayDecode (c s (restrictField O (-y.2)))).tipLog
      (rayDecode (c s (restrictField O (fldI dWin (fun z => cis (-ϑ) * z) (cor p (tdat ϑ 0).a (tdat ϑ 0).ℓ (tdat ϑ 0).g) 1 (-y.2))))).tipLog
      ((rayDecode (c s (restrictField O (-y.2)))).exitTime V)
      ((rayDecode (c s (restrictField O (fldI dWin (fun z => cis (-ϑ) * z) (cor p (tdat ϑ 0).a (tdat ϑ 0).ℓ (tdat ϑ 0).g) 1 (-y.2))))).exitTime V) := by
    refine ae_all_iff.2 fun s => ?_
    have h1 := mov_fixed hg hq (s.θ+π) hD.ch hD.pr hD.tw (hO _) (hO _) (hc s) (hc s)
    change ∀ᵐ φ ∂gffLaw dWin (fun z => -b.harmonic K C z), _ at h1
    rw [← hlaw] at h1
    exact ae_of_ae_map (hnm.comp measurable_snd).aemeasurable h1
  filter_upwards [ae_of_ae_map hΨ.aemeasurable h, ae_of_ae_map hΨ.aemeasurable g1, g2, mv] with y y1 y2 y3 y4 Z hZ s
  have hW : (turnA b.data.length ϑ y.1).W = fun t => y.1.W t + ϑ := rfl
  have h1 := y1 Z (by rw [lift_add y3 y2 hW]; exact hZ) s
  have hfld : -(rot (-ϑ) d y.2) = fldI dWin (fun z => cis (-ϑ) * z) (cor p (tdat ϑ 0).a (tdat ϑ 0).ℓ (tdat ϑ 0).g) 1 (-y.2) := by
    unfold fldI
    rw [show (fun z => -1 * cor p (tdat ϑ 0).a (tdat ϑ 0).ℓ (tdat ϑ 0).g z) = fun _ => -d by funext z; rw [tcor]; ring]
    have hg0 : Ch (points dWin) (points dWin) (fun z => cis ϑ * z) (fun z => cis (-ϑ) * z) (fun _ => -ϑ) := hD.ch
    have h5 := N34_5FinDsk.pull_neg (U := dWin) (V := dWin) (b := fun _ => -d) hg0.gd hg0.gbij.injOn hg0.gbij.mapsTo continuousOn_const y.2
    simp only [neg_neg] at h5
    exact h5.symm
  change Same (bk _ Z s) (LSet (c s) V (restrictField O (-(rot (-ϑ) d y.2)))) at h1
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

/-- **One mark, with a given start.** -/
theorem one_mark_at {K : ℝ} {p : Seed} (hp : p.sector K) (H : OneMark K p) {V O : Window} {c : Side → Fld O → RayPath} (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O)
    (hV : closure (points V) ⊆ Metric.ball 0 1) (hc : ∀ s, Reads p (s.θ+π) V O (c s)) (hl : ∀ s φ, Ln p V (rayDecode (c s φ)))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ fullTurn) (w : ℝ) : ∃ v : ℝ, w - v ∈ Ioo α β ∧
      ∀ᵐ y ∂diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (CircleWord.reciprocal w v (p.exteriorSeed K).ρ), Germ V O c y.1 (-y.2) := by
  obtain ⟨w', v', h1, h2⟩ := H V O c hO hV hc hl α β hα hαβ hβ
  have e : w - (v' + (w - w')) = w' - v' := by ring
  refine ⟨v' + (w - w'), by rw [e]; exact h1, ?_⟩
  refine germ_turn hp hO hV hc hl (w' - w) (by rw [e]; exact ⟨hα.trans h1.1.le, h1.2.le.trans hβ⟩) ?_
  rwa [show w + (w' - w) = w' by ring, show v' + (w - w') + (w' - w) = v' by ring]

end IGBlueprint.Lib.N72_0Fin.Vis
