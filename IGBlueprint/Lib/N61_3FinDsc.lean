import IGBlueprint.Lib.N61_3FinGeo
import IGBlueprint.Lib.N61_3FinHlf
import IGBlueprint.Lib.N62_1FinDkm
import IGBlueprint.Lib.N51_1FinLst

/-!
# Node 61.3: the comparison field on the disc

`JD K b y`: the radial path of the word `b` read from the disc field `y`. `mg K b`: the law of the field. `Up`: the disc field in the half-plane
with the pole at the gap `g`. `dlt`: the difference of the means of two words, cut off outside a cap. `cmpF`: the comparison field.
`up_law`: in the half-plane `mg K b` is the law of a word. `up_cmp`: the comparison field in the half-plane. `path_word`: the paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology SupercriticalConformalCovariance
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric SupercriticalConformalCovariance
open _root_.IGBlueprint.Lib.N21_3 (Cset)
open IGBlueprint.Lib.N36_2Fin.Rad (rot meas_rot rot_rot bij_turn cis_add)
open IGBlueprint.Lib.N40_2Rep (tw turnA)
open IGBlueprint.Lib.N61_2Fin (sub Drop pos ang pos_mono)
open IGBlueprint.Lib.N33_1Fin (hd dh)
open IGBlueprint.Lib.N49_1Fin (hF hF_dtf dtf_hF hd_mem hd_diff lift2)
open IGBlueprint.Lib.N49_2Fin (rK)

variable {K g m M : ℝ} {p : Prm} {b b' : CircleWord}

/-- The path of the word read from the field. -/
def JD (K : ℝ) (b : CircleWord) (y : DiskField) : Radial := IGBlueprint.jointDisk K 0 ((rK K, b), y)
/-- The law of the field. -/
def mg (K : ℝ) (b : CircleWord) : Measure DiskField := (diskK K 0 (rK K) b).map Prod.snd
/-- The disc field, turned by `c`, in the half-plane with the target `u`. -/
def Uq (K : ℝ) (u : ℂ) (c : ℝ) (y : DiskField) : HField := hF K u (rot (-c) (chi K * c) y)
/-- The disc field in the half-plane. -/
abbrev Up (K g : ℝ) (b : CircleWord) (y : DiskField) : HField := Uq K (up g) (spin b g) y
/-- The difference of the means, cut off outside the cap. -/
def dlt (K g : ℝ) (b b' : CircleWord) (p : Prm) (z : ℂ) : ℝ :=
  (1 - psi p (dh (up g) (cis (-(b.w + g)) * z))) * (b.harmonic K 0 z - b'.harmonic K 0 z)
/-- **The comparison field.** -/
def cmpF (K g : ℝ) (b b' : CircleWord) (p : Prm) (y : DiskField) : DiskField := y - regular dWin (dlt K g b b' p)

/-! ### The fields -/

theorem pull_sub {U V : Window} {f : ℂ → ℂ} {a φ : ℂ → ℝ} (hF : IsConformalBijection f V U) (ha : ContinuousOn a (points V))
    (hφ : ContinuousOn φ (points U)) (h : Fld U) : pullAdd V f a (h - regular U φ) = pullAdd V f a h - regular V fun z => φ (f z) := by
  refine N25_2.fld_ext fun ψ => ?_
  have h1 : ContinuousOn (fun z => φ (f z)) (points V) := hφ.comp hF.1.continuousOn hF.2.mapsTo
  show _ = pullAdd V f a h ψ - regular V (fun z => φ (f z)) ψ
  rw [N9_5Fin.pull_eq hF ha, N9_5Fin.pull_eq hF ha, N25_2.regular_apply (h1.locallyIntegrableOn V.isOpen.measurableSet)]
  show h _ - regular U φ _ + _ = _
  rw [N25_2.regular_apply (hφ.locallyIntegrableOn U.isOpen.measurableSet), ZBConformal.integral_mul_confPushTest]
  ring

theorem harm_cont (b : CircleWord) (K C : ℝ) : ContinuousOn (b.harmonic K C) D := by
  have h1 : ∀ θ : ℝ, ContinuousOn (fun z : ℂ => (1 - z * cis (-θ)).arg) D := fun θ =>
    N49_1Fin.Cu.arg_cont (continuousOn_id.mul continuousOn_const) fun z hz => mem_ball_zero_iff.2 (by
      show ‖z * cis (-θ)‖ < 1
      rw [norm_mul, norm_cis, mul_one]; exact mem_ball_zero_iff.1 hz)
  unfold CircleWord.harmonic
  exact (continuousOn_const.sub (continuousOn_const.mul (h1 _))).sub (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h1 _))

theorem dlt_cont (hg : g ∈ Ioo 0 (2 * π)) (hp : Ok g m M p) : ContinuousOn (dlt K g b b' p) D := by
  have hu := up_mem hg
  refine (continuousOn_const.sub ((psi_smooth hp).continuous.comp_continuousOn ?_)).mul ((harm_cont _ _ _).sub (harm_cont _ _ _))
  unfold dh
  exact ((continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)).continuousOn).div
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn fun z hz => N33_1Fin.one_sub_ne (N36_2Fin.Rad.turn_mem _ hz)

theorem spin_eq (hw : b'.w = b.w) (g : ℝ) : spin b' g = spin b g := by unfold spin; rw [hw]

theorem cis_spin (b : CircleWord) (g : ℝ) : cis (spin b g) = cis (-(b.w + g)) := by
  rw [show spin b g = -(b.w + g) + 2 * π by unfold spin; ring, cis_add, N49_1Fin.cis_two_pi, mul_one]

/-- What is used of the word of `wordPair`. -/
structure Wp (K g : ℝ) (b : CircleWord) (w : Word) : Prop where
  br : w.branching K
  L : ∀ i, ∃ k, g < b.gap k ∧ w.xL i = pos (up g) (b.gap k - g)
  R : ∀ i, ∃ k, b.gap k < g ∧ w.xR i = pos (up g) (b.gap k + 2 * π - g)
  dr : Dr (w.circular K (up g)) (tw (spin b g) b)

theorem exists_wp (hK : narrow K) (hb : Wd K b) (hg : g ∈ Ioo 0 (2 * π)) (hne : ∀ i, b.gap i ≠ g) : ∃ w, Wp K g b w := by
  obtain ⟨w, h1, ⟨h2, h3⟩, h4, -⟩ := wordPair hK hb hg hne
  exact ⟨w, h1, h2, h3, h4⟩

theorem Wp.bw {w : Word} (h : Wp K g b w) (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π) (hmem : ∀ i, b.gap i ∈ Icc m M) : Bw g m M w := by
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  refine ⟨h.br.1.1, fun i => ?_, fun i => ?_⟩
  · obtain ⟨k, h1, h2⟩ := h.L i
    rw [h2]
    rcases (hmem k).2.eq_or_lt with h3 | h3
    · rw [h3]
    · exact (pos_mono (up_mem hg') ⟨by linarith, by linarith [hg'.1]⟩ ⟨by linarith, by linarith [hg'.1]⟩ (by linarith)).le
  · obtain ⟨k, h1, h2⟩ := h.R i
    rw [h2]
    rcases (hmem k).1.eq_or_lt with h3 | h3
    · rw [h3]
    · exact (pos_mono (up_mem hg') ⟨by linarith [hg'.2], by linarith [hg.1]⟩ ⟨by linarith [hg'.2], by linarith⟩ (by linarith)).le

theorem Wp.harm {w : Word} (h : Wp K g b w) (hK0 : 0 < K) (hb : Wd K b) (hg : g ∈ Ioo 0 (2 * π)) {z : ℂ} (hz : z ∈ H) :
    b.harmonic K 0 (cis (-spin b g) * hd (up g) z) = w.mean K z +
      (-chi K * (π / 2 - 2 * (1 - hd (up g) z).arg) - rK K - chi K * spin b g) := by
  have hu := up_mem hg
  obtain ⟨e, he⟩ := h.dr
  have h1 := N62_1Fin.Dk.mean_disk h.br.1.1 hK0 hu (hd_mem hu hz)
  have h2 : N62_1Fin.Dk.diskChart (up g) (hd (up g) z) = z := N33_1Fin.dh_hd hu (N49_1Fin.star_ne hu hz)
  rw [h2, N51_1Fin.const_val hK0 h.br.1.1 hu, ← harm_sub he, harm_turnA hK0 hb.tot] at h1
  have h3 : ∀ C ζ, b.harmonic K C ζ = C + b.harmonic K 0 ζ := fun C ζ => by unfold CircleWord.harmonic; ring
  rw [h3, mul_comm π (K - 5)] at h1
  unfold rK
  linarith

/-- **The comparison field in the half-plane.** -/
theorem up_cmp {w w' : Word} (hK0 : 0 < K) (hb : Wd K b) (hb' : Wd K b') (hw : b'.w = b.w) (h : Wp K g b w) (h' : Wp K g b' w')
    (hg : g ∈ Ioo 0 (2 * π)) (hp : Ok g m M p) (y : DiskField) :
    Up K g b (cmpF K g b b' p y) = Up K g b y - regular hWin (cutD p w w' K) := by
  have hu := up_mem hg
  have hd1 : ContinuousOn (dlt K g b b' p) (points dWin) := by rw [N33_1Fin.points_dWin]; exact dlt_cont hg hp
  have hd2 : ContinuousOn (fun z => dlt K g b b' p (cis (-spin b g) * z)) (points dWin) :=
    hd1.comp (bij_turn _).1.continuousOn (bij_turn _).2.mapsTo
  unfold Up Uq cmpF rot hF
  rw [pull_sub (bij_turn _) continuousOn_const hd1, pull_sub (N51_1Fin.hd_conf hu) (lift2 K hu) hd2]
  congr 1
  refine N29_12Fin.regular_congr fun z hz => ?_
  have hz : z ∈ H := hz
  show dlt K g b b' p (cis (-spin b g) * hd (up g) z) = _
  have h1 : cis (-(b.w + g)) * (cis (-spin b g) * hd (up g) z) = hd (up g) z := by
    rw [← cis_spin, ← mul_assoc, N36_2Fin.Rad.cis_mul_neg, one_mul]
  have h2 := h'.harm hK0 hb' hg hz
  rw [spin_eq hw] at h2
  unfold dlt cutD
  rw [h1, N33_1Fin.dh_hd hu (N49_1Fin.star_ne hu hz), h.harm hK0 hb hg hz, h2]
  ring

/-! ### The kernels -/

theorem path_ae (hK0 : 0 < K) (hb : b.legal) : ∀ᵐ x ∂diskK K 0 (rK K) b, JD K b x.2 = x.1 :=
  ((Lib.jointDisk_spec (b := 0) hK0).2 (rK K) b hb).2

theorem meas_JD (hK0 : 0 < K) (b : CircleWord) : Measurable (JD K b) :=
  (Lib.jointDisk_spec (b := 0) hK0).1.comp measurable_prodMk_left

/-- What holds under the kernel holds for the field and its path. -/
theorem mg_ae (hK0 : 0 < K) (hb : b.legal) {P : DiskPair → Prop} (h : ∀ᵐ x ∂diskK K 0 (rK K) b, P x) : ∀ᵐ y ∂mg K b, P (JD K b y, y) := by
  have hm : Measurable fun y : DiskField => (JD K b y, y) := (meas_JD hK0 b).prodMk measurable_id
  have e : diskK K 0 (rK K) b = (mg K b).map fun y => (JD K b y, y) := by
    unfold mg
    rw [Measure.map_map hm measurable_snd]
    refine (Measure.map_id.symm).trans (Measure.map_congr ?_)
    filter_upwards [path_ae hK0 hb] with x hx
    show x = (JD K b x.2, x.2)
    rw [hx]
  rw [e] at h
  exact ae_of_ae_map hm.aemeasurable h

theorem legal_tw (hb : b.legal) (c : ℝ) : (tw c b).legal := by
  refine ⟨N40_2Rep.ordered_tw.2 hb.1, fun x hx => ?_⟩
  rw [N40_2Rep.sum_tw _ (fun i => if b.gap i ≤ x then b.ρ i else 0) fun i => by rw [N40_2Rep.gap_tw, N40_2Rep.ρ_tw],
    N40_2Rep.sum_tw _ (fun i => if x ≤ b.gap i then b.ρ i else 0) fun i => by rw [N40_2Rep.gap_tw, N40_2Rep.ρ_tw]]
  exact hb.2 x hx

theorem ae_cset (hK0 : 0 < K) (hb : b.legal) (C : ℝ) : ∀ᵐ x ∂diskK K 0 C b, x.1 ∈ Cset :=
  N24_2Fin.ae_pair ((N35_2Fin.diskK_spec K 0 C hK0).2 _ hb.1).1.1 (RepDisk.ae_cont (q := K) (μ := 0 / Real.sqrt K) hK0 hb.1)

/-- The law of the field of the word. -/
theorem word_law {w : Word} {u : ℂ} {c : ℝ} (hK : narrow K) (hb : Wd K b) (hw : w.branching K) (hd : Dr (w.circular K u) (tw c b)) (hu : u ∈ H) :
    mg K (w.circular K u) = (mg K b).map (rot (-c) (chi K * c)) ∧
    ∀ᵐ y ∂mg K b, ∀ t, (JD K (w.circular K u) (rot (-c) (chi K * c) y)).W t = (JD K b y).W t + c := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨e, he⟩ := hd
  have hc := (N35_3.circular35 K w hK.1 hw _ hu).1
  have hm2 := meas_rot (-c) (chi K * c)
  have k1 := ker_sub hK0 (q := K) (β := 0) he hc.1 (N24_1Fin.not_killed_of_legal hc) (rK K)
  have k2 := ker_turn hK0 (β := 0) hb.legal.1 (N24_1Fin.not_killed_of_legal hb.legal) hb.tot (rK K) c
  have m1 : Measurable fun x : DiskPair => (sub' e x.1, x.2) := ((measurable_sub' e).comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun x : DiskPair => (turnA b.data.length c x.1, rot (-c) (chi K * c) x.2) :=
    ((N40_2Rep.measurable_turnA _ _).comp measurable_fst).prodMk (hm2.comp measurable_snd)
  have e1 : mg K (w.circular K u) = (mg K b).map (rot (-c) (chi K * c)) := by
    have a1 := congrArg (Measure.map Prod.snd) k1
    have a2 := congrArg (Measure.map Prod.snd) k2
    rw [Measure.map_map measurable_snd m1] at a1
    rw [Measure.map_map measurable_snd m2] at a2
    refine a1.symm.trans (a2.trans ?_)
    unfold mg
    rw [Measure.map_map hm2 measurable_snd]
    rfl
  have hl := legal_tw hb.legal c
  have p1 := path_ae hK0 hl
  have p2 := p1
  rw [k1] at p1
  rw [k2] at p2
  have q1 := mg_ae hK0 hc ((ae_of_ae_map m1.aemeasurable p1).and (ae_cset hK0 hc _))
  rw [e1] at q1
  have q1 := ae_of_ae_map hm2.aemeasurable q1
  have q2 := mg_ae hK0 hb.legal (ae_of_ae_map m2.aemeasurable p2)
  refine ⟨e1, ?_⟩
  filter_upwards [q1, q2] with y h1 h2 t
  obtain ⟨h1, h3⟩ := h1
  have h1 : JD K (tw c b) (rot (-c) (chi K * c) y) = sub' e (JD K (w.circular K u) (rot (-c) (chi K * c) y)) := h1
  have h2 : JD K (tw c b) (rot (-c) (chi K * c) y) = turnA b.data.length c (JD K b y) := h2
  rw [sub'_eq h3] at h1
  exact congrArg (fun r : Radial => r.W t) (h1.symm.trans h2)

theorem meas_uq {u : ℂ} (hu : u ∈ H) (c : ℝ) : Measurable (Uq K u c) :=
  (N9_5Fin.meas_pull (N51_1Fin.hd_conf hu) (lift2 K hu)).comp (meas_rot _ _)

/-- **The law in the half-plane.** -/
theorem uq_law {w : Word} {u : ℂ} {c : ℝ} (h35 : Open35_3) (hK : narrow K) (hb : Wd K b) (hw : w.branching K)
    (hd : Dr (w.circular K u) (tw c b)) (hu : u ∈ H) :
    (mg K b).map (Uq K u c) = w.field K ∧ ∀ᵐ y ∂mg K b, ∀ t, (radialTarget K w u (Uq K u c y)).W t = (JD K b y).W t + c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hm1 : Measurable (hF K u) := N9_5Fin.meas_pull (N51_1Fin.hd_conf hu) (lift2 K hu)
  have hC : w.diskConstant K u = rK K := by rw [N51_1Fin.const_val hK0 hw.1.1 hu]; unfold rK; ring
  obtain ⟨a1, a2⟩ := N51_1Fin.pr_law h35 hK hw hu
  rw [hC] at a2
  obtain ⟨e1, e2⟩ := word_law hK hb hw hd hu
  have a3 : (w.field K).map (diskTargetField K u) = mg K (w.circular K u) := by
    unfold mg
    rw [← a2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable a1]
    rfl
  refine ⟨?_, e2.mono fun y hy t => ?_⟩
  · unfold Uq
    rw [← Function.comp_def, ← Measure.map_map hm1 (meas_rot _ _), ← e1, ← a3,
      AEMeasurable.map_map_of_aemeasurable hm1.aemeasurable (show AEMeasurable (diskTargetField K u) (w.field K) from
        measurable_snd.comp_aemeasurable a1)]
    refine (Measure.map_congr (Eventually.of_forall fun g => ?_)).trans Measure.map_id
    exact hF_dtf K hu g
  · rw [← hy t]
    show (IGBlueprint.jointDisk K 0 ((w.diskConstant K u, w.circular K u), diskTargetField K u (Uq K u c y))).W t = _
    unfold Uq
    rw [dtf_hF K hu, hC]; rfl

theorem meas_up (hg : g ∈ Ioo 0 (2 * π)) : Measurable (Up K g b) := meas_uq (up_mem hg) _

theorem up_law {w : Word} (h35 : Open35_3) (hK : narrow K) (hb : Wd K b) (h : Wp K g b w) (hg : g ∈ Ioo 0 (2 * π)) :
    (mg K b).map (Up K g b) = w.field K ∧
    ∀ᵐ y ∂mg K b, ∀ t, (radialTarget K w (up g) (Up K g b y)).W t = (JD K b y).W t + spin b g :=
  uq_law h35 hK hb h.br h.dr (up_mem hg)

/-- **The law of the comparison field.** -/
theorem cmp_equiv (h35 : Open35_3) (hK : narrow K) (hb : Wd K b) (hb' : Wd K b') (hw : b'.w = b.w) (hg : g ∈ Ioo m M) (hm : 0 < m)
    (hM : M < 2 * π) (hmem : ∀ i, b.gap i ∈ Icc m M) (hmem' : ∀ i, b'.gap i ∈ Icc m M) (hne : ∀ i, b.gap i ≠ g) (hne' : ∀ i, b'.gap i ≠ g)
    (hp : Ok g m M p) : Equivalent ((mg K b).map (cmpF K g b b' p)) (mg K b') := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  have hu := up_mem hg'
  obtain ⟨w, h⟩ := exists_wp hK hb hg' hne
  obtain ⟨w', h'⟩ := exists_wp hK hb' hg' hne'
  have hdt : Measurable (diskTargetField K (up g)) := N9_5Fin.meas_pull (N51_1Fin.dh_conf hu) (by
    rw [N33_1Fin.points_dWin]; exact N49_1Fin.lift1 K)
  have hDn := (meas_rot (spin b g) (-(chi K * spin b g))).comp hdt
  have hinv : ∀ y, rot (spin b g) (-(chi K * spin b g)) (diskTargetField K (up g) (Up K g b y)) = y := fun y => by
    unfold Up Uq; rw [dtf_hF K hu, rot_rot]
  have hcm : Measurable (cmpF K g b b' p) := N25_2.measurable_sub_fld (W := dWin) _
  have hs : Measurable fun T : HField => T - regular hWin (cutD p w w' K) := N25_2.measurable_sub_fld (W := hWin) _
  have e0 : Up K g b' = Up K g b := by unfold Up; rw [spin_eq hw]
  have h1 := cmp_law (h.bw hg hm hM hmem) (h'.bw hg hm hM hmem') hp K
  have h2 := N25_2.equivalent_map hDn h1
  have e1 : (mg K b).map (cmpF K g b b' p) = ((w.field K).map fun T => T - regular hWin (cutD p w w' K)).map
      (rot (spin b g) (-(chi K * spin b g)) ∘ diskTargetField K (up g)) := by
    rw [← (up_law h35 hK hb h hg').1, Measure.map_map hs (meas_up hg'), Measure.map_map hDn (hs.comp (meas_up hg'))]
    congr 1; funext y
    simp only [Function.comp_apply]
    rw [← up_cmp hK0 hb hb' hw h h' hg' hp, hinv]
  have e2 : mg K b' = (w'.field K).map (rot (spin b g) (-(chi K * spin b g)) ∘ diskTargetField K (up g)) := by
    rw [← (up_law h35 hK hb' h' hg').1, Measure.map_map hDn (meas_up hg'), e0]
    refine Measure.map_id.symm.trans (congrArg (fun f => Measure.map f _) (funext fun y => (hinv y).symm))
  rw [e1, e2]
  exact h2

end IGBlueprint.Lib.N61_3Fin
