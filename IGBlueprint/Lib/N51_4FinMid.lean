import IGBlueprint.Lib.N57_2FinInB
import IGBlueprint.Lib.N49_2FinMkrMkv
import IGBlueprint.Lib.N49_2FinNstRec

/-!
# Node 51.4: a word with all marks at one angle

The text of `N57_2FinInA` for marks at any angle `x` beside the driver. `radial_mid`: turn and keep one mark; the law is the law of a word with one
mark. `ker_mid`: the same for the kernel. `law_mid`, `path_mid`: under the kernel at such a word the turned field, moved to the half-plane, has the
law of the plain half-plane, and the plain path read from it is the turned path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N49_1Fin (ow sum_ow ordered_ow harm_ow tw ow_eq cq nf hF hFm meas_hFm sn_eq al_mem harm_turn harm_tw ker_tw rot_zero)
open IGBlueprint.Lib.N49_2Fin (km km' km'_eq km_V cont_km measurable_km' kmQ measurable_kmQ past_km poisson_km)
open IGBlueprint.Lib.N36_2Fin.Rad (live_one rot cis_add chi_eq cw rcw tc cc mk' measurable_mk' meas_rot ae_rd Tp live_rcw)
open IGBlueprint.Lib.N57_2Fin (live_same kernel_ae TurnsAe)

variable {K c q μ β x : ℝ} {r : Radial} {d : CircleWord}

/-- All marks of the word are at the angle `x`. -/
structure Mid (K x : ℝ) (d : CircleWord) : Prop where
  mem : x ∈ Icc 0 (2 * π)
  off : ∀ i, d.offset i = 0
  tot : d.total = K - 6
  gap : ∀ i, d.gap i = x

theorem Mid.v (h : Mid K x d) (i : d.Idx) : d.v i = d.w + x := by
  have h1 := h.gap i
  unfold CircleWord.gap at h1
  rw [h.off, add_zero] at h1
  linarith

theorem Mid.ord (h : Mid K x d) : d.ordered :=
  ⟨fun i j _ => by rw [h.gap, h.gap], fun i => by rw [h.gap]; exact h.mem⟩

theorem Mid.live (hK : narrow K) (h : Mid K x d) : ¬d.killed :=
  live_same (fun i j => by rw [h.gap, h.gap]) (by rw [h.tot]; linarith [hK.1])

/-- The word with one mark, from the word of the fusion. -/
abbrev om (x : ℝ) (d : CircleWord) (c K : ℝ) : CircleWord := ow d.w (d.w + x) c K

theorem om_gap (h : Mid K x d) : d.w + x - d.w ∈ Icc 0 (2 * π) := by rw [add_sub_cancel_left]; exact h.mem

variable (k : d.Idx)

theorem gap_mid (h : Mid K x d) (j : (om x d c K).Idx) : (km k c r).gap (om x d c K) j = r.gap d k := by
  have : j = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst this
  funext t
  show r.V k t + (c - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - (r.W t + c) = r.V k t + d.offset k - r.W t
  rw [h.off]; push_cast; ring

theorem force_mid (h : Mid K x d) {t : ℝ≥0} (hr : ∀ i, cotInt (r.gap d i) t = cotInt (r.gap d k) t) :
    ∑ j, (om x d c K).ρ j * cotInt ((km k c r).gap (om x d c K) j) t = ∑ j, d.ρ j * cotInt (r.gap d j) t := by
  rw [sum_ow, gap_mid k h]
  simp only [hr]
  rw [← Finset.sum_mul]
  exact congrArg (· * _) h.tot.symm

theorem solves_mid (hK : narrow K) (h : Mid K x d) {B : Angle} (hs : r.solves q μ d B) : (km k c r).solves q μ (om x d c K) B := by
  have hsame := fun (i j : d.Idx) (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ r.life) => N21_1Pair.radial_same_gap_persist hs (i := i) (j := j)
    (by rw [h.gap, h.gap]) t ht
  have hcot := fun (i j : d.Idx) (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ r.life) => N21_1Pair.radial_cotInt_eq_of_same_gap hs (i := i) (j := j)
    (by rw [h.gap, h.gap]) ht
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hs
  have hc := cont_km (i := k) (c := c) (r := r) ⟨h1, h2⟩
  have hK4 := hK.1
  refine ⟨⟨hc.1, hc.2, fun j hj => km_V (by have : 1 ≤ j := hj; omega), fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h6, h7⟩ := h4 t ht
    refine ⟨congrArg (· + c) h6, fun j => ?_⟩
    show (if j = 0 then _ else _) = if j = 0 then _ else _
    rw [h7 k]; rfl
  · obtain ⟨h6, h7, h8, h10⟩ := h5 t ht
    have hsib : N35_2Fin.Sib d (r.atCut d t) := N35_2Fin.sib_atCut (N35_2Fin.sib_refl d) r t
    have h9 : r.V k t - r.W t ∈ Icc 0 (2 * π) := by
      have h9 := h6.2 (hsib.lab k)
      rw [N35_2Fin.cut_gap hsib] at h9
      have e : r.gap d k t = r.V k t + d.offset k - r.W t := rfl
      rwa [e, h.off, add_zero] at h9
    refine ⟨?_, ?_, fun j => ⟨?_, ?_⟩, ?_⟩
    · exact ordered_ow (c := c) h9
    · refine iff_of_false (live_one hK4 _ _) fun he => live_same (fun i j => ?_) ?_ (h7.2 he)
      · obtain ⟨i, rfl⟩ := hsib.lab.surjective i
        obtain ⟨j, rfl⟩ := hsib.lab.surjective j
        rw [N35_2Fin.cut_gap hsib, N35_2Fin.cut_gap hsib]; exact hsame i j t ht
      · rw [hsib.total_eq, h.tot]; linarith
    · rw [gap_mid k h]; exact (h8 _).1
    · rw [gap_mid k h]
      have hj : j = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst hj
      have h11 := (h8 k).2
      rw [h.v] at h11
      show r.V k t + (c - 2 * π) = d.w + x + (c - 2 * π) + _
      rw [h11]; ring
    · rw [force_mid k h fun i => hcot i k t ht]
      show r.W t + c = d.w + c + _ + _ - _
      rw [h10]; ring

theorem radial_mid (hq : 0 < q) (hK : narrow K) (h : Mid K x d) : radial q μ (om x d c K) = (radial q μ d).map (km' k c) := by
  obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := μ) hq h.ord (h.live hK)
  refine N21_1Pair.radialLaw_unique hq (N40_2Rep.radial_spec hq (ordered_ow (om_gap h))) ⟨⟨_, _, P⟩, F, km' k c ∘ X, _, ⟨hP,
    (measurable_km' _ c).comp hX, hB, fun t => ?_, ?_⟩, ((measurable_km' _ c).comp hX).aemeasurable, ?_⟩
  · have : (fun ω => (km' k c (X ω)).past t) = kmQ k c ∘ fun ω => (X ω).past t := by
      funext ω; rw [km'_eq (hXc ω), past_km]; rfl
    show Measurable[F t] (fun ω => (km' k c (X ω)).past t)
    rw [this]; exact (measurable_kmQ _ c).comp (hA t)
  · filter_upwards [hs] with ω hω
    show (km' k c (X ω)).solves _ _ _ _
    rw [km'_eq (hXc ω)]; exact solves_mid k hK h hω
  · rw [← hL, Measure.map_map (measurable_km' _ c) hX]

/-- Along almost every path the marks stay at one angle, and the path lives for all times. -/
theorem same_mid (hq : 0 < q) (hK : narrow K) (h : Mid K x d) : ∀ᵐ r ∂radial q μ d, r ∈ Cset ∧ r.life = ⊤ ∧
    ∀ (i j : d.Idx) (t : ℝ≥0), r.gap d i t = r.gap d j t := by
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := μ) hq h.ord (h.live hK)
  rw [← hL]
  refine N21_1Pair.ae_radial_of_experiment hX.2.1 hXc ?_
  filter_upwards [hX.2.2.2.2] with ω hω
  have hsame := fun (i j : d.Idx) (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ (X ω).life) => N21_1Pair.radial_same_gap_persist hω (i := i) (j := j)
    (by rw [h.gap, h.gap]) t ht
  have hl : (X ω).life = ⊤ := by
    by_contra hne
    have ht : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hne
    have h1 := (hω.2 _ ht.le).2.1.2 ht
    have hsib : N35_2Fin.Sib d ((X ω).atCut d (X ω).life.toNNReal) := N35_2Fin.sib_atCut (N35_2Fin.sib_refl d) _ _
    refine live_same (fun i j => ?_) ?_ h1
    · obtain ⟨i, rfl⟩ := hsib.lab.surjective i
      obtain ⟨j, rfl⟩ := hsib.lab.surjective j
      rw [N35_2Fin.cut_gap hsib, N35_2Fin.cut_gap hsib]; exact hsame i j _ ht.le
    · rw [hsib.total_eq, h.tot]; linarith [hK.1]
  exact ⟨hXc ω, hl, fun i j t => hsame i j t (by rw [hl]; exact le_top)⟩

/-- **The common gap takes each value inside `(0, 2π)`.** -/
theorem hits_mid (hK : narrow K) (h : Mid K x d) (k : d.Idx) {ℓ : ℝ} (hℓ : ℓ ∈ Ioo 0 (2*π)) :
    ∀ᵐ r ∂radial K (0 / √K) d, ∃ t, r.gap d k t = ℓ := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hq : 0 < √K := Real.sqrt_pos.2 hK0
  have hκ : 0 ≤ (K - 4) / 2 := by linarith [hK.1]
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := 0 / √K) hK0 h.ord (h.live hK)
  have hs1 := same_mid (μ := 0 / √K) hK0 hK h
  rw [← hL] at hs1 ⊢
  refine N21_1Pair.ae_radial_of_experiment hX.2.1 hXc ?_
  set M := 2*π + (K - 4)/2 * |Real.cot (ℓ/2)|
  have i1 := N49_2Fin.ae_incr hX.2.2.1 (O := {x | M < -(√K * x)}) (isOpen_lt continuous_const (by fun_prop)) ⟨-((|M|+1)/√K), by
    show M < -(√K * -((|M|+1)/√K)); rw [mul_neg, neg_neg, mul_div_cancel₀ _ hq.ne']; linarith [le_abs_self M]⟩
  have i2 := N49_2Fin.ae_incr hX.2.2.1 (O := {x | M < √K * x}) (isOpen_lt continuous_const (by fun_prop)) ⟨(|M|+1)/√K, by
    show M < √K * ((|M|+1)/√K); rw [mul_div_cancel₀ _ hq.ne']; linarith [le_abs_self M]⟩
  filter_upwards [hX.2.2.2.2, i1, i2, ae_of_ae_map hX.2.1.aemeasurable hs1] with ω hω j1 j2 hs
  have hall : ∀ t : ℝ≥0, (t:ℝ≥0∞) ≤ (X ω).life := fun t => by rw [hs.2.1]; exact le_top
  have hcot := fun (t : ℝ≥0) (i : d.Idx) => N21_1Pair.radial_cotInt_eq_of_same_gap hω (i := i) (j := k) (by rw [h.gap, h.gap]) (hall t)
  have hz : cotInt ((X ω).gap d k) 0 = 0 := intervalIntegral.integral_same
  have hB : N21_1Pair.codeNoise 0 ω = 0 := N21_1Pair.codeNoise_zero ω
  have he : ∀ t, (X ω).gap d k t = x - √K * N21_1Pair.codeNoise t ω + (K - 4)/2 * cotInt ((X ω).gap d k) t := fun t => by
    obtain ⟨-, -, h8, h10⟩ := hω.2 t (hall t)
    have h11 := (h8 k).2
    have h12 : ∑ j, d.ρ j * cotInt ((X ω).gap d j) t = (K - 6) * cotInt ((X ω).gap d k) t := by
      simp only [hcot t]
      rw [← Finset.sum_mul]; exact congrArg (· * _) h.tot
    rw [h12] at h10
    show (X ω).V k t + d.offset k - (X ω).W t = _
    rw [h11, h10, h.v, h.off]; ring
  refine N49_2Fin.path_hits (σ := √K) (κ := (K-4)/2) (X := (X ω).gap d k) (B := fun t => N21_1Pair.codeNoise t ω) hκ
    ((((hXc ω).2 _).add continuous_const).sub (hXc ω).1) (fun t => ?_) (fun t => ((hω.2 t (hall t)).2.2.1 k).1) (fun t => ?_) hℓ j1 j2
  · have hsib : N35_2Fin.Sib d ((X ω).atCut d t) := N35_2Fin.sib_atCut (N35_2Fin.sib_refl d) _ _
    have h9 := (hω.2 t (hall t)).1.2 (hsib.lab k)
    rwa [N35_2Fin.cut_gap hsib] at h9
  · rw [he 0, hB, hz, he t]; ring

theorem turns_mid (hq : 0 < q) (hK : narrow K) (h : Mid K x d) (k : d.Idx) : TurnsAe q β c d (om x d c K) (km' k c) := by
  refine ⟨measurable_km' _ c, radial_mid k hq hK h, (same_mid hq hK h).mono fun r ⟨hr, _, hs⟩ => ⟨fun t => ?_, fun t w => ?_, ?_⟩⟩
  · rw [km'_eq hr]
    unfold Radial.innovation
    rw [force_mid k h fun i => by rw [show r.gap d i = r.gap d k from funext (hs i k)]]
    show (r.W t + c - (d.w + c) + _) / _ - _ = (r.W t - d.w + _) / _ - _
    ring
  · rw [km'_eq hr, poisson_km]
  · rw [km'_eq hr]; rfl

/-! ### The kernel -/

theorem harm_mid (h : Mid K x d) (C : ℝ) (z : ℂ) : d.harmonic K C z = (tw d.w d.w (d.w + x) (d.w + 2*π) K).harmonic K C z := by
  rw [harm_tw]
  unfold CircleWord.harmonic
  simp only [h.v]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, show ∑ i, d.ρ i = K - 6 from h.tot]

/-- **The kernel at a word with all marks at one angle**, turned such that the marks are at `2π`. -/
theorem ker_mid (hK : narrow K) (h : Mid K x d) (k : d.Idx) :
    diskK K 0 (cc K) (rcw 0 ((d.w + (2*π - (d.w + x))) / 2) K) =
      (diskK K 0 (cq K) d).map fun y => (km' k (2*π - (d.w + x)) y.1, nf K (2*π - (d.w + x)) y.2) := by
  have hK0 : 0 < K := by linarith [hK.1]
  rw [← ow_eq]
  exact kernel_ae hK0 h.ord (h.live hK) (ordered_ow (om_gap h)) (live_one hK.1 _ _) (turns_mid hK0 hK h k) fun z _ => by
    rw [harm_mid h]; exact harm_turn hK.1 z

theorem cont_mid (hK : narrow K) (h : Mid K x d) (C : ℝ) : ∀ᵐ y ∂diskK K 0 C d, y.1 ∈ Cset := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h3 := ((N35_2Fin.diskK_spec K 0 C hK0).2 _ h.ord).1.1
  have h4 := RepDisk.ae_cont (q := K) (μ := 0 / Real.sqrt K) hK0 h.ord
  rw [← h3] at h4
  exact ae_of_ae_map measurable_fst.aemeasurable h4

/-- **The path after the cut.** -/
theorem path_mid (hK : narrow K) (h : Mid K x d) (hx : x ∈ Ioo 0 (2*π)) (k : d.Idx) : ∀ᵐ y ∂diskK K 0 (cq K) d,
    let c := 2*π - (d.w + x)
    let r' := IGBlueprint.jointDisk K 0 ((tc K ((d.w + c) / 2), cw ((d.w + c) / 2) K), nf K c y.2)
    r' ∈ Cset ∧ y.1 ∈ Cset ∧ ∀ t, r'.W t = y.1.W t + c := by
  have hm : d.w + x - d.w ∈ Ioo 0 (2*π) := by rwa [add_sub_cancel_left]
  have h1 := ae_rd (θ := 0) hK.1 (al_mem hm)
  rw [ker_mid hK h k] at h1
  have hme : Measurable fun y : DiskPair => (km' k (2*π - (d.w + x)) y.1, nf K (2*π - (d.w + x)) y.2) :=
    ((measurable_km' _ _).comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
  filter_upwards [ae_of_ae_map hme.aemeasurable h1, cont_mid hK h (cq K)] with y h2 h3
  have e : Tp K ((0, (d.w + (2*π - (d.w + x))) / 2), nf K (2*π - (d.w + x)) y.2) =
      IGBlueprint.jointDisk K 0 ((tc K ((d.w + (2*π - (d.w + x))) / 2), cw ((d.w + (2*π - (d.w + x))) / 2) K), nf K (2*π - (d.w + x)) y.2) := by
    show IGBlueprint.jointDisk K 0 (_, rot 0 (-(chi K * 0)) _) = _
    rw [rot_zero _ rfl (by ring)]
  refine ⟨e ▸ h2.1, h3, fun t => ?_⟩
  have h4 := (h2.all t).1
  rw [km'_eq h3] at h4
  rw [← e]
  have h4 : y.1.W t + (2*π - (d.w + x)) = (Tp K ((0, (d.w + (2*π - (d.w + x))) / 2), nf K (2*π - (d.w + x)) y.2)).W t + 0 := h4
  linarith

/-- **The field after the cut.** -/
theorem law_mid (h35 : Open35_3) (hK : narrow K) (h : Mid K x d) (hx : x ∈ Ioo 0 (2*π)) (k : d.Idx) {y : ℂ} (hy : y ∈ H)
    (ha : y.arg = (d.w + (2*π - (d.w + x))) / 2) :
    (diskK K 0 (cq K) d).map (fun z => hF K y (nf K (2*π - (d.w + x)) z.2)) = N49_1Fin.J K := by
  have hm : d.w + x - d.w ∈ Ioo 0 (2*π) := by rwa [add_sub_cancel_left]
  have ho' : (tw d.w d.w (d.w + x) (d.w + 2*π) K).ordered := by
    have g0 : (tw d.w d.w (d.w + x) (d.w + 2*π) K).gap ⟨0, by simp [tw]⟩ = 0 := by
      show d.w + 2*π*((0:ℤ):ℝ) - d.w = 0; push_cast; ring
    have g1 : (tw d.w d.w (d.w + x) (d.w + 2*π) K).gap ⟨1, by simp [tw]⟩ = x := by
      show d.w + x + 2*π*((0:ℤ):ℝ) - d.w = _; push_cast; ring
    have g2 : (tw d.w d.w (d.w + x) (d.w + 2*π) K).gap ⟨2, by simp [tw]⟩ = 2*π := by
      show d.w + 2*π + 2*π*((0:ℤ):ℝ) - d.w = _; push_cast; ring
    have hp := Real.pi_pos
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [tw, List.length_cons, List.length_nil] at hi hj
      have hij : i ≤ j := hij
      interval_cases i <;> interval_cases j <;> first | omega | (simp only [g0, g1, g2]; linarith [hx.1, hx.2])
    · rintro ⟨i, hi⟩
      simp only [tw, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp only [g0, g1, g2] <;> constructor <;> linarith [hx.1, hx.2]
  have h1 := N49_1Fin.rest_law h35 hK.1 ho' hm hy ha
  have hn : ∀ c, Measurable fun y : DiskPair => nf K c y.2 := fun c => (meas_rot _ _).comp measurable_snd
  have hh : Measurable (hF K y) := by
    have h1 := (meas_hFm K).comp (measurable_prodMk_right (y := y))
    have : hF K y = hFm K ∘ fun x => (x, y) := by funext x; show _ = hF K (N49_1Fin.sn y) x; rw [sn_eq hy]
    rw [this]; exact h1
  have a1 : (diskK K 0 (cq K) d).map (fun y => nf K (2*π - (d.w + x)) y.2) =
      (diskK K 0 (cq K) (tw d.w d.w (d.w + x) (d.w + 2*π) K)).map (fun y => nf K (2*π - (d.w + x)) y.2) := by
    have b1 := congrArg (Measure.map Prod.snd) ((ker_mid hK h k).symm.trans (ker_tw hK.1 ho' hm))
    have b2 : Measurable fun y : DiskPair => (km' k (2*π - (d.w + x)) y.1, nf K (2*π - (d.w + x)) y.2) :=
      ((measurable_km' _ _).comp measurable_fst).prodMk (hn _)
    have b3 : Measurable fun y : DiskPair => (mk' (2*π - (d.w + x)) y.1, nf K (2*π - (d.w + x)) y.2) :=
      ((measurable_mk' _).comp measurable_fst).prodMk (hn _)
    rw [Measure.map_map measurable_snd b2, Measure.map_map measurable_snd b3] at b1
    exact b1
  rw [show (fun z : DiskPair => hF K y (nf K (2*π - (d.w + x)) z.2)) = hF K y ∘ fun z : DiskPair => nf K (2*π - (d.w + x)) z.2 from rfl,
    ← Measure.map_map hh (hn _)] at h1 ⊢
  rw [a1]; exact h1

end IGBlueprint.Lib.N51_4Fin
