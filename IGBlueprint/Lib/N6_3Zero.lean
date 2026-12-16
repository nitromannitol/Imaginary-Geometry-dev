import IGBlueprint.Lib.N6_3
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Spec.Supplement.LP4ZeroOne
import InteractingSLE.Spec.Sec5.Aux22StripAvoid

/-!
# Node 6.3, bridge G1: the zero-one law at the start of an adjacent chord

Route (report of card 11):
* a generated trace bounded by `r` up to time `t` has `2t ≤ r²` (Leo,
  `Sec5.Aux22Strip.two_mul_le_sq_of_isGeneratingTrace`), so the chord leaves the ball of radius `r`
  by time `r²` (`exists_exit`, `le_sdist_zero`);
* the stub at radius `r` is then the stub of the trace frozen at time `r²` (`stub_frz`, from
  `N6_3Cut.stub_congr`), and that is a function of the driver on `[0, r²]` (`G`, `measurable_G_past`):
  Leo's trace reconstruction `LP.traceAt s` reads the driver on `[0, s]` only;
* hence a germ event of the chord is, almost surely, an event of the driver measurable for the past
  up to every positive time, and Leo's germ zero-one law for the two-seed driver
  (`LP.ZeroOne.map_killedPath_germ`) applies.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.StageLaw

attribute [local instance] CurveBorel.sphMetric

local notation "I" => unitInterval

/-! ### The trace frozen at a time -/

/-- The stage of a trace frozen at time `t`. -/
def frz (t : ℝ≥0) (η : ℝ≥0 → ℂ) : Stage := { toDrive := { W := 0, V := 0, life := t }, η := η }

theorem frz_good {t : ℝ≥0} {η : ℝ≥0 → ℂ} (hη : Continuous η) :
    frz t (fun s => η (min s t)) ∈ good := by
  have hc : Continuous fun s => η (min s t) := hη.comp (continuous_id.min continuous_const)
  refine ⟨hc, fun m => ⟨⌈(t : ℝ)⌉₊, fun q hq => ?_⟩⟩
  have hq' : (t : ℝ) ≤ q := (Nat.le_ceil _).trans hq
  have ht : t ≤ (q : ℝ).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg t).trans hq')]
    exact hq'
  have e : (frz t fun s => η (min s t)).endPoint = pt (η t) := by
    simp [Stage.endPoint, frz]
  have e2 : (frz t fun s => η (min s t)).η (q : ℝ).toNNReal = η t := by
    simp [frz, min_eq_right ht]
  rw [endPt_eq hc, e, e2, dist_self]
  positivity

theorem raw_frz {t : ℝ≥0} {η : ℝ≥0 → ℂ} (hη : Continuous η) {u : I} (hu : (u : ℝ) < 1) :
    raw (frz t fun s => η (min s t)) u = pt (η (min ((u : ℝ) / (1 - u)).toNNReal t)) := by
  rw [raw_apply, if_pos (frz_good hη), Stage.fromTime, if_pos hu]
  rfl

/-! ### Times on the clock of `raw` -/

/-- The clock time of the trace time `s`. -/
def tI (s : ℝ≥0) : I :=
  ⟨s / (1 + s), div_nonneg s.2 (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩

theorem tI_lt (s : ℝ≥0) : (tI s : ℝ) < 1 := by
  show (s : ℝ) / (1 + s) < 1
  rw [div_lt_one (by positivity)]
  linarith

theorem tI_ratio (s : ℝ≥0) : (tI s : ℝ) / (1 - tI s) = s := by
  show (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s
  have h1 : (0 : ℝ) < 1 + s := by positivity
  field_simp
  ring

theorem tI_mono {s t : ℝ≥0} (h : s ≤ t) : tI s ≤ tI t := by
  show (s : ℝ) / (1 + s) ≤ (t : ℝ) / (1 + t)
  have h1 : (0 : ℝ) < 1 + s := by positivity
  have h2 : (0 : ℝ) < 1 + t := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have : (s : ℝ) ≤ t := h
  nlinarith

theorem le_tI {t : ℝ≥0} {u : I} (hu : u ≤ tI t) :
    (u : ℝ) < 1 ∧ ((u : ℝ) / (1 - u)).toNNReal ≤ t := by
  have hu' : (u : ℝ) ≤ (t : ℝ) / (1 + t) := hu
  have h1 : (0 : ℝ) < 1 + t := by positivity
  have hlt : (u : ℝ) < 1 := hu'.trans_lt (tI_lt t)
  refine ⟨hlt, (Real.toNNReal_le_iff_le_coe).2 ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have h2 : (u : ℝ) * (1 + t) ≤ t := by rwa [← le_div_iff₀ h1]
  nlinarith

/-! ### The chord leaves the ball of radius `r` by time `r²` -/

theorem exists_exit {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) {r : ℝ} (hr : 0 < r) : ∃ s : ℝ≥0, s ≤ (r ^ 2).toNNReal ∧ r < ‖a.η s‖ := by
  by_contra h
  push_neg at h
  have h2 := InteractingSLE.Sec5.Aux22Strip.two_mul_le_sq_of_isGeneratingTrace
    (w := a.W) (T := a.life) hW.continuousOn hw0 hg.1 (t := (r ^ 2).toNNReal)
    (by rw [hl]; exact ENNReal.coe_lt_top) (B := r) h
  rw [Real.coe_toNNReal _ (by positivity)] at h2
  nlinarith

theorem le_sdist_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {z : ℂ} (hz : r < ‖z‖) :
    r ≤ sdist (pt 0) (pt z) := by
  rw [N1_1.sdist_pt_pt]
  simp only [zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_one, one_mul]
  set n := ‖z‖ with hn
  have hn0 : 0 < n := hr0.trans hz
  have hs0 : 0 < √(1 + n ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs : √(1 + n ^ 2) ≤ 2 * n / r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h1 : r ^ 2 ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 * r ^ 2 ≤ n ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg n)
    nlinarith
  have hx : r / 2 ≤ n / √(1 + n ^ 2) := by
    rw [le_div_iff₀ hs0]
    calc r / 2 * √(1 + n ^ 2) ≤ r / 2 * (2 * n / r) := by gcongr
      _ = n := by field_simp
  have hx1 : n / √(1 + n ^ 2) ≤ 1 := by
    rw [div_le_one hs0]
    calc n = √(n ^ 2) := (Real.sqrt_sq hn0.le).symm
      _ ≤ √(1 + n ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hπ : r / 2 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have harc : r / 2 ≤ Real.arcsin (n / √(1 + n ^ 2)) := by
    rw [Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_pos], hπ⟩
      ⟨by linarith [div_nonneg hn0.le hs0.le], hx1⟩]
    exact (Real.sin_le (by linarith)).trans hx
  linarith

/-- **The stub at radius `r` is the stub of the trace frozen at time `r²`.** -/
theorem stub_frz {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (Curve.ofRaw (raw a)).stub r =
      (Curve.ofRaw (raw (frz (r ^ 2).toNNReal fun s => a.η (min s (r ^ 2).toNNReal)))).stub r := by
  have hc : Continuous a.η := (good_of_generated hg).1
  obtain ⟨s, hst, hs⟩ := exists_exit hg hl hW hw0 hr0
  refine stub_congr (v := tI (r ^ 2).toNNReal) hr0 (fun u hu => ?_) ⟨tI s, tI_mono hst, ?_⟩
  · obtain ⟨hu1, hut⟩ := le_tI hu
    rw [N2_9.raw_lt hg hu1, raw_frz hc hu1, min_eq_left hut]
  · have h0 : (0 : ℝ) < 1 := one_pos
    rw [N2_9.raw_lt hg (u := 0) h0, N2_9.raw_lt hg (tI_lt s), tI_ratio, Real.toNNReal_coe]
    have e0 : (((0 : I) : ℝ) / (1 - ((0 : I) : ℝ))).toNNReal = 0 := by simp
    rw [e0, hg.1.1]
    exact le_sdist_zero hr0 hr1 hs

/-! ### The stub as a function of the driver -/

/-- The trace read off the driver, frozen at time `t`. -/
def dTrace (t : ℝ≥0) (x : ℝ≥0 → ℝ) : ℝ≥0 → ℂ := StageLaw.creg fun s => InteractingSLE.LP.traceAt (min s t) x

/-- The stub at radius `r` read off the driver on `[0, r²]`. -/
def G (r : ℝ) (x : ℝ≥0 → ℝ) : Curve :=
  (Curve.ofRaw (raw (frz (r ^ 2).toNNReal (dTrace (r ^ 2).toNNReal x)))).stub r

/-- The driver stopped at time `t`. -/
def stopP (t : ℝ≥0) (x : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := fun s => x (min s t)

theorem measurable_frz_dTrace (t : ℝ≥0) : Measurable fun x => frz t (dTrace t x) := by
  have hη : Measurable fun x => dTrace t x :=
    measurable_creg fun s => InteractingSLE.LP.measurable_traceAt (min s t)
  refine measurable_of_comap ?_
  simp only [Function.comp_def]
  refine measurable_const.prodMk (hη.prodMk ?_)
  convert measurable_const (a := true) using 1
  funext x
  exact decide_eq_true (continuous_creg _)

theorem measurable_G (r : ℝ) : Measurable (G r) :=
  (measurable_stub r).comp (measurable_path'.comp (measurable_frz_dTrace _))

theorem dTrace_stop (t : ℝ≥0) (x : ℝ≥0 → ℝ) : dTrace t (stopP t x) = dTrace t x := by
  unfold dTrace
  congr 1
  funext s
  exact InteractingSLE.LP.traceAt_congr fun q hq => by
    simp [stopP, min_eq_left (hq.trans (min_le_right s t))]

theorem measurable_stopP (t : ℝ≥0) :
    Measurable[InteractingSLE.LP.ZeroOne.pathPast t] (stopP t) := by
  rw [measurable_iff_comap_le]
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff]
  intro s
  exact measurable_iff_comap_le.1
    (InteractingSLE.LP.ZeroOne.measurable_coord_pathPast (min_le_right s t))

/-- **The stub at radius `r` is measurable for the past of the driver up to time `r²`.** -/
theorem measurable_G_past (r : ℝ) :
    Measurable[InteractingSLE.LP.ZeroOne.pathPast (r ^ 2).toNNReal] (G r) := by
  have e : G r = G r ∘ stopP (r ^ 2).toNNReal := funext fun x => by
    simp only [Function.comp_apply, G, dTrace_stop]
  rw [e]
  exact (measurable_G r).comp (measurable_stopP _)

theorem traceAt_eq {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) (u : ℝ≥0) : InteractingSLE.LP.traceAt u a.W = a.η u := by
  have h := congrFun (congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq (w' := a.W) hg.1
    hW.continuousOn hw0 fun _ _ => rfl)) u
  rw [hl] at h
  simpa [InteractingSLE.LP.drivingTrace] using h

/-- **On a generated stage the driver gives the stub.** -/
theorem G_eq {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    G r a.W = (Curve.ofRaw (raw a)).stub r := by
  have hc : Continuous a.η := (good_of_generated hg).1
  have e : dTrace (r ^ 2).toNNReal a.W = fun s => a.η (min s (r ^ 2).toNNReal) := by
    unfold dTrace
    have e' : (fun s => InteractingSLE.LP.traceAt (min s (r ^ 2).toNNReal) a.W) =
        fun s => a.η (min s (r ^ 2).toNNReal) :=
      funext fun s => traceAt_eq hg hl hW hw0 _
    rw [e']
    exact creg_eq (hc.comp (continuous_id.min continuous_const))
  rw [G, e, stub_frz hg hl hW hw0 hr0 hr1]

/-! ### The zero-one law -/

theorem rad_le_one (n : ℕ) : rad n ≤ 1 := by
  unfold rad
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem exists_rad_sq_le {t : ℝ≥0} (ht : 0 < t) : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → (rad M ^ 2).toNNReal ≤ t := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t from ht)
  refine ⟨M₀, fun M hM => ?_⟩
  rw [Real.toNNReal_le_iff_le_coe]
  have h1 : rad M ^ 2 ≤ rad M := by
    have := rad_pos M
    nlinarith [rad_le_one M]
  exact h1.trans ((rad_anti hM).trans hM₀.le)

theorem xL_adjacent (a b : ℝ) : (Word.adjacent a b).xL = InteractingSLE.LP.twoSeedXL := by
  funext i
  obtain ⟨n, hn⟩ := i
  obtain rfl : n = 0 := by simpa [Word.adjacent] using hn
  rfl

theorem xR_adjacent (a b : ℝ) : (Word.adjacent a b).xR = InteractingSLE.LP.twoSeedXR := by
  funext i
  obtain ⟨n, hn⟩ := i
  obtain rfl : n = 0 := by simpa [Word.adjacent] using hn
  rfl

theorem ρL_adjacent (a b : ℝ) : (Word.adjacent a b).ρL = fun _ => a := by
  funext i
  obtain ⟨n, hn⟩ := i
  obtain rfl : n = 0 := by simpa [Word.adjacent] using hn
  rfl

theorem ρR_adjacent (a b : ℝ) : (Word.adjacent a b).ρR = fun _ => b := by
  funext i
  obtain ⟨n, hn⟩ := i
  obtain rfl : n = 0 := by simpa [Word.adjacent] using hn
  rfl

/-- **(G1) The zero-one law at the start of an adjacent chord.** -/
theorem adj_germ_zeroOne (k a b : ℝ) (hk : 0 < k) (ha : -2 < a) (hb : -2 < b) (T : Set Curve)
    (hT : Germ stubSeq T) : ZeroOne (adjLaw k a b) T := by
  have hS : IsStageLaw k (Word.adjacent a b) (stageLaw k (Word.adjacent a b)) :=
    Classical.epsilon_spec (exists_isStageLaw hk (ordered_adjacent a b))
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hae⟩, hXa, hlaw⟩ := hS
  haveI := hE.1
  have h2 := hE.2
  rw [xL_adjacent, xR_adjacent, ρL_adjacent, ρR_adjacent] at h2
  set W : ℝ≥0 → e.space → ℝ := fun t ω => ((Stage.toDrive ∘ X) ω).W t with hWdef
  set ζ : e.space → ℝ≥0∞ := Drive.life ∘ (Stage.toDrive ∘ X) with hζdef
  set K := InteractingSLE.LP.ZeroOne.killedPath W ζ with hKdef
  have hK : Measurable K := InteractingSLE.LP.ZeroOne.measurable_killedPath h2.2.1
  have hgL := InteractingSLE.LP.ae_good hk ha hb h2
  -- the germ set, read through the stubs
  have hT' : ∀ M, ∃ s, MeasurableSet s ∧ stubSeq M ⁻¹' s = T := fun M =>
    MeasurableSpace.measurableSet_comap.1 (hT M)
  choose S hSm hSeq using hT'
  set A : Set (ℝ≥0 → ℝ) := ⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : N ≤ M), G (rad M) ⁻¹' S M with hAdef
  have hA : ∀ t : ℝ≥0, 0 < t → MeasurableSet[InteractingSLE.LP.ZeroOne.pathPast t] A := by
    intro t ht
    obtain ⟨M₀, hM₀⟩ := exists_rad_sq_le ht
    have e : A = ⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : max N M₀ ≤ M), G (rad M) ⁻¹' S M := by
      ext x
      simp only [hAdef, mem_iInter, mem_iUnion, exists_prop]
      constructor
      · intro h N
        exact h (max N M₀)
      · intro h N
        obtain ⟨M, hM, hx⟩ := h N
        exact ⟨M, (le_max_left _ _).trans hM, hx⟩
    rw [e]
    refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun M =>
      MeasurableSet.iUnion fun hM => ?_
    exact InteractingSLE.LP.ZeroOne.pathPast_mono (hM₀ M ((le_max_right _ _).trans hM)) _
      (measurable_G_past (rad M) (hSm M))
  have hAm : MeasurableSet A := InteractingSLE.LP.ZeroOne.pathPast_le 1 A (hA 1 one_pos)
  have hTm : MeasurableSet T := by
    rw [← hSeq 0]
    exact measurable_stub _ (hSm 0)
  -- almost surely the driver event is the chord event
  have hae' : ∀ᵐ ω ∂e.law, (K ω ∈ A ↔ Curve.ofRaw (raw (X ω)) ∈ T) := by
    filter_upwards [hae, hgL] with ω h1 h3
    obtain ⟨hζ, hWc, hW0⟩ := h3
    have hl : (X ω).life = ⊤ := hζ
    have hKω : K ω = (X ω).W := by
      funext t
      simp [hKdef, InteractingSLE.LP.ZeroOne.killedPath, InteractingSLE.Sec7.killedProc, hζ, hWdef]
    have hM : ∀ M, (K ω ∈ G (rad M) ⁻¹' S M ↔ Curve.ofRaw (raw (X ω)) ∈ T) := fun M => by
      rw [mem_preimage, hKω, G_eq h1.2 hl hWc hW0 (rad_pos M) (rad_le_one M), ← hSeq M]
      rfl
    simp only [hAdef, mem_iInter, mem_iUnion, exists_prop, hM]
    exact ⟨fun h => (h 0).choose_spec.2, fun h N => ⟨N, le_rfl, h⟩⟩
  have hgood : ∀ᵐ x ∂stageLaw k (Word.adjacent a b), x ∈ good := by
    rw [← hlaw, ae_map_iff (p := fun x : Stage => x ∈ good) hXa measurableSet_good]
    filter_upwards [hae] with ω h
    exact good_of_generated h.2
  have hval : adjLaw k a b T = e.law.map K A := by
    calc adjLaw k a b T = (stageLaw k (Word.adjacent a b)).map (fun x => Curve.ofRaw (raw x)) T := by
          unfold adjLaw chordal
          rw [Measure.map_congr (hgood.mono fun x hx => path_eq_raw hx)]
      _ = e.law {ω | Curve.ofRaw (raw (X ω)) ∈ T} := by
          rw [← hlaw, Measure.map_map measurable_path' hXm,
            Measure.map_apply (measurable_path'.comp hXm) hTm]
          rfl
      _ = e.law (K ⁻¹' A) := by
          refine measure_congr (Filter.eventuallyEq_set.2 ?_)
          filter_upwards [hae'] with ω h
          exact h.symm
      _ = e.law.map K A := (Measure.map_apply hK hAm).symm
  rw [ZeroOne, hval]
  exact InteractingSLE.LP.ZeroOne.map_killedPath_germ hk ha hb h2 hA

/-! ### Toward G2: germ sets of driving paths are local, and transfer of zero-one events -/

/-- The past up to `t` is the pullback of the product σ-algebra by the restriction to `[0, t]`. -/
theorem pathPast_eq_comap (t : ℝ≥0) : InteractingSLE.LP.ZeroOne.pathPast t =
    MeasurableSpace.comap (fun (x : ℝ≥0 → ℝ) (s : {s : ℝ≥0 // s ≤ t}) => x s.1)
      MeasurableSpace.pi := by
  unfold InteractingSLE.LP.ZeroOne.pathPast
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  rfl

/-- **A set measurable for the past up to `t` only sees the path on `[0, t]`.** -/
theorem mem_of_pathPast {t : ℝ≥0} {A : Set (ℝ≥0 → ℝ)}
    (hA : MeasurableSet[InteractingSLE.LP.ZeroOne.pathPast t] A) {x x' : ℝ≥0 → ℝ}
    (h : ∀ s ≤ t, x s = x' s) : x ∈ A ↔ x' ∈ A := by
  rw [pathPast_eq_comap] at hA
  obtain ⟨B, -, rfl⟩ := hA
  have e : (fun s : {s : ℝ≥0 // s ≤ t} => x s.1) = fun s => x' s.1 := funext fun s => h s.1 s.2
  simp only [mem_preimage, e]

/-- **A germ set of driving paths only depends on the germ**: the hypothesis `hΦ` of Leo's
transfer `CfNoReturn.Germ.ae_of_twoSeed`. -/
theorem germ_local {A : Set (ℝ≥0 → ℝ)}
    (hA : ∀ t : ℝ≥0, 0 < t → MeasurableSet[InteractingSLE.LP.ZeroOne.pathPast t] A)
    {x x' : ℝ≥0 → ℝ} (h : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : ℝ≥0, s < ε → x s = x' s) :
    x ∈ A ↔ x' ∈ A := by
  obtain ⟨ε, hε, hx⟩ := h
  exact mem_of_pathPast (hA (ε / 2) (half_pos hε)) fun s hs => hx s (hs.trans_lt (half_lt_self hε))

/-- **Equal probabilities from transfer of almost sure events**: if every almost sure event
of a zero-one event pair for `ν` is almost sure for `μ`, then `μ` and `ν` agree on it. -/
theorem eq_of_transfer {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set X} (hA : MeasurableSet A) (h01 : ZeroOne ν A)
    (h1 : ν A = 1 → μ A = 1) (h0 : ν Aᶜ = 1 → μ Aᶜ = 1) : μ A = ν A := by
  rcases h01 with h | h
  · have hc : ν Aᶜ = 1 := by rw [prob_compl_eq_one_sub hA, h, tsub_zero]
    have hμc := h0 hc
    rw [prob_compl_eq_one_sub hA] at hμc
    rw [h]
    rcases eq_or_ne (μ A) 0 with h' | h'
    · exact h'
    · exfalso
      have hlt : 1 - μ A < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h'
      rw [hμc] at hlt
      exact lt_irrefl _ hlt
  · rw [h, h1 h]

/-! ### The node from the two remaining bridges -/

/-- The total weight of a side is its cumulative weight at a large radius. -/
theorem exists_cum_eq_total (w : Word) (s : Side) : ∃ r, 0 ≤ r ∧ w.cum s r = w.total s := by
  refine ⟨∑ i : Fin (w.atSide s).length, |((w.atSide s).get i).1|,
    Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  unfold Word.cum Word.total
  refine Finset.sum_congr rfl fun i _ => if_pos ?_
  exact Finset.single_le_sum (f := fun j : Fin (w.atSide s).length => |((w.atSide s).get j).1|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem total_gt {w : Word} (hw : w.legal) (s : Side) : -2 < w.total s := by
  obtain ⟨r, hr, e⟩ := exists_cum_eq_total w s
  rw [← e]
  exact hw.2 s r hr

/-- **Node 6.3 from the initial identification (G2) and the terminal identification**; the
zero-one bridge (G1) is `adj_germ_zeroOne`. -/
theorem n6_3_of_init_term (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hG2 : ∀ G, Germ stubSeq G → chordal k w G = adjLaw k (w.cum .left 0) (w.cum .right 0) G)
    (hterm : ∀ (N : ℕ) (E : Set (Curve × Curve)), MeasurableSet E →
      (∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) →
      chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
        ∫⁻ c, inChart exchange (adjLaw k (w.total .right) (w.total .left))
          (Prod.mk (stubSeq N c) ⁻¹' E) ∂chordal k w) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_bridges k w hk.1 (fun T hT =>
    ⟨adj_germ_zeroOne k _ _ hk.1 (hw.2 .left 0 le_rfl) (hw.2 .right 0 le_rfl) T hT,
      adj_germ_zeroOne k _ _ hk.1 (total_gt hw .right) (total_gt hw .left) T hT⟩) hG2 hterm

end IGBlueprint.Lib.N6_3
