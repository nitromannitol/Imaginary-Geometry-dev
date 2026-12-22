import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1RadialInterior
import IGBlueprint.Lib.N29_2Seq
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N22_1ExitMeas
import IGBlueprint.Lib.N21_3Third

/-! Node 34.3: a measurable reader of the logarithmic path of a sampled ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- The regularity of a sampled ray, read on its logarithmic path. -/
def NiceRay (a : Ray) : Prop :=
  Continuous (Ray.logPath ⊤ a) ∧
    Tendsto (fun t => (Ray.logPath ⊤ a t).re) atBot atBot ∧
    Tendsto (fun t => (Ray.logPath ⊤ a t).re) atTop atTop ∧
    Function.Injective (fun t => Complex.exp (Ray.logPath ⊤ a t)) ∧
    (∀ n, ∃ T : ℝ, ∀ q : ℚ, (a n).η q = Complex.exp (Ray.logPath ⊤ a (min (q : ℝ) T))) ∧
    (∀ N : ℝ, ∃ n, ∀ q : ℚ, (q : ℝ) ≤ N → (a n).η q = Complex.exp (Ray.logPath ⊤ a q)) ∧
    ∀ t, Ray.live ⊤ a t

/-! ### Recovering a continuous ray from its rational values -/

private abbrev E3 := ℝ × ℝ × ℂ

private def val (f : PlaneRay) (q : ℚ) : E3 := (f.U q, f.X q, f.η q)

private def dy (t : ℝ) (m : ℕ) : ℚ := (⌊t * 2 ^ m⌋ : ℚ) / 2 ^ m

private def ext (v : ℚ → E3) (t : ℝ) : E3 := limUnder atTop (fun m => v (dy t m))

private def UC (v : ℚ → E3) : Prop :=
  ∀ N k : ℕ, ∃ m : ℕ, ∀ q r : ℚ, |(q : ℝ)| ≤ N → |(r : ℝ)| ≤ N →
    |(q : ℝ) - r| ≤ 1 / ((m : ℝ) + 1) → dist (v q) (v r) ≤ 1 / ((k : ℝ) + 1)

private theorem abs_dy_sub (t : ℝ) (m : ℕ) : |((dy t m : ℚ) : ℝ) - t| ≤ (1 / 2) ^ m := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hd : ((dy t m : ℚ) : ℝ) - t = ((⌊t * 2 ^ m⌋ : ℝ) - t * 2 ^ m) / 2 ^ m := by
    simp only [dy]
    push_cast
    field_simp
  rw [hd, abs_div, abs_of_pos h2, div_pow, one_pow]
  refine div_le_div_of_nonneg_right ?_ h2.le
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (t * 2 ^ m)]

private theorem tendsto_dy (t : ℝ) : Tendsto (fun m => ((dy t m : ℚ) : ℝ)) atTop (𝓝 t) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  exact abs_dy_sub t m

private theorem abs_dy_le (t : ℝ) (m : ℕ) : |((dy t m : ℚ) : ℝ)| ≤ |t| + 1 := by
  have h1 := abs_dy_sub t m
  have h2 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 := abs_add_le (((dy t m : ℚ) : ℝ) - t) t
  rw [sub_add_cancel] at h3
  linarith

private theorem tendsto_ext {v : ℚ → E3} (hv : UC v) (t : ℝ) :
    Tendsto (fun m => v (dy t m)) atTop (𝓝 (ext v t)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := hv (⌈|t|⌉₊ + 1) k
  have hN : |t| + 1 ≤ ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil |t|]
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually_le_const hpos)
  refine ⟨M, fun a ha b hb => lt_of_le_of_lt (hm _ _ ((abs_dy_le t a).trans hN)
    ((abs_dy_le t b).trans hN) ?_) hk⟩
  have h1 := (abs_dy_sub t a).trans (hM a ha)
  have h2 := (abs_dy_sub t b).trans (hM b hb)
  have h3 := abs_sub_le ((dy t a : ℚ) : ℝ) t ((dy t b : ℚ) : ℝ)
  rw [abs_sub_comm t] at h3
  linarith

private theorem continuous_ext {v : ℚ → E3} (hv : UC v) : Continuous (ext v) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := hv (⌈|t|⌉₊ + 2) k
  have hN : |t| + 2 ≤ ((⌈|t|⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil |t|]
  refine ⟨min (1 / ((m : ℝ) + 1)) 1, lt_min (by positivity) one_pos, fun s hs => ?_⟩
  rw [Real.dist_eq, lt_min_iff] at hs
  have hs' : |s| ≤ |t| + 1 := by
    have h := abs_add_le (s - t) t
    rw [sub_add_cancel] at h
    linarith [hs.2]
  have hlim : Tendsto (fun a => |((dy s a : ℚ) : ℝ) - ((dy t a : ℚ) : ℝ)|) atTop
      (𝓝 |s - t|) := ((tendsto_dy s).sub (tendsto_dy t)).abs
  refine lt_of_le_of_lt (le_of_tendsto ((tendsto_ext hv s).dist (tendsto_ext hv t)) ?_) hk
  filter_upwards [hlim.eventually_le_const hs.1] with a ha
  exact hm _ _ ((abs_dy_le s a).trans (by linarith)) ((abs_dy_le t a).trans (by linarith)) ha

private theorem uc_val {f : PlaneRay} (hf : f ∈ N24_5.Good) : UC (val f) := by
  intro N k
  have hF : Continuous fun t => (f.U t, f.X t, f.η t) := hf.1.prodMk (hf.2.2.prodMk hf.2.1)
  have hu := (isCompact_Icc (a := -(N : ℝ)) (b := N)).uniformContinuousOn_of_continuous
    hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun q r hq hr hqr => (h q (abs_le.1 hq) r (abs_le.1 hr) ?_).le⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hqr hm

private theorem ext_val {f : PlaneRay} (hf : f ∈ N24_5.Good) (t : ℝ) :
    ext (val f) t = (f.U t, f.X t, f.η t) := by
  have hF : Continuous fun t => (f.U t, f.X t, f.η t) := hf.1.prodMk (hf.2.2.prodMk hf.2.1)
  exact ((hF.tendsto t).comp (tendsto_dy t)).limUnder_eq

private def rec3 (v : ℚ → E3) : PlaneRay :=
  if UC v then ⟨fun t => (ext v t).1, fun t => (ext v t).2.1, fun t => (ext v t).2.2⟩
  else ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

private theorem rec3_val {f : PlaneRay} (hf : f ∈ N24_5.Good) : rec3 (val f) = f := by
  rw [rec3, if_pos (uc_val hf)]
  simp only [ext_val hf]

private theorem measurableSet_UC : MeasurableSet {v : ℚ → E3 | UC v} := by
  simp only [UC, setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion
    fun m => MeasurableSet.iInter fun q => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le ((measurable_pi_apply q).dist (measurable_pi_apply r)) measurable_const

private theorem measurable_ext (t : ℝ) : Measurable fun v : ℚ → E3 => ext v t :=
  (StronglyMeasurable.limUnder (l := atTop) fun m =>
    (measurable_pi_apply (dy t m)).stronglyMeasurable).measurable

private theorem measurable_rec3 : Measurable rec3 := by
  have hc : ∀ v, Continuous (rec3 v).U ∧ Continuous (rec3 v).η ∧ Continuous (rec3 v).X := by
    intro v
    by_cases h : UC v
    · simp only [rec3, if_pos h]
      have hx := continuous_ext h
      exact ⟨continuous_fst.comp hx, continuous_snd.comp (continuous_snd.comp hx),
        continuous_fst.comp (continuous_snd.comp hx)⟩
    · simp only [rec3, if_neg h]
      exact ⟨continuous_const, continuous_const, continuous_const⟩
  have hite : ∀ {β : Type} [MeasurableSpace β] (F : PlaneRay → β) (g h : (ℚ → E3) → β),
      (∀ v, UC v → F (rec3 v) = g v) → (∀ v, ¬UC v → F (rec3 v) = h v) → Measurable g →
      Measurable h → Measurable fun v => F (rec3 v) := by
    intro β _ F g h h1 h2 hg hh
    have e : (fun v => F (rec3 v)) = fun v => if UC v then g v else h v := by
      funext v
      split_ifs with hv
      exacts [h1 v hv, h2 v hv]
    rw [e]
    exact Measurable.ite measurableSet_UC hg hh
  refine N29_2Seq.measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact hite (fun a => a.U t) (fun v => (ext v t).1) (fun _ => 0)
      (fun v h => by simp only [rec3, if_pos h]) (fun v h => by simp only [rec3, if_neg h])
      (measurable_fst.comp (measurable_ext t)) measurable_const
  · exact hite (fun a => a.X t) (fun v => (ext v t).2.1) (fun _ => 0)
      (fun v h => by simp only [rec3, if_pos h]) (fun v h => by simp only [rec3, if_neg h])
      (measurable_fst.comp (measurable_snd.comp (measurable_ext t))) measurable_const
  · exact hite (fun a => a.η t) (fun v => (ext v t).2.2) (fun _ => 0)
      (fun v h => by simp only [rec3, if_pos h]) (fun v h => by simp only [rec3, if_neg h])
      (measurable_snd.comp (measurable_snd.comp (measurable_ext t))) measurable_const
  · simp only [(hc _).1, (hc _).2.1, and_self, decide_true]
    exact measurable_const
  · simp only [(hc _).2.2, decide_true]
    exact measurable_const

/-! ### The reader -/

private theorem exitTime_mono {e : PlaneRay} (he : TipProps e) {m n : ℕ} (hmn : m ≤ n) :
    e.exitTime (exhauster ⊤ m) ≤ e.exitTime (exhauster ⊤ n) := by
  have hm := exitTime_spec he (zero_mem_exhauster m) (isBounded_exhauster m)
  have hn := exitTime_spec he (zero_mem_exhauster n) (isBounded_exhauster n)
  by_contra h
  exact hn.1 (exhauster_mono hmn (hm.2 _ (not_le.1 h)))

private theorem seq_good {e : PlaneRay} (hf : e ∈ N24_5.Good) (i : ℤ) (n : ℕ) :
    (e.addIndex i).sequence n ∈ N24_5.Good := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hf.1.add continuous_const).comp (continuous_const.min continuous_id)
  · exact hf.2.1.comp (continuous_const.min continuous_id)
  · exact hf.2.2.comp (continuous_const.min continuous_id)

private theorem val_seq (e : PlaneRay) (i : ℤ) (n : ℕ) (q : ℚ) :
    val ((e.addIndex i).sequence n) q =
      ((val (e.sequence n) q).1 + i * fullTurn, (val (e.sequence n) q).2) := rfl

private theorem eq_of_val {f g : PlaneRay} (hf : f ∈ N24_5.Good) (hg : g ∈ N24_5.Good)
    (h : val f = val g) : f = g := by
  rw [← rec3_val hf, ← rec3_val hg, h]

private theorem reader_index {p : Seed} (M : Set PlaneRay) (hM : MeasurableSet M)
    (hK : ∀ e ∈ M, e.generated ∧ LogProps e ∧ Continuous e.tipLog ∧ Function.Injective e.η ∧
      e ∈ N24_5.Good)
    (hae : ∀ᵐ e ∂p.rayLaw, e ∈ M) (i : ℤ) :
    ∃ G : Set Ray, ∃ Λ : ℚ → Ray → ℂ, MeasurableSet G ∧ (∀ q, Measurable (Λ q)) ∧
      (∀ a ∈ G, NiceRay a ∧ ∀ q : ℚ, Λ q a = Ray.logPath ⊤ a q) ∧
      ∀ᵐ e ∂p.rayLaw, (e.addIndex i).sequence ∈ G := by
  have hrd : ∀ t : ℝ, ∃ R : PlaneRay → ℂ, Measurable R ∧
      ∀ e, e.generated → e.η t ≠ 0 → R e = e.tipLog t :=
    fun t => N29_2.exists_measurable_tipLog_at t
  choose R hRm hR using hrd
  let ψ : Ray → ℚ → E3 := fun a q =>
    let v := limUnder atTop (fun n => val (a n) q)
    (v.1 - i * fullTurn, v.2)
  let er : Ray → PlaneRay := fun a => rec3 (ψ a)
  have hval : ∀ q : ℚ, Measurable fun f : PlaneRay => val f q := fun q =>
    (N24_5.measurable_rayU q).prodMk ((N24_5.measurable_rayX q).prodMk (N24_5.measurable_rayη q))
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun q => ?_
    have h : Measurable fun a : Ray => limUnder atTop (fun n => val (a n) q) :=
      (StronglyMeasurable.limUnder (l := atTop) fun n =>
        ((hval q).comp (measurable_pi_apply n)).stronglyMeasurable).measurable
    exact ((measurable_fst.comp h).sub_const _).prodMk (measurable_snd.comp h)
  have her : Measurable er := measurable_rec3.comp hψ
  let s : ℕ → PlaneRay → PlaneRay := fun n f => if f ∈ N24_5.Good then f.sequence n else default
  have hs : ∀ n, Measurable (s n) := by
    intro n
    refine Measurable.dite (s := N24_5.Good) (f := fun f : N24_5.Good => f.1.sequence n)
      (g := fun _ => default) ?_ measurable_const N24_5.measurableSet_good
    exact (measurable_pi_apply n).comp N29_2Seq.measurable_sequence
  let G : Set Ray := {a | (∀ n, a n ∈ N24_5.Good) ∧ er a ∈ M ∧
    ∀ n (q : ℚ), ((val (s n (er a)) q).1 + i * fullTurn, (val (s n (er a)) q).2) = val (a n) q}
  have hG : MeasurableSet G := by
    refine MeasurableSet.inter ?_ ((her hM).inter ?_)
    · have e : {a : Ray | ∀ n, a n ∈ N24_5.Good} = ⋂ n, (fun a : Ray => a n) ⁻¹' N24_5.Good := by
        ext a
        simp
      show MeasurableSet {a : Ray | ∀ n, a n ∈ N24_5.Good}
      rw [e]
      exact MeasurableSet.iInter fun n => measurable_pi_apply n N24_5.measurableSet_good
    · have e : {a : Ray | ∀ n (q : ℚ), ((val (s n (er a)) q).1 + i * fullTurn,
            (val (s n (er a)) q).2) = val (a n) q} =
          ⋂ n, ⋂ q : ℚ, {a : Ray | ((val (s n (er a)) q).1 + i * fullTurn,
            (val (s n (er a)) q).2) = val (a n) q} := by
        ext a
        simp
      show MeasurableSet {a : Ray | ∀ n (q : ℚ), ((val (s n (er a)) q).1 + i * fullTurn,
        (val (s n (er a)) q).2) = val (a n) q}
      rw [e]
      refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun q => ?_
      have h : Measurable fun a => val (s n (er a)) q := (hval q).comp ((hs n).comp her)
      exact measurableSet_eq_fun
        (((measurable_fst.comp h).add_const _).prodMk (measurable_snd.comp h))
        ((hval q).comp (measurable_pi_apply n))
  refine ⟨G, fun q a => R q (er a) + (fullTurn : ℂ) * (i : ℂ) * Complex.I, hG,
    fun q => ((hRm q).comp her).add_const _, ?_, ?_⟩
  · rintro a ⟨ha, heM, heq⟩
    set e := er a with he
    obtain ⟨hgen, hl, hc, hinj, hgood⟩ := hK e heM
    have hseq : a = (e.addIndex i).sequence := by
      funext n
      refine eq_of_val (ha n) (seq_good hgood i n) (funext fun q => ?_)
      rw [val_seq, ← heq n q]
      simp only [s, if_pos hgood]
    have hlog : ∀ t, Ray.logPath ⊤ a t = deck i (e.tipLog t) := fun t => by
      rw [hseq]
      exact logPath_sequence hl.toTipProps i t
    have hexp : ∀ t, Complex.exp (Ray.logPath ⊤ a t) = e.η t := fun t => by
      rw [hlog, exp_deck, exp_tipLog (hl.tip t) (hl.ne t)]
    have hre : (fun t => (Ray.logPath ⊤ a t).re) = fun t => Real.log ‖e.η t‖ := by
      funext t
      rw [← hexp t, Complex.norm_exp, Real.log_exp]
    have hη : ∀ n (q : ℚ), (a n).η q =
        Complex.exp (Ray.logPath ⊤ a (min (q : ℝ) (e.exitTime (exhauster ⊤ n)))) := by
      intro n q
      rw [hexp, min_comm]
      conv_lhs => rw [hseq]
      show e.η (min ((e.addIndex i).exitTime (exhauster ⊤ n)) q) = _
      rfl
    refine ⟨⟨?_, ?_, ?_, ?_, fun n => ⟨_, hη n⟩, ?_, ?_⟩, ?_⟩
    · have : Ray.logPath ⊤ a = fun t => deck i (e.tipLog t) := funext hlog
      rw [this]
      exact (hc.add continuous_const :)
    · rw [hre]
      refine Real.tendsto_log_nhdsNE_zero.comp ?_
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa using hl.zero.norm, Eventually.of_forall fun t => norm_ne_zero_iff.2 (hl.ne t)⟩
    · rw [hre]
      exact Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp hl.infty)
    · simp only [hexp]
      exact hinj
    · intro N
      obtain ⟨n, hn⟩ := exists_lt_exitTime hl.toTipProps N
      refine ⟨n, fun q hq => ?_⟩
      rw [hη n q, min_eq_left (hq.trans hn.le)]
    · intro t
      rw [hseq]
      exact live_sequence hl.toTipProps i t
    · intro q
      show R q e + (fullTurn : ℂ) * (i : ℂ) * Complex.I = _
      rw [hlog, hR q e hgen (hl.ne q)]
      rfl
  · filter_upwards [hae] with e heM
    obtain ⟨-, hl, -, -, hgood⟩ := hK e heM
    set a := (e.addIndex i).sequence with ha
    have hψa : ψ a = val e := by
      funext q
      obtain ⟨n0, hn0⟩ := exists_lt_exitTime hl.toTipProps q
      have hev : ∀ᶠ n in atTop, val (a n) q = ((val e q).1 + i * fullTurn, (val e q).2) := by
        filter_upwards [eventually_ge_atTop n0] with n hn
        have h : (q : ℝ) ≤ e.exitTime (exhauster ⊤ n) :=
          hn0.le.trans (exitTime_mono hl.toTipProps hn)
        have h' : min ((e.addIndex i).exitTime (exhauster ⊤ n)) (q : ℝ) = q := min_eq_right h
        show ((e.addIndex i).U (min ((e.addIndex i).exitTime (exhauster ⊤ n)) q),
          e.X (min ((e.addIndex i).exitTime (exhauster ⊤ n)) q),
          e.η (min ((e.addIndex i).exitTime (exhauster ⊤ n)) q)) = _
        rw [h']
        rfl
      have hlim : limUnder atTop (fun n => val (a n) q) =
          ((val e q).1 + i * fullTurn, (val e q).2) :=
        (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limUnder_eq
      simp only [ψ, hlim, add_sub_cancel_right]
    have hera : er a = e := by
      simp only [er, hψa]
      exact rec3_val hgood
    refine ⟨fun n => seq_good hgood i n, by rw [hera]; exact heM, fun n q => ?_⟩
    rw [hera]
    simp only [s, if_pos hgood]
    exact (val_seq e i n q).symm

/-- A measurable reader of the logarithmic path, valid on a measurable set of nice rays which
carries every shifted sample of an injective seed. -/
theorem exists_reader {p : Seed} (hp : p.good) (hq : p.q < 4) (hav : avoid p.q ≤ p.ρ)
    (i : ℤ) :
    ∃ G : Set Ray, ∃ Λ : ℚ → Ray → ℂ, MeasurableSet G ∧ (∀ q, Measurable (Λ q)) ∧
      (∀ a ∈ G, NiceRay a ∧ ∀ q : ℚ, Λ q a = Ray.logPath ⊤ a q) ∧
      ∀ᵐ e ∂p.rayLaw, (e.addIndex i).sequence ∈ G := by
  have hL : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Continuous e.X := by
    filter_upwards [(N21_3.rayLaw_planeLaw p hp).2.1] with e he
    exact ⟨he.1, he.2.1⟩
  have hK : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog ∧
      Function.Injective e.η ∧ e ∈ N24_5.Good := by
    filter_upwards [hL, ae_logProps hp hq, ae_continuous_tipLog hp hq,
      ae_injective_rayLaw_of_avoid hp hq hav,
      N29_2Seq.ae_good p hp (hL.mono fun _ h => h.2)] with e h1 h2 h3 h4 h5
    exact ⟨h1.1, h2, h3, h4, h5⟩
  set B : Set PlaneRay := {e | ¬(e.generated ∧ LogProps e ∧ Continuous e.tipLog ∧
    Function.Injective e.η ∧ e ∈ N24_5.Good)} with hB
  have hB0 : p.rayLaw B = 0 := ae_iff.1 hK
  refine reader_index (toMeasurable p.rayLaw B)ᶜ (measurableSet_toMeasurable _ _).compl
    (fun e he => ?_) ?_ i
  · by_contra h
    exact he (subset_toMeasurable p.rayLaw B h)
  · refine compl_mem_ae_iff.2 ?_
    rw [measure_toMeasurable, hB0]

end IGBlueprint.Lib.N34_3
