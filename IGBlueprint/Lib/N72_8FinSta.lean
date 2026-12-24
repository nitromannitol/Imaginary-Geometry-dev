import IGBlueprint.Lib.N72_8FinKnw
import IGBlueprint.Lib.N72_0FinStp

/-!
# Node 72.8: the common start of two banks

`rayArc ℓ S`: the curve in the half-plane which follows the line `ℓ` of the logarithm of the disk up to `S`. `Starts p x Z`: each side of `Z` begins with such an arc of
its source ray. This is stronger than `Germs`: the frozen chart `packedLog` is not continuous at the source. `read_ae`: the source rays near the source are read from
the field near the source. `common`: banks with starts, for two samples whose fields agree near the source, have a common start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp wp_ne wp_inj wp_cont wp_zero wp_tendsto)
open IGBlueprint.Lib.N72_0Fin.Loc (Lin)
open IGBlueprint.Lib.N72_0Fin.Vis (sB sO s_ob sO_disk)
open IGBlueprint.Lib.N22_1Fin (RayPath rayDecode)
open IGBlueprint.Lib.N72_0FinSrc (sourceSeed sourceMean sourceRay)

variable {T : ℝ} {ℓ : ℝ → ℂ}

/-- The points of the arc of `ℓ` up to `S`, from the source. -/
def arcFun (ℓ : ℝ → ℂ) (S t : ℝ) : Sph := if t ≤ 0 then pt 0 else wp (-Complex.I * ℓ (S + Real.log t))

/-- The arc of `ℓ` up to `S`, from the source. -/
def rayArc (ℓ : ℝ → ℂ) (S : ℝ) : Curve := Curve.ofFun (arcFun ℓ S)

/-- Each side of `Z` begins with an arc of its source ray. -/
def Starts (p : ConeProfile) (x : DiskPair) (Z : BankPair) : Prop :=
  ∀ s : Side, ∀ᶠ S in atBot, ∃ v ∈ Ioo (0 : ℝ) 1, (Z s).part 0 v = rayArc (sourceLine p (s.θ+π) x).pos S

theorem rayArc_congr {ℓ' : ℝ → ℂ} {S : ℝ} (h : ∀ t ≤ S, ℓ t = ℓ' t) : rayArc ℓ S = rayArc ℓ' S := by
  refine N5_2.ofFun_congr fun u hu => ?_
  unfold arcFun
  split_ifs with h1
  · rfl
  · rw [h _ (by simpa using Real.log_nonpos hu.1 hu.2)]

theorem arc_cont (h : Lin ℓ T) {S : ℝ} (hST : S ≤ T) : ContinuousOn (arcFun ℓ S) (Icc 0 1) := by
  refine N72_0Fin.Grm.clock_cont (T := S) (g := fun t => wp (-Complex.I * ℓ t)) (wp_cont.comp_continuousOn (continuousOn_const.mul (h.cont.mono (Iic_subset_Iic.2 hST)))) ?_
  refine wp_tendsto (tendsto_atTop_mono (fun t => ?_) (tendsto_abs_atBot_atTop.comp h.low))
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact Complex.abs_re_le_norm _

/-- **A curve begins with an arc of a line.** (ADAPTED COPY of `N72_0Fin.Grm.line_arc`, without the chart.) -/
theorem starts_of {X : Curve} (hX : X.Simple) (hs : X.start = pt 0) (hf : X.finish = pole) (h : Lin ℓ T) {R : ℝ}
    (hR : ∀ v : ℂ, v.re < R → v ∈ ℓ '' Iic T → wp (-Complex.I * v) ∈ X.trace) : ∀ᶠ S in atBot, ∃ v ∈ Ioo (0 : ℝ) 1, X.part 0 v = rayArc ℓ S := by
  obtain ⟨S₀, hS₀⟩ := eventually_atBot.1 (h.low.eventually (eventually_lt_atBot (min R 0)))
  filter_upwards [Iic_mem_atBot S₀, Iic_mem_atBot T] with S hSS hST
  have hre : ∀ t ≤ S, (ℓ t).re < min R 0 := fun t ht => hS₀ t (ht.trans hSS)
  have hne : ∀ t ≤ S, ℓ t ≠ 0 := fun t ht e => by
    have := (hre t ht).trans_le (min_le_right _ _); rw [e] at this; exact lt_irrefl _ this
  have hFc := arc_cont h hST
  have hlog : ∀ t ∈ Icc (0 : ℝ) 1, S + Real.log t ≤ S := fun t ht => by simpa using Real.log_nonpos ht.1 ht.2
  have hFi : InjOn (arcFun ℓ S) (Icc 0 1) := by
    intro a ha b hb e
    simp only [arcFun] at e
    split_ifs at e with h1 h2 h2
    · exact (le_antisymm h1 ha.1).trans (le_antisymm h2 hb.1).symm
    · exact absurd e.symm (wp_ne _)
    · exact absurd e (wp_ne _)
    · have e1 := h.inj ((hlog a ha).trans hST) ((hlog b hb).trans hST) (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (wp_inj e))
      exact Real.log_injOn_pos (not_le.1 h1) (not_le.1 h2) (add_left_cancel e1)
  have hdS : (rayArc ℓ S).Simple := N11_3Fin.simple_ofFun hFc hFi
  have hdt : (rayArc ℓ S).trace ⊆ X.trace := by
    unfold rayArc
    rw [N5_2.trace_ofFun hFc]
    rintro _ ⟨t, ht, rfl⟩
    simp only [arcFun]
    split_ifs with h1
    · rw [← hs]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact hR _ ((hre _ (hlog t ht)).trans_le (min_le_left _ _)) ⟨_, (hlog t ht).trans hST, rfl⟩
  have hd1 : (rayArc ℓ S).finish = wp (-Complex.I * ℓ S) := by
    unfold rayArc
    rw [N37_4Fin.finish_ofFun hFc]; simp only [arcFun]; rw [ite_eq_right (by norm_num), Real.log_one, add_zero]
  have hd0 : (rayArc ℓ S).start = pt 0 := by unfold rayArc; rw [N4_3Rep.start_ofFun hFc]; exact ite_eq_left le_rfl
  obtain ⟨v, hv, ev⟩ : wp (-Complex.I * ℓ S) ∈ X.trace := hdt (by rw [← hd1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hv0 : v ≠ 0 := by rintro rfl; exact wp_ne _ (ev.symm.trans hs)
  have hv1 : v ≠ 1 := by
    rintro rfl
    exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hne S le_rfl) (wp_inj ((ev.symm.trans hf).trans wp_zero.symm))
  exact ⟨v, ⟨hv.1.lt_of_ne hv0.symm, hv.2.lt_of_ne hv1⟩,
    N62_4.ordered_subarc_of_trace hX hdS hdt le_rfl (hv.1.lt_of_ne hv0.symm) hv.2 (hs.trans hd0.symm) (ev.trans hd1.symm)⟩

/-- In the packed chart an arc of a line is the packed line. -/
theorem rayArc_packed (h : Lin ℓ T) {L : Passage} (hL : ∀ t ≤ T, L.pos t = ℓ t) : ∀ᶠ S in atBot, (rayArc ℓ S).map packedLog = L.packedTo S := by
  obtain ⟨S₀, hS₀⟩ := eventually_atBot.1 (h.low.eventually (eventually_lt_atBot 0))
  filter_upwards [Iic_mem_atBot S₀, Iic_mem_atBot T] with S hSS hST
  have hne : ∀ t ≤ S, ℓ t ≠ 0 := fun t ht e => by
    have : (ℓ t).re < 0 := hS₀ t (ht.trans hSS)
    rw [e] at this; exact lt_irrefl _ this
  have hlog : ∀ t ∈ Icc (0 : ℝ) 1, S + Real.log t ≤ S := fun t ht => by simpa using Real.log_nonpos ht.1 ht.2
  have hP : ∀ t ∈ Icc (0 : ℝ) 1, packedLog (arcFun ℓ S t) = if t ≤ 0 then pt (-1) else packed (ℓ (S + Real.log t)) := fun t ht => by
    simp only [arcFun]
    split_ifs with h1
    · exact ite_eq_left rfl
    · exact N72_0Fin.Grm.packed_wp (hne _ (hlog t ht))
  have hPc : ContinuousOn (fun t => packedLog (arcFun ℓ S t)) (Icc 0 1) := by
    refine ContinuousOn.congr (N72_0Fin.Grm.clock_cont (T := S) (g := fun t => packed (ℓ t)) ?_ (N72_0Fin.Grm.packed_low h.low)) hP
    exact (OnePoint.continuous_coe.comp N29_5Fin.continuous_pk).comp_continuousOn (h.cont.mono (Iic_subset_Iic.2 hST))
  unfold rayArc
  rw [N62_7Fin.map_ofFun (arc_cont h hST) hPc]
  refine N5_2.ofFun_congr fun u hu => ?_
  rw [hP u hu]
  split_ifs with h1
  · rfl
  · rw [hL _ ((hlog u hu).trans hST)]

/-- What the field near the source says about the source rays of `x`. -/
def Read (p : ConeProfile) (c : (n : ℕ) → Side → Fld (sO n) → RayPath) (x : DiskPair) : Prop :=
  ∀ n (s : Side), ∀ t ≤ (rayDecode (c n s (restrictField (sO n) (-x.2)))).exitTime (sB n),
    t ∈ (sourceLine p (s.θ+π) x).I ∧ (sourceLine p (s.θ+π) x).pos t = (rayDecode (c n s (restrictField (sO n) (-x.2)))).tipLog t

/-- The values of `c` are rays with simple logarithmic lines. -/
def Fair (c : (n : ℕ) → Side → Fld (sO n) → RayPath) : Prop :=
  ∀ n s φ, Lin (rayDecode (c n s φ)).tipLog ((rayDecode (c n s φ)).exitTime (sB n))

/-- **Readings of the source rays are right almost surely.** -/
theorem read_of {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) {c : (n : ℕ) → Side → Fld (sO n) → RayPath}
    (hc : ∀ n s, N72_0Fin.Loc.Reads (sourceSeed p) (s.θ+π) (sB n) (sO n) (c n s)) : ∀ᵐ x ∂markedLaw p, Read p c x := by
  have hs := N72_0Fin.seed_sector hp hr
  have hd := N26_4Fin.disk_data
  have hm : properData dWin (sourceMean p) := ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, N72_0FinSrc.source_harmonic p⟩
  have hP : IsProbabilityMeasure (gffLaw dWin (sourceMean p)) := N25_2.isProbabilityMeasure_gffLaw hm.1.2 (N24_3Fin.harm_loc hm.2.2.2.2)
  have hfit : (Background.proper dWin (sourceMean p)).fits (sourceSeed p) := ⟨.inl ⟨hm.1, hm.2.2.2.1, hm.2.2.2.2, rfl⟩, hm.2.1, fun h => absurd h hm.2.2.2.1⟩
  have hlaw : (Background.proper dWin (sourceMean p)).law = gffLaw dWin (sourceMean p) := ite_eq_right hm.2.2.2.1
  have h5 : ∀ᵐ φ ∂gffLaw dWin (sourceMean p), ∀ n (s : Side), ∀ t ≤ (rayDecode (c n s (restrictField (sO n) φ))).exitTime (sB n),
      Ray.live (around dWin 0) (sourceRay p (s.θ+π) φ) t ∧
      Ray.logPath (around dWin 0) (sourceRay p (s.θ+π) φ) t = (rayDecode (c n s (restrictField (sO n) φ))).tipLog t :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun s => N72_0Fin.Loc.read_line hs.2.2.1 (hc n s) (Ω := DiskField) (P := gffLaw dWin (sourceMean p)) (b := .proper dWin (sourceMean p)) hfit
      (h := id) ⟨aemeasurable_id, Measure.map_id.trans hlaw.symm⟩ (N72_0FinSrc.sourceVersion_of_a₀ hp hr _).2 (s_ob n (b := .proper dWin _) (sO_disk n))
  have hmn : AEMeasurable (fun x : DiskPair => -x.2) (markedLaw p) := (N72_0Fin.Ltc.meas_neg.comp measurable_snd).aemeasurable
  rw [← N72_0Fin.neg_field hp (low hp hr)] at h5
  filter_upwards [ae_of_ae_map hmn h5] with x hx n s t ht
  refine ⟨(hx n s t ht).1, ?_⟩
  show deck 0 (Ray.logPath _ _ t) = _
  rw [(hx n s t ht).2]; unfold deck; simp

/-- **There are readings.** -/
theorem read_ae {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∃ c : (n : ℕ) → Side → Fld (sO n) → RayPath, Fair c ∧ ∀ᵐ x ∂markedLaw p, Read p c x := by
  have hs := N72_0Fin.seed_sector hp hr
  have hq : flowing (sourceSeed p).q := ⟨hs.2.2.1.1, N40_2Rep.sector_q_lt hs⟩
  choose c hc hl using fun (n : ℕ) (s : Side) => N72_0Fin.Loc.exists_nice hs.2.2.1 hq (s.θ+π) (s_ob n (b := .proper dWin 0) (sO_disk n))
  exact ⟨c, fun n s φ => (hl n s φ).lin, read_of hp hr hc⟩

/-- The clause of 72.0 and 72.8 follows from the starts. -/
theorem germs_of_starts {p : ConeProfile} {c : (n : ℕ) → Side → Fld (sO n) → RayPath} (hc : Fair c) {x : DiskPair} (hx : Read p c x) {Z : BankPair}
    (h : Starts p x Z) : Germs p x Z := by
  intro s
  set e := rayDecode (c 0 s (restrictField (sO 0) (-x.2))) with he
  have h1 := rayArc_packed (hc 0 s _) (L := sourceLine p (s.θ+π) x) fun t ht => (hx 0 s t ht).2
  obtain ⟨S, ⟨v, hv, e1⟩, e2, e3⟩ := ((h s).and (h1.and (Iic_mem_atBot (e.exitTime (sB 0))))).exists
  refine ⟨v, hv, S, (hx 0 s S e3).1, ?_⟩
  rw [e1, rayArc_congr (ℓ' := e.tipLog) fun t ht => (hx 0 s t (ht.trans e3)).2]
  exact e2

theorem field_eq (p : ConeProfile) {U : Window} (hU : U ≤ dWin) {x y : DiskPair} (h : restrictField U (p.signed x) = restrictField U (p.signed y)) :
    restrictField U (-x.2) = restrictField U (-y.2) := by
  rw [N72_0Fin.Ltc.restrict_neg hU, N72_0Fin.Ltc.restrict_neg hU]
  refine congrArg _ ?_
  have e : ∀ z : DiskPair, p.signed z = z.2 + p.signed (default, 0) := fun z => by show z.2 + _ = z.2 + (0 + _); rw [zero_add]
  rw [e x, e y, N4_1.restrictField_add hU, N4_1.restrictField_add hU] at h
  exact add_right_cancel h

/-- **Fields which agree near the source give a common start.** -/
theorem common {p : ConeProfile} {c : (n : ℕ) → Side → Fld (sO n) → RayPath} {x y : DiskPair} (hx : Read p c x) (hy : Read p c y)
    {X Y : BankPair} (hX : Starts p x X) (hY : Starts p y Y) {U : Window} (h0 : (0 : ℂ) ∈ points U)
    (h : restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y)) (s : Side) :
    ∃ v ∈ Ioo (0 : ℝ) 1, ∃ w ∈ Ioo (0 : ℝ) 1, (X s).part 0 v = (Y s).part 0 w := by
  obtain ⟨n, hn⟩ := N72_0Fin.Vis.sO_low h0
  have hO : sO n ≤ U ⊓ dWin := le_inf (fun z hz => by
    exact hn.2 (subset_closure hz)) (s_ob n (b := .proper dWin 0) (sO_disk n)).le
  have h1 := field_eq p inf_le_right h
  have h2 : restrictField (sO n) (-x.2) = restrictField (sO n) (-y.2) := by
    rw [← N28_2Fin.restrict_restrict hO inf_le_right, h1, N28_2Fin.restrict_restrict hO inf_le_right]
  obtain ⟨S, ⟨v, hv, e1⟩, ⟨w, hw, e2⟩, e3⟩ :=
    ((hX s).and ((hY s).and (Iic_mem_atBot ((rayDecode (c n s (restrictField (sO n) (-x.2)))).exitTime (sB n))))).exists
  refine ⟨v, hv, w, hw, e1.trans (Eq.trans (rayArc_congr fun t ht => ?_) e2.symm)⟩
  rw [(hx n s t (ht.trans e3)).2, (hy n s t (h2 ▸ ht.trans e3)).2, h2]

end IGBlueprint.Lib.N72_8Fin
