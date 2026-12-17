import IGBlueprint.Lib.N4_5H
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N3_2

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric EMetric
open scoped NNReal ENNReal

/-! # Node 4.5: almost every chord of a legal word is a simple chord with record order

* `meas_exists`: for `K ⊆ ℝ²` compact and `C ⊆ Sph²` closed, the curves with
  `(c.run s, c.run t) ∈ C` for some `(s, t) ∈ K` form a measurable set.
* `measurableSet_simple`, `measurableSet_rec`: simplicity and record order are measurable.
* `path_good`: the path of a generated simple stage with infinite lifetime is a simple chord from
  `0` to `pole` in `closure half` with record order.
* `C3a`: almost every chord of a legal word is such a chord.
-/

namespace IGBlueprint.Lib.N4_5I

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Measurability -/

theorem meas_exists {K : Set (ℝ × ℝ)} (hK : IsCompact K) {C : Set (Sph × Sph)} (hC : IsClosed C) :
    MeasurableSet {c : Curve | ∃ z ∈ K, (c.run z.1, c.run z.2) ∈ C} := by
  obtain ⟨D, hDK, hDc, hKD⟩ := hK.isSeparable.exists_countable_dense_subset
  set F : Curve → ℝ × ℝ → Sph × Sph := fun c z => (c.run z.1, c.run z.2) with hF
  have hFc : ∀ c, Continuous (F c) := fun c =>
    ((N17_2Window.continuous_run c).comp continuous_fst).prodMk
      ((N17_2Window.continuous_run c).comp continuous_snd)
  have he : {c : Curve | ∃ z ∈ K, F c z ∈ C} =
      ⋂ m : ℕ, ⋃ d ∈ D, {c : Curve | infEDist (F c d) C < (m : ℝ≥0∞)⁻¹} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z, hzK, hzC⟩ m
      have hε : (0 : ℝ≥0∞) < (m : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top m)
      have hV : IsOpen {t : ℝ × ℝ | edist (F c t) (F c z) < (m : ℝ≥0∞)⁻¹} :=
        isOpen_lt ((hFc c).edist continuous_const) continuous_const
      obtain ⟨d, hdV, hdD⟩ := _root_.mem_closure_iff.1 (hKD hzK) _ hV (by simp [hε])
      exact ⟨d, hdD, lt_of_le_of_lt (infEDist_le_edist_of_mem hzC) hdV⟩
    · intro h
      choose d hdD hd using h
      obtain ⟨z, hzK, φ, hφ, hlim⟩ := hK.tendsto_subseq (fun m => hDK (hdD m))
      refine ⟨z, hzK, ?_⟩
      have h1 : Tendsto (fun m => infEDist (F c (d (φ m))) C) atTop (𝓝 (infEDist (F c z) C)) :=
        (continuous_infEDist.tendsto _).comp (((hFc c).tendsto z).comp hlim)
      have h2 : Tendsto (fun m => ((φ m : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp hφ.tendsto_atTop
      have h3 : infEDist (F c z) C ≤ 0 :=
        le_of_tendsto_of_tendsto' h1 h2 fun m => (hd (φ m)).le
      rw [← hC.closure_eq, mem_closure_iff_infEDist_zero]
      exact le_antisymm h3 bot_le
  show MeasurableSet {c : Curve | ∃ z ∈ K, F c z ∈ C}
  rw [he]
  refine MeasurableSet.iInter fun m => MeasurableSet.biUnion hDc fun d _ => ?_
  have hm : Measurable fun c : Curve => F c d :=
    (N1_1.measurable_run _).prodMk (N1_1.measurable_run _)
  exact measurableSet_lt (continuous_infEDist.measurable.comp hm) measurable_const

theorem isCompact_box {S : Set (ℝ × ℝ)} (hS : IsClosed S) (hsub : S ⊆ Icc 0 1 ×ˢ Icc 0 1) :
    IsCompact S :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS hsub

/-- Pairs of times at least `1/(n+1)` apart. -/
def Kn (n : ℕ) : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ {z | z.1 + 1 / ((n : ℝ) + 1) ≤ z.2}

theorem isCompact_Kn (n : ℕ) : IsCompact (Kn n) :=
  isCompact_box ((isClosed_Icc.prod isClosed_Icc).inter
    (isClosed_le (continuous_fst.add continuous_const) continuous_snd)) inter_subset_left

theorem simple_iff (c : Curve) :
    c.Simple ↔ ∀ n : ℕ, ¬ ∃ z ∈ Kn n, (c.run z.1, c.run z.2) ∈ diagonal Sph := by
  constructor
  · rintro hs n ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    have := hs h1 h2 h4
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [mem_ofPred_eq] at h3
    linarith
  · intro h s hs t ht he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      exact h n ⟨(s, t), ⟨⟨hs, ht⟩, by simp only [mem_ofPred_eq]; linarith⟩, he⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      exact h n ⟨(t, s), ⟨⟨ht, hs⟩, by simp only [mem_ofPred_eq]; linarith⟩, he.symm⟩

theorem measurableSet_simple : MeasurableSet {c : Curve | c.Simple} := by
  have : {c : Curve | c.Simple} =
      ⋂ n : ℕ, {c : Curve | ∃ z ∈ Kn n, (c.run z.1, c.run z.2) ∈ diagonal Sph}ᶜ := by
    ext c; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, simple_iff]
  rw [this]
  exact MeasurableSet.iInter fun n => (meas_exists (isCompact_Kn n) isClosed_diagonal).compl

/-- Pairs of interior times, ordered with gap, away from the ends. -/
def Kr (n : ℕ) : Set (ℝ × ℝ) :=
  {z | 1 / ((n : ℝ) + 1) ≤ z.1 ∧ z.1 + 1 / ((n : ℝ) + 1) ≤ z.2 ∧ z.2 ≤ 1 - 1 / ((n : ℝ) + 1)}

theorem isCompact_Kr (n : ℕ) : IsCompact (Kr n) := by
  refine isCompact_box ?_ ?_
  · refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le (continuous_fst.add continuous_const) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  · rintro z ⟨h1, h2, h3⟩
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Real value pairs on one side, with the first at least as far out. -/
def Br (m : ℕ) : Set (ℝ × ℝ) :=
  {xy | 1 / ((m : ℝ) + 1) ≤ xy.1 * xy.2 ∧ |xy.2| ≤ |xy.1| ∧ |xy.1| ≤ (m : ℝ) + 1}

def Cr (m : ℕ) : Set (Sph × Sph) := (fun xy : ℝ × ℝ => (realPt xy.1, realPt xy.2)) '' Br m

theorem isClosed_Cr (m : ℕ) : IsClosed (Cr m) := by
  have hcont : Continuous fun xy : ℝ × ℝ => (realPt xy.1, realPt xy.2) :=
    ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp continuous_fst).prodMk
      ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp continuous_snd)
  have hB : IsCompact (Br m) := by
    refine ((isCompact_Icc (a := -((m : ℝ) + 1)) (b := (m : ℝ) + 1)).prod
      (isCompact_Icc (a := -((m : ℝ) + 1)) (b := (m : ℝ) + 1))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const (continuous_fst.mul continuous_snd)).inter
        ((isClosed_le continuous_snd.abs continuous_fst.abs).inter
          (isClosed_le continuous_fst.abs continuous_const))
    · rintro ⟨x, y⟩ ⟨-, h2, h3⟩
      simp only at h2 h3
      exact ⟨abs_le.1 h3, abs_le.1 (h2.trans h3)⟩
  exact (hB.image hcont).isClosed

theorem rec_iff (c : Curve) :
    N4_5D.Rec c ↔ ∀ n m : ℕ, ¬ ∃ z ∈ Kr n, (c.run z.1, c.run z.2) ∈ Cr m := by
  constructor
  · rintro hr n m ⟨z, ⟨h1, h2, h3⟩, ⟨⟨x, y⟩, ⟨hb1, hb2, -⟩, he⟩⟩
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hq : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    simp only [Prod.mk.injEq] at he
    have := hr z.1 z.2 x y (by linarith) (by linarith) (by linarith) he.1.symm he.2.symm
      (by simp only at hb1; linarith)
    simp only at hb2
    linarith
  · intro h u v x y hu huv hv hru hrv hxy
    by_contra hle
    push Not at hle
    have hmin : 0 < min u (min (v - u) (1 - v)) := lt_min hu (lt_min (by linarith) (by linarith))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hmin
    obtain ⟨m1, hm1⟩ := exists_nat_one_div_lt hxy
    obtain ⟨m2, hm2⟩ := exists_nat_ge |x|
    set m := max m1 m2
    have hm1' : 1 / ((m : ℝ) + 1) ≤ 1 / ((m1 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)
    have hm2' : (m2 : ℝ) ≤ m := by exact_mod_cast le_max_right _ _
    have h1 : 1 / ((n : ℝ) + 1) < u := lt_of_lt_of_le hn (min_le_left _ _)
    have h2 : 1 / ((n : ℝ) + 1) < v - u :=
      lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : 1 / ((n : ℝ) + 1) < 1 - v :=
      lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_right _ _))
    refine h n m ⟨(u, v), ⟨h1.le, by simp only; linarith, by simp only; linarith⟩,
      ⟨(x, y), ⟨by simp only; linarith, hle, by simp only; linarith⟩, ?_⟩⟩
    simp only [hru, hrv]

theorem measurableSet_rec : MeasurableSet {c : Curve | N4_5D.Rec c} := by
  have : {c : Curve | N4_5D.Rec c} =
      ⋂ n : ℕ, ⋂ m : ℕ, {c : Curve | ∃ z ∈ Kr n, (c.run z.1, c.run z.2) ∈ Cr m}ᶜ := by
    ext c; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, rec_iff]
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
    (meas_exists (isCompact_Kr n) (isClosed_Cr m)).compl

/-- The good chords. -/
def Good (c : Curve) : Prop :=
  c.Simple ∧ c.run 0 = pt 0 ∧ c.run 1 = pole ∧ c.trace ⊆ closure half ∧ N4_5D.Rec c

theorem measurableSet_good : MeasurableSet {c : Curve | Good c} := by
  have h0 : MeasurableSet {c : Curve | c.run 0 = pt 0} :=
    N1_1.measurable_run 0 (measurableSet_singleton _)
  have h1 : MeasurableSet {c : Curve | c.run 1 = pole} :=
    N1_1.measurable_run 1 (measurableSet_singleton _)
  have hT := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  exact measurableSet_simple.inter (h0.inter (h1.inter (hT.inter measurableSet_rec)))

/-! ### The path of a simple stage -/

theorem tau_lt {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v < 1) :
    (u / (1 - u)).toNNReal < (v / (1 - v)).toNNReal := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 - v := by linarith
  rw [Real.toNNReal_lt_toNNReal_iff (div_pos (by linarith) h2), div_lt_div_iff₀ h1 h2]
  nlinarith

theorem fromTime_lt {a : Stage} (hl : a.life = ⊤) {u : ℝ} (hu : u < 1) :
    a.fromTime u = pt (a.η (u / (1 - u)).toNNReal) := by
  unfold Stage.fromTime; rw [if_pos hu]

theorem fromTime_one {a : Stage} (hl : a.life = ⊤) : a.fromTime 1 = pole := by
  unfold Stage.fromTime Stage.endPoint; simp [hl]

theorem fromTime_ne {a : Stage} (hs : SimpleStage a) (hl : a.life = ⊤) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : a.fromTime u ≠ a.fromTime v := by
  rw [fromTime_lt hl (lt_of_lt_of_le huv hv)]
  rcases hv.lt_or_eq with hv1 | rfl
  · rw [fromTime_lt hl hv1]
    intro he
    have he' := OnePoint.coe_injective he
    have := hs.1 (by simp [hl]) (by simp [hl]) he'
    exact (tau_lt hu huv hv1).ne this
  · rw [fromTime_one hl]
    exact OnePoint.coe_ne_infty _

/-- **The path of a generated simple stage with infinite lifetime.** -/
theorem path_good {a : Stage} (hg : a.generated) (hs : SimpleStage a) (hl : a.life = ⊤) :
    Good a.path := by
  set p := N1_1.rawOf (N4_3Start.fromTime_continuousOn hg) with hpdef
  have hpath : a.path = Curve.ofRaw p := N1_1.ofFun_eq_rawOf _
  have hp : ∀ t : I, p t = a.fromTime t := fun t => rfl
  have hinj : Function.Injective p := by
    intro s t he
    rw [hp, hp] at he
    rcases lt_trichotomy (s : ℝ) t with h | h | h
    · exact absurd he (fromTime_ne hs hl s.2.1 h t.2.2)
    · exact Subtype.ext h
    · exact absurd he.symm (fromTime_ne hs hl t.2.1 h s.2.2)
  have hL := N4_5B.clock_pos hinj
  refine ⟨hpath ▸ N4_5B.simple_ofRaw hinj, ?_, ?_, ?_, ?_⟩
  · have := N4_3Start.path_start hg
    simpa [Curve.start, realPt] using this
  · have := N4_3Rep.finish_ofRaw p
    rw [← hpath] at this
    show a.path.finish = pole
    rw [this, hp]
    exact fromTime_one hl
  · have := N3_2.trace_raw hg
    rwa [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)] at this
  · intro u v x y hu huv hv hru hrv hxy
    rw [hpath] at hru hrv
    obtain ⟨tu, htu⟩ := N4_3Rep.Phi_surj p hL ⟨u, hu.le, (huv.trans hv).le⟩
    obtain ⟨tv, htv⟩ := N4_3Rep.Phi_surj p hL ⟨v, (hu.trans huv).le, hv.le⟩
    have eu : (N4_3Rep.Phi p tu : ℝ) = u := congrArg Subtype.val htu
    have ev : (N4_3Rep.Phi p tv : ℝ) = v := congrArg Subtype.val htv
    have hru' : a.fromTime tu = realPt x := by
      rw [← hp, ← N4_5B.run_Phi hinj, eu]; exact hru
    have hrv' : a.fromTime tv = realPt y := by
      rw [← hp, ← N4_5B.run_Phi hinj, ev]; exact hrv
    have htuv : (tu : ℝ) < tv := by
      by_contra hle
      push Not at hle
      have := N4_3Rep.Phi_mono p (show tv ≤ tu from hle)
      have : v ≤ u := by rw [← eu, ← ev]; exact this
      linarith
    have htv1 : (tv : ℝ) < 1 := by
      refine lt_of_le_of_ne tv.2.2 fun h1 => ?_
      have : tv = 1 := Subtype.ext h1
      rw [this, N4_3Rep.Phi_one p hL] at ev
      simp at ev; linarith
    have htu0 : 0 < (tu : ℝ) := by
      refine lt_of_le_of_ne tu.2.1 fun h0 => ?_
      have : tu = 0 := Subtype.ext h0.symm
      rw [this, N4_3Rep.Phi_zero p hL] at eu
      simp at eu; linarith
    rw [fromTime_lt hl (htuv.trans htv1)] at hru'
    rw [fromTime_lt hl htv1] at hrv'
    set τu := ((tu : ℝ) / (1 - tu)).toNNReal
    set τv := ((tv : ℝ) / (1 - tv)).toNNReal
    have hx : a.η τu = x := OnePoint.coe_injective hru'
    have hy : a.η τv = y := OnePoint.coe_injective hrv'
    have hτ : τu < τv := tau_lt tu.2.1 htuv htv1
    have hτv : 0 < τv := Real.toNNReal_pos.2 (div_pos (htu0.trans htuv) (by linarith))
    obtain ⟨s', hrec⟩ := hs.2.1 τv hτv (by simp [hl]) (by rw [hy]; simp)
    have h1 := hrec.2.1
    have h2 := hrec.2.2 τu hτ (by rw [hx]; simp)
    rw [hy] at h1 h2
    rw [hx] at h2
    simp only [Complex.ofReal_re, Side.ray, mem_ofPred_eq] at h1 h2
    cases s' with
    | left =>
      simp only [Side.sign] at h1 h2
      have hy0 : y < 0 := by linarith
      have hx0 : x < 0 := by nlinarith
      rw [abs_of_neg hx0, abs_of_neg hy0]; linarith
    | right =>
      simp only [Side.sign] at h1 h2
      have hy0 : 0 < y := by linarith
      have hx0 : 0 < x := by nlinarith
      rw [abs_of_pos hx0, abs_of_pos hy0]; linarith

/-! ### Almost every chord of a legal word -/

/-- **(C3a)** -/
theorem C3a (k : ℝ) (w : Word) (hk : ordinary k) (hw : w.ready) (hl : w.legal) :
    ∀ᵐ c ∂chordal k w, Good c := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hl.1)
  obtain ⟨e, X, ⟨-, ⟨F, B, hE⟩, hae⟩, hXa, hlaw⟩ := hS
  haveI := hE.1
  have hζ : ∀ᵐ ω ∂e.law, (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ :=
    InteractingSLE.Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hl.1 (N6_3.leftAdm hl)
      (N6_3.rightAdm hl) hE.2
  have hsimple : ∀ᵐ ω ∂e.law, SimpleStage (X ω) := by
    have h := n2_8 k w hk hw
    rw [← hlaw] at h
    exact ae_of_ae_map hXa h
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]; exact PathMeasurable.aemeasurable_path hk.1 hl.1
  have hch : chordal k w = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]
  rw [hch, ae_map_iff (hp.comp_aemeasurable hXa) measurableSet_good]
  filter_upwards [hζ, hsimple, hae] with ω h1 h2 h3
  exact path_good h3.2 h2 h1

/-- **(C3)**, the third conjunct of node 4.5. -/
theorem C3 (k : ℝ) (w : Word) (hk : ordinary k) (hw : w.ready) :
    w.legal → ∀ᵐ c ∂chordal k w, ∀ A, IsComp (H \ c.finiteTrace) A →
      ∃ p : Pocket, p.ofChord c ∧ A = points p.dom := fun hl =>
  (C3a k w hk hw hl).mono fun _ hc _ hA =>
    N4_5H.all_pocket hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hA

end IGBlueprint.Lib.N4_5I
