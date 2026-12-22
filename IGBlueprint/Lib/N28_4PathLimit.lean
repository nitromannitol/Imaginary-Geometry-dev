import IGBlueprint.Lib.N28_4Defs
import IGBlueprint.Lib.N28_4Coordinate
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N26_3_PlanePaths
import IGBlueprint.Lib.N26_3_ExitLevel

/-!
# Node 28.4: the compactified path of a plane ray

The prefixes of an entrance ray tend to its compactified path, and so do the translated codes
of a ray sample. Hence `limitPath` is the translated compactified path and ends at the pole.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

open IGBlueprint.Lib.N24_5Ray

attribute [local instance] CurveBorel.sphMetric

/-- `u ↦ e^s u / (1 + e^s u)` up to `u₀ = e^(r-s)`, then linear up to `1`. -/
def clock (s r u : ℝ) : ℝ :=
  if u ≤ Real.exp (r - s) then Real.exp s * u / (1 + Real.exp s * u)
  else sig r + (u - Real.exp (r - s)) * ((1 - sig r) / (1 - Real.exp (r - s)))

theorem exists_clock_iso {s r : ℝ} (hrs : r < s) :
    ∃ φ : unitInterval ≃o unitInterval, ∀ u : unitInterval, (φ u : ℝ) = clock s r u := by
  set u0 := Real.exp (r - s) with hu0
  have h0 : 0 < u0 := Real.exp_pos _
  have h1 : u0 < 1 := by
    rw [hu0, Real.exp_lt_one_iff]; linarith
  have hmul : Real.exp s * u0 = Real.exp r := by
    rw [hu0, ← Real.exp_add]; congr 1; ring
  have hsw : Real.exp s * u0 / (1 + Real.exp s * u0) = sig r := by rw [hmul]; rfl
  have hslope : 0 < (1 - sig r) / (1 - u0) :=
    div_pos (sub_pos.2 (sig_lt_one r)) (sub_pos.2 h1)
  have hmob : ∀ a b : ℝ, 0 ≤ a → a < b →
      Real.exp s * a / (1 + Real.exp s * a) < Real.exp s * b / (1 + Real.exp s * b) := by
    intro a b ha hab
    have hE := Real.exp_pos s
    have hda : 0 < 1 + Real.exp s * a := by positivity
    have hdb : 0 < 1 + Real.exp s * b := by
      have : 0 ≤ b := ha.trans hab.le
      positivity
    rw [div_lt_div_iff₀ hda hdb]
    have := mul_lt_mul_of_pos_left hab hE
    nlinarith
  have hmono : StrictMonoOn (clock s r) (Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    unfold clock
    rw [← hu0]
    by_cases hbu : b ≤ u0
    · rw [if_pos (hab.le.trans hbu), if_pos hbu]
      exact hmob a b ha.1 hab
    · have hbu' : u0 < b := not_le.1 hbu
      rw [if_neg hbu]
      have hpos : 0 < (b - u0) * ((1 - sig r) / (1 - u0)) := mul_pos (sub_pos.2 hbu') hslope
      by_cases hau : a ≤ u0
      · rw [if_pos hau]
        have : Real.exp s * a / (1 + Real.exp s * a) ≤ sig r := by
          rcases hau.lt_or_eq with h | h
          · rw [← hsw]; exact (hmob a u0 ha.1 h).le
          · rw [h, hsw]
        linarith
      · rw [if_neg hau]
        have := mul_lt_mul_of_pos_right (sub_lt_sub_right hab u0) hslope
        linarith
  have hz : clock s r 0 = 0 := by
    unfold clock
    rw [← hu0, if_pos h0.le]; simp
  have hone : clock s r 1 = 1 := by
    unfold clock
    rw [← hu0, if_neg (not_le.2 h1)]
    have : (1 - u0) ≠ 0 := (sub_pos.2 h1).ne'
    field_simp
    ring
  have hmem : ∀ u : unitInterval, clock s r u ∈ unitInterval := by
    intro u
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have a := hmono.monotoneOn h01 u.2 u.2.1
    have b := hmono.monotoneOn u.2 h11 u.2.2
    rw [hz] at a
    rw [hone] at b
    exact ⟨a, b⟩
  have hcont : Continuous fun u : unitInterval => clock s r u := by
    unfold clock
    rw [← hu0]
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
    · refine (continuous_const.mul continuous_subtype_val).div
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun u => ?_
      have := u.2.1
      have := Real.exp_pos s
      positivity
    · exact continuous_const.add ((continuous_subtype_val.sub continuous_const).mul continuous_const)
    · intro u hu
      rw [hu, hsw, sub_self, zero_mul, add_zero]
  let f : unitInterval → unitInterval := fun u => ⟨clock s r u, hmem u⟩
  have hf : StrictMono f := fun a b hab => hmono a.2 b.2 hab
  have hfc : Continuous f := hcont.subtype_mk _
  have hsur : Function.Surjective f := by
    intro y
    have hf0 : f 0 = 0 := Subtype.ext hz
    have hf1 : f 1 = 1 := Subtype.ext hone
    have := intermediate_value_univ (0 : unitInterval) 1 hfc
    exact this ⟨by rw [hf0]; exact y.2.1, by rw [hf1]; exact y.2.2⟩
  exact ⟨StrictMono.orderIsoOfSurjective f hf hsur, fun u => rfl⟩

/-- Late prefixes are uniformly close to the compactified path, up to a clock change. -/
theorem prefix_close {e : PlaneRay} (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in atTop, ∃ φ : unitInterval ≃o unitInterval, ∀ u : unitInterval,
      dist (pt (arcFun e s u)) (pathFun e (φ u)) ≤ δ := by
  have hpole : Tendsto (fun t => pt (e.η t)) atTop (𝓝 pole) := tendsto_pt_cobounded.comp ht
  obtain ⟨r, hr⟩ := Metric.tendsto_atTop.1 hpole (δ / 2) (half_pos hδ)
  filter_upwards [eventually_gt_atTop r] with s hs
  obtain ⟨φ, hφ⟩ := exists_clock_iso hs
  refine ⟨φ, fun u => ?_⟩
  rw [hφ u]
  have h0 : 0 < Real.exp (r - s) := Real.exp_pos _
  have h1 : Real.exp (r - s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  rcases u.2.1.eq_or_lt with hu | hu
  · have hc : clock s r u = 0 := by
      unfold clock
      rw [← hu, if_pos h0.le]; simp
    rw [hc, pathFun_zero]
    unfold arcFun
    rw [if_pos (le_of_eq hu.symm), dist_self]
    exact hδ.le
  have harc : arcFun e s u = e.η (s + Real.log u) := by
    unfold arcFun
    rw [if_neg (not_le.2 hu)]
  rw [harc]
  by_cases hcase : (u : ℝ) ≤ Real.exp (r - s)
  · have hc : clock s r u = sig (s + Real.log u) := by
      unfold clock sig
      rw [if_pos hcase, Real.exp_add, Real.exp_log hu]
    rw [hc, pathFun_sig, dist_self]
    exact hδ.le
  have hcase' : Real.exp (r - s) < u := not_le.1 hcase
  have hlate : r ≤ s + Real.log u := by
    have := Real.log_lt_log h0 hcase'
    rw [Real.log_exp] at this
    linarith
  have hslope : 0 < (1 - sig r) / (1 - Real.exp (r - s)) :=
    div_pos (sub_pos.2 (sig_lt_one r)) (sub_pos.2 h1)
  have hv : sig r < clock s r u := by
    unfold clock
    rw [if_neg hcase]
    have := mul_pos (sub_pos.2 hcase') hslope
    linarith
  have hv1 : clock s r u ≤ 1 := by
    have := (φ u).2.2
    rwa [hφ u] at this
  have hpath : dist (pathFun e (clock s r u)) pole ≤ δ / 2 := by
    rcases hv1.eq_or_lt with h | h
    · rw [h]
      unfold pathFun
      rw [if_neg (by norm_num), if_neg (lt_irrefl _), dist_self]
      exact (half_pos hδ).le
    · set v := clock s r u with hvdef
      have hv0 : 0 < v := (sig_pos r).trans hv
      have hq : 0 < v / (1 - v) := div_pos hv0 (sub_pos.2 h)
      have hsv : sig (Real.log (v / (1 - v))) = v := by
        unfold sig
        rw [Real.exp_log hq]
        have : (1 - v) ≠ 0 := (sub_pos.2 h).ne'
        field_simp
        ring
      have hrv : r ≤ Real.log (v / (1 - v)) := by
        refine (sig_strictMono.lt_iff_lt.1 ?_).le
        rw [hsv]; exact hv
      rw [← hsv, pathFun_sig]
      exact (hr _ hrv).le
  have h2 := (hr _ hlate).le
  calc dist (pt (e.η (s + Real.log u))) (pathFun e (clock s r u))
      ≤ dist (pt (e.η (s + Real.log u))) pole + dist pole (pathFun e (clock s r u)) :=
        dist_triangle _ _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h2 (by rw [dist_comm]; exact hpath)
    _ = δ := add_halves δ

/-- The translated prefixes tend to the translated compactified path. -/
theorem tendsto_map_prefix {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) {T : SphereMap} (hT : Continuous T)
    {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) :
    directedLimit atTop (fun n => (e.prefixTo (S n)).map T) (e.path.map T) := by
  have hpre : ∀ s, (e.prefixTo s).map T = Curve.ofFun (T ∘ fun τ => pt (arcFun e s τ)) := by
    intro s
    have hc : ContinuousOn (fun τ => pt (arcFun e s τ)) unitInterval :=
      OnePoint.continuous_coe.comp_continuousOn (continuousOn_arcFun hg s)
    have he : e.prefixTo s = Curve.ofFun (fun τ => pt (arcFun e s τ)) := by
      unfold PlaneRay.prefixTo arcFun
      congr 1
      funext τ
      split <;> rfl
    rw [he, N5_2.map_ofFun hc hT]
  have hpath : e.path.map T = Curve.ofFun (T ∘ pathFun e) := by
    rw [path_eq, N5_2.map_ofFun (continuous_pathFun hg ht).continuousOn hT]
  refine (CurveMeas.directedLimit_iff _ _).2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have huc : UniformContinuous T := CompactSpace.uniformContinuous_of_continuous hT
  have hε' : 0 < ε / (2 * (π / 2)) := by have := Real.pi_pos; positivity
  obtain ⟨δ, hδ, hδT⟩ := Metric.uniformContinuous_iff.1 huc _ hε'
  filter_upwards [hS.eventually (prefix_close ht (half_pos hδ))] with n hn
  obtain ⟨φ, hφ⟩ := hn
  have hc : Continuous fun u : unitInterval => T (pt (arcFun e (S n) u)) :=
    hT.comp (OnePoint.continuous_coe.comp
      (continuousOn_arcFun hg (S n)).restrict)
  have hc' : Continuous fun u : unitInterval => T (pathFun e u) :=
    hT.comp ((continuous_pathFun hg ht).comp continuous_subtype_val)
  let f : RawCurve := ⟨_, hc⟩
  let f' : RawCurve := ⟨_, hc'⟩
  have hf : (e.prefixTo (S n)).map T = Curve.ofRaw f := by
    rw [hpre]; exact N17_2Chart.ofFun_eq fun _ => rfl
  have hf' : e.path.map T = Curve.ofRaw f' := by
    rw [hpath]; exact N17_2Chart.ofFun_eq fun _ => rfl
  have hle : matchCost f f' ≤ π / 2 * (ε / (2 * (π / 2))) := by
    refine matchCost_le f f' φ _ fun u => ?_
    refine (CurveBorel.sdist_le_dist _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (hδT ((hφ u).trans_lt (half_lt_self hδ))).le
  have heq : π / 2 * (ε / (2 * (π / 2))) = ε / 2 := by
    have := Real.pi_pos.ne'
    field_simp
  show Curve.fd _ _ < ε
  rw [hf, hf', CurveBorel.fd_ofRaw]
  exact (hle.trans_eq heq).trans_lt (half_lt_self hε)

/-- The exit times of the exhausting windows tend to infinity. -/
theorem tendsto_exitTime {e : PlaneRay} (hg : e.generated) (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) :
    Tendsto (fun n => e.exitTime (exhauster ⊤ n)) atTop atTop := by
  have hw := N26_3.plane_levels
  have hzero : ∀ n, (0 : ℂ) ∈ points (exhauster ⊤ n) := fun n => (hw.1 n).1.1
  have hne : ∀ n, {s | e.η s ∉ points (exhauster ⊤ n)}.Nonempty := fun n =>
    N22_1.generated_has_exit hg (hzero n)
      ((hw.1 n).1.2.2.1.isBounded.subset subset_closure)
  have hbdd : ∀ n, BddBelow {s | e.η s ∉ points (exhauster ⊤ n)} := fun n => by
    obtain ⟨a, ha⟩ := eventually_atBot.1
      (h0.eventually ((exhauster ⊤ n).isOpen.mem_nhds (hzero n)))
    exact ⟨a, fun t ht => le_of_not_ge fun h => ht (ha t h)⟩
  have hmono : Monotone fun n => e.exitTime (exhauster ⊤ n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    refine csInf_le_csInf (hbdd n) (hne (n + 1)) fun s hs h => hs ?_
    exact (subset_closure.trans (hw.1 n).2.2) h
  refine tendsto_atTop_atTop_of_monotone hmono fun t => ?_
  obtain ⟨n, hn⟩ := N26_3.plane_level t
  exact ⟨n, hn e hg hc⟩

/-- **The compactified path of a ray sample** (IG 12082–90). -/
theorem path_limit {Ω : Type} [MeasurableSpace Ω] {k θ : ℝ} (hk : flowing k) {b : Background}
    {P : Measure Ω} {h : Ω → Fld b.U} (hu : b.U = ⊤) {z : ℂ} {X : Ω → Ray}
    (hs : RaySample b (.flow k 0 0) P z θ h X) :
    ∀ᵐ x ∂P, directedLimit atTop (Ray.geometry ⊤ z (X x)) (Ray.limitPath ⊤ z (X x)) ∧
      (Ray.limitPath ⊤ z (X x)).finish = pole := by
  obtain ⟨U, m, g⟩ := b
  subst hu
  obtain ⟨hp, -, -, -⟩ := flow_graph hk
  obtain ⟨-, -, hbr⟩ := hs
  change if (⊤ : Window) = ⊤ then _ else _ at hbr
  rw [if_pos rfl] at hbr
  obtain ⟨e, hl, ha⟩ := hbr
  set p : Seed := .flow k 0 0 with hpdef
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hadm : ∀ᵐ y ∂entrance p, y.1.admissible := hE.2.1.2.2.1
  have hTransRay : ∀ᵐ y ∂p.rayLaw, Tendsto y.η atTop (Bornology.cobounded ℂ) :=
    (n20_1 p.q p.ρ p.μ hp.1 hp.2).2.mono fun y hy => N24_5.tendsto_cobounded_of_pt hy
  have hTrans : ∀ᵐ y ∂entrance p, Tendsto y.1.η atTop (Bornology.cobounded ℂ) :=
    ae_of_ae_map measurable_fst.aemeasurable ((N24_5.map_fst_entrance hp).symm ▸ hTransRay)
  have hall := hadm.and hTrans
  rw [← hl.2] at hall
  have hall' := ae_of_ae_map hl.1 hall
  filter_upwards [hall', ha] with x hx hax
  obtain ⟨i, -, hi⟩ := hax
  obtain ⟨hax', ht⟩ := hx
  have hgen : (e x).generated := fun T => (hax'.2 T).1
  have hcont : Continuous (e x).η := (N21_3.admissible_cont hax').1.2
  have htop : around ⊤ z = (⊤ : Window) := if_pos rfl
  have hgeo : Ray.geometry ⊤ z (X x) =
      fun n => ((e x).prefixTo ((e x).exitTime (exhauster ⊤ n))).map (translate z) := by
    funext n
    show (Ray.code (around ⊤ z) (X x) n).map (translate z) = _
    rw [htop, hi, N26_3.plane_paths hgen hcont i n]
    rfl
  have hd : directedLimit atTop (Ray.geometry ⊤ z (X x)) ((e x).path.map (translate z)) := by
    rw [hgeo]
    exact tendsto_map_prefix hgen ht (N5_2.continuous_translate z)
      (tendsto_exitTime hgen hcont (hgen 0).1)
  have hd' : directedLimit atTop (Ray.geometry ⊤ z (X x)) (Ray.limitPath ⊤ z (X x)) :=
    Classical.epsilon_spec (p := fun c => directedLimit atTop (Ray.geometry ⊤ z (X x)) c) ⟨_, hd⟩
  have heq : Ray.limitPath ⊤ z (X x) = (e x).path.map (translate z) :=
    by
      refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
      have := Tendsto.add hd' hd
      rw [add_zero] at this
      exact ge_of_tendsto' this fun n => dist_triangle_left _ _ _
  refine ⟨hd', ?_⟩
  have hcp := continuous_pathFun hgen ht
  have hm : (e x).path.map (translate z) = Curve.ofRaw
      ⟨_, (N5_2.continuous_translate z).comp (hcp.comp (continuous_subtype_val (p := unitInterval)))⟩ := by
    rw [path_eq, N5_2.map_ofFun hcp.continuousOn (N5_2.continuous_translate z)]
    exact N17_2Chart.ofFun_eq fun _ => rfl
  rw [heq, hm, N4_3Rep.finish_ofRaw]
  change translate z (pathFun (e x) 1) = pole
  have h1 : pathFun (e x) 1 = pole := by
    unfold pathFun
    rw [if_neg (by norm_num), if_neg (lt_irrefl _)]
  rw [h1]
  rfl

end IGBlueprint.Lib.N28_4
