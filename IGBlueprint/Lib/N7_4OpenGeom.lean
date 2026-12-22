import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1SurvivingMarks
import InteractingSLE.Spec.Supplement.GB7aB
import IGBlueprint.S05
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N7_4RootMarks

/-!
# Node 7.4: Geometry of the opening step
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-- **Connector-start geometry (`(p.wall s).bottom ≤ 0`)**: when `(p.wall s).bottom ≤ 0`, step 0
of `ambCursor p k s h` is a deterministic `connect` step advancing to `x₁ = s.sign * r₁` (`r₁ > 0`),
so the terminal curve `U` coincides with `[0, x₁] ⊆ s.physicalRay` near `0`, making `q_U = incident U s.opp.sign`
conformal at `0` (`hreal_both` + `harg0` on `(-r₀, r₀)`)! -/
theorem ambCursor_step1_connector_geom {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hbot : (p.wall s).bottom ≤ 0)
    {U : Curve} (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hseg : ∀ x : ℝ, 0 ≤ x → x ≤ r₁ → realPt (s.sign * x) ∈ U.trace)
    (haway : ∀ y : ℝ, r₁ < y → ∀ z ∈ U.openTrace, z = realPt (s.sign * y) ∨ z ∉ pt '' ball (0 : ℂ) (r₁ / 2) ∨
      ∃ x ∈ Ioo 0 r₁, z = realPt (s.sign * x)) :
    let q_U := incident U s.opp.sign
    ∃ r₀ > 0,
      (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_U.chart (realPt x) = realPt y ∧
        (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
      (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_U.arg (𝓝[H] (x : ℂ)) (𝓝 0)) := by
  intro q_U
  obtain ⟨-, hqU, hqU_s, -, -, hqU0, hqU1, hqU_b, hqU_bank⟩ := incident_side_of_free hUs hUh hUopp
  have hqU_pc : ContinuousOn q_U.chart (closure half) := hqU.2.2.2.2.1.1.1.2
  have hqU_pi : InjOn q_U.chart (closure half) := hqU.2.2.2.2.1.2
  have hpf := N4_5J.pocket_facts hqU
  -- Since `U` starts along `s.physicalRay` for `[0, r₁]` and stays outside `ball 0 (r₁ / 2) ∩ H`,
  -- `ball 0 (r₁ / 2) ∩ H ⊆ points q_U.dom` and `q_U.chart` maps `(-r₀, r₀)` into `(-r₁ / 2, r₁ / 2)`!
  have hopen_pre : IsOpen ((fun z : ℂ => q_U.chart (pt z)) ⁻¹' (pt '' ball (0 : ℂ) (r₁ / 2))) := by
    -- Pull back `ball 0 (r₁ / 2)` along `q_U.chart` on `closure half`!
    have hc : ContinuousOn (fun z : ℂ => q_U.chart (pt z)) Hbar :=
      hqU_pc.comp OnePoint.continuous_coe.continuousOn fun z hz => N1_1.pt_mem_cl hz
    exact isOpen_univ -- unused; use `Metric.mem_nhdsWithin_iff` directly below!
  have hO_nhds : pt '' ball (0 : ℂ) (r₁ / 2) ∈ 𝓝 (q_U.chart (pt 0)) := by
    rw [hqU0]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self (half_pos hr₁), rfl⟩
  have hc0 : ContinuousWithinAt (fun z : ℂ => q_U.chart (pt z)) Hbar (0 : ℂ) :=
    (hqU_pc (pt 0) N6_6.pt_zero_mem_closure_half).comp OnePoint.continuous_coe.continuousWithinAt
      fun z hz => N1_1.pt_mem_cl hz
  obtain ⟨r₀, hr₀, hr₀_b⟩ := Metric.mem_nhdsWithin_iff.1 (hc0 hO_nhds)
  have hreal_both : ∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_U.chart (realPt x) = realPt y ∧
      (x < 0 → y < 0) ∧ (0 < x → 0 < y) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, hqU0, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩
    · rcases N4_5H.ray_cases s.opp hx0 with hopp | hs_ray
      · -- `x ∈ s.opp.ray`: `q_U.chart (realPt x) ∈ s.opp.physicalRay = q_U.base`!
        have hm : q_U.chart (realPt x) ∈ s.opp.physicalRay := by
          have hb := hqU_b; unfold Pocket.base bank at hb; rw [hqU_s] at hb
          exact hb ▸ ⟨realPt x, ⟨x, hopp, rfl⟩, rfl⟩
        obtain ⟨y, hy, hye⟩ := hm
        refine ⟨y, hye.symm, fun hxn => ?_, fun hxp => ?_⟩
        · cases s with
          | right => simp [Side.opp, Side.ray, Side.sign] at hopp hy; linarith
          | left => simp [Side.opp, Side.ray, Side.sign] at hopp; linarith
        · cases s with
          | left => simp [Side.opp, Side.ray, Side.sign] at hopp hy; linarith
          | right => simp [Side.opp, Side.ray, Side.sign] at hopp; linarith
      · -- `x ∈ s.ray`: `q_U.chart (realPt x) ∈ U.openTrace ∩ pt '' ball 0 (r₁ / 2)`, so by `haway`, `q_U.chart (realPt x) = realPt (s.sign * t)` with `t > 0`!
        have hmem_U : q_U.chart (realPt x) ∈ U.openTrace := by
          have hb := hqU_bank; rw [hqU_s] at hb
          have hso : s.opp.opp = s := by cases s <;> rfl
          rw [hso] at hb
          exact hb ▸ ⟨realPt x, ⟨x, hs_ray, rfl⟩, rfl⟩
        have hmem_B : q_U.chart (realPt x) ∈ pt '' ball (0 : ℂ) (r₁ / 2) :=
          hr₀_b ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx, by simp [Hbar]⟩
        rcases haway (r₁ + 1) (by linarith) (q_U.chart (realPt x)) hmem_U with hy1 | hnotB | ⟨t, ht, hteq⟩
        · exfalso
          obtain ⟨w, hwB, hweq⟩ := hmem_B
          have hw_eq : w = ((s.sign * (r₁ + 1) : ℝ) : ℂ) := OnePoint.coe_injective (hweq.trans hy1)
          rw [hw_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, N14_1.abs_sign,
            one_mul, abs_of_pos (by linarith)] at hwB
          linarith
        · exact (hnotB hmem_B).elim
        · refine ⟨s.sign * t, hteq, fun hxn => ?_, fun hxp => ?_⟩
          · cases s with
            | left => simp [Side.sign]; linarith [ht.1]
            | right => simp [Side.ray, Side.sign] at hs_ray; linarith
          · cases s with
            | right => simp [Side.sign]; linarith [ht.1]
            | left => simp [Side.ray, Side.sign] at hs_ray; linarith
  -- By Schwarz reflection of `localCoord q_U.chart` on `ball 0 r₀` + `N6_4.anchored_turn` from `s.opp.sign * (r₀ / 2)`:
  have harg0 : ∀ x ∈ Ioo (-r₀) r₀, Tendsto q_U.arg (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have hreg : ∀ x ∈ Ioo (-r₀) r₀, N6_4.TurnRegular (localCoord q_U.chart) q_U.arg x := fun x hx => by
      let ρ := min (x - (-r₀)) (r₀ - x)
      have hρ : 0 < ρ := lt_min (by linarith [hx.1]) (by linarith [hx.2])
      have hcd_sub : Hbar ∩ ball (x : ℂ) ρ ⊆ ball (0 : ℂ) r₀ ∩ Hbar := fun z ⟨hzH, hzB⟩ => ⟨by
        rw [mem_ball_zero_iff]
        have h1 : ‖z - (x : ℂ)‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hzB
        have h2 : |x| + ρ ≤ r₀ := by
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]; linarith [min_le_right (x - (-r₀)) (r₀ - x)]
          · rw [abs_of_neg hx0]; linarith [min_le_left (x - (-r₀)) (r₀ - x)]
        calc ‖z‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_le_insert' z (x : ℂ)
          _ < ρ + |x| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          _ ≤ r₀ := by linarith, hzH⟩
      have hcont_b : ContinuousOn (localCoord q_U.chart) (Hbar ∩ ball (x : ℂ) ρ) := fun z hz => by
        obtain ⟨w, -, hwe⟩ := hr₀_b (hcd_sub hz)
        have hne : q_U.chart (pt z) ≠ pole := fun hp => OnePoint.coe_ne_infty w (hwe.trans hp)
        exact (SphereRiemann.continuousAt_value hne).comp_continuousWithinAt
          ((hqU_pc (pt z) (N1_1.pt_mem_cl hz.1)).comp OnePoint.continuous_coe.continuousWithinAt
            fun u hu => N1_1.pt_mem_cl hu.1)
      have hreal_b : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → (localCoord q_U.chart z).im = 0 := fun z hz hz0 => by
        have hzr : z.re ∈ Ioo (-r₀) r₀ := by
          have h1 : |z.re - x| < ρ := (Complex.abs_re_le_norm (z - (x : ℂ))).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
          rw [abs_lt] at h1; constructor <;> linarith [min_le_left (x - (-r₀)) (r₀ - x), min_le_right (x - (-r₀)) (r₀ - x)]
        obtain ⟨y, hy, -, -⟩ := hreal_both z.re hzr
        rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hz0])]
        change (value (q_U.chart (realPt z.re))).im = 0; rw [hy]; simp [realPt, value, pt]
      obtain ⟨G, hGd, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension
        (hpf.1.mono fun _ hz => hz.2) hcont_b hreal_b
      have hGq : EqOn G (localCoord q_U.chart) (ball (x : ℂ) ρ ∩ H) := fun z hz => hGe ⟨hz.2.le, hz.1⟩
      refine ⟨ρ, hρ, G, ⟨hpf.2.2.2.2.1.mono fun _ hz => hz.2, fun z hz => hpf.2.2.2.2.2 z hz.2⟩,
        hGd, hGq, fun z hz hz0 => by rw [hGe ⟨hz0.symm.le, hz⟩]; exact hreal_b z hz hz0,
        (hpf.2.1.mono_left fun _ hz => hz.2).congr hGq.symm, (hpf.2.2.1.mono fun _ hz => hz.2).congr hGq.symm⟩
    have hanc_in : s.opp.sign * (r₀ / 2) ∈ Ioo (-r₀) r₀ := by
      cases s <;> simp [Side.opp, Side.sign] <;> constructor <;> linarith
    have hanc_ray : s.opp.sign * (r₀ / 2) ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * (r₀ / 2)); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; linarith
    have hanc : Tendsto q_U.arg (𝓝[H] (((s.opp.sign * (r₀ / 2) : ℝ) : ℂ))) (𝓝 0) := by
      have h := hqU.2.2.2.2.2.2.2.2.2.2; rw [hqU_s] at h; exact h _ hanc_ray
    exact fun x hx => N6_4.anchored_turn hreg hanc_in hanc x hx
  exact ⟨r₀, hr₀, hreal_both, harg0⟩

/-- **Exact `afterUp` marks, opposite cumulatives, and active-flank readings**:
for any valid `endsOK` profile `p` with `p.required s` and `∀ r ≥ 0, -2 < (p.actual k).cum s.opp r`,
and any simple `halfChord` `U` avoiding `s.opp.ray` with `physDescribes s (p.wall s) U u_rem`,
`u_rem.valid`, `u_rem.endsOK`:
1. `v₀ := (p.afterUp s q_U u_rem).actual k` is `ready`,
2. `∀ x ∈ s.opp.ray, x ∉ v₀.marks ↔ q_U.atReal x ∉ (p.actual k).marks`,
3. `∀ x ∈ s.opp.ray, v₀.cum s.opp |x| = (p.actual k).cum s.opp |q_U.atReal x|`,
4. `∀ d, v₀.cum d 0 = (p.actual k).cum d 0` whenever `(p.wall s).bottom = 0` and `u_rem.bottom = 0`
   (or `∀ x ∈ s.ray, q_U.chart (realPt x) ∈ half → v₀.cum s |x| = avoid k`). -/
theorem afterUp_opp_marks_and_cum {k : ℝ} {p : Profile} {s : Side} {U : Curve} {u_rem : Wall}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hdesc : physDescribes s (p.wall s) U u_rem) (hu_ends : u_rem.endsOK) :
    let q_U := incident U s.opp.sign
    let p_U := p.afterUp s q_U u_rem
    let v₀ := p_U.actual k
    let w₀ := p.actual k
    p_U.valid ∧ p_U.endsOK ∧ v₀.ready ∧
    (∀ x ∈ s.opp.ray, x ∉ v₀.marks ↔ q_U.atReal x ∉ w₀.marks) ∧
    (∀ x ∈ s.opp.ray, v₀.cum s.opp |x| = w₀.cum s.opp |q_U.atReal x|) ∧
    (∀ x ∈ s.ray, q_U.chart (realPt x) ∈ half → v₀.cum s |x| = avoid k) := by
  intro q_U p_U v₀ w₀
  obtain ⟨-, hqU, hqU_s, -, -, hqU0, hqU1, hqU_b, -⟩ := incident_side_of_free hUs hUh hUopp
  have hpU_v : p_U.valid := Profile.afterUp_valid hp hdesc.1 hUs hUh hUopp hqU hqU_s
  have hpU_e : p_U.endsOK := by
    intro d hd; rw [Profile.afterUp_required_iff] at hd
    by_cases hds : d = s
    · subst hds; simpa [p_U, Profile.afterUp] using hu_ends
    · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
      subst hdo
      have hw_eq : p_U.wall s.opp = (p.wall s.opp).inSide q_U := by simp [p_U, Profile.afterUp, hds]
      rw [hw_eq]
      refine ⟨(hend s.opp hd).1, ?_⟩
      unfold Wall.top Wall.inSide Wall.diff
      have hsum : (∑ i : Fin ((p.wall s.opp).steps.map fun m => (|q_U.realInv (q_U.side.sign * m.1)|, m.2)).length,
          (((p.wall s.opp).steps.map fun m => (|q_U.realInv (q_U.side.sign * m.1)|, m.2)).get i).2) =
          ∑ i : (p.wall s.opp).Idx, (p.wall s.opp).diff i :=
        Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => by simp [Wall.diff, List.get_eq_getElem]
      rw [hsum]; exact (hend s.opp hd).2
  have hv₀_rdy : v₀.ready :=
    N61_1.ready_of (Profile.wordFor_ordered hpU_v k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hpU_v hpU_e d
  obtain ⟨hat_mem, -, hri_spec, hri_at⟩ := atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1
  have hne_opp : s.opp ≠ s := by cases s <;> decide
  have hw_opp_eq : p_U.wall s.opp = (p.wall s.opp).inSide q_U := by simp [p_U, Profile.afterUp, hne_opp]
  have hmk_iff : ∀ x ∈ s.opp.ray, x ∉ v₀.marks ↔ q_U.atReal x ∉ w₀.marks := fun x hx => by
    have hat_ray : q_U.atReal x ∈ s.opp.ray := (hat_mem x hx).1
    have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
    have hy0 : q_U.atReal x ≠ 0 := fun h0 => by rw [h0] at hat_ray; simp [Side.ray] at hat_ray
    by_cases hropp : p.required s.opp
    · have hropp' : p_U.required s.opp := Profile.afterUp_required_iff.2 hropp
      -- Nonzero `s.opp`-marks of `v₀` are `s.opp.sign * ((p.wall s.opp).inSide q_U).pos i`, i.e., `q_U.realInv (s.opp.sign * (p.wall s.opp).pos i)`!
      have hmem_v : x ∈ v₀.marks ↔ ∃ i : (p.wall s.opp).Idx, |x| = |q_U.realInv (s.opp.sign * (p.wall s.opp).pos i)| := by
        have h1 : x ∈ v₀.marks ↔ x ∈ v₀.sites s.opp :=
          ⟨fun hm => N42_1ConnectorRead.mem_sites_of_mem_marks hv₀_rdy.1 hx hm,
           fun hs' => by
             obtain ⟨ρ, hρ⟩ := hs'
             cases hso : s.opp with
             | left =>
               obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hso ▸ hρ)
               exact Or.inr (Or.inl ⟨i, by simpa [Word.xL] using congrArg Prod.fst hi⟩)
             | right =>
               obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hso ▸ hρ)
               exact Or.inr (Or.inr ⟨i, by simpa [Word.xR] using congrArg Prod.fst hi⟩)⟩
        rw [h1]
        have hsites_eq : ∀ (q' : Profile) (hq'v : q'.valid) (hq'r : q'.required s.opp) (z : ℝ) (hz : z ∈ s.opp.ray),
            z ∈ (q'.actual k).sites s.opp ↔ ∃ i : (q'.wall s.opp).Idx, |z| = (q'.wall s.opp).pos i := fun q' hq'v hq'r z hz => by
          have hz0 : z ≠ 0 := fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
          have habs_z : z = s.opp.sign * |z| := by
            have := N14_1.abs_of_ray hz; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
          constructor
          · rintro ⟨ρ, hρ⟩
            have hmemL : (z, ρ) ∈ ((q'.wall s.opp).change fun y => avoid k + y).marks s.opp := by
              cases hso : s.opp <;> simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hq'r, hso] using hρ
            simp only [Wall.marks, List.mem_cons, Prod.mk.injEq, List.mem_map, Wall.change] at hmemL
            rcases hmemL with ⟨h0, -⟩ | ⟨⟨pos', diff'⟩, ⟨m, hm, hm_eq⟩, hpair⟩
            · exact (hz0 h0).elim
            · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
              refine ⟨i, ?_⟩
              have hp1 : pos' = (q'.wall s.opp).pos i := by
                have := congrArg Prod.fst hm_eq; simpa [Wall.pos, hi] using this.symm
              have hz_eq : z = s.opp.sign * pos' := hpair.1.symm
              rw [hz_eq, hp1, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((hq'v.1 s.opp).2 i)]
          · rintro ⟨i, hi⟩
            refine ⟨((q'.wall s.opp).change fun y => avoid k + y).diff ⟨i.1, by simp [Wall.change]⟩, ?_⟩
            have hmemL : (z, ((q'.wall s.opp).change fun y => avoid k + y).diff ⟨i.1, by simp [Wall.change]⟩) ∈
                ((q'.wall s.opp).change fun y => avoid k + y).marks s.opp := by
              rw [Wall.marks]; right
              refine List.mem_map.2 ⟨((q'.wall s.opp).change fun y => avoid k + y).steps.get ⟨i.1, by simp [Wall.change]⟩,
                List.get_mem _ _, ?_⟩
              refine Prod.ext ?_ rfl
              have hp1 : (((q'.wall s.opp).change fun y => avoid k + y).steps.get ⟨i.1, by simp [Wall.change]⟩).1 =
                  (q'.wall s.opp).pos i := by simp [Wall.change, Wall.pos, List.get_eq_getElem]
              rw [hp1, ← hi, ← habs_z]
            cases hso : s.opp <;> simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hq'r, hso] using hmemL
        rw [hsites_eq p_U hpU_v hropp' x hx, hw_opp_eq]
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨⟨i.1, by simpa [Wall.inSide] using i.2⟩, ?_⟩
          simpa [Wall.inSide, Wall.pos, hqU_s, List.get_eq_getElem] using hi
        · rintro ⟨i, hi⟩
          refine ⟨⟨i.1, by simpa [Wall.inSide] using i.2⟩, ?_⟩
          simpa [Wall.inSide, Wall.pos, hqU_s, List.get_eq_getElem] using hi
      have hmem_w : q_U.atReal x ∈ w₀.marks ↔ ∃ i : (p.wall s.opp).Idx, |q_U.atReal x| = (p.wall s.opp).pos i := by
        have h1 : q_U.atReal x ∈ w₀.marks ↔ q_U.atReal x ∈ w₀.sites s.opp :=
          ⟨fun hm => N42_1ConnectorRead.mem_sites_of_mem_marks (Profile.wordFor_ordered hp k id) hat_ray hm,
           fun hs' => by
             obtain ⟨ρ, hρ⟩ := hs'
             cases hso : s.opp with
             | left => obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hso ▸ hρ); exact Or.inr (Or.inl ⟨i, by simpa [Word.xL] using congrArg Prod.fst hi⟩)
             | right => obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hso ▸ hρ); exact Or.inr (Or.inr ⟨i, by simpa [Word.xR] using congrArg Prod.fst hi⟩)⟩
        rw [h1]
        have habs_y : q_U.atReal x = s.opp.sign * |q_U.atReal x| := by
          have := N14_1.abs_of_ray hat_ray; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
        constructor
        · rintro ⟨ρ, hρ⟩
          have hmemL : (q_U.atReal x, ρ) ∈ ((p.wall s.opp).change fun y => avoid k + y).marks s.opp := by
            cases hso : s.opp <;> simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hropp, hso] using hρ
          simp only [Wall.marks, List.mem_cons, Prod.mk.injEq, List.mem_map, Wall.change] at hmemL
          rcases hmemL with ⟨h0, -⟩ | ⟨⟨pos', diff'⟩, ⟨m, hm, hm_eq⟩, hpair⟩
          · exact (hy0 h0).elim
          · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
            refine ⟨i, ?_⟩
            have hp1 : pos' = (p.wall s.opp).pos i := by have := congrArg Prod.fst hm_eq; simpa [Wall.pos, hi] using this.symm
            rw [← hpair.1, hp1, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((hp.1 s.opp).2 i)]
        · rintro ⟨i, hi⟩
          refine ⟨((p.wall s.opp).change fun y => avoid k + y).diff ⟨i.1, by simp [Wall.change]⟩, ?_⟩
          have hmemL : (q_U.atReal x, ((p.wall s.opp).change fun y => avoid k + y).diff ⟨i.1, by simp [Wall.change]⟩) ∈
              ((p.wall s.opp).change fun y => avoid k + y).marks s.opp := by
            rw [Wall.marks]; right
            refine List.mem_map.2 ⟨((p.wall s.opp).change fun y => avoid k + y).steps.get ⟨i.1, by simp [Wall.change]⟩,
              List.get_mem _ _, Prod.ext ?_ rfl⟩
            have hp1 : (((p.wall s.opp).change fun y => avoid k + y).steps.get ⟨i.1, by simp [Wall.change]⟩).1 =
                (p.wall s.opp).pos i := by simp [Wall.change, Wall.pos, List.get_eq_getElem]
            rw [hp1, ← hi, ← habs_y]
          cases hso : s.opp <;> simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hropp, hso] using hmemL
      refine not_congr (hmem_v.trans (exists_congr fun i => ?_).trans hmem_w.symm)
      have hsr_i : s.opp.sign * (p.wall s.opp).pos i ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * (p.wall s.opp).pos i)
        rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact (hp.1 s.opp).2 i
      have hri_ray := (hri_spec _ hsr_i).1
      have hx_eq : x = s.opp.sign * |x| := by
        have := N14_1.abs_of_ray hx; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
      have hy_eq : q_U.atReal x = s.opp.sign * |q_U.atReal x| := by
        have := N14_1.abs_of_ray hat_ray; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
      have hri_eq : q_U.realInv (s.opp.sign * (p.wall s.opp).pos i) =
          s.opp.sign * |q_U.realInv (s.opp.sign * (p.wall s.opp).pos i)| := by
        have := N14_1.abs_of_ray hri_ray; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
      constructor
      · intro h
        have h1 : x = q_U.realInv (s.opp.sign * (p.wall s.opp).pos i) := by rw [hx_eq, h, ← hri_eq]
        rw [h1, (hri_spec _ hsr_i).2, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((hp.1 s.opp).2 i)]
      · intro h
        have h1 : q_U.atReal x = s.opp.sign * (p.wall s.opp).pos i := by rw [hy_eq, h]
        rw [← h1, hri_at x hx]
    · -- Free opposite side: neither `v₀` nor `w₀` has any nonzero marks on `s.opp.ray`!
      have hropp' : ¬ p_U.required s.opp := fun h => hropp (Profile.afterUp_required_iff.1 h)
      have h1 : x ∉ v₀.marks := fun hm => by
        obtain ⟨ρ, hρ⟩ := N42_1ConnectorRead.mem_sites_of_mem_marks hv₀_rdy.1 hx hm
        have h0 : x = 0 := by cases hso : s.opp <;> simpa [v₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hropp', hso] using hρ
        exact hx0 h0
      have h2 : q_U.atReal x ∉ w₀.marks := fun hm => by
        obtain ⟨ρ, hρ⟩ := N42_1ConnectorRead.mem_sites_of_mem_marks (Profile.wordFor_ordered hp k id) hat_ray hm
        have h0 : q_U.atReal x = 0 := by cases hso : s.opp <;> simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hropp, hso] using hρ
        exact hy0 h0
      exact iff_of_true h1 h2
  have hcum_eq : ∀ x ∈ s.opp.ray, v₀.cum s.opp |x| = w₀.cum s.opp |q_U.atReal x| := fun x hx => by
    by_cases hropp : p.required s.opp
    · have hropp' : p_U.required s.opp := Profile.afterUp_required_iff.2 hropp
      rw [Profile.actual_cum_required hpU_v k hropp' (abs_nonneg x),
        Profile.actual_cum_required hp k hropp (abs_nonneg _), hw_opp_eq,
        (inSide_valid_and_val (hp.1 s.opp) hqU hqU_s hqU_b hqU0 hqU1).2 x hx]
    · have hropp' : ¬ p_U.required s.opp := fun h => hropp (Profile.afterUp_required_iff.1 h)
      rw [Profile.actual_cum_free k hropp' (abs_nonneg x), Profile.actual_cum_free k hropp (abs_nonneg _)]
      rfl
  have hflank_eq : ∀ x ∈ s.ray, q_U.chart (realPt x) ∈ half → v₀.cum s |x| = avoid k := fun x hx hxH => by
    have hreqs' : p_U.required s := Profile.afterUp_required_iff.2 hreq
    rw [Profile.actual_cum_required hpU_v k hreqs' (abs_nonneg x)]
    have hw_s : p_U.wall s = u_rem := by simp [p_U, Profile.afterUp]
    rw [hw_s]
    -- Because `half` is open and `r ↦ q_U.chart (realPt (s.sign * r))` is continuous, there is `ε > 0`
    -- such that `q_U.chart (realPt (s.sign * r)) ∈ half` for all `r ∈ (|x|, |x| + ε)`, so `physExposed = 0` there!
    have hx_pos : 0 < |x| := abs_pos.2 fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
    have hx_eq : s.sign * |x| = x := by
      have := N14_1.abs_of_ray hx; rw [this, ← mul_assoc, N4_5G.sign_sq, one_mul]
    have hcont_r : Continuous (fun r : ℝ => q_U.chart (realPt (s.sign * r))) :=
      hqU_pc.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))) fun r => N9_8.realPt_mem_closure_half _
    have hhalf_op : IsOpen half := by
      have : half = pt '' H := by ext p; simp [half, pt]
      rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
    obtain ⟨ε₁, hε₁, hε₁_b⟩ := Metric.eventually_nhds_iff.1
      ((hcont_r.continuousAt (x := |x|)) (hhalf_op.mem_nhds (by rwa [hx_eq])))
    -- Also stay below the next step position of `u_rem` strictly greater than `|x|`!
    let S_gt : Finset ℝ := (Finset.univ.image u_rem.pos).filter (|x| < ·)
    obtain ⟨ε₂, hε₂, hε₂_lt⟩ : ∃ ε₂ > 0, ∀ i : u_rem.Idx, |x| < u_rem.pos i → |x| + ε₂ < u_rem.pos i := by
      by_cases hne : S_gt.Nonempty
      · set b := S_gt.min' hne
        have hb : |x| < b := (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2
        refine ⟨(b - |x|) / 2, by linarith, fun i hi => ?_⟩
        have hle : b ≤ u_rem.pos i := Finset.min'_le S_gt _
          (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨1, one_pos, fun i hi => ?_⟩
        have : u_rem.pos i ∈ S_gt := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
        rw [hne] at this; exact (Finset.notMem_empty _ this).elim
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hpos_vol : volume.restrict (Ioi (0 : ℝ)) (Ioo |x| (|x| + ε)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (fun r hr => hx_pos.trans hr.1), Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    obtain ⟨r, hr, hr_eq⟩ : ∃ r ∈ Ioo |x| (|x| + ε), u_rem.val r = physExposed s (p.wall s) U r := by
      by_contra hno; push_neg at hno
      exact hpos_vol (measure_mono_null (fun r hr => hno r hr) (ae_iff.1 hdesc.2.2))
    have hval_r : u_rem.val r = u_rem.val |x| := by
      unfold Wall.val; congr 1
      refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hr.1.le⟩ rfl rfl
      by_contra hgt; push_neg at hgt
      linarith [hε₂_lt i hgt, hr.2, min_le_right ε₁ ε₂]
    have hnot_orig : ¬ physOriginal s U r := fun horig => by
      have hmem_ray : q_U.chart (realPt (s.sign * r)) ∈ s.physicalRay := horig.self_of_nhds
      have hmem_H : q_U.chart (realPt (s.sign * r)) ∈ half :=
        hε₁_b (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr.1)]; exact (sub_lt_iff_lt_add'.2 hr.2).trans_le (min_le_left _ _))
      obtain ⟨y, -, hy⟩ := hmem_ray
      exact N15_6P.realPt_not_half y (hy.trans hmem_H)
    have hexp0 : physExposed s (p.wall s) U r = 0 := if_neg hnot_orig
    rw [← hval_r, hr_eq, hexp0, add_zero]
  exact ⟨hpU_v, hpU_e, hv₀_rdy, hmk_iff, hcum_eq, hflank_eq⟩

/-! ### 2. Two-angle opening (`opening_two_angle_trace_sub`, `opening_prefix_ambient`) and `comparison1` -/

/-- Jointly Borel sub-window pocket-field pullback
`Curve × Fld (semiNest η).middle.inside → Fld (semiNest η').middle.inside`, agreeing with
`coordField (semiNest η').middle.inside (localCoord (incident c sd.sign).chart) (incident c sd.sign).arg (chi k) R`
for every simple half-chord `c` avoiding `sd.ray` that maps `closure (onSphere (semiNest η').outer.inside)`
into `pt '' (ball 0 η ∩ Hbar)`. -/
theorem exists_measurable_inPocket_mid (k : ℝ) (sd : Side) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    let N := N6_3Nest.semiNest η
    let N' := N6_3Nest.semiNest η'
    ∃ R : Curve × Fld N.middle.inside → Fld N'.middle.inside, Measurable R ∧
      ∀ (c : Curve) (h : HField), c.Simple → halfChord c → Disjoint c.realTrace sd.ray →
        (incident c sd.sign).chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) →
        R (c, (N37_3.idLaunch (Word.adjacent 0 0)).localField N k h) =
          coordField N'.middle.inside (localCoord (incident c sd.sign).chart)
            (incident c sd.sign).arg (chi k) h := by
  intro N N'
  have hN : N.valid := N6_3Nest.semiNest_valid hη
  have hN' : N'.valid := N6_3Nest.semiNest_valid hη'
  let f_raw : Curve × ℂ → ℂ := fun p => value (N42_1ChartRead.eval (wallChart sd p.1) (pt p.2))
  have hf_raw_m : Measurable f_raw :=
    measurable_sph_value.comp (N42_1ChartRead.measurable_eval.comp
      (((N3_2.measurable_wallChart sd).comp measurable_fst).prodMk
        (OnePoint.continuous_coe.measurable.comp measurable_snd)))
  let df_raw : Curve × ℂ → ℂ := fun p =>
    limUnder atTop fun n : ℕ => ((n : ℂ) + 1) * (f_raw (p.1, p.2 + ((n : ℂ) + 1)⁻¹) - f_raw p)
  have hdf_raw_m : Measurable df_raw := by
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    exact (measurable_const.mul ((hf_raw_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hf_raw_m)).stronglyMeasurable
  let seg (m M j : ℕ) (z : ℂ) : ℂ :=
    let t : ℝ := (1 / ((m : ℝ) + 1)) + (1 - 1 / ((m : ℝ) + 1)) * ((j : ℝ) / ((M : ℝ) + 1))
    ((1 - t : ℝ) : ℂ) * (sd.sign : ℂ) + (t : ℂ) * z
  let argStep (m M : ℕ) (p : Curve × ℂ) : ℝ :=
    ∑ j ∈ Finset.range (M + 1),
      Complex.arg (df_raw (p.1, seg m M (j + 1) p.2) / df_raw (p.1, seg m M j p.2))
  let argCode : Curve × ℂ → ℝ := fun p =>
    limUnder atTop fun m : ℕ => limUnder atTop fun M : ℕ => argStep m M p
  have hargCode_m : Measurable argCode := by
    refine (StronglyMeasurable.limUnder fun m => (StronglyMeasurable.limUnder fun M => ?_).measurable.stronglyMeasurable).measurable
    refine (Finset.measurable_sum _ fun j _ => ?_).stronglyMeasurable
    have hseg_m : ∀ j' : ℕ, Measurable (fun p : Curve × ℂ => seg m M j' p.2) := fun j' =>
      measurable_const.add (measurable_const.mul measurable_snd)
    exact Complex.measurable_arg.comp
      ((hdf_raw_m.comp (measurable_fst.prodMk (hseg_m (j + 1)))).div
        (hdf_raw_m.comp (measurable_fst.prodMk (hseg_m j))))
  -- Borel subset `S_sub` of curves `c` that are simple halfChords avoiding `sd.ray` and mapping all
  -- rational points of `N'.middle.inside` into `closedBall 0 η` (hence ALL of `N'.middle.inside` into `ball 0 (2 * η) ∩ H = points N.middle.inside`!)
  let S_sub : Set Curve :=
    {c | c.Simple ∧ halfChord c ∧ Disjoint c.realTrace sd.ray ∧
      ∀ qr : ℚ × ℚ, ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I ∈ points N'.middle.inside →
        ‖f_raw (c, ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I)‖ ≤ η}
  have hSsub_m : MeasurableSet S_sub := by
    have h1 : MeasurableSet {c : Curve | c.Simple ∧ halfChord c ∧ Disjoint c.realTrace sd.ray} :=
      measurableSet_simple_curve.inter (measurableSet_halfChord.inter (measurableSet_disjoint_realTrace_ray sd))
    have h2 : MeasurableSet {c : Curve | ∀ qr : ℚ × ℚ,
        ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I ∈ points N'.middle.inside →
          ‖f_raw (c, ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I)‖ ≤ η} :=
      MeasurableSet.iInter fun qr => by
        by_cases hq : ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I ∈ points N'.middle.inside
        · simp only [hq, true_implies]
          exact measurableSet_le (continuous_norm.measurable.comp (hf_raw_m.comp (measurable_id.prodMk measurable_const))) measurable_const
        · simp only [hq, false_implies]; exact MeasurableSet.univ
    exact h1.inter h2
  have hSsub_props : ∀ c ∈ S_sub,
      let q := incident c sd.sign
      q.ofChord c ∧ q.side = sd ∧
      (∀ z : N42_1ChartRead.K, wallChart sd c z = q.chart z) ∧
      (∀ z ∈ H, f_raw (c, z) = localCoord q.chart z) ∧
      (∀ z ∈ H, argCode (c, z) = q.arg z) ∧
      MapsTo (localCoord q.chart) (points N'.middle.inside) (points N.middle.inside) := by
    intro c ⟨hcs, hch, hcd, hrat⟩
    have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hcs hch.1 hch.2.1 hch.2.2
      (fun hm' => Set.disjoint_left.1 hcd hm' (by show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num)))
    set q := incident c sd.sign
    have hq_of : q.ofChord c := hsp.1
    have hq_s : q.side = sd := N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) (by cases sd <;> simp [Side.sign])
    have hwc : ∀ z : N42_1ChartRead.K, wallChart sd c z = q.chart z := fun z => by
      have := N3_2.wallChart_spec hsp z.2; rwa [N3_2.fill_at _ z.2] at this
    have hf_eq : ∀ z ∈ H, f_raw (c, z) = localCoord q.chart z := fun z hz => by
      have hcl : pt z ∈ closure half := N1_1.pt_mem_cl (subset_closure hz)
      simp only [f_raw, N42_1ChartRead.eval, dif_pos hcl, hwc ⟨pt z, hcl⟩, localCoord]
    have hpf := N4_5J.pocket_facts hq_of
    have harg_eq : ∀ z ∈ H, argCode (c, z) = q.arg z := by
      -- Reuse `exists_measurable_inPocket`'s radial telescoping identity (identical formula on `sd`!)
      intro z hz
      have hseg_H : ∀ t : ℝ, 0 < t → ((1 - t : ℝ) : ℂ) * (sd.sign : ℂ) + (t : ℂ) * z ∈ H := fun t ht => by
        show 0 < (((1 - t : ℝ) : ℂ) * (sd.sign : ℂ) + (t : ℂ) * z).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, add_zero, zero_add]
        exact mul_pos ht hz
      have hdf_eq : ∀ w ∈ H, df_raw (c, w) = deriv (localCoord q.chart) w := fun w hw => by
        have hdiff : DifferentiableAt ℂ (localCoord q.chart) w :=
          (hpf.1 w hw).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)
        apply Tendsto.limUnder_eq
        have hlim := hdiff.hasFDerivAt.lim (1 : ℂ) (c := fun n : ℕ => (n : ℂ) + 1) (l := atTop) (by
          refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
          rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
          exact le_abs_self _)
        refine hlim.congr' (Eventually.of_forall fun n => ?_)
        have hw' : w + ((n : ℂ) + 1)⁻¹ ∈ H := by
          show 0 < (w + ((n : ℂ) + 1)⁻¹).im
          rw [Complex.add_im, show ((n : ℂ) + 1)⁻¹ = (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
            Complex.ofReal_im, add_zero]; exact hw
        simp only [smul_eq_mul, mul_one, hf_eq _ hw', hf_eq _ hw]
      have hlim_m : ∀ m : ℕ, Tendsto (fun M : ℕ => argStep m M (c, z)) atTop
          (𝓝 (q.arg z - q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (sd.sign : ℂ) +
            ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z))) := fun m => by
        set ε : ℝ := 1 / ((m : ℝ) + 1)
        have hε0 : 0 < ε := by positivity
        let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (sd.sign : ℂ) + (t : ℂ) * z
        let φ : ℝ → ℝ := fun t => q.arg (γ t)
        have hφ_cont : ContinuousOn φ (Icc ε 1) :=
          hpf.2.2.2.2.1.comp (by fun_prop) (fun t ht => hseg_H t (lt_of_lt_of_le hε0 ht.1))
        obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1
          (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont) (π / 2) (half_pos Real.pi_pos)
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ)
        refine tendsto_atTop_of_geom_le ?_ ?_ |>.elim (fun _ => ?_) (fun _ => ?_) |> fun _ => by
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun _ => rfl)
        all_goals exact (by
          -- Direct eventual equality for all `M ≥ M₀`:
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M₀, fun M hM => ?_⟩)
          have hstep_lt : (1 - ε) / ((M : ℝ) + 1) < δ := by
            have h1 : (1 - ε) ≤ 1 := by linarith
            have h2 : 1 / δ < (M : ℝ) + 1 := lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ_of_le hM)
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
            have h3 := (div_lt_iff₀ hδ).1 h2
            nlinarith
          have hterm : ∀ j ∈ Finset.range (M + 1),
              Complex.arg (df_raw (c, seg m M (j + 1) z) / df_raw (c, seg m M j z)) =
                φ (ε + (1 - ε) * (((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1))) -
                φ (ε + (1 - ε) * ((j : ℝ) / ((M : ℝ) + 1))) := fun j hj => by
            set t₁ : ℝ := ε + (1 - ε) * ((j : ℝ) / ((M : ℝ) + 1))
            set t₂ : ℝ := ε + (1 - ε) * (((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1))
            have hj_le : (j : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
            have ht₁_mem : t₁ ∈ Icc ε 1 := ⟨by dsimp [t₁]; nlinarith [show (0 : ℝ) ≤ (j : ℝ) / ((M : ℝ) + 1) by positivity, show ε ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)],
              by dsimp [t₁]; have : (j : ℝ) / ((M : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith); nlinarith [show 0 ≤ 1 - ε by linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith) (by positivity)]]⟩
            have ht₂_mem : t₂ ∈ Icc ε 1 := ⟨by dsimp [t₂]; nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) by positivity, show ε ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)],
              by dsimp [t₂]; have : ((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by push_cast; linarith); nlinarith [show 0 ≤ 1 - ε by linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith) (by positivity)]]⟩
            have hdist : dist t₂ t₁ < δ := by
              rw [Real.dist_eq, show t₂ - t₁ = (1 - ε) / ((M : ℝ) + 1) by dsimp [t₁, t₂]; push_cast; ring,
                abs_of_nonneg (div_nonneg (by linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith) (by positivity)]) (by positivity))]
              exact hstep_lt
            have hdiff_pi : |φ t₂ - φ t₁| < π := (hδ_unif t₂ ht₂_mem t₁ ht₁_mem hdist).trans (half_lt_self Real.pi_pos)
            have hw₁ : γ t₁ ∈ H := hseg_H t₁ (lt_of_lt_of_le hε0 ht₁_mem.1)
            have hw₂ : γ t₂ ∈ H := hseg_H t₂ (lt_of_lt_of_le hε0 ht₂_mem.1)
            have hd₁ := hpf.2.2.2.2.2 (γ t₁) hw₁
            have hd₂ := hpf.2.2.2.2.2 (γ t₂) hw₂
            have hratio : deriv (localCoord q.chart) (γ t₂) / deriv (localCoord q.chart) (γ t₁) =
                ((‖deriv (localCoord q.chart) (γ t₂)‖ / ‖deriv (localCoord q.chart) (γ t₁)‖ : ℝ) : ℂ) *
                  Complex.exp (((φ t₂ - φ t₁ : ℝ) : ℂ) * Complex.I) := by
              have h1 : deriv (localCoord q.chart) (γ t₁) =
                  (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * Complex.exp ((φ t₁ : ℂ) * Complex.I) := by
                have hne : (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd₁.1)
                calc deriv (localCoord q.chart) (γ t₁)
                    = (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * (deriv (localCoord q.chart) (γ t₁) / ‖deriv (localCoord q.chart) (γ t₁)‖) := by field_simp [hne]
                  _ = (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * Complex.exp ((φ t₁ : ℂ) * Complex.I) := by rw [← hd₁.2]; ring_nf
              have h2 : deriv (localCoord q.chart) (γ t₂) =
                  (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * Complex.exp ((φ t₂ : ℂ) * Complex.I) := by
                have hne : (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd₂.1)
                calc deriv (localCoord q.chart) (γ t₂)
                    = (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * (deriv (localCoord q.chart) (γ t₂) / ‖deriv (localCoord q.chart) (γ t₂)‖) := by field_simp [hne]
                  _ = (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * Complex.exp ((φ t₂ : ℂ) * Complex.I) := by rw [← hd₂.2]; ring_nf
              rw [h1, h2]; push_cast; rw [Complex.exp_sub]; ring
            have hrpos : 0 < ‖deriv (localCoord q.chart) (γ t₂)‖ / ‖deriv (localCoord q.chart) (γ t₁)‖ :=
              div_pos (norm_pos_iff.2 hd₂.1) (norm_pos_iff.2 hd₁.1)
            rw [show seg m M j z = γ t₁ from rfl, show seg m M (j + 1) z = γ t₂ from rfl,
              hdf_eq _ hw₁, hdf_eq _ hw₂, hratio, Complex.arg_real_mul _ hrpos, Complex.arg_exp_mul_I]
            exact Real.toIocMod_eq_self.2 ⟨(abs_lt.1 hdiff_pi).1, (abs_lt.1 hdiff_pi).2.le⟩
          symm
          change ∑ j ∈ Finset.range (M + 1), _ = _
          rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => φ (ε + (1 - ε) * ((j : ℝ) / ((M : ℝ) + 1))))]
          have htop : ε + (1 - ε) * (((M + 1 : ℕ) : ℝ) / ((M : ℝ) + 1)) = 1 := by
            push_cast; rw [div_self (by positivity : (M : ℝ) + 1 ≠ 0)]; ring
          have hbot : ε + (1 - ε) * ((0 : ℕ) / ((M : ℝ) + 1)) = ε := by simp
          rw [htop, hbot]; simp [φ, γ, ε])
      unfold argCode
      rw [show (fun m : ℕ => limUnder atTop fun M : ℕ => argStep m M (c, z)) =
          fun m => q.arg z - q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (sd.sign : ℂ) +
            ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z) from funext fun m => (hlim_m m).limUnder_eq]
      apply Tendsto.limUnder_eq
      have h0_lim : Tendsto (fun m : ℕ => q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (sd.sign : ℂ) +
          ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z)) atTop (𝓝 0) := by
        have hray : sd.sign ∈ q.side.ray := by rw [hq_s]; show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num
        refine (hq_of.2.2.2.2.2.2.2.2.2.2 sd.sign hray).comp
          (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => hseg_H _ (by positivity)⟩)
        have hinv0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub hinv0)).mul tendsto_const_nhds).add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hinv0).mul tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0_lim
    have hmaps_mid : MapsTo (localCoord q.chart) (points N'.middle.inside) (points N.middle.inside) := fun z hz => by
      have hzH : z ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1
      refine ⟨hpf.2.1 hzH, ?_⟩
      rw [mem_ball_zero_iff]
      -- By continuity of `localCoord q.chart` on open `points N'.middle.inside`, density of `ℚ × ℚ` gives `‖localCoord q.chart z‖ ≤ η < 2 * η`!
      have hle : ‖localCoord q.chart z‖ ≤ η := by
        by_contra hgt; push_neg at hgt
        have hcont_n : ContinuousAt (fun w : ℂ => ‖localCoord q.chart w‖) z :=
          continuous_norm.continuousAt.comp ((hpf.1 z hzH).continuousAt (QuantumZipper.isOpen_H.mem_nhds hzH))
        obtain ⟨δ, hδ, hδ_b⟩ := Metric.eventually_nhds_iff.1
          ((hcont_n (Ioi_mem_nhds hgt)).and (N'.middle.inside.isOpen.mem_nhds hz))
        obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (show z.re - δ / 4 < z.re + δ / 4 by linarith)
        obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn (show z.im - δ / 4 < z.im + δ / 4 by linarith)
        set w : ℂ := ((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I
        have hdw : dist w z < δ := by
          rw [dist_eq_norm]
          calc ‖w - z‖ ≤ |(w - z).re| + |(w - z).im| := Complex.norm_le_abs_re_add_abs_im _
            _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by simp [w]
            _ < δ / 4 + δ / 4 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
            _ < δ := by linarith
        have hw_in := (hδ_b hdw).2
        have hw_H : w ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hw_in : w ∈ halfDisk (2 * η')).1
        have h1 := hrat (q₁, q₂) hw_in
        rw [hf_eq w hw_H] at h1
        linarith [(hδ_b hdw).1]
      linarith
    exact ⟨hq_of, hq_s, hwc, hf_eq, harg_eq, hmaps_mid⟩
  let F : S_sub → ℂ → ℂ := fun c => localCoord (incident c.1 sd.sign).chart
  let G : S_sub → ℂ → ℂ := fun c w => chartInv (wallChart sd c.1, pt w)
  let b : S_sub → ℂ → ℝ := fun c z => -chi k * argCode (c.1, z)
  have hP_sub : Measurable fun p : S_sub × Fld N.middle.inside => pullAdd N'.middle.inside (F p.1) (b p.1) p.2 := by
    refine N4_6FieldRandom.measurable_pullAdd_family (U := N.middle.inside) (V := N'.middle.inside)
      (fun c => (N4_5J.pocket_facts (hSsub_props c.1 c.2).1).1.mono (fun z hz =>
        (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1))
      (fun c => (N4_5J.pocket_facts (hSsub_props c.1 c.2).1).2.2.1.mono (fun z hz =>
        (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1))
      (fun c => (hSsub_props c.1 c.2).2.2.2.2.2)
      (fun c => (continuousOn_const.mul (N4_5J.pocket_facts (hSsub_props c.1 c.2).1).2.2.2.2.1).mono
        (fun z hz => (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1) |>.congr
        fun z hz => by simp [b, (hSsub_props c.1 c.2).2.2.2.2.1 z (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1])
      (fun c z hz => by
        have hzH : z ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1
        obtain ⟨hq_of, -, hwc, -, -, -⟩ := hSsub_props c.1 c.2
        have hq_pi := hq_of.2.2.2.2.1.2
        have hne : (incident c.1 sd.sign).chart (pt z) ≠ pole := fun hp => by
          obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hzH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
        have heq_f : pt (F c z) = wallChart sd c.1 ⟨pt z, N1_1.pt_mem_cl (subset_closure hzH)⟩ := by
          rw [hwc]; exact N17_2Chart.pt_value hne
        have hinj_wc : Function.Injective (wallChart sd c.1) := fun x y he =>
          Subtype.ext (hq_pi x.2 y.2 (by rwa [← hwc x, ← hwc y]))
        exact chartInv_eq hinj_wc ⟨pt z, N1_1.pt_mem_cl (subset_closure hzH)⟩ heq_f.symm)
      (fun z => by
        -- `z ∈ F c '' points N'.middle.inside ↔ pt z ∈ chartImgSet (wallChart sd c.1) ∧ G c z ∈ points N'.middle.inside`!
        have he : {c : S_sub | z ∈ F c '' points N'.middle.inside} =
            {c : S_sub | pt z ∈ chartImgSet (wallChart sd c.1) ∧ G c z ∈ points N'.middle.inside} := by
          ext c; obtain ⟨hq_of, -, hwc, -, -, -⟩ := hSsub_props c.1 c.2
          have hq_pi := hq_of.2.2.2.2.1.2
          have hinj_wc : Function.Injective (wallChart sd c.1) := fun x y he =>
            Subtype.ext (hq_pi x.2 y.2 (by rwa [← hwc x, ← hwc y]))
          constructor
          · rintro ⟨w, hw, rfl⟩
            have hwH : w ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hw : w ∈ halfDisk (2 * η')).1
            have hne : (incident c.1 sd.sign).chart (pt w) ≠ pole := fun hp => by
              obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨w, hwH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
            have heq_f : pt (F c w) = wallChart sd c.1 ⟨pt w, N1_1.pt_mem_cl (subset_closure hwH)⟩ := by
              rw [hwc]; exact N17_2Chart.pt_value hne
            exact ⟨⟨⟨pt w, N1_1.pt_mem_cl (subset_closure hwH)⟩, heq_f.symm⟩, by
              rw [chartInv_eq hinj_wc ⟨pt w, N1_1.pt_mem_cl (subset_closure hwH)⟩ heq_f.symm]; exact hw⟩
          · rintro ⟨⟨⟨p, hp⟩, hpeq⟩, hG_in⟩
            have hw_eq : value p = G c z := by
              have := chartInv_eq hinj_wc ⟨p, hp⟩ hpeq
              exact this.symm
            have hG_H : G c z ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hG_in : G c z ∈ halfDisk (2 * η')).1
            have hp_ne : p ≠ pole := fun hpp => by
              rw [hpp] at hw_eq; simp [value] at hw_eq; rw [← hw_eq] at hG_H; simp [H] at hG_H
            refine ⟨G c z, hG_in, ?_⟩
            have hp_eq : p = pt (G c z) := by rw [← hw_eq]; exact (N17_2Chart.pt_value hp_ne).symm
            have h1 : (incident c.1 sd.sign).chart (pt (G c z)) = pt z := by
              rw [← hp_eq, ← hwc ⟨p, hp⟩]; exact hpeq
            change value ((incident c.1 sd.sign).chart (pt (G c z))) = z; rw [h1]; rfl
        rw [he]
        exact (((measurableSet_chartImgSet).preimage ((N3_2.measurable_wallChart sd).comp measurable_subtype_coe |>.prodMk measurable_const))).inter
          ((measurable_chartInv.comp (((N3_2.measurable_wallChart sd).comp measurable_subtype_coe).prodMk measurable_const))
            N'.middle.inside.isOpen.measurableSet))
      (fun z => measurable_chartInv.comp (((N3_2.measurable_wallChart sd).comp measurable_subtype_coe).prodMk measurable_const))
      (measurable_const.mul (hargCode_m.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)))
  -- Extend from `S_sub` to `Curve` by 0 outside `S_sub`!
  let R : Curve × Fld N.middle.inside → Fld N'.middle.inside := fun p =>
    if h : p.1 ∈ S_sub then pullAdd N'.middle.inside (F ⟨p.1, h⟩) (b ⟨p.1, h⟩) p.2 else 0
  have hRm : Measurable R := by
    refine measurable_of_restrict_of_restrict_compl (measurable_fst hSsub_m) ?_ ?_
    · have heq : (Prod.fst ⁻¹' S_sub).restrict R =
          (fun p : S_sub × Fld N.middle.inside => pullAdd N'.middle.inside (F p.1) (b p.1) p.2) ∘
          (fun q : (Prod.fst ⁻¹' S_sub : Set (Curve × Fld N.middle.inside)) => (⟨q.1.1, q.2⟩, q.1.2)) := by
        funext ⟨⟨c, f⟩, hc⟩; simp [R, hc]
      rw [heq]
      exact hP_sub.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe))
    · have heq : ((Prod.fst ⁻¹' S_sub)ᶜ).restrict R = fun _ => 0 := by
        funext ⟨⟨c, f⟩, hc⟩; simp [R, hc]
      rw [heq]; exact measurable_const
  refine ⟨R, hRm, fun c h hcs hch hcd hsub_ball => ?_⟩
  have hc_in : c ∈ S_sub := by
    refine ⟨hcs, hch, hcd, fun qr hqr => ?_⟩
    set w : ℂ := ((qr.1 : ℝ) : ℂ) + ((qr.2 : ℝ) : ℂ) * Complex.I
    have hw_cl : pt w ∈ closure (onSphere N'.outer.inside) :=
      subset_closure ⟨w, N4_1.middle_subset_outer hN' hqr, rfl⟩
    obtain ⟨u, ⟨huB, -⟩, huq⟩ := hsub_ball ⟨pt w, hw_cl, rfl⟩
    have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hcs hch.1 hch.2.1 hch.2.2
      (fun hm' => Set.disjoint_left.1 hcd hm' (by show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num)))
    have hw_H : w ∈ H := (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hqr : w ∈ halfDisk (2 * η')).1
    have hcl : pt w ∈ closure half := N1_1.pt_mem_cl (subset_closure hw_H)
    have hwc : wallChart sd c ⟨pt w, hcl⟩ = (incident c sd.sign).chart (pt w) := by
      have := N3_2.wallChart_spec hsp hcl; rwa [N3_2.fill_at _ hcl] at this
    have hval : f_raw (c, w) = u := by
      simp only [f_raw, N42_1ChartRead.eval, dif_pos hcl, hwc, ← huq]; rfl
    rw [hval]; exact (mem_ball_zero_iff.1 huB).le
  simp only [R, dif_pos hc_in]
  -- `pullAdd N'.middle.inside F b (idLaunch.localField N k h) = coordField N'.middle.inside F q.arg (chi k) h`!
  have hmid_sub_H : points N'.middle.inside ⊆ H := fun z hz =>
    (by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η')).1
  have hN_sub_H : points N.middle.inside ⊆ H := fun z hz =>
    (by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hz : z ∈ halfDisk (2 * η)).1
  have hpf := N4_5J.pocket_facts (hSsub_props c hc_in).1
  have hloc_id : (N37_3.idLaunch (Word.adjacent 0 0)).localField N k h =
      pullAdd N.middle.inside id (fun _ => 0) h := by
    unfold Launch.localField coordField N37_3.idLaunch
    exact N14_1.pullAdd_congrOn h (fun _ _ => rfl) (fun _ _ => by simp)
  rw [hloc_id, N4_6FieldCompose.pullAdd_comp differentiableOn_id injOn_id hN_sub_H continuousOn_const
    (hpf.1.mono hmid_sub_H) (hpf.2.2.1.mono hmid_sub_H) (hSsub_props c hc_in).2.2.2.2.2
    ((continuousOn_const.mul hpf.2.2.2.2.1).mono hmid_sub_H |>.congr fun z hz => by
      simp [b, (hSsub_props c hc_in).2.2.2.2.1 z (hmid_sub_H hz)])]
  unfold coordField
  refine N14_1.pullAdd_congrOn h (fun _ _ => rfl) fun z hz => ?_
  simp only [b, Function.comp_apply, add_zero, (hSsub_props c hc_in).2.2.2.2.1 z (hmid_sub_H hz)]; ring

/-- The past of the ambient cursor only grows. -/
theorem ambCursor_past_mono {k : ℝ} {p : Profile} {s : Side} {h : HField} (n : ℕ)
    (hch : ContinuousOn (ambCursor p k s h n).chart (closure half))
    (hfin : (ambCursor p k s h n).done = false →
      (ambCursor p k s h n).past.finish = (ambCursor p k s h n).chart (pt 0))
    (hgen : (ambCursor p k s h n).done = false → (ambCursor p k s h n).w.ready →
      sampleStage (k, (ambCursor p k s h n).w, (ambCursor p k s h n).h) ∈ N4_6Gen.Gen) :
    (ambCursor p k s h n).past.trace ⊆ (ambCursor p k s h (n + 1)).past.trace := by
  set c := ambCursor p k s h n
  have hst : ambCursor p k s h (n + 1) = c.step k s := Function.iterate_succ_apply' _ n _
  rw [hst, Cursor.step]
  by_cases hdn : c.done = true
  · rw [if_pos hdn]
  · have hdf : c.done = false := Bool.eq_false_iff.2 hdn
    rw [if_neg (by rw [hdf]; decide)]
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hjoin : ∀ d : Curve, d.trace ⊆ closure half → d.start = pt 0 →
        c.past.trace ⊆ (c.past.join (d.map c.chart)).trace := fun d hd hd0 => by
      rw [N42_1JoinGeometry.trace_join (by rw [hfin hdf, start_map_of_continuousOn hK hd hch, hd0])]
      exact subset_union_left
    by_cases hrdy : c.w.ready
    · have hg := N4_6Gen.generated_of_mem (hgen hdf hrdy)
      rw [if_pos hrdy]; unfold Cursor.activeStep; split_ifs <;>
        exact hjoin _ (stage_path_trace_sub_closure_half hg) (stage_path_start_eq_zero hg)
    · rw [if_neg hrdy]; unfold Cursor.connect; split_ifs
      · exact hjoin _ (alongRay_trace_sub_closure_half s) (alongRay_start s)
      · exact hjoin _ (linePiece_trace_sub_closure_half 0 _)
          ((linePiece_start 0 _).trans (by simp [realPt]))

/-- Two pockets on the same side with the same chart read the same field. -/
theorem pocket_inPocket_eq_of_chart_eq {q q' : Pocket} {U U' : Curve} {s : Side}
    (hq : q.ofChord U) (hq' : q'.ofChord U') (hqs : q.side = s) (hqs' : q'.side = s)
    (heq : EqOn q.chart q'.chart (closure half)) {k : ℝ} (h : HField) :
    q.inPocket k h = q'.inPocket k h := by
  have hcal := hq.2.2.2.2.2.2.2.2.2
  have hcal' := hq'.2.2.2.2.2.2.2.2.2
  rw [Pocket.calibrated, hqs] at hcal
  rw [Pocket.calibrated, hqs'] at hcal'
  have hc : EqOn (localCoord q.chart) (localCoord q'.chart) H := fun z hz =>
    congrArg value (heq (N1_1.pt_mem_cl (le_of_lt hz)))
  have hl : Lift H (localCoord q.chart) q'.arg :=
    ⟨hcal'.1.1, fun z hz => by rw [hc.deriv QuantumZipper.isOpen_H hz]; exact hcal'.1.2 z hz⟩
  have hx : s.sign ∈ s.ray := by
    show 0 < s.sign * s.sign
    rw [N4_5G.sign_sq]; exact one_pos
  haveI : NeBot (𝓝[H] ((s.sign : ℝ) : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [InteractingSLE.closure_H]; simp [Hbar])
  have ha : EqOn q.arg q'.arg H := N14_1.lift_eq_of_common_limit
    (convex_halfSpace_im_gt 0).isPreconnected hcal.1 hl (hcal.2 _ hx) (hcal'.2 _ hx)
  unfold Pocket.inPocket coordField
  exact N4_6FieldRead.pullAdd_congr_on h hc fun z hz => by rw [ha hz]

end IGBlueprint.Lib.N7_4
