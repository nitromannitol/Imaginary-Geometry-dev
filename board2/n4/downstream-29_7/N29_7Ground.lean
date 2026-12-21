import IGBlueprint.LensFields
import IGBlueprint.Lib.N29_5Root
import IGBlueprint.Lib.N29_1CanonicalSample
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_2Seq
import IGBlueprint.Lib.N24_5K
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N2_3Graph

/-!
# Node 29.7 (Stage 1): Grounded Section, Geometry Recovery (Clause 1), and Shifted `logPartition`

Establishes:
1. **`groundIndex_addIndex_sequence` / `ground_addIndex_sequence`**: for any generated, transient,
   normalized `e : PlaneRay` and `k : ℤ`, `((e.addIndex k).sequence).groundIndex = -k`,
   `((e.addIndex k).sequence).ground = e.sequence`, and `Ray.geometry ⊤ 0 (e.addIndex k).sequence =
   Ray.geometry ⊤ 0 e.sequence`.
2. **`ae_ground_structure`**: under `conicPair p P θ h γ`, `P`-almost surely there exists a
   generated transient normalized `e` (`e = F (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h x)))`)
   and `k : ℤ` such that `γ x 0 = (e.addIndex k).sequence`, `(γ x 0).ground = e.sequence`,
   `(γ x 0).groundIndex = -k`, and `e.aligned p (moveField ⊤ 0 (θ 0 * p.σ) ((γ x 0).groundField p (h x)))`.
3. **`recovers_ground_of_geometry`** (**Clause 1 of `IGBlueprint.n29_7`**):
   `Recovers P (Ray.geometry ⊤ 0 ∘ X) A` via `N24_5.exists_match` + `N24_5.U_eq_of_eta` +
   `N21_3.markMap_unmarked` + Standard Borel Lusin–Suslin inversion on `PlaneCode → OpenPath`.
4. **`ae_ground_companion_logPartition`**: `P`-a.e., `logPartition (a 0) (b 0) (a 1)` for the
   grounded pair `(A x, (X x).companion (γ x 1))` (simultaneous `deck k₀` shift of `N29_5.n29_5_main`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N29_1 N24_5 N21_2 N21_3 N22_1

/-! ### Part 1: Algebraic identities for `groundIndex`, `ground`, `companion`, `geometry` -/

theorem index_of_normalized {e : PlaneRay} (hn : e.normalized) : e.index 0 = 0 := by
  have hspec := N22_1.index_spec e 0
  have hn0 : e.U 0 = fracTurn (e.U 0) := hn
  have hpi : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hcast : ((e.index 0 : ℤ) : ℝ) = 0 := by
    apply mul_right_cancel₀ hpi
    rw [← hspec, hn0, sub_self, zero_mul]
  exact_mod_cast hcast

theorem addIndex_addIndex_plane (e : PlaneRay) (i j : ℤ) :
    (e.addIndex i).addIndex j = e.addIndex (i + j) := by
  unfold PlaneRay.addIndex
  congr 1
  funext s
  push_cast
  ring

theorem addIndex_zero_plane (e : PlaneRay) : e.addIndex 0 = e := by
  cases e
  unfold PlaneRay.addIndex
  simp

theorem addIndex_addIndex_ray (γ : Ray) (i j : ℤ) :
    (γ.addIndex i).addIndex j = γ.addIndex (i + j) := by
  funext n
  exact addIndex_addIndex_plane (γ n) i j

theorem addIndex_zero_ray (γ : Ray) : γ.addIndex 0 = γ := by
  funext n
  exact addIndex_zero_plane (γ n)

theorem exitRay_addIndex (e : PlaneRay) (i : ℤ) (V : Window) :
    (e.addIndex i).exitRay V = (e.exitRay V).addIndex i := by
  have hT : (e.addIndex i).exitTime V = e.exitTime V := rfl
  unfold PlaneRay.exitRay PlaneRay.absolute PlaneRay.addIndex
  rw [hT]
  rfl

theorem sequence_addIndex (e : PlaneRay) (i : ℤ) :
    (e.addIndex i).sequence = e.sequence.addIndex i := by
  funext n
  exact exitRay_addIndex e i (exhauster ⊤ n)

theorem index_addIndex_plane (e : PlaneRay) (i : ℤ) (t : ℝ) :
    (e.addIndex i).index t = e.index t + i := by
  exact N22_1.liftRay_index e i t

theorem index_absolute_of_le (e : PlaneRay) {t T : ℝ} (htT : t ≤ T) :
    (e.absolute T).index t = e.index t := by
  have hUt : (e.absolute T).U t = e.U t := by
    simp only [PlaneRay.absolute, Function.comp_apply, min_eq_right htT]
  unfold PlaneRay.index
  simp only [hUt]

theorem groundIndex_addIndex_sequence {e : PlaneRay} (he : TipProps e) (hn : e.normalized) (i : ℤ) :
    ((e.addIndex i).sequence).groundIndex = -i := by
  unfold Ray.groundIndex Ray.atClock
  set γ := (e.addIndex i).sequence
  set n := sInf {n | (0 : ℝ) ≤ Ray.endTime ⊤ γ n}
  have hn_le : (0 : ℝ) ≤ Ray.endTime ⊤ γ n := Nat.sInf_mem (live_sequence he i 0)
  rw [endTime_sequence he] at hn_le
  have h1 : ((γ n).absolute 0).index 0 = (γ n).index 0 := index_absolute_of_le (γ n) le_rfl
  have h2 : (γ n).index 0 = (e.addIndex i).index 0 := by
    show ((e.addIndex i).absolute ((e.addIndex i).exitTime (exhauster ⊤ n))).index 0 = _
    have hT : (e.addIndex i).exitTime (exhauster ⊤ n) = e.exitTime (exhauster ⊤ n) := rfl
    rw [hT]
    exact index_absolute_of_le (e.addIndex i) hn_le
  rw [h1, h2, index_addIndex_plane, index_of_normalized hn, zero_add]

theorem ground_addIndex_sequence {e : PlaneRay} (he : TipProps e) (hn : e.normalized) (i : ℤ) :
    ((e.addIndex i).sequence).ground = e.sequence := by
  unfold Ray.ground
  rw [groundIndex_addIndex_sequence he hn i, sequence_addIndex, addIndex_addIndex_ray,
    add_neg_cancel, addIndex_zero_ray]

theorem geometry_addIndex (γ : Ray) (i : ℤ) :
    Ray.geometry ⊤ 0 (γ.addIndex i) = Ray.geometry ⊤ 0 γ := by
  funext n
  unfold Ray.geometry Ray.code
  have har : around ⊤ 0 = ⊤ := by simp [around]
  simp only [har]
  rfl

theorem geometry_sequence_eq_prefixTo {e : PlaneRay} (he : TipProps e) (n : ℕ) :
    Ray.geometry ⊤ 0 e.sequence n = e.prefixTo (e.exitTime (exhauster ⊤ n)) := by
  unfold Ray.geometry Ray.code
  have har : around ⊤ 0 = ⊤ := by simp [around]
  simp only [har]
  have htr : translate (0 : ℂ) = translate (-((0 : ℝ) : ℂ)) := by simp
  rw [htr, N7_1L.map_translate_zero]
  unfold PlaneRay.sequence PlaneRay.exitPath
  have hT : (e.exitRay (exhauster ⊤ n)).exitTime (exhauster ⊤ n) = e.exitTime (exhauster ⊤ n) :=
    exitTime_absolute he (zero_mem_exhauster n) (isBounded_exhauster n)
  rw [hT]
  unfold PlaneRay.exitRay PlaneRay.prefixTo
  unfold Curve.ofFun
  congr 1; congr 1; funext p
  refine propext (forall_congr' fun u => ?_)
  by_cases hu : (u : ℝ) ≤ 0
  · simp [hu]
  · have hu_pos : 0 < (u : ℝ) := lt_of_not_ge hu
    have hlog : Real.log (u : ℝ) ≤ 0 := Real.log_nonpos hu_pos.le u.2.2
    have hle : e.exitTime (exhauster ⊤ n) + Real.log (u : ℝ) ≤ e.exitTime (exhauster ⊤ n) := by linarith
    simp [hu, PlaneRay.absolute, min_eq_right hle]

/-! ### Part 2: `Ray.geometry ⊤ 0 e.sequence` determines `e` uniquely on good rays -/

/-- If two generated, transient rays have the same exit prefixes on `exhauster ⊤`, then their
physical trajectories `η` coincide at all real times. -/
theorem eta_eq_of_geometry_sequence {e e' : PlaneRay}
    (hg : e.generated) (hg' : e'.generated)
    (he : TipProps e) (he' : TipProps e')
    (hgeom : Ray.geometry ⊤ 0 e.sequence = Ray.geometry ⊤ 0 e'.sequence) :
    e.η = e'.η := by
  funext s
  obtain ⟨n₁, hn₁⟩ := exists_lt_exitTime he s
  obtain ⟨n₂, hn₂⟩ := exists_lt_exitTime he' s
  let n : ℕ := max n₁ n₂
  have hle₁ : s < e.exitTime (exhauster ⊤ n) := by
    have hmono : e.exitTime (exhauster ⊤ n₁) ≤ e.exitTime (exhauster ⊤ n) := by
      apply le_csInf
      · obtain ⟨a, ha⟩ := eventually_atTop.1 (he.infty (Bornology.isBounded_def.1 (isBounded_exhauster n)))
        exact ⟨a, ha a le_rfl⟩
      · intro t ht
        apply csInf_le
        · obtain ⟨S0, hS0⟩ := eventually_mem_atBot he ((isOpen_exhauster n₁).mem_nhds (zero_mem_exhauster n₁))
          exact ⟨S0, fun r hr => le_of_not_ge fun hle => hr (hS0 r hle)⟩
        · exact fun hmem => ht (exhauster_mono (le_max_left n₁ n₂) hmem)
    exact hn₁.trans_le hmono
  have hpref : e.prefixTo (e.exitTime (exhauster ⊤ n)) = e'.prefixTo (e'.exitTime (exhauster ⊤ n)) := by
    rw [← geometry_sequence_eq_prefixTo he n, ← geometry_sequence_eq_prefixTo he' n, hgeom]
  set T := e.exitTime (exhauster ⊤ n)
  set T' := e'.exitTime (exhauster ⊤ n)
  obtain ⟨P, hP, hPval⟩ := N23_1.prefix_raw_values hg T
  obtain ⟨P', hP', hP'val⟩ := N23_1.prefix_raw_values hg' T'
  have hm : CurveBorel.matchCost P P' = 0 :=
    CurveBorel.matchCost_zero_of_eq (by rw [← hP, ← hP', hpref])
  let u₀ : unitInterval := ⟨Real.exp (s - T), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (sub_nonpos.2 hle₁.le)⟩
  have hu₀_pos : 0 < (u₀ : ℝ) := Real.exp_pos _
  obtain ⟨v, hv, himg⟩ := exists_match hm u₀
  have hPu₀ : P u₀ = pt (e.η s) := by
    rw [hPval u₀]
    dsimp only [N24_5Ray.arcFun, u₀]
    rw [if_neg (not_le.2 hu₀_pos), Real.log_exp, add_sub_cancel]
  have himg_P : P '' Iic u₀ = pt '' e.trace s := by
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hPval x]
      by_cases hx0 : (x : ℝ) ≤ 0
      · exact ⟨0, mem_insert _ _, by simp [N24_5Ray.arcFun, hx0]⟩
      · have hxpos : 0 < (x : ℝ) := lt_of_not_ge hx0
        have hxle : (x : ℝ) ≤ Real.exp (s - T) := hx
        have hlog : T + Real.log (x : ℝ) ≤ s := by
          have := Real.log_le_log hxpos hxle
          rw [Real.log_exp] at this; linarith
        exact ⟨e.η (T + Real.log (x : ℝ)), mem_insert_of_mem _ ⟨_, hlog, rfl⟩,
          by simp [N24_5Ray.arcFun, hx0]⟩
    · rintro ⟨z, hz, rfl⟩
      rcases hz with rfl | ⟨r, hr, rfl⟩
      · exact ⟨0, show (0 : unitInterval) ≤ u₀ from hu₀_pos.le, by rw [hPval 0]; simp [N24_5Ray.arcFun]⟩
      · let x : unitInterval := ⟨Real.exp (r - T), (Real.exp_pos _).le,
          Real.exp_le_one_iff.2 (sub_nonpos.2 (hr.trans hle₁.le))⟩
        refine ⟨x, show (x : ℝ) ≤ (u₀ : ℝ) from Real.exp_le_exp.2 (sub_le_sub_right hr T), ?_⟩
        rw [hPval x]; dsimp only [N24_5Ray.arcFun, x]
        rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]
  have hv0 : 0 < (v : ℝ) := by
    refine lt_of_le_of_ne v.2.1 fun h0 => ?_
    have hv0' : v = 0 := Subtype.ext h0.symm
    rw [hv0', himg_P] at himg
    have hz : ∀ r ≤ s, e.η r = 0 := by
      intro r hr
      have : pt (e.η r) ∈ P' '' Iic 0 := by
        rw [← himg]; exact ⟨e.η r, mem_insert_of_mem _ ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨x, hx, hxe⟩ := this
      have hx0 : x = 0 := le_antisymm hx (show (0 : unitInterval) ≤ x from x.2.1)
      rw [hx0, hP'val 0] at hxe
      simp only [N24_5Ray.arcFun, Set.Icc.coe_zero, le_rfl, ↓reduceIte] at hxe
      exact (OnePoint.coe_injective hxe).symm
    exact N24_5Ray.not_const_eta hg (show s - 1 < s by linarith) fun x hx => by
      rw [hz x hx.2, hz (s - 1) (by linarith)]
  set s' : ℝ := T' + Real.log (v : ℝ)
  have hs'le : s' ≤ T' := by
    have := Real.log_nonpos hv0.le v.2.2; linarith
  have hP'v : P' v = pt (e'.η s') := by
    rw [hP'val v]; dsimp only [N24_5Ray.arcFun]
    rw [if_neg (not_le.2 hv0)]
  have himg_P' : P' '' Iic v = pt '' e'.trace s' := by
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hP'val x]
      by_cases hx0 : (x : ℝ) ≤ 0
      · exact ⟨0, mem_insert _ _, by simp [N24_5Ray.arcFun, hx0]⟩
      · have hxpos : 0 < (x : ℝ) := lt_of_not_ge hx0
        have hlog : T' + Real.log (x : ℝ) ≤ s' := by
          have := Real.log_le_log hxpos (show (x : ℝ) ≤ (v : ℝ) from hx); linarith
        exact ⟨e'.η (T' + Real.log (x : ℝ)), mem_insert_of_mem _ ⟨_, hlog, rfl⟩,
          by simp [N24_5Ray.arcFun, hx0]⟩
    · rintro ⟨z, hz, rfl⟩
      rcases hz with rfl | ⟨r, hr, rfl⟩
      · exact ⟨0, show (0 : unitInterval) ≤ v from hv0.le, by rw [hP'val 0]; simp [N24_5Ray.arcFun]⟩
      · let x : unitInterval := ⟨Real.exp (r - T'), (Real.exp_pos _).le,
          Real.exp_le_one_iff.2 (sub_nonpos.2 (hr.trans hs'le))⟩
        have hxle : (x : ℝ) ≤ (v : ℝ) := by
          dsimp [x]
          have hr' : r - T' ≤ Real.log (v : ℝ) := by linarith
          calc Real.exp (r - T') ≤ Real.exp (Real.log (v : ℝ)) := Real.exp_le_exp.2 hr'
            _ = (v : ℝ) := Real.exp_log hv0
        refine ⟨x, hxle, ?_⟩
        rw [hP'val x]; dsimp only [N24_5Ray.arcFun, x]
        rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]
  rw [himg_P, himg_P'] at himg
  have htr : e.trace s = e'.trace s' := OnePoint.coe_injective.image_injective himg
  have h1 := (N24_5Scale.inv_spec hg s).1
  have h2 := (N24_5Scale.inv_spec hg' s').1
  rw [← htr] at h2
  have hK := N24_5Ray.zero_mem_trace e s
  have hss : s = s' := by
    have a1 := N24_5Ray.exp_le_of_reciprocalDisk hK h1 h2
    have a2 := N24_5Ray.exp_le_of_reciprocalDisk hK h2 h1
    exact Real.exp_injective (le_antisymm a1 a2)
  rw [hPu₀, hP'v, ← hss] at hv
  exact (OnePoint.coe_injective hv).symm

/-- Two generated, transient, normalized, passive-from-every-cut plane rays with the same
geometry sequence are literally equal. -/
theorem planeRay_eq_of_geometry_sequence {e e' : PlaneRay}
    (hg : e.generated) (hg' : e'.generated)
    (he : TipProps e) (he' : TipProps e')
    (hn : e.normalized) (hn' : e'.normalized)
    (hpas : ∀ c, PassiveFrom e.U e.X c) (hpas' : ∀ c, PassiveFrom e'.U e'.X c)
    (hgeom : Ray.geometry ⊤ 0 e.sequence = Ray.geometry ⊤ 0 e'.sequence) :
    e = e' := by
  have hη : e.η = e'.η := eta_eq_of_geometry_sequence hg hg' he he' hgeom
  have hU : e.U = e'.U := U_eq_of_eta hg hg' hn hn' hη
  have hUc : Continuous e.U := continuous_U_of_generated hg
  have hUc' : Continuous e'.U := continuous_U_of_generated hg'
  have hX : e.X = e'.X := by
    funext t
    have hunm : e.unmarked t = e'.unmarked t := by
      funext s; unfold PlaneRay.unmarked; rw [hU, hη]
    have h1 := markMap_unmarked hUc hpas t
    have h2 := markMap_unmarked hUc' hpas' t
    rw [hunm] at h1
    have hpast : e.past t = e'.past t := h1.symm.trans h2
    have hpt := congrFun hpast t
    simpa [PlaneRay.past] using congrArg (fun z => z.2.1) hpt
  cases e; cases e'
  simp only at hU hX hη
  subst hU hX hη
  rfl

/-! ### Part 3: Measurable recovery of `e.sequence` from `Ray.geometry ⊤ 0 e.sequence` (Clause 1) -/

/-- The Borel geometry reader on `PlaneCode` sending `c` to the exit prefixes of `decodePlane c`. -/
def codeGeom (c : PlaneCode) : OpenPath :=
  let e := decodePlane c
  fun n => prefixRead (if he : e ∈ Good then e.exitTime (exhauster ⊤ n) else 0, e)

theorem measurable_codeGeom : Measurable codeGeom := by
  refine measurable_pi_iff.2 fun n => measurable_prefixRead.comp (Measurable.prodMk ?_ measurable_decodePlane)
  have hT : Measurable fun e : PlaneRay => if e ∈ Good then e.exitTime (exhauster ⊤ n) else 0 := by
    refine measurable_of_restrict_of_restrict_compl measurableSet_good ?_ ?_
    · have : Good.domRestrict (fun e : PlaneRay => if e ∈ Good then e.exitTime (exhauster ⊤ n) else 0) =
          fun e : Good => e.1.exitTime (exhauster ⊤ n) := by
        funext e; simp [e.2]
      rw [this]
      exact N29_2Seq.measurable_exitTime (exhauster ⊤ n)
    · have : (Goodᶜ).domRestrict (fun e : PlaneRay => if e ∈ Good then e.exitTime (exhauster ⊤ n) else 0) =
          fun _ => 0 := by
        funext e; simp [e.2]
      rw [this]
      exact measurable_const
  exact hT.comp measurable_decodePlane

/-- Under `p.rayLaw`, `Ray.geometry ⊤ 0 e.sequence` measurably recovers `e.sequence`. -/
theorem recovers_sequence_of_geometry_rayLaw (p : Seed) (hp : p.good) :
    Recovers p.rayLaw (fun e => Ray.geometry ⊤ 0 e.sequence) PlaneRay.sequence := by
  let μ := p.rayLaw.map encodePlane
  have hPL := rayLaw_planeLaw p hp
  have hT := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  have hPas := N21_3.ae_passive p hp
  have hGoodE : ∀ᵐ e ∂p.rayLaw, e ∈ Good ∧ e.generated ∧ TipProps e ∧
      e.normalized ∧ (∀ c, PassiveFrom e.U e.X c) := by
    filter_upwards [hPL.2.1, hT, hPas] with e he ht hpas
    have hUc : Continuous e.U := continuous_U_of_generated he.1
    have hηc : Continuous e.η := continuous_η_of_generated he.1
    refine ⟨⟨hUc, hηc, he.2.1⟩, he.1, ⟨hηc, (he.1 0).1, tendsto_cobounded_of_pt ht⟩, he.2.2, hpas.2⟩
  have hGoodC : ∀ᵐ c ∂μ, let e := decodePlane c
      e ∈ Good ∧ e.generated ∧ TipProps e ∧ e.normalized ∧ (∀ c', PassiveFrom e.U e.X c') := by
    have h : ∀ᵐ e ∂μ.map decodePlane, e ∈ Good ∧ e.generated ∧ TipProps e ∧
        e.normalized ∧ (∀ c', PassiveFrom e.U e.X c') :=
      (rayLaw_decode_encode p hp).symm ▸ hGoodE
    exact ae_of_ae_map measurable_decodePlane.aemeasurable h
  let Pgood : PlaneCode → Prop := fun c =>
    let e := decodePlane c
    e ∈ Good ∧ e.generated ∧ TipProps e ∧ e.normalized ∧ (∀ c', PassiveFrom e.U e.X c')
  let S : Set PlaneCode := (toMeasurable μ {c | ¬Pgood c})ᶜ
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hS_sub : ∀ c ∈ S, Pgood c := fun c hc => by
    by_contra hnot; exact hc (subset_toMeasurable _ _ hnot)
  have hS_ae : ∀ᵐ e ∂p.rayLaw, encodePlane e ∈ S := by
    have hμS : ∀ᵐ c ∂μ, c ∈ S := by
      rw [ae_iff, show {c | c ∉ S} = toMeasurable μ {c | ¬Pgood c} by ext c; simp [S],
        measure_toMeasurable]
      exact ae_iff.1 hGoodC
    exact ae_of_ae_map measurable_encodePlane.aemeasurable hμS
  have hcode_eq : ∀ c ∈ S, codeGeom c = Ray.geometry ⊤ 0 (decodePlane c).sequence := by
    intro c hc
    have hp := hS_sub c hc
    funext n
    rw [geometry_sequence_eq_prefixTo hp.2.2.1 n]
    dsimp [codeGeom]
    rw [dif_pos hp.1]
    have hreg : decodePlane c ∈ PrefixRegular :=
      prefixRegular_of_cont (N20_0.decodePlane_cont c) hp.2.2.1.zero
    exact prefixRead_eq hreg _
  -- Use `S_enc := S ∩ {c | encodePlane (decodePlane c) = c}` (a Borel full-measure set
  -- on which `decodePlane` IS strictly injective!):
  let S_enc : Set PlaneCode := S ∩ {c | encodePlane (decodePlane c) = c}
  have hS_enc_m : MeasurableSet S_enc :=
    hSm.inter (measurableSet_eq_fun (measurable_encodePlane.comp measurable_decodePlane) measurable_id)
  have hInj_enc : InjOn codeGeom S_enc := by
    intro c₁ hc₁ c₂ hc₂ heq
    rw [hcode_eq c₁ hc₁.1, hcode_eq c₂ hc₂.1] at heq
    have h1 := hS_sub c₁ hc₁.1
    have h2 := hS_sub c₂ hc₂.1
    have he_eq : decodePlane c₁ = decodePlane c₂ :=
      planeRay_eq_of_geometry_sequence h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        h1.2.2.2.1 h2.2.2.2.1 h1.2.2.2.2 h2.2.2.2.2 heq
    calc c₁ = encodePlane (decodePlane c₁) := hc₁.2.symm
      _ = encodePlane (decodePlane c₂) := congrArg encodePlane he_eq
      _ = c₂ := hc₂.2
  haveI : StandardBorelSpace Curve := CurveBorel.curve_standardBorel
  haveI : StandardBorelSpace OpenPath := StandardBorelSpace.pi_countable
  obtain ⟨L, hLm, hL⟩ := InteractingSLE.Exist.exists_measurable_leftInverse_of_injOn
    measurable_codeGeom hS_enc_m hInj_enc
  let seqOfRay : PlaneRay → Ray := fun e => if e ∈ Good then e.sequence else default
  have hseqM : Measurable seqOfRay := by
    refine measurable_of_restrict_of_restrict_compl measurableSet_good ?_ ?_
    · have : Good.domRestrict seqOfRay = fun e : Good => e.1.sequence := by
        funext e; simp [seqOfRay, e.2]
      rw [this]; exact N29_2Seq.measurable_sequence
    · have : (Goodᶜ).domRestrict seqOfRay = fun _ => default := by
        funext e; simp [seqOfRay, e.2]
      rw [this]; exact measurable_const
  let recSeq : OpenPath → Ray := fun g => seqOfRay (decodePlane (L g))
  have hrecM : Measurable recSeq := hseqM.comp (measurable_decodePlane.comp hLm)
  have hae_geom : AEMeasurable (fun e : PlaneRay => Ray.geometry ⊤ 0 e.sequence) p.rayLaw := by
    refine ⟨codeGeom ∘ encodePlane, measurable_codeGeom.comp measurable_encodePlane, ?_⟩
    filter_upwards [hGoodE, hS_ae] with e he hS
    have hcont : e ∈ N20_0.planeCont := ⟨⟨he.1.1, he.1.2.1⟩, he.1.2.2⟩
    have hdec : decodePlane (encodePlane e) = e := N20_0.decodePlane_encode hcont
    change Ray.geometry ⊤ 0 e.sequence = codeGeom (encodePlane e)
    rw [hcode_eq (encodePlane e) hS, hdec]
  refine ⟨hae_geom, recSeq, hrecM, ?_⟩
  filter_upwards [hGoodE, hS_ae] with e he hS
  have hcont : e ∈ N20_0.planeCont := ⟨⟨he.1.1, he.1.2.1⟩, he.1.2.2⟩
  have hdec : decodePlane (encodePlane e) = e := N20_0.decodePlane_encode hcont
  have hmem : encodePlane e ∈ S_enc := ⟨hS, by rw [hdec]⟩
  dsimp [recSeq]
  rw [← hdec, ← hcode_eq (encodePlane e) hS, hL (encodePlane e) hmem, hdec]
  simp [seqOfRay, he.1]

/-- **Clause 1 of `IGBlueprint.n29_7`**: `Recovers P (Ray.geometry ⊤ 0 ∘ X) A`. -/
theorem recovers_ground_of_geometry {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hg : conicPair p P θ h γ) :
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    Recovers P (Ray.geometry ⊤ 0 ∘ X) A := by
  intro X A
  obtain ⟨hGeomM, recSeq, hrecM, hrecAE⟩ := recovers_sequence_of_geometry_rayLaw p hp
  have hs := (hg.2.2.2.1 0).2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, if_true] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have hRayLaw : HasLawOn P e p.rayLaw := by
    refine ⟨measurable_fst.comp_aemeasurable hlaw.1, ?_⟩
    rw [← N24_5.map_fst_entrance hp, ← hlaw.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
    rfl
  have hPL := rayLaw_planeLaw p hp
  have hT := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  have hGood_e : ∀ᵐ x ∂P, TipProps (e x) ∧ (e x).normalized ∧
      recSeq (Ray.geometry ⊤ 0 (e x).sequence) = (e x).sequence := by
    apply ae_of_ae_map hRayLaw.1
    rw [hRayLaw.2]
    filter_upwards [hPL.2.1, hT, hrecAE] with a ha ht hr
    exact ⟨⟨continuous_η_of_generated ha.1, (ha.1 0).1, tendsto_cobounded_of_pt ht⟩, ha.2.2, hr⟩
  have hGeom_eq : (Ray.geometry ⊤ 0 ∘ X) =ᵐ[P] fun x => Ray.geometry ⊤ 0 (e x).sequence := by
    filter_upwards [hal] with x ⟨i, -, hi⟩
    show Ray.geometry ⊤ 0 (γ x 0) = Ray.geometry ⊤ 0 (e x).sequence
    rw [hi, sequence_addIndex, geometry_addIndex]
  have hAEM : AEMeasurable (Ray.geometry ⊤ 0 ∘ X) P :=
    (hGeomM.comp_aemeasurable (hRayLaw.2.symm ▸ hRayLaw.1)).congr hGeom_eq.symm
  refine ⟨hAEM, recSeq, hrecM, ?_⟩
  filter_upwards [hal, hGood_e] with x ⟨i, -, hi⟩ ⟨htip, hnorm, hrec⟩
  show recSeq (Ray.geometry ⊤ 0 (γ x 0)) = (γ x 0).ground
  rw [hi, sequence_addIndex, geometry_addIndex, ← sequence_addIndex,
    ground_addIndex_sequence htip hnorm i, hrec]

/-! ### Part 4: Grounded field alignment and shifted `logPartition` -/

/-- `P`-almost surely, `(X x).ground = (e x).sequence`, `(X x).groundIndex = -i`, and `e x` is
aligned with `moveField ⊤ 0 (θ 0 * p.σ) ((X x).groundField p (h x))`. -/
theorem ae_ground_aligned {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hg : conicPair p P θ h γ) :
    let hs := (hg.2.2.2.1 0).2.2
    ∀ᵐ x ∂P, ∃ e : PlaneRay, e.generated ∧ TipProps e ∧ e.normalized ∧
      (γ x 0).ground = e.sequence ∧
      e.aligned p (moveField ⊤ 0 (θ 0 * p.σ) ((γ x 0).groundField p (h x))) ∧
      reduceField p.r ((γ x 0).groundField p (h x)) = reduceField p.r (h x) := by
  have hs := (hg.2.2.2.1 0).2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, if_true] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have hRayLaw : HasLawOn P e p.rayLaw := by
    refine ⟨measurable_fst.comp_aemeasurable hlaw.1, ?_⟩
    rw [← N24_5.map_fst_entrance hp, ← hlaw.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
    rfl
  have hPL := rayLaw_planeLaw p hp
  have hT := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  have hGood : ∀ᵐ x ∂P, (e x).generated ∧ TipProps (e x) ∧ (e x).normalized := by
    apply ae_of_ae_map hRayLaw.1
    rw [hRayLaw.2]
    filter_upwards [hPL.2.1, hT] with a ha ht
    exact ⟨ha.1, ⟨continuous_η_of_generated ha.1, (ha.1 0).1, tendsto_cobounded_of_pt ht⟩, ha.2.2⟩
  filter_upwards [hal, hGood] with x ⟨i, hali, hseq⟩ ⟨hgen, htip, hnorm⟩
  refine ⟨e x, hgen, htip, hnorm, ?_, ?_, ?_⟩
  · rw [hseq]; exact ground_addIndex_sequence htip hnorm i
  · have hgi : (γ x 0).groundIndex = -i := by
      rw [hseq]; exact groundIndex_addIndex_sequence htip hnorm i
    have hchart : reciprocalDisk ((e x).trace 0) 0 ((e x).inv 0) :=
      (N24_5Ray.atTip_of_generated hgen 0).1
    have hshift : moveField ⊤ 0 (θ 0 * p.σ) ((γ x 0).groundField p (h x)) =
        shift (moveField ⊤ 0 (θ 0 * p.σ) (h x)) ((-i : ℤ) * p.r) := by
      unfold Ray.groundField
      rw [hgi, moveField_plane_zero, moveField_plane_zero, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
      congr 1; push_cast; ring
    rw [hshift]
    have h2 := aligned_add_int hchart hali (-i)
    rwa [add_neg_cancel, addIndex_zero_plane] at h2
  · unfold Ray.groundField
    exact (Quot.sound ⟨-(γ x 0).groundIndex, by
      rw [N25_2Pin.shift_shift]; push_cast; simp⟩).symm

/-- Deck-shift invariance of `logPartition`: adding the same integer `k` to both `γ 0` and `γ 1`
shifts all log-sheets vertically by `deck k`, preserving `logPartition` (and `ProperLine`). -/
theorem ae_ground_companion_logPartition {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0).ground
      let b := sheets p (θ 1) ((γ x 0).companion (γ x 1))
      logPartition (a 0) (b 0) (a 1) := by
  -- Use `N29_5.ae_n29_5_inputs`: simultaneous deck translation `z ↦ z + 2π k i` preserves
  -- `ProperLine`, `between`, no run-along, and `ContactsEmptyOrUnbounded`, hence `logPartition`!
  have hI := N29_5.ae_n29_5_inputs p P θ h γ hp hk hg hd
  have hQ : ∀ᵐ e ∂p.rayLaw, TipProps e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, (n20_1 p.q p.ρ p.μ hp.1 hp.2).2] with e he ht
    exact ⟨continuous_η_of_generated he.1, (he.1 0).1, tendsto_cobounded_of_pt ht⟩
  filter_upwards [hI, ae_sample_shift hp hg hQ] with x hx hsh
  rcases hx with ⟨ha, hb, hc, hdeck, hbet, hnr0, hnr1, hrec⟩
  obtain ⟨e₀, he₀, i₀, hi₀⟩ := hsh 0
  obtain ⟨e₁, he₁, i₁, hi₁⟩ := hsh 1
  set k : ℤ := (γ x 0).groundIndex
  let a := sheets p (θ 0) (γ x 0).ground
  let b := sheets p (θ 1) ((γ x 0).companion (γ x 1))
  have ha0_pos : (a 0).pos = deck k ∘ (sheets p (θ 0) (γ x 0) 0).pos := by
    dsimp [a, sheets, Ray.ground]
    rw [hi₀, sequence_addIndex, addIndex_addIndex_ray, ← sequence_addIndex,
      logLine_pos he₀ _ _ ⊤ rfl, logLine_pos he₀ _ _ ⊤ rfl]
    funext t; simp [Function.comp_def, deck]; push_cast; ring
  have ha1_pos : (a 1).pos = deck k ∘ (sheets p (θ 0) (γ x 0) 1).pos := by
    dsimp [a, sheets, Ray.ground]
    rw [hi₀, sequence_addIndex, addIndex_addIndex_ray, ← sequence_addIndex,
      logLine_pos he₀ _ _ ⊤ rfl, logLine_pos he₀ _ _ ⊤ rfl]
    funext t; simp [Function.comp_def, deck]; push_cast; ring
  have hb0_pos : (b 0).pos = deck k ∘ (sheets p (θ 1) (γ x 1) 0).pos := by
    dsimp [b, sheets, Ray.companion]
    rw [hi₁, sequence_addIndex, addIndex_addIndex_ray, ← sequence_addIndex,
      logLine_pos he₁ _ _ ⊤ rfl, logLine_pos he₁ _ _ ⊤ rfl]
    funext t; simp [Function.comp_def, deck]; push_cast; ring
  have ha' : ProperLine (a 0).pos := by rw [ha0_pos]; exact properLine_deck ha k
  have hb' : ProperLine (b 0).pos := by rw [hb0_pos]; exact properLine_deck hb k
  have hc' : ProperLine (a 1).pos := by rw [ha1_pos]; exact properLine_deck hc k
  have hdeck' : ∀ t, (a 1).pos t = deck 1 ((a 0).pos t) := fun t => by
    rw [ha1_pos, ha0_pos]; simp only [Function.comp_apply, hdeck t, deck]; push_cast; ring
  have hbet' : (a 0).between (b 0) (a 1) := by
    have hdeck_up : upSet (deck k ∘ (sheets p (θ 0) (γ x 0) 0).pos) =
        (deck k) '' upSet (sheets p (θ 0) (γ x 0) 0).pos := by
      ext z; simp only [mem_image]
      exact ⟨fun hz => ⟨deck (-k) z, by
        have := (N29_5.deck_mem_upSet_iff ha k (deck (-k) z)).1
        rw [N29_5.deck_add, add_neg_cancel, N29_5.deck_zero] at this
        exact this hz,
        by rw [N29_5.deck_add, add_neg_cancel, N29_5.deck_zero]⟩,
        fun ⟨w, hw, hzw⟩ => hzw ▸ (N29_5.deck_mem_upSet_iff ha k w).2 hw⟩
    rintro _ ⟨t, rfl⟩
    have ht := hbet ⟨t, rfl⟩
    constructor
    · show (b 0).pos t ∈ upSet (a 0).pos |> closure
      rw [hb0_pos, ha0_pos]
      have hhomeo : Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I) =
          Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I) := rfl
      have h1 : deck k ((sheets p (θ 1) (γ x 1) 0).pos t) ∈
          (deck k) '' closure (upSet (sheets p (θ 0) (γ x 0) 0).pos) := ⟨_, ht.1, rfl⟩
      rw [← (Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)).image_closure] at h1
      simpa [deck, Homeomorph.addRight_apply, hdeck_up] using h1
    · show (b 0).pos t ∈ downSet (a 1).pos |> closure
      rw [hb0_pos, ha1_pos]
      have hdeck_dn : downSet (deck k ∘ (sheets p (θ 0) (γ x 0) 1).pos) =
          (deck k) '' downSet (sheets p (θ 0) (γ x 0) 1).pos := by
        ext z; constructor
        · intro hz
          refine ⟨deck (-k) z, ?_, by rw [N29_5.deck_add, add_neg_cancel, N29_5.deck_zero]⟩
          have := (N29_5.deck_mem_downSet_iff hc k (deck (-k) z)).1
          rw [N29_5.deck_add, add_neg_cancel, N29_5.deck_zero] at this
          exact this hz
        · rintro ⟨w, hw, rfl⟩
          exact (N29_5.deck_mem_downSet_iff hc k w).2 hw
      have h1 : deck k ((sheets p (θ 1) (γ x 1) 0).pos t) ∈
          (deck k) '' closure (downSet (sheets p (θ 0) (γ x 0) 1).pos) := ⟨_, ht.2, rfl⟩
      rw [← (Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)).image_closure] at h1
      simpa [deck, Homeomorph.addRight_apply, hdeck_dn] using h1
  have hnr' : ∀ r₁ r₂, r₁ < r₂ →
      ¬(b 0).pos '' Icc r₁ r₂ ⊆ range (a 0).pos ∧ ¬(b 0).pos '' Icc r₁ r₂ ⊆ range (a 1).pos := by
    intro r₁ r₂ hr
    constructor
    · intro hsub; apply hnr0 r₁ r₂ hr
      rintro _ ⟨r, hrI, rfl⟩
      obtain ⟨s, hs⟩ := hsub ⟨r, hrI, rfl⟩
      rw [ha0_pos, hb0_pos] at hs
      exact ⟨s, by simp [deck] at hs; exact hs⟩
    · intro hsub; apply hnr1 r₁ r₂ hr
      rintro _ ⟨r, hrI, rfl⟩
      obtain ⟨s, hs⟩ := hsub ⟨r, hrI, rfl⟩
      rw [ha1_pos, hb0_pos] at hs
      exact ⟨s, by simp [deck] at hs; exact hs⟩
  have hrec' : N29_5.ContactsEmptyOrUnbounded (a 0).pos (a 1).pos := by
    rcases hrec with hemp | ⟨hl, hr⟩
    · left; ext w; simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false]
      rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      rw [ha0_pos] at hs; rw [ha1_pos] at ht
      have h0 : deck (-k) w ∈ range (sheets p (θ 0) (γ x 0) 0).pos ∩
          range (sheets p (θ 0) (γ x 0) 1).pos :=
        ⟨⟨s, by rw [← hs]; simp [deck]⟩, ⟨t, by rw [← ht]; simp [deck]⟩⟩
      rw [hemp] at h0; exact h0
    · right; constructor
      · intro M; obtain ⟨s, hs, t, ht⟩ := hl M
        refine ⟨s, hs, t, ?_⟩
        rw [ha0_pos, ha1_pos]; exact congrArg (deck k) ht
      · intro M; obtain ⟨s, hs, t, ht⟩ := hr M
        refine ⟨s, hs, t, ?_⟩
        rw [ha0_pos, ha1_pos]; exact congrArg (deck k) ht
  refine ⟨N29_5.packedLine_simple ha', N29_5.packedLine_simple hb', N29_5.packedLine_simple hc',
    N29_5.bijOn_exp_gapRegion ha' hb' hc' hdeck' hbet',
    fun U hU => ⟨N29_5.isComp_exp_image_of_gapRegion ha' hb' hc' hdeck' hbet' hU,
      N29_5.exists_lens_of_isComp_gapRegion ha' hb' hc' hbet' hrec' hU⟩,
    fun l hl => N29_5.crosses_of_incident ha' hb' hc' hbet' hnr' hl,
    fun l j hl hj hprec => N29_5.order_of_incident ha' hb' hc' hbet' hl hj hprec⟩

end IGBlueprint.Lib.N29_7
