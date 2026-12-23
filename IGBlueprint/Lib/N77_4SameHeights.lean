import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N77_4Band
import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N6_5FinRef
import IGBlueprint.Lib.N23_1FinPlane

/-!
`same_heights` of node 77.4: the turn count `j` and the two tips fix the end heights of the crossing arc of the
strip up to one period. No topology of the strip is used: the angle of the chart has a limit at every wall point,
so the change of argument along an arc is the difference of the two limits, and it moves by one full turn when an
end moves by one period.

The hypotheses are the fields of `StubStrip.StubChart`, the clauses of `keepsStubs` which are used (with `HasLog`
in place of the lifts, see `N77_4Stubs.hasLog_of_lifts`) and the two tip lemmas.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_4SameHeights

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N77_4Band (Cross)
open IGBlueprint.Lib.N77_4Stubs (HasLog three continuousOn_three join_join stubs_times stub_end stub_start)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)

def openStrip (m : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 m}

def closedStrip (m : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 m}

noncomputable def period : ℂ := (fullTurn : ℂ) * Complex.I

/-- The clauses of `keepsStubs` on the first path which are used. -/
def Stubs (A D : Curve) (j : ℤ) (X : Curve) : Prop :=
  A.Prefix X ∧ D.rev.Prefix X.rev ∧ X.visits A.finish = 1 ∧ X.visits D.start = 1 ∧
    middleTurns X (X.firstTime {A.finish}) (X.firstTime {D.start}) = j ∧ HasLog X

/-! ### Real functions with integer values -/

private theorem int_const {S : Set ℝ} (hS : IsPreconnected S) {h : ℝ → ℝ} (hc : ContinuousOn h S)
    (hi : ∀ x ∈ S, ∃ n : ℤ, h x = n) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : h x = h y := by
  have key : ∀ x ∈ S, ∀ y ∈ S, ¬ h x < h y := by
    intro x hx y hy hlt
    obtain ⟨n, hn⟩ := hi x hx
    obtain ⟨k, hk⟩ := hi y hy
    have hnk : n < k := by rw [hn, hk] at hlt; exact_mod_cast hlt
    have h1 : (n : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hnk
    have hv : (n : ℝ) + 1 / 2 ∈ Icc (h x) (h y) := by
      rw [hn, hk]; exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz'⟩ := hS.intermediate_value hx hy hc hv
    obtain ⟨l, hl⟩ := hi z hz
    rw [hl] at hz'
    have h2 : 2 * l = 2 * n + 1 := by
      have : (2 : ℝ) * l = 2 * n + 1 := by rw [hz']; ring
      exact_mod_cast this
    omega
  rcases lt_trichotomy (h x) (h y) with h1 | h1 | h1
  · exact absurd h1 (key x hx y hy)
  · exact h1
  · exact absurd h1 (key y hy x hx)

private theorem int_const_plane {S : Set ℂ} (hS : IsPreconnected S) {h : ℂ → ℝ} (hc : ContinuousOn h S)
    (hi : ∀ x ∈ S, ∃ n : ℤ, h x = n) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : h x = h y := by
  have hS' : IsPreconnected (h '' S) := hS.image h hc
  have hi' : ∀ v ∈ h '' S, ∃ n : ℤ, id v = n := by
    rintro _ ⟨z, hz, rfl⟩
    exact hi z hz
  exact int_const hS' continuousOn_id hi' (mem_image_of_mem h hx) (mem_image_of_mem h hy)

private theorem fullTurn_ne : fullTurn ≠ 0 := by
  unfold fullTurn; positivity

private theorem turns_of_exp {a b : ℝ} (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    ∃ n : ℤ, (a - b) / fullTurn = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 := congrArg Complex.im hn
  simp at h1
  rw [h1, div_eq_iff fullTurn_ne]
  unfold fullTurn
  ring

/-- A unit vector read off a nonzero number. -/
private theorem exp_of_polar {v : ℂ} (hv : v ≠ 0) {t : ℝ} (h : (‖v‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) = v) :
    Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((v.arg : ℂ) * Complex.I) := by
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hv)
  exact mul_left_cancel₀ hn (h.trans (Complex.norm_mul_exp_arg_mul_I v).symm)

/-! ### The limits of the angle at the walls -/

private theorem value_tendsto {ι : Type*} {a : ℂ} {f : ι → Sph} {l : Filter ι} (h : Tendsto f l (𝓝 (pt a))) :
    Tendsto (fun z => value (f z)) l (𝓝 a) ∧ ∀ᶠ z in l, f z = pt (value (f z)) := by
  have hr : range (pt : ℂ → Sph) ∈ 𝓝 (pt a) := OnePoint.isOpen_range_coe.mem_nhds ⟨a, rfl⟩
  have hv : ContinuousAt value (pt a) := by
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 ?_
    exact continuousAt_id
  refine ⟨hv.tendsto.comp h, (h.eventually hr).mono fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := hz
  rw [← hw]
  rfl

theorem wall_limit {m : ℝ} (hm : 0 < m) {φ : ℂ → Sph} (cont : ContinuousOn φ (closedStrip m)) {Θ : ℂ → ℝ}
    (hΘ : ContinuousOn Θ (openStrip m))
    (hturn : ∀ z ∈ openStrip m, ∀ v : ℂ, φ z = pt v → (‖v‖ : ℂ) * Complex.exp (Θ z * Complex.I) = v)
    {p : ℂ} (hp : p ∈ closedStrip m) {a : ℂ} (ha : a ≠ 0) (hφ : φ p = pt a) :
    ∃ c : ℝ, Tendsto Θ (𝓝[openStrip m] p) (𝓝 c) := by
  have hsub : openStrip m ⊆ closedStrip m := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have h0 : Tendsto φ (𝓝[closedStrip m] p) (𝓝 (pt a)) := by
    have h := cont p hp
    rwa [ContinuousWithinAt, hφ] at h
  obtain ⟨hv, hf⟩ := value_tendsto h0
  have hq : Tendsto (fun z => value (φ z) / a) (𝓝[closedStrip m] p) (𝓝 1) := by
    have := hv.div_const a
    rwa [div_self ha] at this
  have hb : ∀ᶠ z in 𝓝[closedStrip m] p, φ z = pt (value (φ z)) ∧ dist (value (φ z) / a) 1 < 1 :=
    hf.and (hq (Metric.ball_mem_nhds 1 one_pos))
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhdsWithin_iff.1 hb
  set U := Metric.ball p ε ∩ openStrip m with hUdef
  have hUc : IsPreconnected U := by
    have h1 : Convex ℝ (openStrip m) := (convex_Ioo 0 m).linear_preimage Complex.reLm
    exact ((convex_ball p ε).inter h1).isPreconnected
  have hmem : ∀ z ∈ U, φ z = pt (value (φ z)) ∧ dist (value (φ z) / a) 1 < 1 :=
    fun z hz => hU ⟨hz.1, hsub hz.2⟩
  have hslit : ∀ z ∈ U, value (φ z) / a ∈ Complex.slitPlane := fun z hz => by
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 := (hmem z hz).2
    rw [Complex.dist_eq] at h1
    have h2 := (Complex.abs_re_le_norm (value (φ z) / a - 1)).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    linarith [h2.1]
  have hne : ∀ z ∈ U, value (φ z) ≠ 0 := fun z hz h => by
    have h1 := hslit z hz
    rw [h, zero_div] at h1
    exact Complex.slitPlane_ne_zero h1 rfl
  set g : ℂ → ℝ := fun z => (Θ z - (value (φ z) / a).arg - a.arg) / fullTurn with hg
  have hgc : ContinuousOn g U := by
    have hvc : ContinuousOn (fun z => value (φ z) / a) U := by
      intro z hz
      have hz' : φ z = pt (value (φ z)) := (hmem z hz).1
      have h1 : Tendsto φ (𝓝[U] z) (𝓝 (pt (value (φ z)))) := by
        have h2 := (cont z (hsub hz.2)).mono_left (nhdsWithin_mono z (fun w (hw : w ∈ U) => hsub hw.2))
        exact h2.trans (le_of_eq (congrArg 𝓝 hz'))
      exact (value_tendsto h1).1.div_const a
    have harg : ContinuousOn (fun z => (value (φ z) / a).arg) U := fun z hz =>
      ContinuousAt.comp_continuousWithinAt (f := fun z => value (φ z) / a) (Complex.continuousAt_arg (hslit z hz)) (hvc z hz)
    exact (((hΘ.mono inter_subset_right).sub harg).sub continuousOn_const).div_const _
  have hgi : ∀ z ∈ U, ∃ n : ℤ, g z = n := by
    intro z hz
    have h1 : Complex.exp ((Θ z : ℂ) * Complex.I) =
        Complex.exp ((((value (φ z) / a).arg + a.arg : ℝ) : ℂ) * Complex.I) := by
      have h2 := exp_of_polar (hne z hz) (hturn z hz.2 _ (hmem z hz).1)
      rw [h2]
      have h3 : (value (φ z) / a) * a = value (φ z) := div_mul_cancel₀ _ ha
      have h4 := Complex.norm_mul_exp_arg_mul_I (value (φ z) / a)
      have h5 := Complex.norm_mul_exp_arg_mul_I a
      have h6 : (‖value (φ z)‖ : ℂ) * Complex.exp ((((value (φ z) / a).arg + a.arg : ℝ) : ℂ) * Complex.I)
          = value (φ z) := by
        have h7 : ‖value (φ z)‖ = ‖value (φ z) / a‖ * ‖a‖ := by rw [← norm_mul, h3]
        rw [h7]
        push_cast
        rw [add_mul, Complex.exp_add]
        calc (‖value (φ z) / a‖ : ℂ) * (‖a‖ : ℂ) *
              (Complex.exp (((value (φ z) / a).arg : ℂ) * Complex.I) * Complex.exp ((a.arg : ℂ) * Complex.I))
            = ((‖value (φ z) / a‖ : ℂ) * Complex.exp (((value (φ z) / a).arg : ℂ) * Complex.I)) *
              ((‖a‖ : ℂ) * Complex.exp ((a.arg : ℂ) * Complex.I)) := by ring
          _ = value (φ z) := by rw [h4, h5, h3]
      exact (exp_of_polar (hne z hz) h6).symm
    obtain ⟨n, hn⟩ := turns_of_exp h1
    exact ⟨n, by rw [← hn, hg]; dsimp only; rw [sub_sub]⟩
  have hcl : p ∈ closure (openStrip m) := by
    have h1 : openStrip m = Complex.re ⁻¹' Ioo 0 m := rfl
    rw [h1, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hp
  obtain ⟨z0, hz0, hd⟩ := Metric.mem_closure_iff.1 hcl ε hε
  have hz0U : z0 ∈ U := ⟨by rwa [Metric.mem_ball, dist_comm], hz0⟩
  refine ⟨a.arg + g z0 * fullTurn, ?_⟩
  have harg : Tendsto (fun z => (value (φ z) / a).arg) (𝓝[openStrip m] p) (𝓝 0) := by
    have h1 : Tendsto (fun z => (value (φ z) / a).arg) (𝓝[closedStrip m] p) (𝓝 (Complex.arg 1)) :=
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hq
    rw [Complex.arg_one] at h1
    exact h1.mono_left (nhdsWithin_mono p hsub)
  have h2 : Tendsto (fun z => (value (φ z) / a).arg + a.arg + g z0 * fullTurn) (𝓝[openStrip m] p)
      (𝓝 (0 + a.arg + g z0 * fullTurn)) := (harg.add_const _).add_const _
  rw [zero_add] at h2
  refine h2.congr' ?_
  have h3 : U ∈ 𝓝[openStrip m] p := by
    rw [hUdef, inter_comm]
    exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds p hε)
  filter_upwards [h3] with z hz
  rw [← int_const_plane hUc hgc hgi hz hz0U, hg]
  dsimp only
  rw [div_mul_cancel₀ _ fullTurn_ne]
  ring

private theorem add_period_mem {m : ℝ} {z : ℂ} (hz : z ∈ openStrip m) (k : ℤ) :
    z + (k : ℂ) * period ∈ openStrip m := by
  have h : (z + (k : ℂ) * period).re = z.re := by simp [period]
  show (z + (k : ℂ) * period).re ∈ Ioo 0 m
  rw [h]; exact hz

private theorem theta_period {m : ℝ} {Θ : ℂ → ℝ}
    (h : ∀ z ∈ openStrip m, Θ (z + period) = Θ z + fullTurn) (k : ℤ) :
    ∀ z ∈ openStrip m, Θ (z + (k : ℂ) * period) = Θ z + k * fullTurn := by
  induction k using Int.induction_on with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have h1 : z + (((n : ℤ) + 1 : ℤ) : ℂ) * period = (z + ((n : ℤ) : ℂ) * period) + period := by
      push_cast; ring
    rw [h1, h _ (add_period_mem hz _), ih z hz]
    push_cast; ring
  | pred n ih =>
    intro z hz
    have h1 : (z + (((-(n : ℤ)) - 1 : ℤ) : ℂ) * period) + period = z + ((-(n : ℤ) : ℤ) : ℂ) * period := by
      push_cast; ring
    have h2 := h _ (add_period_mem hz ((-(n : ℤ)) - 1))
    rw [h1, ih z hz] at h2
    push_cast at h2 ⊢
    linarith

private theorem limit_period {m : ℝ} (hm : 0 < m) {Θ : ℂ → ℝ}
    (h : ∀ z ∈ openStrip m, Θ (z + period) = Θ z + fullTurn) (k : ℤ) {p : ℂ} {c : ℝ}
    (hc : Tendsto Θ (𝓝[openStrip m] p) (𝓝 c)) :
    Tendsto Θ (𝓝[openStrip m] (p + (k : ℂ) * period)) (𝓝 (c + k * fullTurn)) := by
  have hsh : Tendsto (fun z => z + ((-k : ℤ) : ℂ) * period) (𝓝[openStrip m] (p + (k : ℂ) * period))
      (𝓝[openStrip m] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun z => z + ((-k : ℤ) : ℂ) * period) (𝓝 (p + (k : ℂ) * period))
          (𝓝 (p + (k : ℂ) * period + ((-k : ℤ) : ℂ) * period)) := (continuous_id.add continuous_const).tendsto _
      have h2 : p + (k : ℂ) * period + ((-k : ℤ) : ℂ) * period = p := by push_cast; ring
      rw [h2] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun z hz => add_period_mem hz _
  refine ((hc.comp hsh).add_const (k * fullTurn)).congr' ?_
  refine eventually_nhdsWithin_of_forall fun z hz => ?_
  have h1 := theta_period h (-k) z hz
  simp only [Function.comp_apply, h1]
  push_cast; ring

/-! ### The turn of one arc -/

/-- The crossing arc read in the plane. -/
private theorem strip_run {M : Curve} {m y0 y1 : ℝ} (hm : 0 < m) (hM : Cross m y0 y1 M) :
    ∃ w : ℝ → ℂ, ContinuousOn w (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, w s ∈ closedStrip m) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, w s ∈ openStrip m) ∧ w 0 = (y0 : ℂ) * Complex.I ∧
      w 1 = (m : ℂ) + (y1 : ℂ) * Complex.I ∧ (fun s => value (M.run s)) = w := by
  have hMc : ContinuousOn M.run (Icc 0 1) := (N5_2Fin.continuousOn_run M)
  have vs : M.run 0 = pt ((y0 : ℂ) * Complex.I) := hM.start
  have vf : M.run 1 = pt ((m : ℂ) + (y1 : ℂ) * Complex.I) := hM.finish
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ z ∈ openStrip m, M.run s = pt z := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    have h3 : M.run s ∈ M.openTrace := ⟨s, hs, rfl⟩
    obtain ⟨z, hz, e'⟩ := hM.inside h3
    exact ⟨z, hz, e'.symm⟩
  set w : ℝ → ℂ := fun s => value (M.run s) with hw
  have hfin : ∀ s ∈ Icc (0 : ℝ) 1, M.run s = pt (w s) ∧ w s ∈ closedStrip m := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · have e0 : w s = (y0 : ℂ) * Complex.I := by rw [hw]; dsimp only; rw [← h, vs]; rfl
      refine ⟨by rw [e0, ← h, vs], ?_⟩
      show (w s).re ∈ Icc 0 m
      rw [e0]; simp [hm.le]
    · rcases eq_or_lt_of_le hs.2 with h' | h'
      · have e1 : w s = (m : ℂ) + (y1 : ℂ) * Complex.I := by rw [hw]; dsimp only; rw [h', vf]; rfl
        refine ⟨by rw [e1, h', vf], ?_⟩
        show (w s).re ∈ Icc 0 m
        rw [e1]; simp [hm.le]
      · obtain ⟨z, hz, e'⟩ := hin s ⟨h, h'⟩
        have e2 : w s = z := by rw [hw]; dsimp only; rw [e']; rfl
        exact ⟨by rw [e2, e'], by rw [e2]; exact ⟨hz.1.le, hz.2.le⟩⟩
  have hwc : ContinuousOn w (Icc 0 1) := by
    intro s hs
    have h3 : Tendsto M.run (𝓝[Icc 0 1] s) (𝓝 (pt (w s))) := by
      have h := hMc s hs
      rwa [ContinuousWithinAt, (hfin s hs).1] at h
    exact (value_tendsto h3).1
  refine ⟨w, hwc, fun s hs => (hfin s hs).2, fun s hs => ?_, ?_, ?_, rfl⟩
  · obtain ⟨z, hz, e'⟩ := hin s hs
    have e2 : w s = z := by rw [hw]; dsimp only; rw [e']; rfl
    rwa [e2]
  · rw [hw]; dsimp only; rw [vs]; rfl
  · rw [hw]; dsimp only; rw [vf]; rfl

/-- The ends of the pushed arc. -/
private theorem push_ends {B M : Curve} {m y0 y1 : ℝ} (hm : 0 < m) {φ : ℂ → Sph}
    (cont : ContinuousOn φ (closedStrip m)) (hM : Cross m y0 y1 M) (e : M.map (fun z => φ (value z)) = B) :
    B.start = φ ((y0 : ℂ) * Complex.I) ∧ B.finish = φ ((m : ℂ) + (y1 : ℂ) * Complex.I) := by
  obtain ⟨w, hwc, hwcl, -, hw0, hw1, hwv⟩ := strip_run hm hM
  have hGc : ContinuousOn (fun s => φ (w s)) (Icc 0 1) := cont.comp hwc hwcl
  have hB : B = Curve.ofFun (fun s => φ (w s)) := by rw [← e, ← hwv]; rfl
  obtain ⟨χ, hχ⟩ := exists_clocked hGc
  rw [hB, hχ.start, hχ.finish]
  exact ⟨congrArg φ hw0, congrArg φ hw1⟩

/-- The turn count of the first path, read from the limits of the angle at the two ends of the crossing arc. -/
theorem turn_formula {A D B M : Curve} {m y0 y1 : ℝ} (hm : 0 < m) {φ : ℂ → Sph}
    (cont : ContinuousOn φ (closedStrip m)) {Θ : ℂ → ℝ}
    (hΘ : ContinuousOn Θ (openStrip m))
    (hturn : ∀ z ∈ openStrip m, ∀ v : ℂ, φ z = pt v → (‖v‖ : ℂ) * Complex.exp (Θ z * Complex.I) = v)
    (hM : Cross m y0 y1 M) (e : M.map (fun z => φ (value z)) = B)
    (h1 : A.finish = B.start) (h2 : B.finish = D.start) (hd : Disjoint A.trace D.trace) {j : ℤ}
    (hX : Stubs A D j ((A.join B).join D)) (hA0 : A.finish ≠ pt 0) (hD0 : D.start ≠ pole)
    {c0 c1 : ℝ} (hc0 : Tendsto Θ (𝓝[openStrip m] ((y0 : ℂ) * Complex.I)) (𝓝 c0))
    (hc1 : Tendsto Θ (𝓝[openStrip m] ((m : ℂ) + (y1 : ℂ) * Complex.I)) (𝓝 c1)) :
    (j : ℝ) * fullTurn = c1 - c0 - (value D.start).arg + (value A.finish).arg := by
  set X := (A.join B).join D with hXdef
  obtain ⟨hAX, hDX, hvA, hvD, hj, L, hLc, -, hLX, hX0, hX1⟩ := hX
  obtain ⟨t, ht, t', ht', htt, -, -, hfA, hfD, hf1, hf2, huA, huD⟩ :=
    stubs_times hAX hDX (N6_5Fin.rev_rev D) hvA hvD hd
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun h => hA0 ?_
    rw [hfA, ← h]; exact hX0
  have ht1 : t' < 1 := by
    refine lt_of_le_of_ne ht'.2 fun h => hD0 ?_
    rw [hfD, h]; exact hX1
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, htt.trans ht1⟩
  have ht'I : t' ∈ Ioo (0 : ℝ) 1 := ⟨ht0.trans htt, ht1⟩
  -- the middle of the path, in the parameter of the strip arc
  have hF : ContinuousOn (three A B D) (Icc 0 1) := continuousOn_three h1 h2
  have hXF : X = Curve.ofFun (three A B D) := join_join h1 h2
  obtain ⟨χ, hχ⟩ := exists_clocked hF
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, X.run (χ u) = three A B D u := by
    intro u hu; rw [hXF]; exact hχ.run u hu
  obtain ⟨w, hwc, hwcl, hwo, hw0, hw1, hwv⟩ := strip_run hm hM
  set G : ℝ → Sph := fun s => φ (w s) with hG
  have hGc : ContinuousOn G (Icc 0 1) := cont.comp hwc hwcl
  have hBG : B = Curve.ofFun G := by
    rw [← e, hG, ← hwv]; rfl
  obtain ⟨χ₂, hχ₂⟩ := exists_clocked hGc
  have hBrun : ∀ s ∈ Icc (0 : ℝ) 1, B.run (χ₂ s) = G s := by
    intro s hs; rw [hBG]; exact hχ₂.run s hs
  set τ : ℝ → ℝ := fun s => χ ((χ₂ s + 1) / 3) with hτ
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, (χ₂ s + 1) / 3 ∈ Icc (0 : ℝ) 1 := fun s hs => by
    have h3 := hχ₂.maps hs
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hτG : ∀ s ∈ Icc (0 : ℝ) 1, X.run (τ s) = G s := by
    intro s hs
    have h3 := hχ₂.maps hs
    rw [hτ]; dsimp only
    rw [hrun _ (hmid s hs), ← hBrun s hs]
    unfold three
    split_ifs with a b
    · have h4 : χ₂ s = 0 := by linarith [h3.1]
      rw [h4]
      norm_num
      exact h1
    · congr 1; ring
    · exact absurd (by linarith [h3.2] : (χ₂ s + 1) / 3 ≤ 2 / 3) b
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hτmaps : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc (0 : ℝ) 1 := fun s hs => hχ.maps (hmid s hs)
  have hτ0 : τ 0 = t := by
    refine huA _ (hτmaps 0 h00) ?_
    rw [hτG 0 h00, ← hBrun 0 h00, hχ₂.zero]
    exact h1.symm
  have hτ1 : τ 1 = t' := by
    refine huD _ (hτmaps 1 h11) ?_
    rw [hτG 1 h11, ← hBrun 1 h11, hχ₂.one]
    exact h2
  have hτm : MonotoneOn τ (Icc 0 1) := by
    intro a ha b hb hab
    refine hχ.mono (hmid a ha) (hmid b hb) ?_
    have := hχ₂.mono ha hb hab
    linarith
  have hτc : ContinuousOn τ (Icc 0 1) := by
    have h3 : ContinuousOn (fun s => (χ₂ s + 1) / 3) (Icc 0 1) :=
      (hχ₂.cont.add continuousOn_const).div_const _
    exact hχ.cont.comp h3 hmid
  have hτI : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    have a := hτm h00 hs hs.1
    have b := hτm hs h11 hs.2
    rw [hτ0] at a
    rw [hτ1] at b
    exact ⟨ht0.trans_le a, b.trans_lt ht1⟩
  have hLτ : ContinuousOn (fun s => (L (τ s)).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn (hLc.comp hτc hτI)
  -- the angle of the chart minus the angle of the lift is constant along the arc
  set g : ℝ → ℝ := fun s => (Θ (w s) - (L (τ s)).im) / fullTurn with hg
  have hgc : ContinuousOn g (Ioo 0 1) :=
    ((hΘ.comp (hwc.mono Ioo_subset_Icc_self) hwo).sub (hLτ.mono Ioo_subset_Icc_self)).div_const _
  have hgi : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ n : ℤ, g s = n := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    have h3 : G s = pt (Complex.exp (L (τ s))) := by rw [← hτG s hs']; exact hLX _ (hτI s hs')
    have h4 := hturn (w s) (hwo s hs) _ h3
    have h5 : Complex.exp ((Θ (w s) : ℂ) * Complex.I) =
        Complex.exp (((L (τ s)).im : ℂ) * Complex.I) := by
      have h6 : (‖Complex.exp (L (τ s))‖ : ℂ) * Complex.exp (((L (τ s)).im : ℂ) * Complex.I)
          = Complex.exp (L (τ s)) := by
        rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      have hn : (‖Complex.exp (L (τ s))‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
      exact mul_left_cancel₀ hn (h4.trans h6.symm)
    exact turns_of_exp h5
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set k := g (1 / 2) * fullTurn with hk
  have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, Θ (w s) = (L (τ s)).im + k := by
    intro s hs
    have h3 := int_const isPreconnected_Ioo hgc hgi hs hhalf
    rw [hk, ← h3, hg]
    dsimp only
    rw [div_mul_cancel₀ _ fullTurn_ne]
    ring
  have hend : ∀ (x : ℝ), x ∈ Icc (0 : ℝ) 1 → x ∈ closure (Ioo (0 : ℝ) 1) → ∀ (p : ℂ) (c : ℝ), w x = p →
      Tendsto Θ (𝓝[openStrip m] p) (𝓝 c) → c = (L (τ x)).im + k := by
    intro x hx hxc p c hwx hc
    haveI : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxc
    have h3 : Tendsto w (𝓝[Ioo (0 : ℝ) 1] x) (𝓝[openStrip m] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hwo⟩
      rw [← hwx]
      exact (hwc x hx).mono Ioo_subset_Icc_self
    have h4 : Tendsto (fun s => (L (τ s)).im + k) (𝓝[Ioo (0 : ℝ) 1] x) (𝓝 ((L (τ x)).im + k)) :=
      Tendsto.add_const k ((hLτ x hx).mono Ioo_subset_Icc_self)
    refine tendsto_nhds_unique (hc.comp h3) (h4.congr' ?_)
    exact eventually_nhdsWithin_of_forall fun s hs => (hconst s hs).symm
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have e0 := hend 0 h00 (by rw [hcl]; exact h00) _ c0 hw0 hc0
  have e1 := hend 1 h11 (by rw [hcl]; exact h11) _ c1 hw1 hc1
  rw [hτ0] at e0
  rw [hτ1] at e1
  have hdiff : c1 - c0 = (L t').im - (L t).im := by rw [e0, e1]; ring
  -- the turn count of the path
  have hlift : X.argLift (fun u => (L u).im) := by
    refine ⟨Complex.continuous_im.comp_continuousOn hLc, fun u hu => ?_⟩
    have h3 := hLX u hu
    refine ⟨by rw [h3]; exact OnePoint.coe_ne_infty _, ?_, ?_⟩
    · rw [h3]
      exact fun h => Complex.exp_ne_zero _ (OnePoint.coe_injective h)
    · have h4 : value (X.run u) = Complex.exp (L u) := by rw [h3]; rfl
      rw [h4]
      unfold cis
      have hn : (‖Complex.exp (L u)‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
      rw [eq_div_iff hn, mul_comm (Complex.exp _), Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hsp := Classical.epsilon_spec (p := X.argLift) ⟨_, hlift⟩
  set θ := Classical.epsilon X.argLift with hθ
  have hθL : θ t' - θ t = (L t').im - (L t).im := by
    have hcis : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ n : ℤ, (θ u - (L u).im) / fullTurn = n := by
      intro u hu
      refine turns_of_exp ?_
      exact ((hsp.2 u hu).2.2).trans ((hlift.2 u hu).2.2).symm
    have h3 := int_const isPreconnected_Ioo
      ((hsp.1.sub hlift.1).div_const fullTurn) hcis ht'I htI
    have h4 : θ t' - (L t').im = θ t - (L t).im := (div_left_inj' fullTurn_ne).1 h3
    linarith
  -- the number inside the floor is a whole number of turns
  have harg : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ n : ℤ, ((L u).im - (value (X.run u)).arg) / fullTurn = n := by
    intro u hu
    refine turns_of_exp ?_
    have h3 : value (X.run u) = Complex.exp (L u) := by rw [hLX u hu]; rfl
    rw [h3]
    refine exp_of_polar (Complex.exp_ne_zero _) ?_
    rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  obtain ⟨n, hn⟩ := harg t htI
  obtain ⟨n', hn'⟩ := harg t' ht'I
  have hq : (θ t' - θ t - (value (X.run t')).arg + (value (X.run t)).arg) / fullTurn = ((n' - n : ℤ) : ℝ) := by
    push_cast
    rw [← hn, ← hn', hθL]
    ring
  have hjn : j = n' - n := by
    rw [← hj, hf1, hf2]
    unfold middleTurns
    dsimp only
    rw [← hθ, hq, Int.floor_intCast]
  rw [hjn, ← hq, div_mul_cancel₀ _ fullTurn_ne, hθL, ← hdiff, hfA, hfD]

/-! ### The ends of the stubs -/

private theorem wall_not_totally_disconnected {m c : ℝ} (hm : 0 < m) (hc : c ∈ Icc 0 m) {φ : ℂ → Sph} {p : Sph}
    (h : ∀ z : ℂ, z.re = c → φ z = p)
    (light : IsTotallyDisconnected (closedStrip m ∩ φ ⁻¹' {p})) : False := by
  set f : ℝ → ℂ := fun y => (c : ℂ) + (y : ℂ) * Complex.I with hf
  have hre : ∀ y, (f y).re = c := fun y => by simp [hf]
  have hsub : f '' Icc 0 1 ⊆ closedStrip m ∩ φ ⁻¹' {p} := by
    rintro _ ⟨y, -, rfl⟩
    refine ⟨?_, h _ (hre y)⟩
    show (f y).re ∈ Icc 0 m
    rw [hre]; exact hc
  have hpre : IsPreconnected (f '' Icc 0 1) :=
    isPreconnected_Icc.image f (by rw [hf]; fun_prop : Continuous f).continuousOn
  have h01 := light _ hsub hpre (mem_image_of_mem f (left_mem_Icc.2 zero_le_one))
    (mem_image_of_mem f (right_mem_Icc.2 zero_le_one))
  have h1 := congrArg Complex.im h01
  simp [hf] at h1

private theorem frontier_fill_subset (A : Curve) (p : Sph) :
    frontier (connectedComponentIn A.traceᶜ p)ᶜ ⊆ A.trace := by
  have hcl : IsClosed A.trace :=
    (isCompact_Icc.image_of_continuousOn (N5_2Fin.continuousOn_run A)).isClosed
  rw [frontier_compl]
  have h := N23_1Fin.frontier_component_subset hcl.isOpen_compl p
  rwa [compl_compl] at h

/-! ### The two arcs -/

theorem same_heights (A D : Curve) (j : ℤ) (hd : Disjoint A.trace D.trace) (m : ℝ) (φ : ℂ → Sph)
    (pos : 0 < m) (cont : ContinuousOn φ (closedStrip m))
    (left : φ '' {z | z.re = 0} = frontier (connectedComponentIn A.traceᶜ pole)ᶜ)
    (right : φ '' {z | z.re = m} = frontier (connectedComponentIn D.traceᶜ (pt 0))ᶜ)
    (light : ∀ p, IsTotallyDisconnected (closedStrip m ∩ φ ⁻¹' {p}))
    (turn : ∃ Θ : ℂ → ℝ, ContinuousOn Θ (openStrip m) ∧
      (∀ z ∈ openStrip m, Θ (z + period) = Θ z + fullTurn) ∧
      (∀ z ∈ openStrip m, ∀ v : ℂ, φ z = pt v → (‖v‖ : ℂ) * Complex.exp (Θ z * Complex.I) = v))
    (htipA : A.times A.finish = {1} → ∀ z w : ℂ, z.re = 0 → w.re = 0 →
      φ z = A.finish → φ w = A.finish → ∃ k : ℤ, w = z + (k : ℂ) * period)
    (htipD : D.times D.start = {0} → ∀ z w : ℂ, z.re = m → w.re = m →
      φ z = D.start → φ w = D.start → ∃ k : ℤ, w = z + (k : ℂ) * period)
    (B B' M M' : Curve) (y0 y1 y0' y1' : ℝ) (hM : Cross m y0 y1 M) (hM' : Cross m y0' y1' M')
    (e : M.map (fun z => φ (value z)) = B) (e' : M'.map (fun z => φ (value z)) = B')
    (h1 : A.finish = B.start) (h2 : B.finish = D.start) (h1' : A.finish = B'.start) (h2' : B'.finish = D.start)
    (hX : Stubs A D j ((A.join B).join D)) (hX' : Stubs A D j ((A.join B').join D)) :
    ∃ k : ℤ, y0' = y0 + k * fullTurn ∧ y1' = y1 + k * fullTurn := by
  obtain ⟨Θ, hΘ, hper, hturn⟩ := turn
  -- the facts on the stubs, read from the first path
  have hX1st := hX
  obtain ⟨hAX, hDX, hvA, hvD, -, L, -, -, hLX, hX0, hX1⟩ := hX
  obtain ⟨t, ht, t', ht', htt, eA, eD, hfA, hfD, -, -, huA, huD⟩ :=
    stubs_times hAX hDX (N6_5Fin.rev_rev D) hvA hvD hd
  have hA0 : A.finish ≠ pt 0 := by
    intro h
    have ht0 : t = 0 := (huA 0 ⟨le_rfl, zero_le_one⟩ (hX0.trans h.symm)).symm
    have htr : A.trace = {pt 0} := by
      rw [eA, N15_1.trace_part _ le_rfl ht.1 ht.2, ht0, Icc_self, image_singleton, hX0]
    refine wall_not_totally_disconnected (c := 0) pos ⟨le_rfl, pos.le⟩ (φ := φ) (p := pt 0) (fun z hz => ?_) (light _)
    have h3 : φ z ∈ φ '' {z : ℂ | z.re = 0} := mem_image_of_mem φ hz
    rw [left] at h3
    have h4 := frontier_fill_subset A pole h3
    rwa [htr] at h4
  have hD0 : D.start ≠ pole := by
    intro h
    have ht1 : t' = 1 := (huD 1 ⟨zero_le_one, le_rfl⟩ (hX1.trans h.symm)).symm
    have htr : D.trace = {pole} := by
      rw [eD, N15_1.trace_part _ ht'.1 ht'.2 le_rfl, ht1, Icc_self, image_singleton, hX1]
    refine wall_not_totally_disconnected (c := m) pos ⟨pos.le, le_rfl⟩ (φ := φ) (p := pole) (fun z hz => ?_) (light _)
    have h3 : φ z ∈ φ '' {z : ℂ | z.re = m} := mem_image_of_mem φ hz
    rw [right] at h3
    have h4 := frontier_fill_subset D (pt 0) h3
    rwa [htr] at h4
  have hAs : A.run 0 = pt 0 := by
    have h : A.start = ((A.join B).join D).run 0 := by
      conv_lhs => rw [eA]
      exact N1_1J.part_start _ _ _
    exact h.trans hX0
  have htA : A.times A.finish = {1} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨zero_le_one, le_rfl⟩, rfl⟩, fun v hv => ?_⟩
    rcases stub_end ht eA huA v hv.1 hv.2 with h | h
    · exact h
    · exact absurd ((h 0 ⟨le_rfl, zero_le_one⟩).symm.trans hAs) hA0
  have hDf : D.run 1 = pole := by
    have h : D.finish = ((A.join B).join D).run 1 := by
      conv_lhs => rw [eD]
      exact N1_1J.part_finish _ _ _
    exact h.trans hX1
  have htD : D.times D.start = {0} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨le_rfl, zero_le_one⟩, rfl⟩, fun v hv => ?_⟩
    rcases stub_start ht' eD huD v hv.1 hv.2 with h | h
    · exact h
    · exact absurd ((h 1 ⟨zero_le_one, le_rfl⟩).symm.trans hDf) hD0
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 fun h => hA0 ?_, htt.trans_le ht'.2⟩
    rw [hfA, ← h]; exact hX0
  have ht'I : t' ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht.1.trans_lt htt, lt_of_le_of_ne ht'.2 fun h => hD0 ?_⟩
    rw [hfD, h]; exact hX1
  have hAp : A.finish = pt (Complex.exp (L t)) := hfA.trans (hLX t htI)
  have hDp : D.start = pt (Complex.exp (L t')) := hfD.trans (hLX t' ht'I)
  -- the two ends of the two arcs
  obtain ⟨es, ef⟩ := push_ends pos cont hM e
  obtain ⟨es', ef'⟩ := push_ends pos cont hM' e'
  have z0 : φ ((y0 : ℂ) * Complex.I) = A.finish := es.symm.trans h1.symm
  have z0' : φ ((y0' : ℂ) * Complex.I) = A.finish := es'.symm.trans h1'.symm
  have z1 : φ ((m : ℂ) + (y1 : ℂ) * Complex.I) = D.start := ef.symm.trans h2
  have z1' : φ ((m : ℂ) + (y1' : ℂ) * Complex.I) = D.start := ef'.symm.trans h2'
  obtain ⟨k, hk⟩ := htipA htA ((y0 : ℂ) * Complex.I) ((y0' : ℂ) * Complex.I) (by simp) (by simp) z0 z0'
  obtain ⟨l, hl⟩ := htipD htD ((m : ℂ) + (y1 : ℂ) * Complex.I) ((m : ℂ) + (y1' : ℂ) * Complex.I)
    (by simp) (by simp) z1 z1'
  have hy0 : y0' = y0 + k * fullTurn := by
    have h := congrArg Complex.im hk
    simpa [period] using h
  have hy1 : y1' = y1 + l * fullTurn := by
    have h := congrArg Complex.im hl
    simpa [period] using h
  obtain ⟨c0, hc0⟩ := wall_limit pos cont hΘ hturn (p := (y0 : ℂ) * Complex.I)
    (show ((y0 : ℂ) * Complex.I).re ∈ Icc 0 m by simp [pos.le]) (Complex.exp_ne_zero (L t)) (z0.trans hAp)
  obtain ⟨c1, hc1⟩ := wall_limit pos cont hΘ hturn (p := (m : ℂ) + (y1 : ℂ) * Complex.I)
    (show ((m : ℂ) + (y1 : ℂ) * Complex.I).re ∈ Icc 0 m by simp [pos.le]) (Complex.exp_ne_zero (L t'))
    (z1.trans hDp)
  have hc0' := limit_period pos hper k hc0
  have hc1' := limit_period pos hper l hc1
  rw [← hk] at hc0'
  rw [← hl] at hc1'
  have f := turn_formula pos cont hΘ hturn hM e h1 h2 hd hX1st hA0 hD0 hc0 hc1
  have f' := turn_formula pos cont hΘ hturn hM' e' h1' h2' hd hX' hA0 hD0 hc0' hc1'
  have hkl : (k : ℝ) = l := by
    have h : (k : ℝ) * fullTurn = l * fullTurn := by linarith
    exact mul_right_cancel₀ fullTurn_ne h
  have hkl' : k = l := by exact_mod_cast hkl
  exact ⟨k, hy0, by rw [hkl']; exact hy1⟩

end IGBlueprint.Lib.N77_4SameHeights
