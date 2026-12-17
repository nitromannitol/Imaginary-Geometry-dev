import IGBlueprint.Lib.N4_5ZE
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N1_1Body

/-!
# Node 4.5, the frozen value: the chart condition (b') of the flow data

For a generated simple stage of infinite lifetime and a pocket of its path, every real point off
the side ray is sent by the pocket chart to a point `η τ` of the trace with `τ` before the closing
time, uniformly for `|x| ≤ R` (`opp_time`): the path is `Curve.ofRaw (raw a)` with `raw a`
injective, so its run is `raw a` after the monotone bijection `Phi`, and the arc of the pocket is
the image of an interval of times before the exit; compactness of the chart image of `[-R, R]`
gives the uniform time. A diagonal choice (`exists_r`) gives the radius `r s → ∞` of (b').
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZF

open IGBlueprint IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_5ZE

local notation "I" => unitInterval

/-! ### A diagonal choice of the radius -/

theorem exists_r {σ : ℝ≥0∞} (P : ℝ → ℝ≥0 → Prop)
    (hP : ∀ n : ℕ, ∃ t : ℝ≥0, (t : ℝ≥0∞) < σ ∧ ∀ s : ℝ≥0, t ≤ s → P n s) :
    ∃ r : ℝ≥0 → ℝ, Tendsto r (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) atTop ∧
      ∀ᶠ s in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), P (r s) s := by
  set l := Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)
  choose t ht hPt using hP
  have hσ : (0 : ℝ≥0∞) < σ := lt_of_le_of_lt bot_le (ht 0)
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' hσ
  have hut : ∀ n, u n ≠ ⊤ := fun n => ne_top_of_lt (hu n).2
  set T : ℕ → ℝ≥0 := fun n =>
    (Finset.range (n + 1)).sup fun k => max (t k) (u k).toNNReal with hT
  have hTlt : ∀ n, (T n : ℝ≥0∞) < σ := by
    intro n
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
      Finset.nonempty_range_add_one fun k => max (t k) (u k).toNNReal
    rw [hT]; simp only; rw [hk, ENNReal.coe_max]
    exact max_lt (ht k) (by rw [ENNReal.coe_toNNReal (hut k)]; exact (hu k).2)
  have hTk : ∀ {k n}, k ≤ n → t k ≤ T n ∧ (u k).toNNReal ≤ T n := by
    intro k n hkn
    have h := Finset.le_sup (f := fun k => max (t k) (u k).toNNReal)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))
    exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩
  have hTmono : Monotone T := fun m n hmn =>
    Finset.sup_mono (Finset.range_subset_range.2 (Nat.succ_le_succ hmn))
  have hlt : ∀ᶠ s : ℝ≥0 in l, (s : ℝ≥0∞) < σ := Filter.preimage_mem_comap self_mem_nhdsWithin
  have hge : ∀ n, ∀ᶠ s : ℝ≥0 in l, T n ≤ s := fun n => by
    have h : ∀ᶠ s : ℝ≥0 in l, (T n : ℝ≥0∞) < s :=
      Filter.preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hTlt n)))
    exact h.mono fun s hs => by exact_mod_cast hs.le
  have hex : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → ∃ n, s < T n := by
    intro s hs
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hs)).exists
    refine ⟨n, lt_of_lt_of_le ?_ (hTk le_rfl).2⟩
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (hut n)]; exact hn
  classical
  set r : ℝ≥0 → ℝ := fun s => if h : ∃ n, s < T n then (Nat.find h : ℝ) - 1 else 0 with hr
  have hfind : ∀ s : ℝ≥0, (h : ∃ n, s < T n) → ∀ N, T N ≤ s → N < Nat.find h := by
    intro s h N hN
    by_contra hle
    exact absurd (Nat.find_spec h) (not_lt.2 ((hTmono (not_lt.1 hle)).trans hN))
  refine ⟨r, tendsto_atTop.2 fun b => ?_, ?_⟩
  · filter_upwards [hlt, hge ⌈b⌉₊] with s hs hN
    have h := hex s hs
    simp only [hr, h, ↓reduceDIte]
    have := hfind s h _ hN
    have hb : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    have : ((⌈b⌉₊ : ℕ) : ℝ) + 1 ≤ (Nat.find h : ℝ) := by exact_mod_cast this
    linarith
  · filter_upwards [hlt, hge 0] with s hs h0
    have h := hex s hs
    have hpos := hfind s h 0 h0
    have hm1 : ¬ s < T (Nat.find h - 1) := Nat.find_min h (Nat.sub_lt hpos one_pos)
    simp only [hr, h, ↓reduceDIte]
    have e : (Nat.find h : ℝ) - 1 = ((Nat.find h - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hpos.ne'), Nat.cast_one]
    rw [e]
    exact hPt _ s ((hTk le_rfl).1.trans (not_lt.1 hm1))

/-! ### The raw path of a simple stage of infinite lifetime -/

section Raw

variable {a : Stage}

/-- The time of a parameter `u ∈ [0, 1)`. -/
def tm (u : ℝ) : ℝ≥0 := (u / (1 - u)).toNNReal

theorem tm_strictMonoOn : StrictMonoOn tm (Ico 0 1) := by
  intro u hu v hv huv
  unfold tm
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : 0 < 1 - v := by linarith [hv.2]
  have hv0 : 0 < v / (1 - v) := div_pos (lt_of_le_of_lt hu.1 huv) h2
  rw [Real.toNNReal_lt_toNNReal_iff hv0, div_lt_div_iff₀ h1 h2]
  nlinarith

theorem tm_injOn : InjOn tm (Ico 0 1) := tm_strictMonoOn.injOn

theorem raw_lt (hgen : a.generated) {u : I} (hu : (u : ℝ) < 1) : raw a u = pt (a.η (tm u)) := by
  rw [raw_apply, ite_eq_left (good_of_generated hgen)]
  simp only [Stage.fromTime, hu, ↓reduceIte]; rfl

theorem raw_one (hgen : a.generated) (hl : a.life = ⊤) : raw a 1 = pole := by
  rw [raw_apply, ite_eq_left (good_of_generated hgen)]
  simp only [Stage.fromTime, Set.Icc.coe_one, lt_irrefl, ↓reduceIte, Stage.endPoint, hl]

theorem eta_inj (hl : a.life = ⊤) (hs : IGBlueprint.Lib.N2_8.SimpleStage a) :
    Function.Injective a.η := fun t t' he =>
  hs.1 (show (t : ℝ≥0∞) < a.life by rw [hl]; exact ENNReal.coe_lt_top)
    (show (t' : ℝ≥0∞) < a.life by rw [hl]; exact ENNReal.coe_lt_top) he

theorem raw_inj (hgen : a.generated) (hl : a.life = ⊤) (hs : IGBlueprint.Lib.N2_8.SimpleStage a) :
    Function.Injective (raw a) := by
  have hlt1 : ∀ u : I, (u : ℝ) ≠ 1 → (u : ℝ) < 1 := fun u h => lt_of_le_of_ne u.2.2 h
  intro u v he
  by_cases hu : (u : ℝ) = 1 <;> by_cases hv : (v : ℝ) = 1
  · exact Subtype.ext (hu.trans hv.symm)
  · have e1 : u = 1 := Subtype.ext hu
    rw [e1, raw_one hgen hl, raw_lt hgen (hlt1 v hv)] at he
    exact absurd he.symm (OnePoint.coe_ne_infty _)
  · have e1 : v = 1 := Subtype.ext hv
    rw [e1, raw_one hgen hl, raw_lt hgen (hlt1 u hu)] at he
    exact absurd he (OnePoint.coe_ne_infty _)
  · rw [raw_lt hgen (hlt1 u hu), raw_lt hgen (hlt1 v hv)] at he
    have := eta_inj hl hs (OnePoint.coe_injective he)
    exact Subtype.ext (tm_injOn ⟨u.2.1, hlt1 u hu⟩ ⟨v.2.1, hlt1 v hv⟩ this)

end Raw

/-! ### The raw path at any lifetime -/

section Life

variable {a : Stage} {p : Pocket}

/-- The parameters of the raw path before the lifetime. -/
def Alive (a : Stage) (u : I) : Prop := (u : ℝ) < 1 ∧ (tm u : ℝ≥0∞) < a.life

theorem alive_mono {u v : I} (hv : Alive a v) (huv : u ≤ v) : Alive a u := by
  have huv' : (u : ℝ) ≤ v := huv
  refine ⟨lt_of_le_of_lt huv' hv.1, lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hv.2⟩
  exact tm_strictMonoOn.monotoneOn ⟨u.2.1, lt_of_le_of_lt huv' hv.1⟩ ⟨v.2.1, hv.1⟩ huv'

theorem alive_of_top (hl : a.life = ⊤) {u : I} (hu : (u : ℝ) < 1) : Alive a u :=
  ⟨hu, by rw [hl]; exact ENNReal.coe_lt_top⟩

theorem raw_inj_alive (hgen : a.generated) (hs : IGBlueprint.Lib.N2_8.SimpleStage a) {u v : I}
    (hu : Alive a u) (hv : Alive a v) (he : raw a u = raw a v) : u = v := by
  rw [raw_lt hgen hu.1, raw_lt hgen hv.1] at he
  have := hs.1 hu.2 hv.2 (OnePoint.coe_injective he)
  exact Subtype.ext (tm_injOn ⟨u.2.1, hu.1⟩ ⟨v.2.1, hv.1⟩ this)

theorem raw_dead (hgen : a.generated) (hl : a.life ≠ ⊤) {u : I} (hu : ¬ Alive a u) :
    raw a u = pt (a.η a.life.toNNReal) := by
  by_cases h1 : (u : ℝ) < 1
  · rw [raw_lt hgen h1]
    have hle : a.life ≤ (tm u : ℝ≥0∞) := not_lt.1 fun h => hu ⟨h1, h⟩
    rw [hgen.2.2.1 _ hle]
  · rw [raw_apply, ite_eq_left (good_of_generated hgen)]
    simp only [Stage.fromTime, h1, ↓reduceIte, Stage.endPoint, hl]

open IGBlueprint.Lib.N4_3Rep in
/-- The clock does not move where the raw curve is constant. -/
theorem clock_eq_of_const {f : RawCurve} {t t' : I} (htt : t ≤ t')
    (hc : ∀ y : I, t ≤ y → y ≤ t' → f y = f t) : Curve.clock f t = Curve.clock f t' := by
  have htv : ∀ n, IGBlueprint.Lib.N4_3Rep.tv f t n = IGBlueprint.Lib.N4_3Rep.tv f t' n :=
    fun n => by
    refine le_antisymm (tv_mono f htt (dn_pos n)) ?_
    have h := tv_le_add f htt (dn_pos n) le_rfl
      (fun x y hx1 hx2 hy1 hy2 => by
        rw [hc x hx1 hx2, hc y hy1 hy2, IGBlueprint.Lib.N1_2.sdist_self]; exact dn_pos n)
      (fun y hy1 hy2 => by simp [hc y hy1 hy2, IGBlueprint.Lib.N1_2.sdist_self])
    unfold IGBlueprint.Lib.N4_3Rep.tv; linarith
  rw [clock_eq, clock_eq]
  exact tsum_congr fun n => by unfold IGBlueprint.Lib.N4_3Rep.term; rw [htv n]

open IGBlueprint.Lib.N4_3Rep in
theorem Phi_dead (hgen : a.generated) (hL : 0 < Curve.clock (raw a) 1) {u : I}
    (hu : ¬ Alive a u) : Phi (raw a) u = 1 := by
  by_cases hl : a.life = ⊤
  · have h1 : u = 1 := by
      by_contra hne
      exact hu (alive_of_top hl (lt_of_le_of_ne u.2.2 fun h => hne (Subtype.ext h)))
    rw [h1, Phi_one _ hL]
  · have hc : Curve.clock (raw a) u = Curve.clock (raw a) 1 :=
      clock_eq_of_const (unitInterval.le_one u) fun y hy _ => by
        rw [raw_dead hgen hl hu, raw_dead hgen hl fun h => hu (alive_mono h hy)]
    exact Subtype.ext (by rw [Phi_coe _ hL, hc, div_self hL.ne']; rfl)

open IGBlueprint.Lib.N4_3Rep in
theorem clock_pos_raw (hp : p.ofChord a.path) (hgen : a.generated) :
    0 < Curve.clock (raw a) 1 := by
  rcases (clock_nonneg (raw a) 1).lt_or_eq with h | h
  · exact h
  exfalso
  have hconst : ∀ u : I, raw a u = raw a 0 := fun u => by
    have hu : Curve.clock (raw a) 0 = Curve.clock (raw a) u := by
      rw [clock_zero]
      exact le_antisymm (clock_nonneg _ _) (h ▸ clock_mono _ (unitInterval.le_one u))
    exact (eq_of_clock_eq _ (unitInterval.nonneg u) hu).symm
  have htr : a.path.trace = {raw a 0} := by
    rw [path_eq_raw (good_of_generated hgen), IGBlueprint.Lib.N4_7Dim.trace_ofRaw]
    ext x; constructor
    · rintro ⟨u, rfl⟩; exact hconst u
    · rintro rfl; exact ⟨0, rfl⟩
  have hf : a.path.run p.first ∈ a.path.trace :=
    ⟨p.first, ⟨hp.1, by linarith [hp.2.1, hp.2.2.1]⟩, rfl⟩
  have hl' : a.path.run p.last ∈ a.path.trace :=
    ⟨p.last, ⟨by linarith [hp.1, hp.2.1], hp.2.2.1⟩, rfl⟩
  rw [htr, Set.mem_singleton_iff] at hf hl'
  have h0 : p.chart (pt ((0 : ℝ) : ℂ)) = a.path.run p.first := by
    rw [Complex.ofReal_zero]; exact hp.2.2.2.2.1.1.2.1
  have hP : p.chart pole = a.path.run p.last := hp.2.2.2.2.1.1.2.2
  have he := hp.2.2.2.2.1.2 (IGBlueprint.Lib.N1_1.pt_mem_cl (z := ((0 : ℝ) : ℂ)) (by simp))
    IGBlueprint.Lib.N1_1.pole_mem_closure_half (by rw [h0, hP, hf, hl'])
  exact OnePoint.coe_ne_infty _ he

/-- A stage carrying a pocket has positive lifetime. -/
theorem life_pos (hp : p.ofChord a.path) (hgen : a.generated) : 0 < a.life := by
  by_contra h0
  have hl0 : a.life = 0 := le_antisymm (not_lt.1 h0) bot_le
  have hL := clock_pos_raw hp hgen
  have hlt : a.life ≠ ⊤ := by rw [hl0]; exact ENNReal.zero_ne_top
  have hd : ∀ u : I, ¬ Alive a u := fun u h => by
    have := h.2; rw [hl0] at this; exact (ENNReal.not_lt_zero this).elim
  have hc := clock_eq_of_const (f := raw a) (t := 0) (t' := 1) (unitInterval.nonneg 1)
    fun y _ _ => by rw [raw_dead hgen hlt (hd y), raw_dead hgen hlt (hd 0)]
  rw [IGBlueprint.Lib.N4_3Rep.clock_zero] at hc
  linarith

/-- **The pockets closed before the end of the path**: all of them at infinite lifetime, and those
with `last < 1` otherwise. -/
def Before (a : Stage) (p : Pocket) : Prop := a.life = ⊤ ∨ p.last < 1

open IGBlueprint.Lib.N4_3Rep in
theorem inj_le (hgen : a.generated) (hs : IGBlueprint.Lib.N2_8.SimpleStage a)
    (hL : 0 < Curve.clock (raw a) 1) (hB : Before a p) {Te : I}
    (hTe : (Phi (raw a) Te : ℝ) = p.last) {u v : I} (hu : u ≤ Te) (hv : v ≤ Te)
    (he : raw a u = raw a v) : u = v := by
  rcases hB with hl | hl
  · exact raw_inj hgen hl hs he
  · have hA : Alive a Te := by
      by_contra hd
      rw [Phi_dead hgen hL hd, Set.Icc.coe_one] at hTe
      linarith
    exact raw_inj_alive hgen hs (alive_mono hA hu) (alive_mono hA hv) he

open IGBlueprint.Lib.N4_3Rep in
theorem pre_le (hL : 0 < Curve.clock (raw a) 1) {Te s : I} (hsT : s ≤ Phi (raw a) Te) :
    ∃ t : I, t ≤ Te ∧ Phi (raw a) t = s := by
  obtain ⟨t, ht⟩ := Phi_surj (raw a) hL s
  by_cases h : t ≤ Te
  · exact ⟨t, h, ht⟩
  · exact ⟨Te, le_rfl, le_antisymm (ht ▸ Phi_mono (raw a) (not_le.1 h).le) hsT⟩

theorem run_Phi_raw (hgen : a.generated) (hL : 0 < Curve.clock (raw a) 1) (u : I) :
    a.path.run (IGBlueprint.Lib.N4_3Rep.Phi (raw a) u) = raw a u := by
  rw [path_eq_raw (good_of_generated hgen), IGBlueprint.Lib.N1_2.run_eq_rep]
  exact IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hL u

open IGBlueprint.Lib.N4_3Rep in
/-- **The run is injective up to the closing parameter of a pocket closed before the end.** -/
theorem run_injOn (hgen : a.generated) (hL : 0 < Curve.clock (raw a) 1) {Te : I}
    (hinj : ∀ u v : I, u ≤ Te → v ≤ Te → raw a u = raw a v → u = v)
    (hTe : (Phi (raw a) Te : ℝ) = p.last) (h0 : 0 ≤ p.first) (h1 : p.last ≤ 1) :
    InjOn a.path.run (Icc p.first p.last) := by
  have key : ∀ s ∈ Icc p.first p.last, ∃ t : I, t ≤ Te ∧ (Phi (raw a) t : ℝ) = s := by
    intro s hs'
    obtain ⟨t, ht, he⟩ := pre_le (Te := Te) (s := ⟨s, h0.trans hs'.1, hs'.2.trans h1⟩) hL
      (show s ≤ (Phi (raw a) Te : ℝ) by rw [hTe]; exact hs'.2)
    exact ⟨t, ht, congrArg Subtype.val he⟩
  intro s hs' s' hs'' he
  obtain ⟨t, ht, rfl⟩ := key s hs'
  obtain ⟨t', ht', rfl⟩ := key s' hs''
  rw [run_Phi_raw hgen hL, run_Phi_raw hgen hL] at he
  rw [hinj t t' ht ht' he]

theorem partP_inj' {c : Curve} {u v : ℝ} (hc : InjOn c.run (Icc u v)) (huv : u < v) :
    Function.Injective (IGBlueprint.Lib.N4_5B.partP c u v) := by
  intro t t' he
  have hm : ∀ t : I, u + (v - u) * (t : ℝ) ∈ Icc u v := fun t => by
    constructor <;> nlinarith [t.2.1, t.2.2]
  have := hc (hm t) (hm t') he
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 huv.ne') (add_left_cancel this))

theorem openTrace_part' {c : Curve} {u v : ℝ} (hc : InjOn c.run (Icc u v)) (huv : u < v) :
    (c.part u v).openTrace = {x | ∃ s ∈ Ioo (0 : ℝ) 1, c.run (u + (v - u) * s) = x} := by
  rw [IGBlueprint.Lib.N4_5B.part_eq, IGBlueprint.Lib.N4_5B.openTrace_ofRaw (partP_inj' hc huv)]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, Ioo_subset_Icc_self hs⟩, hs, rfl⟩

open IGBlueprint.Lib.N4_3Rep in
/-- The closing parameter of a pocket closed before the end, when the exit is not the pole, is a
parameter before the lifetime. -/
theorem alive_close (hp : p.ofChord a.path) (hgen : a.generated)
    (hL : 0 < Curve.clock (raw a) 1) (hB : Before a p) (hne : p.exit ≠ pole) {Te : I}
    (hTe : Phi (raw a) Te = ⟨p.last, by linarith [hp.1, hp.2.1], hp.2.2.1⟩) : Alive a Te := by
  rcases hB with hl | hl
  · refine alive_of_top hl (lt_of_le_of_ne Te.2.2 fun h1 => hne ?_)
    have hex : p.exit = raw a Te := by
      show p.chart pole = _
      rw [hp.2.2.2.2.1.1.2.2, ← run_Phi_raw hgen hL Te, hTe]
    rw [hex, show Te = 1 from Subtype.ext h1, raw_one hgen hl]
  · by_contra hd
    have := congrArg Subtype.val ((Phi_dead hgen hL hd).symm.trans hTe)
    simp only [Set.Icc.coe_one] at this
    linarith

theorem early_of_visit (hne : p.exit ≠ pole)
    (h : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ pt (a.η t) = p.exit) : closeTime a p < a.life := by
  simp only [closeTime, hne, ↓reduceIte, h, ↓reduceDIte]
  exact (Classical.choose_spec h).1

open IGBlueprint.Lib.N4_3Rep in
/-- **A pocket closed before the end closes before the lifetime.** -/
theorem early_of_before (hp : p.ofChord a.path) (hgen : a.generated) (hB : Before a p) :
    Early a p := fun hne => by
  have hL := clock_pos_raw hp hgen
  obtain ⟨Te, hTe⟩ := Phi_surj (raw a) hL ⟨p.last, by linarith [hp.1, hp.2.1], hp.2.2.1⟩
  have hA := alive_close hp hgen hL hB hne hTe
  refine early_of_visit hne ⟨tm Te, hA.2, ?_⟩
  show _ = p.chart pole
  rw [hp.2.2.2.2.1.1.2.2, show a.path.run p.last = raw a Te by
    rw [← run_Phi_raw hgen hL Te, hTe], raw_lt hgen hA.1]

/-! ### The last pocket with a fresh exit -/

/-- **The last pocket of a stage of finite lifetime with a fresh exit** (the third clause of
`Pocket.eligible`, at `last = 1`). -/
def Fresh (a : Stage) (p : Pocket) : Prop :=
  a.life ≠ ⊤ ∧ p.last = 1 ∧ p.exit ≠ pole ∧
    ∀ t ∈ Ico (0 : ℝ) 1, a.path.run t ≠ p.exit ∧
      ∀ x ∈ p.side.ray, a.path.run t = realPt x → |x| < |(value p.exit).re|

/-- The pockets treated by the flow chain: closed before the end, or last with a fresh exit. -/
def Good (a : Stage) (p : Pocket) : Prop := Before a p ∨ Fresh a p

/-- The raw parameter of a time. -/
def par (t : ℝ≥0) : I :=
  ⟨t / (1 + t), by positivity, by rw [div_le_one (by positivity)]; linarith [t.coe_nonneg]⟩

theorem par_lt (t : ℝ≥0) : ((par t : I) : ℝ) < 1 := by
  show (t : ℝ) / (1 + t) < 1
  rw [div_lt_one (by positivity)]; linarith

theorem tm_par (t : ℝ≥0) : tm (par t) = t := by
  unfold tm
  have h1 : (1 : ℝ) + t ≠ 0 := by positivity
  have : ((par t : I) : ℝ) / (1 - (par t : I)) = t := by
    show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
    field_simp
    ring
  rw [this, Real.toNNReal_coe]

theorem alive_par {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) : Alive a (par t) :=
  ⟨par_lt t, by rw [tm_par]; exact ht⟩

theorem raw_par (hgen : a.generated) (t : ℝ≥0) : raw a (par t) = pt (a.η t) := by
  rw [raw_lt hgen (par_lt t), tm_par]

section FreshCase

variable (hp : p.ofChord a.path) (hgen : a.generated) (hs : IGBlueprint.Lib.N2_8.SimpleStage a)
  (hF : Fresh a p)
include hp hgen hs hF

omit hp hgen hs in
theorem alive_iff {u : I} : Alive a u ↔ u < par a.life.toNNReal := by
  have hL := ENNReal.coe_toNNReal hF.1
  constructor
  · intro h
    by_contra hle
    have h1 := tm_strictMonoOn.monotoneOn ⟨(par _).2.1, par_lt _⟩ ⟨u.2.1, h.1⟩ (not_lt.1 hle)
    rw [tm_par] at h1
    have h2 := h.2
    rw [← hL] at h2
    exact absurd (ENNReal.coe_lt_coe.1 h2) (not_lt.2 h1)
  · intro h
    have hu1 : (u : ℝ) < 1 := lt_trans h (par_lt _)
    refine ⟨hu1, ?_⟩
    have h1 := tm_strictMonoOn ⟨u.2.1, hu1⟩ ⟨(par _).2.1, par_lt _⟩ h
    rw [tm_par] at h1
    rw [← hL]; exact ENNReal.coe_lt_coe.2 h1

open IGBlueprint.Lib.N4_3Rep in
theorem phi_lt {u : I} (hu : Alive a u) : (Phi (raw a) u : ℝ) < 1 := by
  have hL := clock_pos_raw hp hgen
  have hud := (alive_iff hF).1 hu
  by_contra h
  have h1 : Phi (raw a) u = 1 := Subtype.ext (le_antisymm (Phi (raw a) u).2.2 (not_lt.1 h))
  set m : I := ⟨((u : ℝ) + par a.life.toNNReal) / 2, by linarith [u.2.1, (par a.life.toNNReal).2.1],
    by linarith [u.2.2, (par a.life.toNNReal).2.2]⟩
  have hum : u < m := by
    show (u : ℝ) < ((u : ℝ) + par a.life.toNNReal) / 2
    linarith [show (u : ℝ) < par a.life.toNNReal from hud]
  have hmud : m < par a.life.toNNReal := by
    show ((u : ℝ) + par a.life.toNNReal) / 2 < par a.life.toNNReal
    linarith [show (u : ℝ) < par a.life.toNNReal from hud]
  have hm := (alive_iff hF).2 hmud
  have h2 : Phi (raw a) m = Phi (raw a) u :=
    le_antisymm (by rw [h1]; exact unitInterval.le_one _) (Phi_mono _ hum.le)
  have := raw_inj_alive hgen hs hu hm (eq_of_Phi_eq _ hL h2.symm)
  exact absurd this (ne_of_lt hum)

theorem run_alive {u : I} (hu : Alive a u) :
    (IGBlueprint.Lib.N4_3Rep.Phi (raw a) u : ℝ) ∈ Ico (0 : ℝ) 1 ∧
      a.path.run (IGBlueprint.Lib.N4_3Rep.Phi (raw a) u) = raw a u :=
  ⟨⟨(IGBlueprint.Lib.N4_3Rep.Phi (raw a) u).2.1, phi_lt hp hgen hs hF hu⟩,
    run_Phi_raw hgen (clock_pos_raw hp hgen) u⟩

theorem no_visit {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) : pt (a.η t) ≠ p.exit := by
  obtain ⟨hmem, hrun⟩ := run_alive hp hgen hs hF (alive_par ht)
  rw [raw_par hgen] at hrun
  rw [← hrun]
  exact (hF.2.2.2 _ hmem).1

theorem closeTime_fresh : closeTime a p = a.life := by
  have h : ¬ ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ pt (a.η t) = p.exit :=
    fun ⟨t, ht, he⟩ => no_visit hp hgen hs hF ht he
  simp only [closeTime, hF.2.2.1, ↓reduceIte, h, ↓reduceDIte]

theorem recAt_of_fresh : RecAt a p := by
  intro hne t hts him hpos
  rw [closeTime_fresh hp hgen hs hF] at hts
  obtain ⟨hmem, hrun⟩ := run_alive hp hgen hs hF (alive_par hts)
  rw [raw_par hgen] at hrun
  have hη : pt (a.η t) = realPt (a.η t).re := by
    show pt _ = pt _
    congr 1
    exact Complex.ext (by simp) (by simp [him])
  rw [hη] at hrun
  have h1 := (hF.2.2.2 _ hmem).2 _ hpos hrun
  rw [abs_of_ray hpos] at h1
  obtain ⟨-, hsg, -⟩ := exit_real hp hne
  have h2 : |(value p.exit).re| = p.side.sign * (value p.exit).re := by
    have habs : |p.side.sign| = 1 := by rcases sign_cases p.side with h | h <;> rw [h] <;> simp
    rw [← abs_of_nonneg hsg, abs_mul, habs, one_mul]
  linarith

open IGBlueprint.Lib.N4_3Rep in
theorem end_fresh :
    (Phi (raw a) (par a.life.toNNReal) : ℝ) = p.last ∧
      (∀ u v : I, u ≤ par a.life.toNNReal → v ≤ par a.life.toNNReal → raw a u = raw a v →
        u = v) ∧
      ∀ u : I, u < par a.life.toNNReal → (tm u : ℝ≥0∞) < closeTime a p := by
  have hL := clock_pos_raw hp hgen
  have hdead : ¬ Alive a (par a.life.toNNReal) := fun h =>
    lt_irrefl _ ((alive_iff hF).1 h)
  have hex : raw a (par a.life.toNNReal) = p.exit := by
    show _ = p.chart pole
    rw [hp.2.2.2.2.1.1.2.2, hF.2.1, ← run_Phi_raw hgen hL, Phi_dead hgen hL hdead]
    rfl
  have hne : ∀ u : I, u < par a.life.toNNReal → raw a u ≠ p.exit := fun u hu he => by
    obtain ⟨hmem, hrun⟩ := run_alive hp hgen hs hF ((alive_iff hF).2 hu)
    exact (hF.2.2.2 _ hmem).1 (hrun.trans he)
  refine ⟨by rw [Phi_dead hgen hL hdead, hF.2.1]; rfl, fun u v hu hv he => ?_, fun u hu => ?_⟩
  · rcases hu.lt_or_eq with hu' | rfl <;> rcases hv.lt_or_eq with hv' | hv'
    · exact raw_inj_alive hgen hs ((alive_iff hF).2 hu')
        ((alive_iff hF).2 hv') he
    · rw [hv', hex] at he; exact absurd he (hne u hu')
    · rw [hex] at he; exact absurd he.symm (hne v hv')
    · exact hv'.symm
  · rw [closeTime_fresh hp hgen hs hF]
    exact ((alive_iff hF).2 hu).2

end FreshCase

open IGBlueprint.Lib.N4_3Rep in
/-- **The end parameter of a pocket**: a raw parameter `Te` of the closing point, injectivity of
the raw path up to it, and times before it before the closing time. -/
theorem end_param (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hG : Good a p) :
    ∃ Te : I, (Phi (raw a) Te : ℝ) = p.last ∧
      (∀ u v : I, u ≤ Te → v ≤ Te → raw a u = raw a v → u = v) ∧
      (p.exit ≠ pole → ∀ u : I, u < Te → (tm u : ℝ≥0∞) < closeTime a p) := by
  rcases hG with hB | hF
  · have hL := clock_pos_raw hp hgen
    obtain ⟨Te, hTe⟩ := Phi_surj (raw a) hL ⟨p.last, by linarith [hp.1, hp.2.1], hp.2.2.1⟩
    have hTe' : (Phi (raw a) Te : ℝ) = p.last := congrArg Subtype.val hTe
    refine ⟨Te, hTe', fun u v hu hv he => inj_le hgen hs hL hB hTe' hu hv he,
      fun hne u hu => ?_⟩
    have hA := alive_close hp hgen hL hB hne hTe
    have hex : p.exit = raw a Te := by
      show p.chart pole = _
      rw [hp.2.2.2.2.1.1.2.2, ← run_Phi_raw hgen hL Te, hTe]
    obtain ⟨hτ, hτtop⟩ := closeTime_spec hp hgen hne
    have hE := early_of_before hp hgen hB hne
    rw [hex, raw_lt hgen hA.1] at hτ
    have hcl : ((closeTime a p).toNNReal : ℝ≥0∞) < a.life := by
      rw [ENNReal.coe_toNNReal hτtop]; exact hE
    have := hs.1 hcl hA.2 (OnePoint.coe_injective hτ)
    rw [← ENNReal.coe_toNNReal hτtop, ENNReal.coe_lt_coe, this]
    exact tm_strictMonoOn ⟨u.2.1, lt_trans hu hA.1⟩ ⟨Te.2.1, hA.1⟩ hu
  · obtain ⟨h1, h2, h3⟩ := end_fresh hp hgen hs hF
    exact ⟨_, h1, h2, fun _ => h3⟩

/-- **The record property at the closing time** for the pockets of the flow chain. -/
theorem recAt_of_good (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hG : Good a p) : RecAt a p := by
  rcases hG with hB | hF
  · exact recAt_of_early hp hgen hs (early_of_before hp hgen hB)
  · exact recAt_of_fresh hp hgen hs hF

end Life

/-! ### The chart off the side ray: points of the trace before the closing time -/

section Opp

variable {a : Stage} {p : Pocket}

open IGBlueprint.Lib.N4_3Rep in
/-- **Every real point off the side ray goes to the trace before the closing time**, uniformly
for `|x| ≤ R`, for a pocket closed before the end of the path. -/
theorem opp_time (hp : p.ofChord a.path) (hgen : a.generated) (hB : Good a p)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < closeTime a p ∧ ∀ x : ℝ, |x| ≤ R → x ∉ p.side.ray →
      p.chart (pt x) ≠ pole ∧ value (p.chart (pt x)) ∈ a.η '' Icc 0 t := by
  set q := raw a with hqdef
  have hL : 0 < Curve.clock q 1 := clock_pos_raw hp hgen
  have hrun : ∀ u : I, a.path.run (Phi q u) = q u := run_Phi_raw hgen hL
  have hfirst : p.first ∈ I := ⟨hp.1, by linarith [hp.2.1, hp.2.2.1]⟩
  have hlast : p.last ∈ I := ⟨by linarith [hp.1, hp.2.1], hp.2.2.1⟩
  obtain ⟨Te, hTe', hinj, hct⟩ := end_param hp hgen hs hB
  have hcs : InjOn a.path.run (Icc p.first p.last) := run_injOn hgen hL hinj hTe' hp.1 hp.2.2.1
  -- a time of the run before `last` is a parameter before `Te`
  have hbefore : ∀ v : ℝ, (hv : v ∈ I) → v < p.last → ∃ u : I, u < Te ∧ a.path.run v = q u := by
    intro v hv hvl
    obtain ⟨u, hu⟩ := Phi_surj q hL ⟨v, hv⟩
    refine ⟨u, lt_of_not_ge fun hle => ?_, ?_⟩
    · have h1 : (Phi q Te : ℝ) ≤ (Phi q u : ℝ) := Phi_mono q hle
      rw [hTe', hu] at h1
      exact absurd (show p.last ≤ v from h1) (not_le.2 hvl)
    · have := hrun u; rw [hu] at this; exact this
  have hmem : ∀ x : ℝ, x ∉ p.side.ray → ∃ u : I, u < Te ∧ p.chart (pt x) = q u := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : p.chart (pt ((0 : ℝ) : ℂ)) = a.path.run p.first := by
        rw [Complex.ofReal_zero]; exact hp.2.2.2.2.1.1.2.1
      rw [h0]
      exact hbefore _ hfirst hp.2.1
    · have hopp : x ∈ p.side.opp.ray := by
        show 0 < p.side.opp.sign * x
        rw [IGBlueprint.Lib.N4_5H.opp_sign]
        have h1 : ¬ 0 < p.side.sign * x := hx
        have h2 : p.side.sign * x ≠ 0 := mul_ne_zero
          (by rcases sign_cases p.side with h | h <;> rw [h] <;> norm_num) hx0
        have := lt_of_le_of_ne (not_lt.1 h1) h2
        linarith
      have hb : p.chart (realPt x) ∈ bank p.chart p.side.opp := ⟨realPt x, ⟨x, hopp, rfl⟩, rfl⟩
      rw [hp.2.2.2.2.2.2.2.1, Pocket.arc, openTrace_part' hcs hp.2.1] at hb
      obtain ⟨σ, hσ, he⟩ := hb
      have hv2 : p.first + (p.last - p.first) * σ < p.last := by
        have := mul_lt_mul_of_pos_left hσ.2 (sub_pos.2 hp.2.1); linarith
      have hv1 : p.first < p.first + (p.last - p.first) * σ := by
        have := mul_pos (sub_pos.2 hp.2.1) hσ.1; linarith
      obtain ⟨u, hu, hu'⟩ := hbefore _ ⟨by linarith [hp.1], by linarith [hp.2.2.1]⟩ hv2
      exact ⟨u, hu, by rw [show pt (x : ℂ) = realPt x from rfl, ← he, hu']⟩
  have hlt1 : ∀ u : I, u < Te → (u : ℝ) < 1 := fun u hu =>
    lt_of_lt_of_le (show (u : ℝ) < Te from hu) Te.2.2
  -- compactness
  set K : Set ℝ := {x | |x| ≤ R ∧ x ∉ p.side.ray}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_abs continuous_const).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_id)).isClosed_compl
    · exact (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hx.1
  have hcont : ContinuousOn (fun x : ℝ => p.chart (pt (x : ℂ))) K := by
    have hch : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
    refine hch.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
      fun x _ => IGBlueprint.Lib.N1_1.pt_mem_cl (by simp)
  have hCc : IsCompact ((fun x : ℝ => p.chart (pt (x : ℂ))) '' K) := hKc.image_of_continuousOn hcont
  set U : Set I := {u | u ≤ Te ∧ q u ∈ (fun x : ℝ => p.chart (pt (x : ℂ))) '' K}
  have hUc : IsCompact U :=
    ((isClosed_le continuous_id continuous_const).inter
      (hCc.isClosed.preimage q.continuous)).isCompact
  have h0K : (0 : ℝ) ∈ K := ⟨by simpa using hR, fun h => by simp [Side.ray] at h⟩
  obtain ⟨u0, hu0T, hu0⟩ := hmem 0 h0K.2
  have hUn : U.Nonempty := ⟨u0, hu0T.le, 0, h0K, hu0⟩
  obtain ⟨uR, huR, huRmax⟩ := hUc.exists_isGreatest hUn
  have huRTe : uR < Te := by
    obtain ⟨x, hxK, hx⟩ := huR.2
    obtain ⟨u, hu, hu'⟩ := hmem x hxK.2
    change p.chart (pt (x : ℂ)) = q uR at hx
    rw [hu'] at hx
    rw [← hinj _ _ hu.le huR.1 hx]; exact hu
  refine ⟨tm uR, ?_, fun x hxR hxr => ?_⟩
  · by_cases hne : p.exit = pole
    · simp only [closeTime, hne, ↓reduceIte]; exact ENNReal.coe_lt_top
    · exact hct hne uR huRTe
  · obtain ⟨u, hu, hu'⟩ := hmem x hxr
    have huU : u ∈ U := ⟨hu.le, x, ⟨hxR, hxr⟩, hu'⟩
    have hle : u ≤ uR := huRmax huU
    have h1 := hlt1 u hu
    rw [hu', raw_lt hgen h1]
    refine ⟨OnePoint.coe_ne_infty _, tm u, ⟨bot_le, ?_⟩, rfl⟩
    exact tm_strictMonoOn.monotoneOn ⟨u.2.1, h1⟩ ⟨uR.2.1, hlt1 uR huRTe⟩ hle

end Opp

/-! ### Condition (b') and the reduction of the flow data to the jump limits -/

section Assemble

variable {a : Stage} {p : Pocket}

/-- **Condition (b') of the flow data.** -/
theorem chart_cond (hp : p.ofChord a.path) (hgen : a.generated) (hB : Good a p)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) :
    ∃ r : ℝ≥0 → ℝ, Tendsto r (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime a p))
        atTop ∧
      ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime a p), 0 < s ∧
        ∀ x : ℝ, |x| < r s → p.chart (pt x) ≠ pole ∧
          ((value (p.chart (pt x))).im ≤ 0 ∨ value (p.chart (pt x)) ∈ a.η '' Icc 0 s) := by
  refine exists_r (fun R s => 0 < s ∧ ∀ x : ℝ, |x| < R → p.chart (pt x) ≠ pole ∧
    ((value (p.chart (pt x))).im ≤ 0 ∨ value (p.chart (pt x)) ∈ a.η '' Icc 0 s)) fun n => ?_
  obtain ⟨t, ht, hopp⟩ := opp_time hp hgen hB hs (Nat.cast_nonneg (α := ℝ) n)
  obtain ⟨b, htb, hbσ⟩ := exists_between ht
  have hb : b ≠ ⊤ := ne_top_of_lt hbσ
  have htb' : t < b.toNNReal := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hb]; exact htb
  refine ⟨b.toNNReal, by rw [ENNReal.coe_toNNReal hb]; exact hbσ, fun s hbs =>
    ⟨lt_of_le_of_lt bot_le (htb'.trans_le hbs), fun x hx => ?_⟩⟩
  by_cases hxr : x ∈ p.side.ray
  · obtain ⟨h1, -⟩ := base_pt hp hxr
    rw [show pt (x : ℂ) = realPt x from rfl, h1]
    exact ⟨OnePoint.coe_ne_infty _, Or.inl (show ((hR p x : ℝ) : ℂ).im ≤ 0 by simp)⟩
  · obtain ⟨hne, hm⟩ := hopp x hx.le hxr
    refine ⟨hne, Or.inr ?_⟩
    obtain ⟨τ, hτ, he⟩ := hm
    exact ⟨τ, ⟨hτ.1, hτ.2.trans (htb'.le.trans hbs)⟩, he⟩

open IGBlueprint.Lib.N4_5W in
/-- **The flow data at the closing time, jump limits only**: the remaining condition (d). -/
def FlowData6 (k : ℝ) (w : Word) (a : Stage) (p : Pocket) : Prop :=
  ∃ e : Unit ⊕ (Fin w.left.length ⊕ Fin w.right.length) → EReal,
    (∀ j, Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s j + muF a p s : ℝ) :
      EReal)) (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime a p)) (𝓝 (e j))) ∧
    IGBlueprint.Lib.N4_5Y.jset e ⊆ p.changes w ∧
    ∀ x ∉ p.changes w,
      IGBlueprint.Lib.N4_5Y.jstepSum (fconst k w) (fweights k w) e x = p.pocketHeights w k x

theorem flowData5_of_6 (k : ℝ) (w : Word) (hp : p.ofChord a.path) (hgen : a.generated)
    (hB : Good a p) (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (h : FlowData6 k w a p) :
    FlowData5 k w a p := by
  obtain ⟨r, hr, hBL⟩ := chart_cond hp hgen hB hs
  exact ⟨r, hr, hBL, h⟩

/-- **The frozen value from the jump limits (d) at every eligible pocket.** -/
theorem frozenValue_of_flow6 (k : ℝ) (w : Word)
    (h : ∀ a : Stage, a.generated → a.toDrive.frozen w → IGBlueprint.Lib.N2_8.SimpleStage a →
      a.W 0 = 0 → a.toDrive.transports w → a.life = ⊤ → ∀ p : Pocket, p.eligible w a.path →
        FlowData6 k w a p) :
    IGBlueprint.Lib.N4_5W.FrozenValue k w :=
  frozenValue_of_flow5 k w fun a ha hf hs hW0 htr hl p hp =>
    flowData5_of_6 k w hp.1 ha (Or.inl (Or.inl hl)) hs (h a ha hf hs hW0 htr hl p hp)

end Assemble

/-! ### The start of the driver under the stage law -/

/-- **The driver starts at `0` almost surely under the stage law** (the first premise of item 2). -/
theorem ae_W0 {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw k w, a.W 0 = 0 := by
  have hμ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, -⟩, -, hmap⟩ := hμ
  rw [← hmap, ae_map_iff hXm.aemeasurable
    (measurableSet_eq_fun (IGBlueprint.Lib.N1_1.measurable_stage_W 0) measurable_const)]
  filter_upwards [hE.2.2.2.2.2] with ω hp
  exact hp.1

end IGBlueprint.Lib.N4_5ZF
