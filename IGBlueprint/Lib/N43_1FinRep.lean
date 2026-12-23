import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 43.1: a short curve represented by an initial part of a code

`RepW O c e`: after a first piece inside `O` the curve `c` runs along `e`, and `e` stays in `O` before.
`RepF`: in addition `c` is simple, and `e` is simple on the common piece and does not meet it before.
Both may be read on any raw curves (`RepW.of_raw`, `RepW.to_raw`, `RepF.of_raw`), so they are kept by
injective charts, by longer codes and by composition (`RepF.trans`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.StrongMarkov

local notation "I" => unitInterval

/-- A raw curve as a function on the line. -/
def ex (p : RawCurve) (x : ℝ) : Sph := p (projIcc 0 1 zero_le_one x)

theorem continuous_ex (p : RawCurve) : Continuous (ex p) := p.continuous.comp continuous_projIcc

theorem ex_coe (p : RawCurve) (u : I) : ex p u = p u := by unfold ex; rw [projIcc_val]

theorem run_ex (c : Curve) (x : ℝ) : c.run x = ex c.rep x := N17_2Window.run_eq c x

/-- The base conditions. -/
structure Wit (O : Set Sph) (p q : RawCurve) (s t t' : ℝ) : Prop where
  hs : s ∈ I
  ht : t ∈ I
  ht' : t' ∈ I
  le : t ≤ t'
  inO : ex p '' Icc 0 s ⊆ O
  ne0 : ex p s ≠ ex p 0
  ne1 : ex p s ≠ ex p 1
  inO' : ex q '' Icc 0 t ⊆ O
  ne0' : ex q t ≠ ex q 0
  eq : Curve.ofRaw (partOf p s 1) = Curve.ofRaw (partOf q t t')

/-- The common piece is new for `q`. -/
def New (q : RawCurve) (t t' : ℝ) : Prop :=
  InjOn (ex q) (Icc t t') ∧ Disjoint (ex q '' Ico 0 t) (ex q '' Icc t t')

def RawW (O : Set Sph) (p q : RawCurve) : Prop := ∃ s t t', Wit O p q s t t'

def RawF (O : Set Sph) (p q : RawCurve) : Prop :=
  InjOn (ex p) I ∧ ∃ s t t', Wit O p q s t t' ∧ New q t t'

def RepW (O : Set Sph) (c e : Curve) : Prop := RawW O c.rep e.rep
def RepF (O : Set Sph) (c e : Curve) : Prop := RawF O c.rep e.rep

theorem RepF.toW {O : Set Sph} {c e : Curve} (h : RepF O c e) : RepW O c e := by
  obtain ⟨-, s, t, t', h, -⟩ := h; exact ⟨s, t, t', h⟩

/-! ### Clocks -/

theorem const_of_clock {p : RawCurve} (h : ¬ 0 < Curve.clock p 1) (u : I) : p u = p 0 := by
  have h1 : Curve.clock p 1 = 0 := le_antisymm (not_lt.1 h) (clock_nonneg p 1)
  refine (eq_of_clock_eq p u.2.1 ?_).symm
  rw [clock_zero]
  exact le_antisymm (clock_nonneg p u) (h1 ▸ clock_mono p u.2.2)

theorem clock_pos_of_ne {p : RawCurve} {x y : ℝ} (h : ex p x ≠ ex p y) : 0 < Curve.clock p 1 := by
  by_contra h1
  exact h ((const_of_clock h1 _).trans (const_of_clock h1 _).symm)

theorem ex_rep {p : RawCurve} (hL : 0 < Curve.clock p 1) (x : ℝ) :
    ex (Curve.ofRaw p).rep (phr p x) = ex p x := by
  rw [← run_ex]; exact run_phr hL x

theorem ex_rep0 {p : RawCurve} (hL : 0 < Curve.clock p 1) :
    ex (Curve.ofRaw p).rep 0 = ex p 0 := by have := ex_rep hL 0; rwa [phr_zero hL] at this

theorem ex_rep1 {p : RawCurve} (hL : 0 < Curve.clock p 1) :
    ex (Curve.ofRaw p).rep 1 = ex p 1 := by have := ex_rep hL 1; rwa [phr_one hL] at this

theorem clock_pos_of_rep {p : RawCurve} {x y : ℝ}
    (h : ex (Curve.ofRaw p).rep x ≠ ex (Curve.ofRaw p).rep y) : 0 < Curve.clock p 1 := by
  by_contra h1
  have h2 : ∀ u, (Curve.ofRaw p).rep u ∈ ({p 0} : Set Sph) :=
    N17_2Chart.mem_of_approx isClosed_singleton fun ε hε => ⟨p, fun u => const_of_clock h1 u, by
      rw [← CurveBorel.fd_ofRaw, ofRaw_rep]
      exact (dist_self (Curve.ofRaw p)).trans_lt hε⟩
  exact h ((h2 _).trans (h2 _).symm)

theorem exists_phr {p : RawCurve} (_hL : 0 < Curve.clock p 1) {a b y : ℝ} (hab : a ≤ b)
    (hy : y ∈ Icc (phr p a) (phr p b)) : ∃ x ∈ Icc a b, phr p x = y :=
  intermediate_value_Icc hab (continuous_phr p).continuousOn hy

theorem ofRaw_part {p : RawCurve} (hL : 0 < Curve.clock p 1) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) : Curve.ofRaw (partOf (Curve.ofRaw p).rep (phr p a) (phr p b)) =
      Curve.ofRaw (partOf p a b) := by
  rw [← part_eq_partOf, part_ofRaw hL ha hb hab]
  exact N17_2Chart.ofFun_eq fun _ => rfl

theorem image_phr {p : RawCurve} (hL : 0 < Curve.clock p 1) {a b : ℝ} (hab : a ≤ b) :
    ex (Curve.ofRaw p).rep '' Icc (phr p a) (phr p b) = ex p '' Icc a b := by
  ext z; constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_phr hL hab hy
    exact ⟨x, hx, (ex_rep hL x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨phr p x, ⟨monotone_phr p hx.1, monotone_phr p hx.2⟩, ex_rep hL x⟩

/-- The ends of the common piece. -/
theorem Wit.ends {O : Set Sph} {p q : RawCurve} {s t t' : ℝ} (h : Wit O p q s t t') :
    ex p s = ex q t ∧ ex p 1 = ex q t' := by
  have h1 := congrArg Curve.start h.eq
  have h2 := congrArg Curve.finish h.eq
  rw [start_ofRaw, start_ofRaw] at h1
  rw [finish_ofRaw, finish_ofRaw] at h2
  have e0 : ∀ (f : RawCurve) (a b : ℝ), partOf f a b 0 = ex f a := fun f a b => by
    show f (projIcc 0 1 _ (a + (b - a) * ((0 : I) : ℝ))) = _
    rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, add_zero]; rfl
  have e1 : ∀ (f : RawCurve) (a b : ℝ), partOf f a b 1 = ex f b := fun f a b => by
    show f (projIcc 0 1 _ (a + (b - a) * ((1 : I) : ℝ))) = _
    rw [show ((1 : I) : ℝ) = 1 from rfl, mul_one, add_sub_cancel]; rfl
  rw [e0, e0] at h1
  rw [e1, e1] at h2
  exact ⟨h1, h2⟩

theorem Wit.lt {O : Set Sph} {p q : RawCurve} {s t t' : ℝ} (h : Wit O p q s t t') : t < t' :=
  lt_of_le_of_ne h.le fun e => h.ne1 (h.ends.1.trans ((congrArg (ex q) e).trans h.ends.2.symm))

theorem Wit.to_rep {O : Set Sph} {p q : RawCurve} {s t t' : ℝ} (h : Wit O p q s t t') :
    Wit O (Curve.ofRaw p).rep (Curve.ofRaw q).rep (phr p s) (phr q t) (phr q t') := by
  have hp := clock_pos_of_ne h.ne0
  have hq := clock_pos_of_ne h.ne0'
  refine ⟨phr_mem _ _, phr_mem _ _, phr_mem _ _, monotone_phr q h.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← phr_zero hp, image_phr hp h.hs.1]; exact h.inO
  · rw [ex_rep hp, ex_rep0 hp]; exact h.ne0
  · rw [ex_rep hp, ex_rep1 hp]; exact h.ne1
  · rw [← phr_zero hq, image_phr hq h.ht.1]; exact h.inO'
  · rw [ex_rep hq, ex_rep0 hq]; exact h.ne0'
  · rw [ofRaw_part hq h.ht h.ht' h.le, ← h.eq, ← ofRaw_part hp h.hs ⟨zero_le_one, le_rfl⟩ h.hs.2,
      phr_one hp]

theorem New.to_rep {q : RawCurve} (hq : 0 < Curve.clock q 1) {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t')
    (h : New q t t') : New (Curve.ofRaw q).rep (phr q t) (phr q t') := by
  constructor
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := exists_phr hq htt hx
    obtain ⟨b, hb, rfl⟩ := exists_phr hq htt hy
    rw [ex_rep hq, ex_rep hq] at hxy
    rw [h.1 ha hb hxy]
  · rw [image_phr hq htt]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ h2
    obtain ⟨a, ha, rfl⟩ := exists_phr hq ht (by rw [phr_zero hq]; exact ⟨hx.1, hx.2.le⟩)
    rw [ex_rep hq] at h2
    refine disjoint_left.1 h.2 ⟨a, ⟨ha.1, lt_of_le_of_ne ha.2 ?_⟩, rfl⟩ h2
    rintro rfl; exact lt_irrefl _ hx.2

theorem RepW.of_raw {O : Set Sph} {p q : RawCurve} (h : RawW O p q) :
    RepW O (Curve.ofRaw p) (Curve.ofRaw q) := by
  obtain ⟨s, t, t', h⟩ := h; exact ⟨_, _, _, h.to_rep⟩

theorem inj_rep {p : RawCurve} (hp : 0 < Curve.clock p 1) (h : InjOn (ex p) I) :
    InjOn (ex (Curve.ofRaw p).rep) I := by
  have h1 := (New.to_rep hp le_rfl zero_le_one (t' := 1) ⟨h, by simp⟩).1
  rw [phr_zero hp, phr_one hp] at h1
  exact h1

theorem RepF.of_raw {O : Set Sph} {p q : RawCurve} (h : RawF O p q) :
    RepF O (Curve.ofRaw p) (Curve.ofRaw q) := by
  obtain ⟨hi, s, t, t', h, hN⟩ := h
  exact ⟨inj_rep (clock_pos_of_ne h.ne0) hi, _, _, _, h.to_rep,
    hN.to_rep (clock_pos_of_ne h.ne0') h.ht.1 h.le⟩

/-- The relation may be read on every representative. -/
theorem RepW.to_raw {O : Set Sph} {p q : RawCurve} (h : RepW O (Curve.ofRaw p) (Curve.ofRaw q)) :
    RawW O p q := by
  obtain ⟨s, t, t', h⟩ := h
  have hp := clock_pos_of_rep h.ne0
  have hq := clock_pos_of_rep h.ne0'
  have surj : ∀ {f : RawCurve}, 0 < Curve.clock f 1 → ∀ {y : ℝ}, y ∈ I → ∃ x ∈ I, phr f x = y :=
    fun hf y hy => exists_phr hf zero_le_one (by rw [phr_zero hf, phr_one hf]; exact hy)
  obtain ⟨s₀, hs₀, rfl⟩ := surj hp h.hs
  obtain ⟨t₀, ht₀, rfl⟩ := surj hq h.ht
  obtain ⟨t₁, ht₁, rfl⟩ := surj hq h.ht'
  have hle : t₀ ≤ t₁ := by
    by_contra hlt
    exact absurd (monotone_phr q (not_le.1 hlt).le) (not_le.2 h.lt)
  refine ⟨s₀, t₀, t₁, hs₀, ht₀, ht₁, hle, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← image_phr hp hs₀.1, phr_zero hp]; exact h.inO
  · have := h.ne0
    rwa [ex_rep hp, ex_rep0 hp] at this
  · have := h.ne1
    rwa [ex_rep hp, ex_rep1 hp] at this
  · rw [← image_phr hq ht₀.1, phr_zero hq]; exact h.inO'
  · have := h.ne0'
    rwa [ex_rep hq, ex_rep0 hq] at this
  · have h2 := h.eq
    nth_rewrite 1 [← phr_one hp] at h2
    rwa [ofRaw_part hp hs₀ ⟨zero_le_one, le_rfl⟩ hs₀.2, ofRaw_part hq ht₀ ht₁ hle] at h2

/-! ### Charts -/

theorem ex_comp (g : SphereMap) (p : RawCurve) {K : Set Sph} (hg : ContinuousOn g K)
    (hp : ∀ u, p u ∈ K) (x : ℝ) : ex (N17_2Chart.comp g p hg hp) x = g (ex p x) := rfl

variable {O O' K : Set Sph} {c e : Curve} {g : SphereMap}

theorem Wit.comp {p q : RawCurve} {s t t' : ℝ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hi : InjOn g K) (hO : MapsTo g (O ∩ K) O') (hp : ∀ u, p u ∈ K) (hq : ∀ u, q u ∈ K)
    (h : Wit O p q s t t') :
    Wit O' (N17_2Chart.comp g p hg hp) (N17_2Chart.comp g q hg hq) s t t' := by
  refine ⟨h.hs, h.ht, h.ht', h.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hO ⟨h.inO ⟨x, hx, rfl⟩, hp _⟩
  · exact fun h1 => h.ne0 (hi (hp _) (hp _) h1)
  · exact fun h1 => h.ne1 (hi (hp _) (hp _) h1)
  · rintro _ ⟨x, hx, rfl⟩; exact hO ⟨h.inO' ⟨x, hx, rfl⟩, hq _⟩
  · exact fun h1 => h.ne0' (hi (hq _) (hq _) h1)
  · have h1 := congrArg (fun c : Curve => c.map g) h.eq
    rw [N17_2Chart.map_ofRaw (p := partOf p s 1) hK (fun u => hp _) hg,
      N17_2Chart.map_ofRaw (p := partOf q t t') hK (fun u => hq _) hg] at h1
    exact h1

theorem RepW.map (hK : IsCompact K) (hg : ContinuousOn g K) (hi : InjOn g K)
    (hO : MapsTo g (O ∩ K) O') (hc : c.trace ⊆ K) (he : e.trace ⊆ K) (h : RepW O c e) :
    RepW O' (c.map g) (e.map g) := by
  rw [N17_2Chart.map_eq hK hc hg, N17_2Chart.map_eq hK he hg]
  obtain ⟨s, t, t', h⟩ := h
  exact RepW.of_raw ⟨s, t, t', h.comp hK hg hi hO _ _⟩

theorem RepF.map (hK : IsCompact K) (hg : ContinuousOn g K) (hi : InjOn g K)
    (hO : MapsTo g (O ∩ K) O') (hc : c.trace ⊆ K) (he : e.trace ⊆ K) (h : RepF O c e) :
    RepF O' (c.map g) (e.map g) := by
  rw [N17_2Chart.map_eq hK hc hg, N17_2Chart.map_eq hK he hg]
  have hcK : ∀ u, c.rep u ∈ K := fun u => hc (N17_2Chart.rep_mem_trace c u)
  have heK : ∀ u, e.rep u ∈ K := fun u => he (N17_2Chart.rep_mem_trace e u)
  obtain ⟨hp, s, t, t', h, hN⟩ := h
  refine RepF.of_raw ⟨fun x hx y hy hxy => hp hx hy (hi (hcK _) (hcK _) hxy), s, t, t',
    h.comp hK hg hi hO _ _, fun x hx y hy hxy => hN.1 hx hy (hi (heK _) (heK _) hxy), ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact disjoint_left.1 hN.2 ⟨x, hx, rfl⟩ ⟨y, hy, hi (heK _) (heK _) hxy⟩

/-! ### Longer codes -/

theorem partOf_partOf (f : RawCurve) {a b x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) :
    partOf (partOf f a b) x y = partOf f (a + (b - a) * x) (a + (b - a) * y) := by
  ext u
  show f (projIcc 0 1 _ (a + (b - a) * (projIcc 0 1 zero_le_one (x + (y - x) * u) : ℝ))) =
    f (projIcc 0 1 _ (a + (b - a) * x + ((a + (b - a) * y) - (a + (b - a) * x)) * u))
  have h1 : x + (y - x) * u ∈ I := by
    have h0 := u.2.1
    have h2 := u.2.2
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  rw [projIcc_of_mem zero_le_one h1]
  congr 2
  show a + (b - a) * (x + (y - x) * u) = _
  ring

theorem ex_partOf (f : RawCurve) {a b x : ℝ} (hx : x ∈ I) :
    ex (partOf f a b) x = ex f (a + (b - a) * x) := by
  show f (projIcc 0 1 _ (a + (b - a) * (projIcc 0 1 zero_le_one x : ℝ))) = _
  rw [projIcc_of_mem zero_le_one hx]; rfl

theorem RepW.prefix_right {e₂ : Curve} (h : RepW O c e) (hp : e.Prefix e₂) : RepW O c e₂ := by
  obtain ⟨τ, hτ, rfl⟩ := hp
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : RepW O (Curve.ofRaw c.rep) (Curve.ofRaw (partOf e₂.rep 0 τ)) := by
    rw [ofRaw_rep, ← part_eq_partOf]; exact h
  obtain ⟨s, t, t', h⟩ := h1.to_raw
  refine ⟨s, τ * t, τ * t', h.hs, unitInterval.mul_mem hτ h.ht, unitInterval.mul_mem hτ h.ht',
    mul_le_mul_of_nonneg_left h.le hτ.1, h.inO, h.ne0, h.ne1, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hτ.1.eq_or_lt with h2 | h2
    · rw [← h2, zero_mul] at hx
      have : x = 0 := le_antisymm hx.2 hx.1
      have h3 := h.inO' ⟨0, ⟨le_rfl, h.ht.1⟩, rfl⟩
      rw [ex_partOf _ h0] at h3
      rw [this]; simpa using h3
    · have hxτ : x / τ ∈ Icc 0 t := ⟨div_nonneg hx.1 h2.le, (div_le_iff₀ h2).2 (by linarith [hx.2])⟩
      have h3 := h.inO' ⟨_, hxτ, rfl⟩
      rw [ex_partOf _ ⟨hxτ.1, hxτ.2.trans h.ht.2⟩] at h3
      have : 0 + (τ - 0) * (x / τ) = x := by field_simp; ring
      rwa [this] at h3
  · have h2 := h.ne0'
    rw [ex_partOf _ h.ht, ex_partOf _ h0] at h2
    simpa using h2
  · have h2 := h.eq
    rw [partOf_partOf _ h.ht h.ht'] at h2
    simpa using h2

/-! ### Composition -/

/-- **Composition**: from a code with a new common piece to a code of that piece. -/
theorem RepF.trans (h : RepF O c e) : ∃ t t' : ℝ, 0 < t ∧ t < t' ∧ t' ≤ 1 ∧ e.run t ∈ O ∧
    New e.rep t t' ∧ (e.part t t').trace ⊆ c.trace ∧
      ∀ e₂, RepW O (e.part t t') e₂ → RepW O c e₂ := by
  obtain ⟨hi, s, t, t', h, hN⟩ := h
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have ht0 : 0 < t := lt_of_le_of_ne h.ht.1 fun h2 => h.ne0' (by rw [← h2])
  have hs1 : s < 1 := lt_of_le_of_ne h.hs.2 fun h2 => h.ne1 (by rw [h2])
  have hs0 : 0 < s := lt_of_le_of_ne h.hs.1 fun h2 => h.ne0 (by rw [← h2])
  have hpart : e.part t t' = Curve.ofRaw (partOf c.rep s 1) := by rw [part_eq_partOf, h.eq]
  have hmem : ∀ {x : ℝ}, x ∈ I → s + (1 - s) * x ∈ I := fun {x} hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  refine ⟨t, t', ht0, h.lt, h.ht'.2, ?_, hN, ?_, fun e₂ h2 => ?_⟩
  · rw [run_ex]; exact h.inO' ⟨t, ⟨ht0.le, le_rfl⟩, rfl⟩
  · rw [hpart]
    have hK : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
    rintro _ ⟨x, hx, rfl⟩
    rw [run_ex]
    refine N17_2Chart.mem_of_approx hK (fun ε hε => ⟨partOf c.rep s 1, fun u => ?_, ?_⟩) _
    · exact N17_2Chart.rep_mem_trace c _
    · rw [← CurveBorel.fd_ofRaw, ofRaw_rep]
      exact (dist_self (Curve.ofRaw (partOf c.rep s 1))).trans_lt hε
  · rw [hpart, ← ofRaw_rep e₂] at h2
    obtain ⟨s₁, t₁, t₁', h3⟩ := h2.to_raw
    have hs₁0 : 0 < s₁ := lt_of_le_of_ne h3.hs.1 fun h4 => h3.ne0 (by rw [← h4])
    refine ⟨s + (1 - s) * s₁, t₁, t₁', hmem h3.hs, h3.ht, h3.ht', h3.le, ?_, ?_, ?_, h3.inO', h3.ne0', ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_total x s with h4 | h4
      · exact h.inO ⟨x, ⟨hx.1, h4⟩, rfl⟩
      · have h5 : 0 < 1 - s := by linarith
        have hx' : (x - s) / (1 - s) ∈ Icc 0 s₁ :=
          ⟨div_nonneg (by linarith) h5.le, (div_le_iff₀ h5).2 (by linarith [hx.2])⟩
        have h6 := h3.inO ⟨_, hx', rfl⟩
        rw [ex_partOf _ ⟨hx'.1, hx'.2.trans h3.hs.2⟩] at h6
        have : s + (1 - s) * ((x - s) / (1 - s)) = x := by field_simp; ring
        rwa [this] at h6
    · intro h4
      have h5 := hi (hmem h3.hs) h0I h4
      nlinarith
    · have h4 := h3.ne1
      rw [ex_partOf _ h3.hs, ex_partOf _ h1I] at h4
      simpa using h4
    · have h4 := h3.eq
      rw [partOf_partOf _ h3.hs h1I] at h4
      simpa using h4

theorem RepW.mono (hO : O ⊆ O') (h : RepW O c e) : RepW O' c e := by
  obtain ⟨s, t, t', h⟩ := h
  exact ⟨s, t, t', h.hs, h.ht, h.ht', h.le, h.inO.trans hO, h.ne0, h.ne1, h.inO'.trans hO, h.ne0', h.eq⟩

end IGBlueprint.Lib.N43_1Fin
