import IGBlueprint.Lib.N76_4GeomBorel
import IGBlueprint.Lib.N76_4Code
import IGBlueprint.Lib.N76_4Select
import IGBlueprint.Lib.N76_1ScalarReadings
import IGBlueprint.Lib.N76_1Readings

/-!
# The analytic relation of length welding

`Gset T S`: an analytic set of triples (length, code of the configuration, curve), for a Borel set
of curves `S`.

* `analytic_Gset`: it is analytic;
* `weld_of_mem`: on bead sequences with distinct times, finite totals and positive side lengths,
  a member gives `diagonalWeld` and `A ∈ S`;
* `mem_of_weld`: on such sequences every solution of `diagonalWeld` with `A ∈ S` is a member.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4Weld

open IGBlueprint.Lib.N76_4Geom IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N76_4Code
  IGBlueprint.Lib.N76_4Select

attribute [local instance] sphMetric sph_secondCountable IGBlueprint.Lib.N76_4Geom.countable_side

lemma borel_sph : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] borel_sph

/-! ### The code -/

/-- Total mass and distribution function at the rationals. -/
abbrev SC := ℝ≥0∞ × (ℚ → ℝ≥0∞)

/-- Time and the codes of the two side lengths of a bead. -/
abbrev Z := ℝ × (SC × SC)

def len (γ : ℝ) (g : Fld quantumStrip) (s : Side) : Measure ℝ :=
  stripLengthLimit γ (stripShore g s)

def scode (ν : Measure ℝ) : SC := (ν univ, fun q => ν (Iic (q:ℝ)))

def phi (γ : ℝ) (p : ℝ × Fld quantumStrip) : Z :=
  (p.1, scode (len γ p.2 .left), scode (len γ p.2 .right))

lemma measurable_phi (γ : ℝ) : Measurable (phi γ) := by
  have h : ∀ s, Measurable fun p : ℝ × Fld quantumStrip => scode (len γ p.2 s) := by
    intro s
    have hl : Measurable fun p : ℝ × Fld quantumStrip => len γ p.2 s :=
      ((IGBlueprint.Lib.N76_1Readings.measurable_stripLengthLimit γ).comp
        (IGBlueprint.Lib.N76_1Readings.measurable_stripShore s)).comp measurable_snd
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hl).prodMk
      (measurable_pi_iff.2 fun q => (Measure.measurable_coe measurableSet_Iic).comp hl)
  exact measurable_fst.prodMk ((h .left).prodMk (h .right))

def Wset (k : ℕ) : Set Z := {z | ((k:ℝ≥0∞)+1)⁻¹ < z.2.1.1}

lemma measurableSet_W (k : ℕ) : MeasurableSet (Wset k) :=
  measurableSet_lt measurable_const (measurable_fst.comp (measurable_fst.comp measurable_snd))

def k0 : Measure Z → Code := (exists_code Wset measurableSet_W).choose

lemma measurable_k0 : Measurable k0 := (exists_code Wset measurableSet_W).choose_spec.1

/-- The code of a configuration. -/
def kappa (γ : ℝ) (μ : Measure (ℝ × Fld quantumStrip)) : Code := k0 (μ.map (phi γ))

lemma measurable_kappa (γ : ℝ) : Measurable (kappa γ) :=
  measurable_k0.comp (Measure.measurable_map _ (measurable_phi γ))

/-! ### The conditions -/

variable (T ℓ : ℝ)

def act (z : ℕ → Z) (n : ℕ) : Prop := (z n).1 ∈ Ioo 0 T

def tot (z : ℕ → Z) (J : Set ℝ) (s : Side) : ℝ≥0∞ :=
  ∑' n, if (z n).1 ∈ J then (sel (z n).2 s).1 else 0

/-- The mass of `(-∞, r]` under the image of a measure by a bank. -/
def mass (s : Side) (c : SC) (u : C(ℝ, ℝ)) (r : ℝ) : ℝ≥0∞ :=
  if s = .left then c.1 - ⨆ q : ℚ, if r < u (-(q:ℝ)) then c.2 q else 0
  else ⨅ q : ℚ, if r < u q then c.2 q else c.1

def mu (z : ℕ → Z) (w : ℕ → Wit) (s : Side) (r : ℝ) : ℝ≥0∞ :=
  ∑' n, if act T z n then mass s (sel (z n).2 s) (bk (w n) s) r else 0

def times (z : ℕ → Z) (n : ℕ) (i : Bool) : Set ℝ := if i then Ioc 0 (z n).1 else Ioo 0 (z n).1

def gen (z : ℕ → Z) (n : ℕ) (i : Bool) : ℝ × ℝ :=
  ((tot z (times z n i) .left).toReal, (tot z (times z n i) .right).toReal)

abbrev Ix := (ℕ × Bool × Bool) ⊕ ℚ

def clamp (q : ℚ) : ℝ := max 0 (min (q:ℝ) ℓ)

def Q (z : ℕ → Z) : Ix → ℝ × ℝ
  | .inl (n, i, sw) => if act T z n then (if sw then (gen z n i).swap else gen z n i) else (0, 0)
  | .inr q => (clamp ℓ q, clamp ℓ q)

def Approx (V : Ix → ℝ × ℝ) (N k : ℕ) (p : Fin (N+1) → Ix) : Prop :=
  ∀ j : Fin N, dist (V (p j.castSucc)).2 (V (p j.succ)).1 ≤ 1/((k:ℝ)+1)

def ends (V : Ix → ℝ × ℝ) (N : ℕ) (p : Fin (N+1) → Ix) : ℝ × ℝ :=
  ((V (p 0)).1, (V (p (Fin.last N))).2)

def disk' (w : Wit) : Set Sph := proj false '' dom w

structure Good (r : RC) (z : ℕ → Z) (w : ℕ → Wit) (c : C(unitInterval, ℝ)) : Prop where
  start : r 0 = pt 0
  finish : r 1 = pole
  proper : ∀ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 → r t ≠ pt 0 ∧ r t ≠ pole
  geom : ∀ n, act T z n → Geom' false r (w n)
  dist_times : ∀ n k, act T z n → act T z k → (z n).1 = (z k).1 → n = k
  pos : ∀ n, act T z n → (z n).2.1.1 ≠ 0
  apart : ∀ n k, act T z n → act T z k → n ≠ k → proj false (chart (w n) Complex.I) ∉ disk' (w k)
  cover : ∀ j, (∀ t, r t ≠ pt (TopologicalSpace.denseSeq ℂ j)) →
    ∃ n, act T z n ∧ pt (TopologicalSpace.denseSeq ℂ j) ∈ disk' (w n)
  ord : ∀ n k, act T z n → act T z k → (z n).1 < (z k).1 → ∀ s, hi (w n) s ≤ lo (w k) s
  total : ∀ s, tot z (Ioo 0 T) s = ENNReal.ofReal ℓ
  same : ∀ q : ℚ, mu T z w .left q = mu T z w .right q
  clock : ∀ (q : ℚ) (h : (q:ℝ) ∈ unitInterval), c ⟨q, h⟩ = (mu T z w .left q).toReal
  zero : c 0 = 0
  one : c 1 = ℓ
  mono : Monotone c
  smono : ∀ (q q' : ℚ) (h : (q:ℝ) ∈ unitInterval) (h' : (q':ℝ) ∈ unitInterval), q < q' →
    c ⟨q, h⟩ < c ⟨q', h'⟩
  gens : ∀ n, act T z n → ∀ i, ∃ t u : unitInterval,
    c t = (gen z n i).1 ∧ c u = (gen z n i).2 ∧ r t = r u
  chain : ∀ m : ℕ, ∃ N : ℕ, ∀ k : ℕ, ∀ t u : unitInterval, r t = r u →
    1/((m:ℝ)+1) ≤ |c t - c u| →
    (c t, c u) ∈ closure (ends (Q T ℓ z) N '' {p | Approx (Q T ℓ z) N k p})
  med : ∃ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 ∧ r t = pt 1 ∧ c t = ℓ/2

/-! ### The conditions are Borel -/

abbrev Par := (ℝ × RC) × ((ℕ → Z) × (ℕ → Wit) × C(unitInterval, ℝ))

instance : MeasurableSpace C(unitInterval, ℝ) := borel _
instance : BorelSpace C(unitInterval, ℝ) := ⟨rfl⟩

lemma m_l : Measurable fun x : Par => x.1.1 := measurable_fst.comp measurable_fst
lemma m_r : Measurable fun x : Par => x.1.2 := measurable_snd.comp measurable_fst
lemma m_z : Measurable fun x : Par => x.2.1 := measurable_fst.comp measurable_snd
lemma m_zn (n : ℕ) : Measurable fun x : Par => x.2.1 n := (measurable_pi_apply n).comp m_z
lemma m_w (n : ℕ) : Measurable fun x : Par => x.2.2.1 n :=
  (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
lemma m_c : Measurable fun x : Par => x.2.2.2 :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)
lemma m_rt (t : unitInterval) : Measurable fun x : Par => x.1.2 t :=
  (ContinuousEvalConst.continuous_eval_const t).measurable.comp m_r
lemma m_ct (t : unitInterval) : Measurable fun x : Par => x.2.2.2 t :=
  (ContinuousEvalConst.continuous_eval_const t).measurable.comp m_c

lemma m_act (n : ℕ) : MeasurableSet {x : Par | act T x.2.1 n} :=
  (measurable_fst.comp (m_zn n)) measurableSet_Ioo

lemma m_sc (n : ℕ) (s : Side) : Measurable fun x : Par => sel (x.2.1 n).2 s := by
  cases s
  · exact measurable_fst.comp (measurable_snd.comp (m_zn n))
  · exact measurable_snd.comp (measurable_snd.comp (m_zn n))

lemma m_tot {J : Par → Set ℝ} (hJ : ∀ n, MeasurableSet {x : Par | (x.2.1 n).1 ∈ J x}) (s : Side) :
    Measurable fun x : Par => tot x.2.1 (J x) s :=
  Measurable.ennreal_tsum fun n =>
    Measurable.ite (hJ n) (measurable_fst.comp (m_sc n s)) measurable_const

lemma m_mass (s : Side) (n : ℕ) (q : ℝ) :
    Measurable fun x : Par => mass s (sel (x.2.1 n).2 s) (bk (x.2.2.1 n) s) q := by
  have hb : ∀ y : ℝ, Measurable fun x : Par => bk (x.2.2.1 n) s y := fun y =>
    ((continuous_bkx s).comp (continuous_id.prodMk continuous_const)).measurable.comp (m_w n)
  have h1 : Measurable fun x : Par => (sel (x.2.1 n).2 s).1 := measurable_fst.comp (m_sc n s)
  have h2 : ∀ p : ℚ, Measurable fun x : Par => (sel (x.2.1 n).2 s).2 p := fun p =>
    (measurable_pi_apply p).comp (measurable_snd.comp (m_sc n s))
  unfold mass
  split_ifs
  · exact h1.sub (Measurable.iSup fun p => Measurable.ite
      (measurableSet_lt measurable_const (hb _)) (h2 p) measurable_const)
  · exact Measurable.iInf fun p => Measurable.ite
      (measurableSet_lt measurable_const (hb _)) (h2 p) h1

lemma m_mu (s : Side) (q : ℝ) : Measurable fun x : Par => mu T x.2.1 x.2.2.1 s q :=
  Measurable.ennreal_tsum fun n => Measurable.ite (m_act T n) (m_mass s n q) measurable_const

lemma m_gen (n : ℕ) (i : Bool) : Measurable fun x : Par => gen x.2.1 n i := by
  have h : ∀ s, Measurable fun x : Par => (tot x.2.1 (times x.2.1 n i) s).toReal := by
    intro s
    refine (m_tot (fun k => ?_) s).ennreal_toReal
    cases i
    · exact (measurableSet_lt measurable_const (measurable_fst.comp (m_zn k))).inter
        (measurableSet_lt (measurable_fst.comp (m_zn k)) (measurable_fst.comp (m_zn n)))
    · exact (measurableSet_lt measurable_const (measurable_fst.comp (m_zn k))).inter
        (measurableSet_le (measurable_fst.comp (m_zn k)) (measurable_fst.comp (m_zn n)))
  exact (h .left).prodMk (h .right)

lemma m_Q (j : Ix) : Measurable fun x : Par => Q T x.1.1 x.2.1 j := by
  rcases j with ⟨n, i, sw⟩ | q
  · refine Measurable.ite (m_act T n) ?_ measurable_const
    cases sw
    · exact m_gen n i
    · exact measurable_swap.comp (m_gen n i)
  · have : Measurable fun x : Par => clamp x.1.1 q :=
      measurable_const.max (measurable_const.min m_l)
    exact this.prodMk this

lemma m_disk : MeasurableSet {p : Wit × Sph | p.2 ∈ disk' p.1} := by
  have key : {p : Wit × Sph | p.2 ∈ disk' p.1}
      = {p : Wit × Sph | ∃ y : H, proj false (chart p.1 y) = p.2} := by
    ext p
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, e⟩; exact ⟨⟨y, hy⟩, e⟩
    · rintro ⟨y, e⟩; exact ⟨_, ⟨y.1, y.2, rfl⟩, e⟩
  rw [key]
  refine measurableSet_exists (s := {q : (Wit × Sph) × H | proj false (chart q.1.1 q.2) = q.1.2})
    (Fsig.closed (isClosed_eq ?_ (continuous_snd.comp continuous_fst)))
  exact (continuous_proj' false).comp (continuous_chart (continuous_fst.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) fun _ => im_H _)

lemma m_gensSet : IsClosed {p : RC × C(unitInterval, ℝ) × (ℝ × ℝ) |
    ∃ t u : unitInterval, p.2.1 t = p.2.2.1 ∧ p.2.1 u = p.2.2.2 ∧ p.1 t = p.1 u} := by
  set F : Set ((RC × C(unitInterval, ℝ) × (ℝ × ℝ)) × (unitInterval × unitInterval)) :=
    {q | q.1.2.1 q.2.1 = q.1.2.2.1 ∧ q.1.2.1 q.2.2 = q.1.2.2.2 ∧ q.1.1 q.2.1 = q.1.1 q.2.2} with hF
  have e1 : Continuous fun q : (RC × C(unitInterval, ℝ) × (ℝ × ℝ)) × (unitInterval × unitInterval) =>
      q.1.2.1 q.2.1 := continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp
        continuous_fst)).prodMk (continuous_fst.comp continuous_snd))
  have e2 : Continuous fun q : (RC × C(unitInterval, ℝ) × (ℝ × ℝ)) × (unitInterval × unitInterval) =>
      q.1.2.1 q.2.2 := continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp
        continuous_fst)).prodMk (continuous_snd.comp continuous_snd))
  have e3 : Continuous fun q : (RC × C(unitInterval, ℝ) × (ℝ × ℝ)) × (unitInterval × unitInterval) =>
      q.1.1 q.2.1 := continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))
  have e4 : Continuous fun q : (RC × C(unitInterval, ℝ) × (ℝ × ℝ)) × (unitInterval × unitInterval) =>
      q.1.1 q.2.2 := continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))
  have hFc : IsClosed F := (isClosed_eq e1 (continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp continuous_fst)))).inter ((isClosed_eq e2 (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp continuous_fst)))).inter (isClosed_eq e3 e4))
  have : {p : RC × C(unitInterval, ℝ) × (ℝ × ℝ) |
      ∃ t u : unitInterval, p.2.1 t = p.2.2.1 ∧ p.2.1 u = p.2.2.2 ∧ p.1 t = p.1 u}
      = Prod.fst '' F := by
    ext p
    constructor
    · rintro ⟨t, u, h⟩; exact ⟨(p, (t, u)), h, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q.2.1, q.2.2, hq⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ hFc

lemma m_hit (δ : ℝ) (y : ℝ × ℝ) (m : ℕ) : MeasurableSet {p : RC × C(unitInterval, ℝ) |
    ∃ t : unitInterval × unitInterval, p.1 t.1 = p.1 t.2 ∧
      1/((m:ℝ)+1) ≤ |p.2 t.1 - p.2 t.2| ∧ dist (p.2 t.1, p.2 t.2) y < δ} := by
  have e : ∀ f : unitInterval × unitInterval → unitInterval, Continuous f →
      Continuous fun q : (RC × C(unitInterval, ℝ)) × (unitInterval × unitInterval) =>
        q.1.2 (f q.2) := fun f hf =>
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (hf.comp continuous_snd))
  have er : ∀ f : unitInterval × unitInterval → unitInterval, Continuous f →
      Continuous fun q : (RC × C(unitInterval, ℝ)) × (unitInterval × unitInterval) =>
        q.1.1 (f q.2) := fun f hf =>
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (hf.comp continuous_snd))
  refine (measurableSet_exists (s := {q : (RC × C(unitInterval, ℝ)) × (unitInterval × unitInterval) |
    q.1.1 q.2.1 = q.1.1 q.2.2 ∧ 1/((m:ℝ)+1) ≤ |q.1.2 q.2.1 - q.1.2 q.2.2|} ∩
    {q | dist (q.1.2 q.2.1, q.1.2 q.2.2) y < δ}) (Fsig.inter_open ?_ ?_)).congr
    (by ext p; exact exists_congr fun t => and_assoc)
  · exact (isClosed_eq (er _ continuous_fst) (er _ continuous_snd)).inter
      (isClosed_le continuous_const ((e _ continuous_fst).sub (e _ continuous_snd)).abs)
  · exact isOpen_lt (((e _ continuous_fst).prodMk (e _ continuous_snd)).dist continuous_const)
      continuous_const

/-- A compact set lies in the closure of a countable set iff it misses every rational ball which
the countable set misses. -/
lemma subset_closure_iff {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] (A E : Set X) : A ⊆ closure E ↔
      ∀ (j : ℕ) (δ : ℚ), (∀ e ∈ E, (δ:ℝ) ≤ dist e (TopologicalSpace.denseSeq X j)) →
        ∀ a ∈ A, (δ:ℝ) ≤ dist a (TopologicalSpace.denseSeq X j) := by
  constructor
  · intro h j δ hE a ha
    exact closure_minimal hE (isClosed_le continuous_const
      (continuous_id.dist continuous_const)) (h ha)
  · intro h a ha
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    by_contra hc
    push_neg at hc
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt a
      (show 0 < ε/3 by positivity)
    obtain ⟨δ, h1, h2⟩ := exists_rat_btwn (show ε/3 < ε/2 by linarith)
    have := h j δ (fun e he => ?_) a ha
    · linarith
    · have h3 := hc e he
      have h4 := dist_triangle a (TopologicalSpace.denseSeq X j) e
      rw [dist_comm (TopologicalSpace.denseSeq X j) e] at h4
      linarith

theorem measurableSet_good :
    MeasurableSet {x : Par | Good T x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2} := by
  have mall : ∀ {P : ℕ → Par → Prop}, (∀ n, MeasurableSet {x | P n x}) →
      MeasurableSet {x : Par | ∀ n, P n x} := fun h => by
    rw [setOf_forall]; exact .iInter h
  have mex : ∀ {P : ℕ → Par → Prop}, (∀ n, MeasurableSet {x | P n x}) →
      MeasurableSet {x : Par | ∃ n, P n x} := fun h => by
    rw [setOf_exists]; exact .iUnion h
  have mimp : ∀ {P R : Par → Prop}, MeasurableSet {x | P x} → MeasurableSet {x | R x} →
      MeasurableSet {x : Par | P x → R x} := fun {P R} h1 h2 => by
    have : {x : Par | P x → R x} = {x | P x}ᶜ ∪ {x | R x} := by
      ext x; exact imp_iff_not_or
    rw [this]; exact h1.compl.union h2
  have mnot : ∀ {P : Par → Prop}, MeasurableSet {x | P x} → MeasurableSet {x : Par | ¬ P x} :=
    fun h => h.compl
  have h_start : MeasurableSet {x : Par | x.1.2 0 = pt 0} :=
    measurableSet_eq_fun (m_rt 0) measurable_const
  have h_finish : MeasurableSet {x : Par | x.1.2 1 = pole} :=
    measurableSet_eq_fun (m_rt 1) measurable_const
  have h_proper : MeasurableSet {x : Par | ∀ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 →
      x.1.2 t ≠ pt 0 ∧ x.1.2 t ≠ pole} := by
    have key : {x : Par | ∀ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 →
          x.1.2 t ≠ pt 0 ∧ x.1.2 t ≠ pole}
        = (fun x : Par => x.1.2) ⁻¹' {r : RC | ∃ t : unitInterval,
            (r t = pt 0 ∨ r t = pole) ∧ (t:ℝ) ∈ Ioo (0:ℝ) 1}ᶜ := by
      ext x
      simp only [mem_setOf_eq, mem_preimage, mem_compl_iff, not_exists, not_and]
      refine forall_congr' fun t => ?_
      constructor
      · intro h h1 h2
        rcases h1 with h1 | h1
        · exact (h h2).1 h1
        · exact (h h2).2 h1
      · intro h h2
        exact ⟨fun e => h (Or.inl e) h2, fun e => h (Or.inr e) h2⟩
    rw [key]
    refine m_r (measurableSet_exists (s := {p : RC × unitInterval |
      p.1 p.2 = pt 0 ∨ p.1 p.2 = pole} ∩ {p | (p.2:ℝ) ∈ Ioo (0:ℝ) 1})
      (Fsig.inter_open ?_ ?_)).compl
    · exact (isClosed_eq continuous_eval continuous_const).union
        (isClosed_eq continuous_eval continuous_const)
    · exact isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
  have h_geom : ∀ n, MeasurableSet {x : Par | Geom' false x.1.2 (x.2.2.1 n)} := fun n =>
    (measurable_const.prodMk (m_r.prodMk (m_w n)) : Measurable fun x : Par =>
      (false, x.1.2, x.2.2.1 n)) measurableSet_geom'
  have mz1 : ∀ n, Measurable fun x : Par => (x.2.1 n).1 := fun n => measurable_fst.comp (m_zn n)
  have md : ∀ (n : ℕ) (f : Par → Sph), Measurable f →
      MeasurableSet {x : Par | f x ∈ disk' (x.2.2.1 n)} := fun n f hf =>
    ((m_w n).prodMk hf) m_disk
  have mchI : ∀ n, Measurable fun x : Par => proj false (chart (x.2.2.1 n) Complex.I) := fun n =>
    (continuous_proj' false).measurable.comp ((measurable_chart (by simp)).comp (m_w n))
  have h_cover : ∀ j, MeasurableSet {x : Par | ∀ t, x.1.2 t ≠ pt (TopologicalSpace.denseSeq ℂ j)} := by
    intro j
    have key : {x : Par | ∀ t, x.1.2 t ≠ pt (TopologicalSpace.denseSeq ℂ j)}
        = (fun x : Par => x.1.2) ⁻¹' {r : RC | ∃ t : unitInterval,
            r t = pt (TopologicalSpace.denseSeq ℂ j)}ᶜ := by
      ext x; simp
    rw [key]
    refine m_r (measurableSet_exists (s := {p : RC × unitInterval |
      p.1 p.2 = pt (TopologicalSpace.denseSeq ℂ j)}) (Fsig.closed ?_)).compl
    exact isClosed_eq continuous_eval continuous_const
  have h_lohi : ∀ n k s, MeasurableSet {x : Par | hi (x.2.2.1 n) s ≤ lo (x.2.2.1 k) s} :=
    fun n k s => measurableSet_le ((continuous_hi s).measurable.comp (m_w n))
      ((continuous_lo s).measurable.comp (m_w k))
  have h_total : ∀ s, MeasurableSet {x : Par | tot x.2.1 (Ioo 0 T) s = ENNReal.ofReal x.1.1} :=
    fun s => measurableSet_eq_fun (m_tot (fun n => (mz1 n) measurableSet_Ioo) s) m_l.ennreal_ofReal
  have h_gens : ∀ n i, MeasurableSet {x : Par | ∃ t u : unitInterval,
      x.2.2.2 t = (gen x.2.1 n i).1 ∧ x.2.2.2 u = (gen x.2.1 n i).2 ∧ x.1.2 t = x.1.2 u} :=
    fun n i => (m_r.prodMk (m_c.prodMk (m_gen n i))) m_gensSet.measurableSet
  have h_chain : ∀ m N k : ℕ, MeasurableSet {x : Par | ∀ t u : unitInterval, x.1.2 t = x.1.2 u →
      1/((m:ℝ)+1) ≤ |x.2.2.2 t - x.2.2.2 u| → (x.2.2.2 t, x.2.2.2 u) ∈
        closure (ends (Q T x.1.1 x.2.1) N '' {p | Approx (Q T x.1.1 x.2.1) N k p})} := by
    intro m N k
    set d := TopologicalSpace.denseSeq (ℝ × ℝ) with hd
    have key : {x : Par | ∀ t u : unitInterval, x.1.2 t = x.1.2 u →
          1/((m:ℝ)+1) ≤ |x.2.2.2 t - x.2.2.2 u| → (x.2.2.2 t, x.2.2.2 u) ∈
            closure (ends (Q T x.1.1 x.2.1) N '' {p | Approx (Q T x.1.1 x.2.1) N k p})}
        = ⋂ j : ℕ, ⋂ δ : ℚ,
          ({x : Par | ∀ p : Fin (N+1) → Ix, Approx (Q T x.1.1 x.2.1) N k p →
              (δ:ℝ) ≤ dist (ends (Q T x.1.1 x.2.1) N p) (d j)}ᶜ ∪
            ((fun x : Par => (x.1.2, x.2.2.2)) ⁻¹' {p : RC × C(unitInterval, ℝ) |
              ∃ t : unitInterval × unitInterval, p.1 t.1 = p.1 t.2 ∧
                1/((m:ℝ)+1) ≤ |p.2 t.1 - p.2 t.2| ∧ dist (p.2 t.1, p.2 t.2) (d j) < δ})ᶜ) := by
      ext x
      set A : Set (ℝ × ℝ) := {y | ∃ t u : unitInterval, x.1.2 t = x.1.2 u ∧
        1/((m:ℝ)+1) ≤ |x.2.2.2 t - x.2.2.2 u| ∧ y = (x.2.2.2 t, x.2.2.2 u)} with hA
      have h1 : (∀ t u : unitInterval, x.1.2 t = x.1.2 u →
          1/((m:ℝ)+1) ≤ |x.2.2.2 t - x.2.2.2 u| → (x.2.2.2 t, x.2.2.2 u) ∈
            closure (ends (Q T x.1.1 x.2.1) N '' {p | Approx (Q T x.1.1 x.2.1) N k p}))
          ↔ A ⊆ closure (ends (Q T x.1.1 x.2.1) N '' {p | Approx (Q T x.1.1 x.2.1) N k p}) := by
        constructor
        · rintro h _ ⟨t, u, a, b, rfl⟩; exact h t u a b
        · intro h t u a b; exact h ⟨t, u, a, b, rfl⟩
      simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage]
      rw [h1, subset_closure_iff]
      refine forall_congr' fun j => forall_congr' fun δ => ?_
      rw [← imp_iff_not_or]
      refine imp_congr ?_ ?_
      · rw [forall_mem_image]; rfl
      · constructor
        · rintro h ⟨t, a, b, c⟩
          exact not_lt_of_ge (h _ ⟨t.1, t.2, a, b, rfl⟩) c
        · rintro h _ ⟨t, u, a, b, rfl⟩
          exact not_lt.1 fun c => h ⟨(t, u), a, b, c⟩
    rw [key]
    refine .iInter fun j => .iInter fun δ => MeasurableSet.union (MeasurableSet.compl ?_)
      ((m_r.prodMk m_c) (m_hit _ _ _)).compl
    rw [setOf_forall]
    refine .iInter fun p => mimp ?_ ?_
    · unfold Approx
      rw [setOf_forall]
      exact .iInter fun i => measurableSet_le ((measurable_snd.comp (m_Q T _)).dist
        (measurable_fst.comp (m_Q T _))) measurable_const
    · exact measurableSet_le measurable_const (((measurable_fst.comp (m_Q T _)).prodMk
        (measurable_snd.comp (m_Q T _))).dist measurable_const)
  have h_med : MeasurableSet {x : Par | ∃ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 ∧
      x.1.2 t = pt 1 ∧ x.2.2.2 t = x.1.1/2} := by
    have key : {x : Par | ∃ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 ∧
          x.1.2 t = pt 1 ∧ x.2.2.2 t = x.1.1/2}
        = (fun x : Par => (x.1, x.2.2.2)) ⁻¹' {p : (ℝ × RC) × C(unitInterval, ℝ) |
          ∃ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 ∧ p.1.2 t = pt 1 ∧ p.2 t = p.1.1/2} := rfl
    rw [key]
    refine (measurable_fst.prodMk m_c) (measurableSet_exists (s := {q : ((ℝ × RC) ×
      C(unitInterval, ℝ)) × unitInterval | q.1.1.2 q.2 = pt 1 ∧ q.1.2 q.2 = q.1.1.1/2} ∩
      {q | (q.2:ℝ) ∈ Ioo (0:ℝ) 1}) ?_ |>.congr ?_)
    · refine Fsig.inter_open ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ ?_))
        (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
      · exact continuous_eval.comp ((continuous_snd.comp (continuous_fst.comp
          continuous_fst)).prodMk continuous_snd)
      · exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      · exact (continuous_fst.comp (continuous_fst.comp continuous_fst)).div_const _
    · ext p
      exact exists_congr fun t => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have key : {x : Par | Good T x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2} =
      {x | x.1.2 0 = pt 0} ∩ {x | x.1.2 1 = pole} ∩
      {x | ∀ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 → x.1.2 t ≠ pt 0 ∧ x.1.2 t ≠ pole} ∩
      {x | ∀ n, act T x.2.1 n → Geom' false x.1.2 (x.2.2.1 n)} ∩
      {x | ∀ n k, act T x.2.1 n → act T x.2.1 k → (x.2.1 n).1 = (x.2.1 k).1 → n = k} ∩
      {x | ∀ n, act T x.2.1 n → (x.2.1 n).2.1.1 ≠ 0} ∩
      {x | ∀ n k, act T x.2.1 n → act T x.2.1 k → n ≠ k →
        proj false (chart (x.2.2.1 n) Complex.I) ∉ disk' (x.2.2.1 k)} ∩
      {x | ∀ j, (∀ t, x.1.2 t ≠ pt (TopologicalSpace.denseSeq ℂ j)) →
        ∃ n, act T x.2.1 n ∧ pt (TopologicalSpace.denseSeq ℂ j) ∈ disk' (x.2.2.1 n)} ∩
      {x | ∀ n k, act T x.2.1 n → act T x.2.1 k → (x.2.1 n).1 < (x.2.1 k).1 →
        ∀ s, hi (x.2.2.1 n) s ≤ lo (x.2.2.1 k) s} ∩
      {x | ∀ s, tot x.2.1 (Ioo 0 T) s = ENNReal.ofReal x.1.1} ∩
      {x | ∀ q : ℚ, mu T x.2.1 x.2.2.1 .left q = mu T x.2.1 x.2.2.1 .right q} ∩
      {x | ∀ (q : ℚ) (h : (q:ℝ) ∈ unitInterval),
        x.2.2.2 ⟨q, h⟩ = (mu T x.2.1 x.2.2.1 .left q).toReal} ∩
      {x | x.2.2.2 0 = 0} ∩ {x | x.2.2.2 1 = x.1.1} ∩ {x | Monotone x.2.2.2} ∩
      {x | ∀ (q q' : ℚ) (h : (q:ℝ) ∈ unitInterval) (h' : (q':ℝ) ∈ unitInterval), q < q' →
        x.2.2.2 ⟨q, h⟩ < x.2.2.2 ⟨q', h'⟩} ∩
      {x | ∀ n, act T x.2.1 n → ∀ i, ∃ t u : unitInterval,
        x.2.2.2 t = (gen x.2.1 n i).1 ∧ x.2.2.2 u = (gen x.2.1 n i).2 ∧ x.1.2 t = x.1.2 u} ∩
      {x | ∀ m : ℕ, ∃ N : ℕ, ∀ k : ℕ, ∀ t u : unitInterval, x.1.2 t = x.1.2 u →
        1/((m:ℝ)+1) ≤ |x.2.2.2 t - x.2.2.2 u| → (x.2.2.2 t, x.2.2.2 u) ∈
          closure (ends (Q T x.1.1 x.2.1) N '' {p | Approx (Q T x.1.1 x.2.1) N k p})} ∩
      {x | ∃ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 ∧ x.1.2 t = pt 1 ∧ x.2.2.2 t = x.1.1/2} := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.start, h.finish⟩, h.proper⟩, h.geom⟩, h.dist_times⟩, h.pos⟩,
        h.apart⟩, h.cover⟩, h.ord⟩, h.total⟩, h.same⟩, h.clock⟩, h.zero⟩, h.one⟩, h.mono⟩,
        h.smono⟩, h.gens⟩, h.chain⟩, h.med⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
        h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  rw [key]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.inter (MeasurableSet.inter h_start h_finish) h_proper) ?g) ?dt) ?pos) ?ap)
    ?cov) ?ord) ?tot) ?same) ?clock) ?zero) ?one) ?mono) ?smono) ?gens) ?chain) h_med
  case g => exact mall fun n => mimp (m_act T n) (h_geom n)
  case dt => exact mall fun n => mall fun k => mimp (m_act T n) (mimp (m_act T k)
      (mimp (measurableSet_eq_fun (mz1 n) (mz1 k)) (MeasurableSet.const _)))
  case pos =>
    exact mall fun n => mimp (m_act T n) (mnot (measurableSet_eq_fun
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (m_zn n))))
      measurable_const))
  case ap => exact mall fun n => mall fun k => mimp (m_act T n) (mimp (m_act T k)
      (mimp (MeasurableSet.const _) (mnot (md k _ (mchI n)))))
  case cov =>
    exact mall fun j => mimp (h_cover j)
      (mex fun n => (m_act T n).inter (md n _ measurable_const))
  case ord =>
    refine mall fun n => mall fun k => mimp (m_act T n) (mimp (m_act T k)
      (mimp (measurableSet_lt (mz1 n) (mz1 k)) ?_))
    rw [setOf_forall]; exact .iInter fun s => h_lohi n k s
  case tot => rw [setOf_forall]; exact .iInter h_total
  case same =>
    rw [setOf_forall]
    exact .iInter fun q => measurableSet_eq_fun (m_mu T _ _) (m_mu T _ _)
  case clock =>
    rw [setOf_forall]
    refine .iInter fun q => ?_
    rw [setOf_forall]
    exact .iInter fun h => measurableSet_eq_fun (m_ct _) (m_mu T _ _).ennreal_toReal
  case zero => exact measurableSet_eq_fun (m_ct 0) measurable_const
  case one => exact measurableSet_eq_fun (m_ct 1) m_l
  case mono =>
    have : IsClosed {c : C(unitInterval, ℝ) | Monotone c} := by
      have : {c : C(unitInterval, ℝ) | Monotone c} = ⋂ a, ⋂ b, ⋂ (_ : a ≤ b), {c | c a ≤ c b} := by
        ext c; simp only [mem_iInter, mem_setOf_eq]; rfl
      rw [this]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le (ContinuousEvalConst.continuous_eval_const a)
          (ContinuousEvalConst.continuous_eval_const b)
    exact m_c this.measurableSet
  case smono =>
    rw [setOf_forall]
    refine .iInter fun q => ?_
    rw [setOf_forall]
    refine .iInter fun q' => ?_
    rw [setOf_forall]
    refine .iInter fun h => ?_
    rw [setOf_forall]
    exact .iInter fun h' => mimp (MeasurableSet.const _) (measurableSet_lt (m_ct _) (m_ct _))
  case gens =>
    refine mall fun n => mimp (m_act T n) ?_
    rw [setOf_forall]; exact .iInter fun i => h_gens n i
  case chain => exact mall fun m => mex fun N => mall fun k => h_chain m N k

/-! ### The relation -/

def counting' (z : ℕ → Z) : Measure Z :=
  Measure.sum fun n => if act T z n then Measure.dirac (z n) else 0

lemma measurable_counting : Measurable (counting' T) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have : (fun z : ℕ → Z => counting' T z B)
      = fun z => ∑' n, if act T z n then B.indicator 1 (z n) else 0 := by
    funext z
    rw [counting', Measure.sum_apply _ hB]
    refine tsum_congr fun n => ?_
    split_ifs
    · exact Measure.dirac_apply' _ hB
    · rfl
  rw [this]
  refine Measurable.ennreal_tsum fun n => Measurable.ite ?_
    ((measurable_one.indicator hB).comp (measurable_pi_apply n)) measurable_const
  exact (measurable_fst.comp (measurable_pi_apply n)) measurableSet_Ioo

/-- The analytic relation. -/
def Gset (S : Set Curve) : Set ((ℝ × Code) × Curve) :=
  {p | ∃ (z : ℕ → Z) (w : ℕ → Wit) (c : C(unitInterval, ℝ)),
    Good T p.1.1 p.2.rep z w c ∧ k0 (counting' T z) = p.1.2 ∧ p.2 ∈ S}

lemma polish_C (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [PolishSpace Y] : PolishSpace C(X, Y) := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  infer_instance

theorem analytic_Gset {S : Set Curve} (hS : MeasurableSet S) : AnalyticSet (Gset T S) := by
  haveI : PolishSpace Curve := (curve_polish).1
  haveI : BorelSpace Curve := (curve_polish).2
  haveI : LocallyCompactSpace (Ioo (0:ℝ) 1) := isOpen_Ioo.locallyCompactSpace
  haveI : LocallyCompactSpace K := isClosed_closure.locallyCompactSpace
  haveI := polish_C (Ioo (0:ℝ) 1) ℂ
  haveI := polish_C ℝ ℝ
  haveI := polish_C K ℂ
  haveI : PolishSpace Wit := inferInstance
  haveI := polish_C unitInterval ℝ
  haveI : PolishSpace Code := inferInstance
  haveI : PolishSpace ((ℝ × Code) × Curve) := inferInstance
  haveI : PolishSpace (ℕ → Z) := inferInstance
  have h3 : TopologicalSpace.IsCompletelyMetrizableSpace Wit := inferInstance
  have h4 : ∀ n : ℕ, TopologicalSpace.IsCompletelyMetrizableSpace ((fun _ => Wit) n) := fun _ => h3
  have h5 : TopologicalSpace.IsCompletelyMetrizableSpace (ℕ → Wit) := inferInstance
  haveI : PolishSpace (ℕ → Wit) := inferInstance
  have c1 : TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × Code) × Curve) := inferInstance
  have c2 : TopologicalSpace.IsCompletelyMetrizableSpace (ℕ → Z) := inferInstance
  have c3 : TopologicalSpace.IsCompletelyMetrizableSpace C(unitInterval, ℝ) := inferInstance
  have c4 : TopologicalSpace.IsCompletelyMetrizableSpace
      ((ℕ → Z) × (ℕ → Wit) × C(unitInterval, ℝ)) := inferInstance
  have c5 : TopologicalSpace.IsCompletelyMetrizableSpace
      (((ℝ × Code) × Curve) × ((ℕ → Z) × (ℕ → Wit) × C(unitInterval, ℝ))) := inferInstance
  have s1 : TopologicalSpace.SeparableSpace
      (((ℝ × Code) × Curve) × ((ℕ → Z) × (ℕ → Wit) × C(unitInterval, ℝ))) := inferInstance
  haveI : PolishSpace
      (((ℝ × Code) × Curve) × ((ℕ → Z) × (ℕ → Wit) × C(unitInterval, ℝ))) := inferInstance
  have b1 : BorelSpace Code := inferInstance
  have b2 : BorelSpace (ℝ × Code) := inferInstance
  have b3 : BorelSpace ((ℝ × Code) × Curve) := inferInstance
  have b4 : BorelSpace Z := inferInstance
  have b5 : BorelSpace (ℕ → Z) := inferInstance
  have t1 : SecondCountableTopology Wit := inferInstance
  have b6 : BorelSpace Wit := inferInstance
  have b7 : ∀ n : ℕ, BorelSpace ((fun _ => Wit) n) := fun _ => b6
  have b8 : BorelSpace (ℕ → Wit) := inferInstance
  have b9 : BorelSpace C(unitInterval, ℝ) := inferInstance
  have b10 : BorelSpace ((ℕ → Wit) × C(unitInterval, ℝ)) := inferInstance
  have b11 : BorelSpace ((ℕ → Z) × (ℕ → Wit) × C(unitInterval, ℝ)) := inferInstance
  have b12 : BorelSpace
      (((ℝ × Code) × Curve) × ((ℕ → Z) × (ℕ → Wit) × C(unitInterval, ℝ))) := inferInstance
  set B : Set (((ℝ × Code) × Curve) × ((ℕ → Z) × (ℕ → Wit) × C(unitInterval, ℝ))) :=
    {x | Good T x.1.1.1 x.1.2.rep x.2.1 x.2.2.1 x.2.2.2} ∩
      ({x | k0 (counting' T x.2.1) = x.1.1.2} ∩ {x | x.1.2 ∈ S}) with hB
  have m1 : Measurable fun x : ((ℝ × Code) × Curve) × ((ℕ → Z) × (ℕ → Wit) × C(unitInterval, ℝ)) =>
      (((x.1.1.1, x.1.2.rep), x.2) : Par) :=
    (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  have hBm : MeasurableSet B := by
    refine (m1 (measurableSet_good T)).inter (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_eq_fun (measurable_k0.comp ((measurable_counting T).comp
        (measurable_fst.comp measurable_snd)))
        (measurable_snd.comp (measurable_fst.comp measurable_fst))
    · exact (measurable_snd.comp measurable_fst) hS
  have e : Gset T S = Prod.fst '' B := by
    ext p
    constructor
    · rintro ⟨z, w, c, h⟩; exact ⟨(p, (z, w, c)), h, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2.1, x.2.2.1, x.2.2.2, hx⟩
  rw [e]
  exact hBm.analyticSet.image_of_continuous continuous_fst

end IGBlueprint.Lib.N76_4Weld
