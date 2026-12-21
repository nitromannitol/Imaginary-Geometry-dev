import IGBlueprint.Lib.N27_1PastStop

/-! Node 27.1 (board draft, igc-c2): **Galmarino-form past determination, and hitting stops.**

`PastStop.PastDetermined τ e` (`τ e ≤ s ↔ τ (e.absolute s) ≤ s`) is what `RecordStop` needs, but it
does not propagate through a recursion. The equality form does:

* `Galm τ a`: `τ (a.absolute t) = τ a` when `τ a ≤ t`, and `t < τ (a.absolute t)` when `t < τ a`;
* `pastDetermined_of_galm`.

The cap chain's next stop is a **truncated hitting stop**
`hitStop σ K T a = inf {u ≥ σ a | a.η u ∈ K a ∨ u = max (σ a) T}`: the first time after `σ` that the
ray meets a past-determined closed set `K a`, truncated at the deterministic time `max (σ a) T`. The
truncation keeps the set nonempty also for frozen rays `a.absolute t`, which never move after `t`;
without it `sInf ∅ = 0` breaks past determination.

* `hitStop_ge`, `hitStop_le`, `hitStop_mem` (attained, for continuous `η` and closed `K a`);
* `galm_hitStop`: Galmarino passes from `σ` to `hitStop σ K T`, for a continuous ray and a closed
  `K a` that is the same for every freezing `a.absolute t` with `t ≥ σ a`;
* `galm_const`: constant stops are Galmarino (the start of the recursion);
* `hitStop_eq_of_first`: if `c ≥ σ a` is a hit, there is no hit in `[σ a, c)`, and `c ≤ max (σ a) T`,
  then `hitStop σ K T a = c`. This is the form in which (S3) (the plane hit is the cap exit) enters. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace Galmarino

/-- Galmarino-form past determination of a stop at a ray. -/
def Galm (τ : PlaneRay → ℝ) (a : PlaneRay) : Prop :=
  ∀ t, (τ a ≤ t → τ (a.absolute t) = τ a) ∧ (t < τ a → t < τ (a.absolute t))

theorem pastDetermined_of_galm {τ : PlaneRay → ℝ} {a : PlaneRay} (h : Galm τ a) :
    PastStop.PastDetermined τ a := by
  intro s
  constructor
  · intro hs
    rw [(h s).1 hs]
    exact hs
  · intro hs
    by_contra hlt
    push_neg at hlt
    exact absurd hs (not_le.2 ((h s).2 hlt))

theorem galm_const (c : ℝ) (a : PlaneRay) : Galm (fun _ => c) a :=
  fun _ => ⟨fun _ => rfl, fun h => h⟩

theorem absolute_absolute_of_le {a : PlaneRay} {s t : ℝ} (hst : s ≤ t) :
    (a.absolute t).absolute s = a.absolute s := by
  show (⟨fun u => a.U (min t (min s u)), fun u => a.X (min t (min s u)),
    fun u => a.η (min t (min s u))⟩ : PlaneRay) = ⟨fun u => a.U (min s u), fun u => a.X (min s u),
    fun u => a.η (min s u)⟩
  have h : ∀ u, min t (min s u) = min s u := fun u => min_eq_right ((min_le_left s u).trans hst)
  simp only [h]

theorem continuous_absolute_eta {a : PlaneRay} (hc : Continuous a.η) (t : ℝ) :
    Continuous (a.absolute t).η :=
  hc.comp (continuous_const.min continuous_id)

/-- The hitting set of the truncated hitting stop. -/
def hitSet (σ : PlaneRay → ℝ) (K : PlaneRay → Set ℂ) (T : ℝ) (a : PlaneRay) : Set ℝ :=
  {u | σ a ≤ u ∧ (a.η u ∈ K a ∨ u = max (σ a) T)}

/-- **The truncated hitting stop.** -/
def hitStop (σ : PlaneRay → ℝ) (K : PlaneRay → Set ℂ) (T : ℝ) (a : PlaneRay) : ℝ :=
  sInf (hitSet σ K T a)

variable {σ : PlaneRay → ℝ} {K : PlaneRay → Set ℂ} {T : ℝ}

theorem max_mem_hitSet (a : PlaneRay) : max (σ a) T ∈ hitSet σ K T a :=
  ⟨le_max_left _ _, Or.inr rfl⟩

theorem hitSet_nonempty (a : PlaneRay) : (hitSet σ K T a).Nonempty :=
  ⟨_, max_mem_hitSet a⟩

theorem hitSet_bddBelow (a : PlaneRay) : BddBelow (hitSet σ K T a) :=
  ⟨σ a, fun _ hu => hu.1⟩

theorem hitStop_ge (a : PlaneRay) : σ a ≤ hitStop σ K T a :=
  le_csInf (hitSet_nonempty a) fun _ hu => hu.1

theorem hitStop_le (a : PlaneRay) : hitStop σ K T a ≤ max (σ a) T :=
  csInf_le (hitSet_bddBelow a) (max_mem_hitSet a)

theorem hitStop_le_of_mem {a : PlaneRay} {u : ℝ} (hu : u ∈ hitSet σ K T a) :
    hitStop σ K T a ≤ u :=
  csInf_le (hitSet_bddBelow a) hu

theorem isClosed_hitSet {a : PlaneRay} (hc : Continuous a.η) (hK : IsClosed (K a)) :
    IsClosed (hitSet σ K T a) := by
  have : hitSet σ K T a = Ici (σ a) ∩ (a.η ⁻¹' K a ∪ {max (σ a) T}) := by
    ext u
    simp only [hitSet, mem_setOf_eq, mem_inter_iff, mem_Ici, mem_union, mem_preimage,
      mem_singleton_iff]
  rw [this]
  exact isClosed_Ici.inter ((hK.preimage hc).union isClosed_singleton)

theorem hitStop_mem {a : PlaneRay} (hc : Continuous a.η) (hK : IsClosed (K a)) :
    hitStop σ K T a ∈ hitSet σ K T a :=
  (isClosed_hitSet hc hK).csInf_mem (hitSet_nonempty a) (hitSet_bddBelow a)

/-- Below `t`, the hitting sets of `a` and of its freezing at `t` agree, once `σ` and `K` agree. -/
theorem mem_hitSet_absolute_iff {a : PlaneRay} {t u : ℝ} (hu : u ≤ t)
    (hσ : σ (a.absolute t) = σ a) (hK : K (a.absolute t) = K a) :
    u ∈ hitSet σ K T (a.absolute t) ↔ u ∈ hitSet σ K T a := by
  have hη : (a.absolute t).η u = a.η u := by
    show a.η (min t u) = a.η u
    rw [min_eq_right hu]
  simp only [hitSet, mem_setOf_eq, hσ, hK, hη]

/-- **Galmarino passes to the truncated hitting stop.** -/
theorem galm_hitStop {a : PlaneRay} (hσ : Galm σ a)
    (hK : ∀ t, σ a ≤ t → K (a.absolute t) = K a) (hc : Continuous a.η) (hKc : IsClosed (K a)) :
    Galm (hitStop σ K T) a := by
  intro t
  constructor
  · intro ht
    have hst : σ a ≤ t := (hitStop_ge a).trans ht
    have hσt := (hσ t).1 hst
    have hKt := hK t hst
    have hmem := hitStop_mem (σ := σ) (T := T) hc hKc
    apply le_antisymm
    · exact hitStop_le_of_mem ((mem_hitSet_absolute_iff ht hσt hKt).2 hmem)
    · refine le_csInf (hitSet_nonempty _) fun u hu => ?_
      by_contra hlt
      push_neg at hlt
      have hu' := (mem_hitSet_absolute_iff (hlt.le.trans ht) hσt hKt).1 hu
      exact absurd (hitStop_le_of_mem hu') (not_le.2 hlt)
  · intro ht
    rcases lt_or_ge t (σ a) with hts | hst
    · exact lt_of_lt_of_le ((hσ t).2 hts) (hitStop_ge _)
    · have hσt := (hσ t).1 hst
      have hKt := hK t hst
      have hKc' : IsClosed (K (a.absolute t)) := by
        rw [hKt]
        exact hKc
      have hmem := hitStop_mem (σ := σ) (T := T) (continuous_absolute_eta hc t) hKc'
      by_contra hle
      push_neg at hle
      have hu' := (mem_hitSet_absolute_iff hle hσt hKt).1 hmem
      exact absurd (hitStop_le_of_mem hu') (not_le.2 (lt_of_le_of_lt hle ht))

/-- **The hitting stop is a given first hit.** -/
theorem hitStop_eq_of_first {a : PlaneRay} {c : ℝ} (hσc : σ a ≤ c) (hcK : a.η c ∈ K a)
    (hfirst : ∀ u, σ a ≤ u → u < c → a.η u ∉ K a) (hcT : c ≤ max (σ a) T) :
    hitStop σ K T a = c := by
  apply le_antisymm
  · exact hitStop_le_of_mem ⟨hσc, Or.inl hcK⟩
  · refine le_csInf (hitSet_nonempty a) fun u hu => ?_
    by_contra hlt
    push_neg at hlt
    rcases hu.2 with h | h
    · exact hfirst u hu.1 hlt h
    · rw [h] at hlt
      exact absurd hcT (not_le.2 hlt)

end Galmarino

end IGBlueprint.Lib.N27_1
