import IGBlueprint.Lib.N11_1FinStpTurn

/-! # Node 11.1, `Step`: the twin after a common trace

`next` is the twin of the experiments after the common trace `P`. The point `p` of the common coordinate and the
points `ω t` of the two charts are the images of the tip. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7 InteractingSLE.HalfPlaneSep
open QuantumZipper (H Hbar)
open scoped Classical
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLeg

open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpRim

variable {k : ℝ} {s : Twin} {P : Set ℂ} {l r p : ℝ} {w' : Bool → Word} {ω : Bool → ℝ} {θ : Bool → ℂ → ℝ}

/-- The normalized argument of the derivative of the inverse map. -/
def IsAl (P : Set ℂ) (l r : ℝ) (A : ℂ → ℝ) : Prop := Lift H (inv (Kc P)) A ∧
  (∀ v, hi (Kc P) r < v → Tendsto A (𝓝[H] (v : ℂ)) (𝓝 0)) ∧
  ∃ n : ℤ, ∀ v, v < lo (Kc P) l → Tendsto A (𝓝[H] (v : ℂ)) (𝓝 (2 * Real.pi * n))

def Al (P : Set ℂ) (l r : ℝ) : ℂ → ℝ := Classical.epsilon (IsAl P l r)

theorem isAl (hB : Blob P l r) : IsAl P l r (Al P l r) := Classical.epsilon_spec (exists_inv_lift hB.edge)

/-- The twin after the trace `P`. -/
def next (s : Twin) (P : Set ℂ) (l r p : ℝ) (w' : Bool → Word) (ω : Bool → ℝ) (θ : Bool → ℂ → ℝ) : Twin where
  w := w'
  f t z := F s P t (z + p) - ω t
  a t z := ang s P t (θ t) (Al P l r) (z + p)
  b t y := bd (F s P t) (y + p) - ω t
  G := {y | y + p ∈ J s P l r}
  M := (s.M.filter fun m => Out l r m).image fun m => bv (Kc P) m - p

/-- The data of a common trace. -/
structure Cut (k : ℝ) (s : Twin) (P : Set ℂ) (l r p : ℝ) (w' : Bool → Word) (ω : Bool → ℝ)
    (θ : Bool → ℂ → ℝ) : Prop where
  ok : s.Ok k
  blob : Blob P l r
  sub : P ⊆ s.dom
  mid : Mid s P l r
  side : (p = hi (Kc P) r ∧ ∀ t, ω t = hi (Kt s P t) (s.b t r)) ∨
    (p = lo (Kc P) l ∧ ∀ t, ω t = lo (Kt s P t) (s.b t l))
  ready : ∀ t, (w' t).ready
  out : ∀ t q, Out (s.b t l) (s.b t r) q → (w' t).heights k (bv (Kt s P t) q - ω t) = (s.w t).heights k q
  midR : ∀ t v, 0 < v → v < hi (Kt s P t) (s.b t r) - ω t → (w' t).heights k v = Real.pi / Real.sqrt k
  midL : ∀ t v, v < 0 → lo (Kt s P t) (s.b t l) - ω t < v → (w' t).heights k v = -(Real.pi / Real.sqrt k)
  lift : ∀ t, Lift (H \ Kt s P t) (mapOut (Kt s P t)) (θ t)
  arg : ∀ t q, IsFree (Kt s P t) q → Tendsto (θ t) (𝓝[H] (q : ℂ)) (𝓝 0)
  sep : ∃ m ∈ s.M, l ≤ m ∧ m ≤ r

/-! ### Inverse images near a point -/

section Near

variable {K : Set ℂ}

theorem near_right (hE : Edge K l r) {v₀ g : ℝ} (h0 : (v₀ = hi K r ∧ g = r) ∨ (r < g ∧ v₀ = bv K g)) {N : Set ℝ}
    (hN : N ∈ 𝓝 g) : ∀ᶠ v in 𝓝 v₀, ∀ q, r < q → bv K q = v → q ∈ N := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
  rcases h0 with ⟨rfl, rfl⟩ | ⟨hg, rfl⟩
  · have h2 : g < g + ε := by linarith
    filter_upwards [Iio_mem_nhds (hE.hi_lt h2)] with v hv q hq e
    have h3 := (hE.monoR.lt_iff_lt hq h2).1 (e ▸ hv)
    apply hb
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · set q₁ := max (g - ε) ((g + r) / 2) with hq₁
    have h1 : q₁ < g := max_lt (by linarith) (by linarith)
    have h2 : g < g + ε := by linarith
    have h3 : r < q₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    filter_upwards [Ioo_mem_nhds (hE.monoR h3 hg h1) (hE.monoR hg (hg.trans h2) h2)] with v hv q hq e
    have h4 := (hE.monoR.lt_iff_lt h3 hq).1 (e ▸ hv.1)
    have h5 := (hE.monoR.lt_iff_lt hq (hg.trans h2)).1 (e ▸ hv.2)
    apply hb
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (g - ε) ((g + r) / 2)]

theorem near_left (hE : Edge K l r) {v₀ g : ℝ} (h0 : (v₀ = lo K l ∧ g = l) ∨ (g < l ∧ v₀ = bv K g)) {N : Set ℝ}
    (hN : N ∈ 𝓝 g) : ∀ᶠ v in 𝓝 v₀, ∀ q, q < l → bv K q = v → q ∈ N := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
  rcases h0 with ⟨rfl, rfl⟩ | ⟨hg, rfl⟩
  · have h2 : g - ε < g := by linarith
    filter_upwards [Ioi_mem_nhds (hE.lt_lo h2)] with v hv q hq e
    have h3 := (hE.monoL.lt_iff_lt h2 hq).1 (e ▸ hv)
    apply hb
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · set q₁ := min (g + ε) ((g + l) / 2) with hq₁
    have h1 : g < q₁ := lt_min (by linarith) (by linarith)
    have h2 : g - ε < g := by linarith
    have h3 : q₁ < l := (min_le_right _ _).trans_lt (by linarith)
    filter_upwards [Ioo_mem_nhds (hE.monoL (h2.trans hg) hg h2) (hE.monoL hg h3 h1)] with v hv q hq e
    have h4 := (hE.monoL.lt_iff_lt (h2.trans hg) hq).1 (e ▸ hv.1)
    have h5 := (hE.monoL.lt_iff_lt hq h3).1 (e ▸ hv.2)
    apply hb
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (g + ε) ((g + l) / 2)]

end Near

theorem tendsto_shift (p y : ℝ) :
    Tendsto (fun z : ℂ => z + p) (𝓝[H] (y : ℂ)) (𝓝[H] ((y + p : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
  · have : Continuous fun z : ℂ => z + p := by fun_prop
    rw [ofReal_add]
    exact (this.tendsto _).mono_left nhdsWithin_le_nhds
  · show 0 < (z + p).im
    rw [add_im, ofReal_im, add_zero]; exact hz

theorem shift_mem {p : ℝ} {z : ℂ} (hz : z ∈ H) : z + p ∈ H := by
  show 0 < (z + p).im
  rw [add_im, ofReal_im, add_zero]; exact hz

namespace Cut

variable (h : Cut k s P l r p w' ω θ)
include h

theorem p_mem : p ∈ Icc (lo (Kc P) l) (hi (Kc P) r) := by
  have := h.blob.edge.lo_le_hi
  rcases h.side with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨this, le_rfl⟩
  · exact ⟨le_rfl, this⟩

theorem base (t : Bool) : bd (F s P t) p = ω t := by
  rcases h.side with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · rw [bd_hi h.ok h.blob h.sub h.mid t, h1]
  · rw [bd_lo h.ok h.blob h.sub h.mid t, h1]

/-- A property of the points beyond the trace at the images. -/
theorem good {N : Set ℝ} (hN : ∀ g ∈ s.G, ∀ᶠ q in 𝓝[≠] g, q ∈ N) {v₀ : ℝ} (hv₀ : v₀ ∈ J s P l r) :
    ∀ᶠ v in 𝓝[≠] v₀, ∀ q, Out l r q → bv (Kc P) q = v → q ∈ N := by
  have hE := h.blob.edge
  have hN' : ∀ g ∈ s.G, insert g N ∈ 𝓝 g := fun g hg => by
    have := hN g hg
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with q hq
    rcases eq_or_ne q g with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (hq hne)
  -- the right and the left side
  have hR : ∀ᶠ v in 𝓝[≠] v₀, ∀ q, r < q → bv (Kc P) q = v → q ∈ N := by
    rcases lt_or_ge v₀ (hi (Kc P) r) with h1 | h1
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with v hv q hq e
      exact absurd (e ▸ hE.hi_lt hq) (not_lt.2 (le_of_lt hv))
    · obtain ⟨g, hg, h2⟩ : ∃ g ∈ s.G, (v₀ = hi (Kc P) r ∧ g = r) ∨ (r < g ∧ v₀ = bv (Kc P) g) := by
        rcases h1.eq_or_lt with h1 | h1
        · exact ⟨r, rG h.blob h.sub, Or.inl ⟨h1.symm, rfl⟩⟩
        · obtain ⟨g, hg, rfl⟩ := hE.exists_hi h1
          exact ⟨g, (mem_J_iff h.blob (Or.inr hg)).1 hv₀, Or.inr ⟨hg, rfl⟩⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (near_right hE h2 (hN' g hg)), self_mem_nhdsWithin] with v hv hne q hq e
      rcases hv q hq e with rfl | h3
      · rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact absurd h2 hq.ne'
        · exact absurd (e.symm.trans h2.symm) hne
      · exact h3
  have hL : ∀ᶠ v in 𝓝[≠] v₀, ∀ q, q < l → bv (Kc P) q = v → q ∈ N := by
    rcases lt_or_ge (lo (Kc P) l) v₀ with h1 | h1
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with v hv q hq e
      exact absurd (e ▸ hE.lt_lo hq) (not_lt.2 (le_of_lt hv))
    · obtain ⟨g, hg, h2⟩ : ∃ g ∈ s.G, (v₀ = lo (Kc P) l ∧ g = l) ∨ (g < l ∧ v₀ = bv (Kc P) g) := by
        rcases h1.eq_or_lt with h1 | h1
        · exact ⟨l, lG h.blob h.sub, Or.inl ⟨h1, rfl⟩⟩
        · obtain ⟨g, hg, rfl⟩ := hE.exists_lo h1
          exact ⟨g, (mem_J_iff h.blob (Or.inl hg)).1 hv₀, Or.inr ⟨hg, rfl⟩⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (near_left hE h2 (hN' g hg)), self_mem_nhdsWithin] with v hv hne q hq e
      rcases hv q hq e with rfl | h3
      · rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact absurd h2 hq.ne
        · exact absurd (e.symm.trans h2.symm) hne
      · exact h3
  filter_upwards [hR, hL] with v h1 h2 q hq e
  rcases hq with hq | hq
  · exact h2 q hq e
  · exact h1 q hq e

theorem mono (t : Bool) : StrictMonoOn (bd (F s P t)) (J s P l r) := bd_mono h.ok h.blob h.sub h.mid t

theorem pJ : p ∈ J s P l r := Or.inl h.p_mem

/-- The heights near a point. -/
theorem heights {y : ℝ} (hy : y + p ∈ J s P l r) : ∀ᶠ u in 𝓝[≠] y,
    (w' false).heights k (bd (F s P false) (u + p) - ω false) =
      (w' true).heights k (bd (F s P true) (u + p) - ω true) := by
  have hE := h.blob.edge
  have hsh : Tendsto (fun u : ℝ => u + p) (𝓝[≠] y) (𝓝[≠] (y + p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add_const p).tendsto y).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu e
    exact hu (add_right_cancel e)
  have h1 := hsh.eventually (h.good (N := {q | (s.w false).heights k (s.b false q) = (s.w true).heights k (s.b true q)})
    h.ok.heights hy)
  have h2 := hsh.eventually (mem_nhdsWithin_of_mem_nhds ((isOpen_J h.ok h.blob h.sub).mem_nhds hy))
  have h3 : ∀ e : ℝ, ∀ᶠ v in 𝓝[≠] (y + p), v ≠ e := fun e => by
    rcases eq_or_ne (y + p) e with rfl | hne
    · exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)
  filter_upwards [h1, h2, hsh.eventually (h3 p), hsh.eventually (h3 (hi (Kc P) r)),
    hsh.eventually (h3 (lo (Kc P) l))] with u hu huJ h4 h5 h6
  generalize u + p = v at hu huJ h4 h5 h6
  rcases huJ with hv | ⟨q, ⟨hq, ho⟩, rfl⟩
  · have hvJ : v ∈ J s P l r := Or.inl hv
    rcases lt_or_gt_of_ne h4 with h7 | h7
    · have h8 : ∀ t, (w' t).heights k (bd (F s P t) v - ω t) = -(Real.pi / Real.sqrt k) := fun t => by
        refine h.midL t _ ?_ ?_
        · rw [sub_neg, ← h.base t]; exact h.mono t hvJ h.pJ h7
        · rw [sub_lt_sub_iff_right, ← bd_lo h.ok h.blob h.sub h.mid t]
          exact h.mono t (Or.inl ⟨le_rfl, hE.lo_le_hi⟩) hvJ (lt_of_le_of_ne hv.1 (Ne.symm h6))
      rw [h8, h8]
    · have h8 : ∀ t, (w' t).heights k (bd (F s P t) v - ω t) = Real.pi / Real.sqrt k := fun t => by
        refine h.midR t _ ?_ ?_
        · rw [sub_pos, ← h.base t]; exact h.mono t h.pJ hvJ h7
        · rw [sub_lt_sub_iff_right, ← bd_hi h.ok h.blob h.sub h.mid t]
          exact h.mono t hvJ (Or.inl ⟨hE.lo_le_hi, le_rfl⟩) (lt_of_le_of_ne hv.2 h5)
      rw [h8, h8]
  · have h8 : ∀ t, (w' t).heights k (bd (F s P t) (bv (Kc P) q) - ω t) = (s.w t).heights k (s.b t q) := fun t => by
      rw [bd_out h.ok h.blob h.sub t hq ho, h.out t _ ((out_iff h.ok h.blob h.sub t hq).2 ho)]
    rw [h8, h8]
    exact hu q ho rfl

end Cut

end IGBlueprint.Lib.N11_1FinStpLeg
