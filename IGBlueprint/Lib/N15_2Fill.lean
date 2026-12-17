import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N15_3Once
import InteractingSLE.Spec.Supplement.BR6Proof
import InteractingSLE.Spec.Sec5.Aux61CptThm

/-!
# Node 15.2: the filled shore

IG.tex 7171-7180: for `b ≤ d = crit K`, the counterflow weights are legal and IG I, Theorem 1.4
makes the right ray a connector. In Leo's library this step is Theorem BR6, sufficiency
(`Theorem14.BR6Proof.ae_visit_of_conditions`, supplement p. 610, used there in the proof of
Theorem 1.4).
- For `k > 4`, an integrated evolution of an ordered word with admissible left group ends,
  admissible right group ends before `z`, and right cumulative weights `≤ k/2 - 4` on the
  intervals meeting `(z, ∞)` visits `z` almost surely.
- For the adjacent word `(a; b)` these conditions are `-2 < a`, `-2 < b` and `b ≤ crit K`.
- Theorem 1.3 of IG I enters as `Sec5.Aux61Cpt.theorem13Statement_of_cptCover`.

* `mem_trace_of_eta`: a point of the trace of a generated stage is on its path.
* **`visit_right`**: for `b ≤ crit K` and `x > 0`, `∀ᵐ c ∂adjLaw K a b, realPt x ∈ c.trace`.
* **`visit_left`**: the mirror image with `a`, through `N15_3.chordal_swap`.
* **`hfill`**, **`n15_2`**: the frozen statement of node 15.2, through `N15_2.assemble`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_2Fill

open IGBlueprint IGBlueprint.Lib.N15_3

/-- **A point of the trace of a generated stage lies on its path.** -/
theorem mem_trace_of_eta {a : Stage} (hg : a.generated) {t0 : ℝ≥0} {z : ℂ} (ht0 : a.η t0 = z) :
    pt z ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace := by
  have hgood := PathMeasurable.good_of_generated hg
  have ht0' : (0 : ℝ) ≤ t0 := t0.2
  have hlt : (t0 : ℝ) / (1 + t0) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  set u0 : unitInterval := ⟨(t0 : ℝ) / (1 + t0), by positivity, hlt.le⟩ with hu0def
  have hq : (t0 : ℝ) / (1 + t0) / (1 - (t0 : ℝ) / (1 + t0)) = t0 := by
    field_simp
    ring
  rw [N15_3G1Cut.trace_ofRaw]
  refine ⟨u0, ?_⟩
  rw [PathMeasurable.raw_apply, if_pos hgood]
  show (if (t0 : ℝ) / (1 + t0) < 1 then
    pt (a.η ((t0 : ℝ) / (1 + t0) / (1 - (t0 : ℝ) / (1 + t0))).toNNReal) else a.endPoint) = _
  rw [if_pos hlt, hq, Real.toNNReal_coe, ht0]

theorem rhoL_adj (a b : ℝ) (i : Fin (Word.adjacent a b).left.length) :
    (Word.adjacent a b).ρL i = a := by
  rcases i with ⟨k, hk⟩
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  rfl

theorem rhoR_adj (a b : ℝ) (i : Fin (Word.adjacent a b).right.length) :
    (Word.adjacent a b).ρR i = b := by
  rcases i with ⟨k, hk⟩
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  rfl

theorem sum_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) (c : ℝ) (hf : ∀ i, f i = c)
    (s : Finset (Fin n)) (hs : s.Nonempty) : ∑ i ∈ s, f i = c := by
  subst hn
  obtain ⟨i, hi⟩ := hs
  have : s = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ => Subsingleton.elim j i⟩
  rw [this, Finset.sum_singleton, hf]

/-- **The right shore is visited** at every fixed point when `b ≤ crit K` (IG.tex 7171-7180;
BR6 sufficiency in Leo's library). -/
theorem visit_right {K a b : ℝ} (hK : 4 < K) (ha : -2 < a) (hb : -2 < b) (hbc : b ≤ crit K)
    {x : ℝ} (hx : 0 < x) : ∀ᵐ c ∂adjLaw K a b, realPt x ∈ c.trace := by
  have hK0 : 0 < K := by linarith
  set w := Word.adjacent a b with hwdef
  have hw : w.ordered := N6_3.ordered_adjacent a b
  obtain ⟨e, X, hR', -, -⟩ : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK0 hw)
  have hch := N6_3.chordal_eq_raw hK0 hw hR'
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hR'
  have : IsProbabilityMeasure e.law := hEv.1
  have hη : ∀ᵐ ω ∂e.law, InteractingSLE.IsGeneratingTrace (fun t => (X ω).W t) (X ω).life
      (X ω).η := hae.mono fun ω hω => hω.2.1
  have hL1 : w.left.length = 1 := rfl
  have hR1 : w.right.length = 1 := rfl
  have h1 : InteractingSLE.Theorem14.GW0.LeftGroupEndsAdmissible w.xL w.ρL := fun j _ => by
    rw [sum_one hL1 w.ρL a (rhoL_adj a b) (Finset.univ.filter fun i => i ≤ j) ⟨j, by simp⟩]
    exact ha
  have h2 : InteractingSLE.Theorem14.BR6.RightAdmissibleBefore w.xR w.ρR x := fun m _ _ => by
    rw [sum_one hR1 w.ρR b (rhoR_adj a b) (Finset.univ.filter fun i => i ≤ m) ⟨m, by simp⟩]
    exact hb
  have h3 : InteractingSLE.Theorem14.BR6.RightLowBeyond K w.xR w.ρR x := by
    intro p hp _
    have hp0 : p = 0 := by
      rcases hp with hp | ⟨i, hi⟩
      · exact hp
      · rw [← hi, N15_2.xR_adj]
    have i0 : Fin w.right.length := ⟨0, by rw [hR1]; exact Nat.one_pos⟩
    rw [sum_one hR1 w.ρR b (rhoR_adj a b) (Finset.univ.filter fun i => w.xR i ≤ p)
      ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [N15_2.xR_adj, hp0]⟩⟩]
    exact hbc
  have hzR : ∃ i, w.xR i < x :=
    ⟨⟨0, by rw [hR1]; exact Nat.one_pos⟩, by rw [N15_2.xR_adj]; exact hx⟩
  have hv := InteractingSLE.Theorem14.BR6Proof.ae_visit_of_conditions
    InteractingSLE.Sec5.Aux61Cpt.theorem13Statement_of_cptCover.{0} hK hx hw
    (by rw [hL1]; exact Nat.one_pos) hzR hEv.2 hη h1 h2 h3
  show ∀ᵐ c ∂chordal K w, realPt x ∈ c.trace
  rw [hch]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hXm).aemeasurable
    (measurableSet_mem_trace' (realPt x))).2 ?_
  filter_upwards [hv, hae] with ω hω hg
  obtain ⟨t, -, ht⟩ := hω
  exact mem_trace_of_eta hg.2 ht

theorem swap_adjacent (a b : ℝ) : (Word.adjacent b a).swap = Word.adjacent a b := by
  simp [Word.swap, Word.adjacent]

/-- **The left shore is visited** at every fixed point when `a ≤ crit K`: the mirror image. -/
theorem visit_left {K a b : ℝ} (hK : 4 < K) (ha : -2 < a) (hb : -2 < b) (hac : a ≤ crit K)
    {x : ℝ} (hx : x < 0) : ∀ᵐ c ∂adjLaw K a b, realPt x ∈ c.trace := by
  have hK0 : 0 < K := by linarith
  have hr := visit_right (a := b) (b := a) hK hb ha hac (x := -x) (by linarith)
  have hsw := chordal_swap hK0 (N6_3.ordered_adjacent b a)
  rw [swap_adjacent] at hsw
  show ∀ᵐ c ∂chordal K (Word.adjacent a b), x ∈ c.realTrace
  rw [hsw]
  refine (ae_map_iff (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable
    (measurableSet_mem_trace' (realPt x))).2 ?_
  filter_upwards [hr] with c hc
  have hsub : ({-x} : Set ℝ) ⊆ c.realTrace := Set.singleton_subset_iff.2 hc
  have := realTrace_cmap hsub
  exact this (show -x ∈ ({-x} : Set ℝ) from rfl)

/-- **The filled clause** of node 15.2 at every fixed point (the input `hfill` of
`N15_2.assemble`). -/
theorem hfill {K a b : ℝ} (hK : narrow K) (ha : -2 < a) (hb : -2 < b) :
    ∀ s : Side, s.select a b ≤ crit K → ∀ x : ℝ, x ∈ s.ray →
      ∀ᵐ c ∂adjLaw K a b, realPt x ∈ c.trace := by
  intro s hs x hx
  cases s with
  | left =>
    have hx' : x < 0 := by
      have : 0 < -1 * x := hx
      linarith
    exact visit_left hK.1 ha hb hs hx'
  | right =>
    have hx' : 0 < x := by
      have : 0 < 1 * x := hx
      linarith
    exact visit_right hK.1 ha hb hs hx'

/-- **Node 15.2.** -/
theorem n15_2 (K a b : ℝ) (hK : narrow K) (ha : -2 < a) (hb : -2 < b) :
    ∀ s : Side, let r := s.select a b
      (r ≤ crit K → ∀ᵐ c ∂adjLaw K a b, s.physicalRay ⊆ c.trace) ∧
      (crit K < r → ∀ z ∈ s.physicalRay, ∀ᵐ c ∂adjLaw K a b, z ∉ c.trace) :=
  N15_2.assemble K a b hK ha hb (hfill hK ha hb)

end IGBlueprint.Lib.N15_2Fill
