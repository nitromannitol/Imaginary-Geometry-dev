import IGBlueprint.Lib.N37_3Carry
import IGBlueprint.Lib.N37_3MushE

/-! Choose a single cap, as a function of the stopped record. Its mean need only be a
version of the conditional law on the corresponding disjoint piece. A pointwise comparison
of two Green potentials on the intersection of arbitrary patched stage sets is unnecessary. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Cy

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Ed IGBlueprint.Lib.N37_3Kl
open IGBlueprint.Lib.N37_3Gr IGBlueprint.Lib.N37_3Rs IGBlueprint.Lib.N37_3K0
open IGBlueprint.Lib.N37_3Gm (chartS)

/-- The correction is specified by its pairings against compactly supported tests. -/
def Correction (a : Stage) (w g : ℂ → ℝ) : Prop :=
  Harmonic H g ∧ ∀ φ : HTest, ∫ z, g z * φ z =
    ∫ z, (greenPotV (chartS a).1 (chartS a).dom (lapDen w)
      ((chartS a).2.1 z) - w ((chartS a).2.1 z)) * φ z

def corrected (d : RootData) (v : ℂ → ℝ) (a : Stage) (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  meanK d.k d.word a z + (v - d.word.mean d.k) ((chartS a).2.1 z) + g z

/-- Deterministic boundary and energy input, required only for a stop strictly inside
the cap on the continuous reference stage. -/
def Carries (d : RootData) (v : ℂ → ℝ) (E : Exhaust d.I) (w : ℕ → ℂ → ℝ) : Prop :=
  ∀ (j : ℕ) (b : Stage), AllCont b → d.trace b →
    ∀ s : ℝ≥0, s < exit b (E.N j).inner → (s : ℝ≥0∞) < b.life →
      ∀ g, Correction (stopped b s) (w j) g →
        d.carried v (stopped b s) s (corrected d v (stopped b s) g)

theorem cap_means {d : RootData} {v : ℂ → ℝ} (hd : d.valid v)
    {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j)) :
    ∃ M : ℕ → Stage → ℂ → ℝ, ∀ j a, Harmonic H (M j a) ∧
      (∃ g, Correction a (w j) g ∧ M j a = corrected d v a g) ∧
      gffLaw hWin (potF (meanK d.k d.word) (w j) (v - d.word.mean d.k - w j) a) =
        gffLaw hWin (M j a) := by
  have hU : Harmonic H (v - d.word.mean d.k) := fun z hz =>
    (hd.2.2.2.2.2.2.1 z hz).sub (N37_3A.harmonic_mean d.word d.k z hz)
  choose M hm hg hp using fun (j : ℕ) (a : Stage) =>
    exists_paired_potF (Mn := meanK d.k d.word) a (harmonic_meanK d.k d.word a)
      hU (hw j).1 (hw j).2.1
  refine ⟨M, fun j a => ⟨hm j a, ?_, gffLaw_congr_int fun φ => (hp j a φ).symm⟩⟩
  obtain ⟨g, h1, h2, h3⟩ := hg j a
  exact ⟨g, ⟨h1, h2⟩, h3⟩

theorem choose_cap {I : Set ℝ} (E : Exhaust I) :
    ∃ J : Stage → ℕ,
      (∀ j a, a ∈ disjointed (fun i => capA (E.N i).inner.edge.trace) j → j = J a) ∧
      ∀ j a, a ∈ capA (E.N j).inner.edge.trace → a ∈ capA (E.N (J a)).inner.edge.trace := by
  let A : ℕ → Set Stage := fun i => capA (E.N i).inner.edge.trace
  have hm : ∀ i, MeasurableSet (A i) := fun i =>
    measurableSet_capA (N37_3.isCompact_trace _).isClosed
  obtain ⟨J, -, hJ⟩ := exists_first_mem (disjointed A) (MeasurableSet.disjointed hm)
  refine ⟨J, fun j a ha => ?_, fun j a ha => ?_⟩
  · by_contra hn
    exact Set.disjoint_left.1 (disjoint_disjointed A hn) ha (hJ j a ha)
  · have hmem : a ∈ ⋃ i, disjointed A i := by
      rw [iUnion_disjointed]
      exact mem_iUnion.2 ⟨j, ha⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    exact disjointed_subset A _ (hJ i a hi)

/-- For the cap chosen by the stopped record the original time is still before exit.
In particular the stopped stage is continuous, even at finite lifetime of the glue. -/
theorem selected_carried {d : RootData} {v : ℂ → ℝ} {E : Exhaust d.I}
    {w : ℕ → ℂ → ℝ} (hdet : Carries d v E w)
    {Mj : ℕ → Stage → ℂ → ℝ}
    (hg : ∀ j a, ∃ g, Correction a (w j) g ∧ Mj j a = corrected d v a g)
    {J : Stage → ℕ}
    (hJ : ∀ j a, a ∈ capA (E.N j).inner.edge.trace → a ∈ capA (E.N (J a)).inner.edge.trace)
    {b : ℕ → Stage} (hc : ∀ j, AllCont (b j)) (ht : ∀ j, d.trace (b j))
    (hcon : Consistent b (fun j => exit (b j) (E.N j).inner))
    (hl : ∀ j, (exit (b j) (E.N j).inner : ℝ≥0∞) < (b j).life)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < (glueSt b (fun j => exit (b j) (E.N j).inner)).life) :
    let a := stopped (glueSt b (fun j => exit (b j) (E.N j).inner)) s
    AllCont a ∧ d.carried v a a.life.toNNReal (Mj (J a) a) := by
  intro a
  obtain ⟨m, hm⟩ := exists_lt_of_lt_life hs
  have hiff : ∀ j, s < exit (b j) (E.N j).inner ↔ a ∈ capA (E.N j).inner.edge.trace := by
    intro j
    obtain ⟨-, hhit, hno⟩ := exit_spec (ht j) (hc j).2 (E.valid j).1
      (inner_flat_subset (E.valid j) (E.flat j))
    refine lt_iff_stopped_glue hcon (N37_3.isCompact_trace _).isClosed ?_ (hc m).2 hm hhit hno
    exact ⟨_, Set.mem_image_of_mem _ unitInterval.zero_mem⟩
  let j := J a
  have hj : s < exit (b j) (E.N j).inner := (hiff j).2 (hJ m a ((hiff m).1 hm))
  have he : a = stopped (b j) s := stopped_glue hcon hj
  obtain ⟨g, hcorr, hM⟩ := hg j a
  change AllCont a ∧ d.carried v a a.life.toNNReal (Mj j a)
  rw [hM, he, stopped_life]
  rw [he] at hcorr
  exact ⟨allCont_stopped (hc j) s, hdet j _ (hc j) (ht j) s hj
    (lt_trans (ENNReal.coe_lt_coe.2 hj) (hl j)) g hcorr⟩

end IGBlueprint.Lib.N37_3Cy
