import IGBlueprint.Lib.N18_1FinDisc
import IGBlueprint.Lib.N5_4FinPt
import InteractingSLE.Foundations.Loewner.YuanShift
import InteractingSLE.Foundations.SLE.SpaceFilling.HitFinal
import InteractingSLE.Spec.Supplement.Aux61Tools

/-!
# Node 18.1: the pocket of a point about to be swallowed

`Pkt W η T z`: the point `z`, off the trace `η`, is swallowed exactly at the time `T`, and the trace
covers the real line. `pkt η T z` is its pocket. The whole boundary of the pocket is on the trace up
to time `T`; in the chart of a time `q < T` the boundary points which are not between the images of
the two ends of the hull belong to the trace after `q`.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open InteractingSLE InteractingSLE.YuanCharacterisation
open IGBlueprint.Lib.N5_4Fin (Alive)

namespace IGBlueprint.Lib.N18_1Fin

/-- The image of the last living real point on the left. -/
def lEnd (W : ℝ → ℝ) (q : ℝ) : ℝ :=
  sSup {c : ℝ | ∃ y : ℝ, y < 0 ∧ Alive W (y : ℂ) q ∧ c = (fwdMap W q (y : ℂ)).re}

/-- The image of the first living real point on the right. -/
def rEnd (W : ℝ → ℝ) (q : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ y : ℝ, 0 < y ∧ Alive W (y : ℂ) q ∧ c = (fwdMap W q (y : ℂ)).re}

/-- The point `z` is swallowed exactly at the time `T` by a trace covering the real line. -/
structure Pkt (W : ℝ → ℝ) (η : ℝ → ℂ) (T : ℝ) (z : ℂ) : Prop where
  hW : Continuous W
  hW0 : W 0 = 0
  tr : IsLoewnerTrace W η
  cover : ∀ x : ℝ, ∃ t, 0 ≤ t ∧ η t = x
  hT : 0 < T
  mem : z ∈ fwdHull W T
  out : ∀ q, 0 ≤ q → q < T → z ∉ fwdHull W q
  off : z ∉ η '' Icc 0 T

/-- The pocket. -/
def pkt (η : ℝ → ℂ) (T : ℝ) (z : ℂ) : Set ℂ := connectedComponentIn (H \ η '' Icc 0 T) z

namespace Pkt

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ} {z : ℂ} (P : Pkt W η T z)
include P

theorem mem_H : z ∈ H := P.mem.1

theorem cont : ContinuousOn η (Ici 0) := P.tr.2.1

theorem compact (t : ℝ) : IsCompact (η '' Icc 0 t) := P.tr.isCompact_image t

theorem base : z ∈ H \ η '' Icc 0 T := ⟨P.mem_H, P.off⟩

theorem self : z ∈ pkt η T z := mem_connectedComponentIn P.base

theorem sub : pkt η T z ⊆ H \ η '' Icc 0 T := connectedComponentIn_subset _ _

theorem open_base : IsOpen (H \ η '' Icc 0 T) := QuantumZipper.isOpen_H.sdiff (P.compact T).isClosed

theorem isOpen : IsOpen (pkt η T z) := P.open_base.connectedComponentIn

theorem conn : IsPreconnected (pkt η T z) := isPreconnected_connectedComponentIn

theorem subset_of {S : Set ℂ} (hS : IsPreconnected S) (hSsub : S ⊆ H \ η '' Icc 0 T) {v : ℂ}
    (hv : v ∈ S) (hvU : v ∈ pkt η T z) : S ⊆ pkt η T z := by
  have h1 := connectedComponentIn_eq hvU
  unfold pkt at *
  rw [h1]
  exact hS.subset_connectedComponentIn hv hSsub

theorem bounded : Bornology.IsBounded (pkt η T z) := by
  have h := P.mem
  rw [P.tr.2.2 T P.hT.le] at h
  have hc : closure (η '' Icc 0 T) = η '' Icc 0 T := (P.compact T).isClosed.closure_eq
  rcases h.2 with h1 | h1
  · rw [hc] at h1; exact absurd h1 P.off
  · rwa [hc] at h1

theorem subset_hull : pkt η T z ⊆ fwdHull W T := fun v hv => by
  rw [P.tr.2.2 T P.hT.le]
  refine ⟨(P.sub hv).1, Or.inr ?_⟩
  rw [(P.compact T).isClosed.closure_eq, ← connectedComponentIn_eq (show v ∈ connectedComponentIn _ z from hv)]
  exact P.bounded

theorem out_hull {q : ℝ} (hq : 0 ≤ q) (hqT : q < T) : pkt η T z ⊆ H \ fwdHull W q := by
  obtain ⟨R, hR0, hR⟩ := (P.compact q).isBounded.subset_ball_lt 0 0
  have hc : ContinuousOn η (Icc 0 q) := P.cont.mono Icc_subset_Ici_self
  have h1 := P.out q hq hqT
  rw [P.tr.2.2 q hq] at h1 ⊢
  refine YuanCharacterisation.subset_H_diff_fillH_of_isPreconnected hR0 hc
    (fun u hu => by simpa using hR (mem_image_of_mem _ hu)) P.conn (fun v hv => (P.sub hv).1) ?_ P.self
    ⟨P.mem_H, h1⟩
  exact disjoint_left.2 fun v hv h => (P.sub hv).2 (image_mono (Icc_subset_Icc_right hqT.le) h)

theorem after {s : ℝ} (hs : 0 ≤ s) : η s ∉ pkt η T z := by
  intro h
  rcases mem_image_or_notMem_closure_of_mem_fwdHull P.tr P.hW P.hW0 P.hT.le (P.subset_hull h) with h1 | h1
  · exact (P.sub h).2 h1
  · exact h1 (subset_closure (mem_image_of_mem _ hs))

theorem bdry_H {p : ℂ} (hp : p ∈ closure (pkt η T z)) (hpU : p ∉ pkt η T z) (hpH : p ∈ H) :
    p ∈ η '' Icc 0 T := by
  by_contra h
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 P.open_base p ⟨hpH, h⟩
  obtain ⟨v, hv, hvp⟩ := Metric.mem_closure_iff.1 hp r hr
  exact hpU (P.subset_of (convex_ball p r).isPreconnected hb (mem_ball'.2 hvp) hv (mem_ball_self hr))

theorem bdry_real {x : ℝ} (hp : (x : ℂ) ∈ closure (pkt η T z)) : (x : ℂ) ∈ η '' Icc 0 T := by
  by_contra h
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (P.compact T).isClosed.isOpen_compl _ h
  have hhalf : ball (x : ℂ) r ∩ H ⊆ pkt η T z := by
    obtain ⟨v, hv, hvp⟩ := Metric.mem_closure_iff.1 hp r hr
    refine P.subset_of ((convex_ball _ r).inter (convex_halfSpace_im_gt 0)).isPreconnected
      (fun u hu => ⟨hu.2, hb hu.1⟩) ⟨mem_ball'.2 hvp, (P.sub hv).1⟩ hv
  obtain ⟨t, ht, htx⟩ := P.cover x
  have hc := P.cont t ht
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hd⟩ := hc r hr
  obtain ⟨u, hu, huK⟩ := P.tr.exists_mem_diff P.hW P.hW0 ht (show t < t + δ / 2 by linarith)
  have h0 : (0 : ℝ) ≤ u := ht.trans hu.1.le
  have h1 := hd (show u ∈ Ici 0 from h0) (by rw [Real.dist_eq, abs_of_pos (by linarith [hu.1])]; linarith [hu.2])
  rw [htx] at h1
  exact P.after h0 (hhalf ⟨h1, huK.1.1⟩)

/-- The whole boundary of the pocket is on the trace up to the closing time. -/
theorem bdry {p : ℂ} (hp : p ∈ closure (pkt η T z)) (hpU : p ∉ pkt η T z) : p ∈ η '' Icc 0 T := by
  have hpi : 0 ≤ p.im := closure_minimal (t := {w : ℂ | 0 ≤ w.im}) (fun w hw => (show 0 < w.im from (P.sub hw).1).le)
    (isClosed_le continuous_const continuous_im) hp
  rcases hpi.eq_or_lt with h | h
  · have e : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [← h])
    rw [e] at hp ⊢
    exact P.bdry_real hp
  · exact P.bdry_H hp hpU h

end Pkt

end IGBlueprint.Lib.N18_1Fin
