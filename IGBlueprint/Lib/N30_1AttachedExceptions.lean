import IGBlueprint.Lib.N30_1IsolatedExceptions
import IGBlueprint.Lib.N30_1AttachedChart

/-! All single simple disk arcs attached to the circle, including
arbitrary interior endpoints and intermediate contacts, satisfy the
geometric finite-exception statement with a strict extended disk chart. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1AttachedExceptions

/-- Finite arc networks with connected spherical complement hull and
finitely many pairwise intersections have genuine finite-exception charts. -/
theorem finiteExceptions_connected_disk_network {n : ℕ} {c : Fin n → Curve}
    {V : Window} (hV : smoothBoundary V) (hVD : points V = D)
    (w : Fin n → ℝ → ℂ) (hwc : ∀ i, ContinuousOn (w i) (Icc 0 1))
    (hwi : ∀ i, InjOn (w i) (Icc 0 1))
    (hwD : ∀ i, arc (w i) ⊆ closedBall (0 : ℂ) 1)
    (hpair : ∀ i j, i ≠ j → (arc (w i) ∩ arc (w j)).Finite)
    (hconn : IsConnected (discᶜ ∪ pt '' (⋃ i, arc (w i))))
    (hrecord : ∀ i s t, 0 ≤ s → s < t → t ≤ 1 →
      ((c i).part s t).Simple ∧ pt ⁻¹' ((c i).part s t).openTrace = arcInt (N30_1Disk.sub (w i) s t))
    {A : Set ℂ} (hA : IsComp (points V \ ⋃ i, arc (w i)) A) :
    finiteExceptions c V A := by
  have hA' : IsComp (D \ ⋃ i, arc (w i)) A := hVD ▸ hA
  obtain ⟨F,hF⟩ := N30_1AttachedChart.exists_extended_of_connected_arc_union w hwc hwi hconn hA'
  have hAc : IsCompact (closure A) :=
    (isBounded_ball.subset ((SphereTopology.isComp_subset hA').trans sdiff_subset)).isCompact_closure
  have hD : circularDomain D := by
    refine ⟨0,Fin.elim0,Fin.elim0,(fun i => i.elim0),(fun i => i.elim0),?_⟩
    simp
  have hwV (i : Fin n) : arc (w i) ⊆ closure (points V) := by
    rw [hVD]
    change arc (w i) ⊆ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero]
    exact hwD i
  exact N30_1IsolatedExceptions.finiteExceptions_of_finite_intersections hV w hwc hwi hwV hpair hrecord
    hA hAc hD hF

/-- A single simple arc attached anywhere to the disk boundary has the
actual finite-exception charts for every face. -/
theorem finiteExceptions_single_attached_arc {c : Curve} {w : ℝ → ℂ} {V : Window}
    (hV : smoothBoundary V) (hVD : points V = D)
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hwD : arc w ⊆ closedBall (0 : ℂ) 1)
    (hatt : (sphere (0 : ℂ) 1 ∩ arc w).Nonempty)
    (hrecord : ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
      (c.part s t).Simple ∧ pt ⁻¹' (c.part s t).openTrace = arcInt (N30_1Disk.sub w s t))
    {A : Set ℂ} (hA : IsComp (points V \ arc w) A) :
    finiteExceptions (fun _ : Fin 1 => c) V A := by
  have hA' : IsComp (D \ arc w) A := hVD ▸ hA
  obtain ⟨F,hF⟩ := N30_1AttachedChart.exists_extended_of_attached_arc hwc hwi hatt hA'
  have hAc : IsCompact (closure A) :=
    (isBounded_ball.subset ((SphereTopology.isComp_subset hA').trans sdiff_subset)).isCompact_closure
  have hD : circularDomain D := by
    refine ⟨0,Fin.elim0,Fin.elim0,(fun i => i.elim0),(fun i => i.elim0),?_⟩
    simp
  have hwV : arc w ⊆ closure (points V) := by
    rw [hVD]
    change arc w ⊆ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero]
    exact hwD
  refine N30_1IsolatedExceptions.finiteExceptions_of_finite_intersections hV (fun _ : Fin 1 => w)
    (fun _ => hwc) (fun _ => hwi) (fun _ => hwV)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => hrecord) ?_ hAc hD hF
  rw [iUnion_const]
  exact hA

end IGBlueprint.Lib.N30_1AttachedExceptions
