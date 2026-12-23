import IGBlueprint.Lib.N72_8FinHeldDefs

/-!
# Node 72.8: `GoStep'`

`SeenP.mono`, `Held'.mono`: fewer tests. `goInner'_of`: the half over the half-plane is G2. `goStep'_of`: **`GoStep'` from G2 and `GoReal'`.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {C : Set Sample} {p : ConeProfile} {S S' : WalkTests} {x : DiskPair} {s : Side} {X : Curve} {t : ℝ}

theorem SeenP.mono (hS : ∀ b u, S b u ⊆ S' b u) (h : SeenP p S x s X t) : SeenP p S' x s X t := by
  obtain ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, q⟩ := h
  exact ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, hS _ _ p13, q⟩

theorem Held'.mono (hS : ∀ b u, S b u ⊆ S' b u) (h : Held' C p S x s X) : Held' C p S' x s X :=
  ⟨h.simple, h.half, h.inner, fun t ht y hy => (h.real t ht y hy).mono hS⟩

theorem full_inter {k : ℝ} (h : Full k S) (h' : Full k S') : Full k fun b u => S b u ∩ S' b u := fun b u hb hu hk => (h b u hb hu hk).and (h' b u hb hu hk)

/-- **`GoInner'`** is G2. -/
theorem goInner'_of (h : GoOfRid) : GoInner' := fun p hp _ C hC =>
  ⟨fun _ _ => univ, fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _, univ, ae_of_all _ fun _ => mem_univ _, fun x _ y _ s X Y hX hY U e t ht v hv e1 hh hU =>
    h p hp C hC x y s X Y hX.simple hY.simple U e t ht v hv e1 hh hU (hX.inner t ht) (hY.inner v hv)⟩

/-- **`GoStep'`** from its halves. (ADAPTED COPY of `goStep_of`.) -/
theorem goStep'_of_halves (h1 : GoInner') (h2 : GoReal') : GoStep' := by
  intro p hp hr C hC
  obtain ⟨S, hS, A, hA, k1⟩ := h1 p hp hr C hC
  obtain ⟨S', hS', A', hA', k2⟩ := h2 p hp hr
  refine ⟨fun b u => S b u ∩ S' b u, full_inter hS hS', A ∩ A', hA.and hA', ?_⟩
  intro x hx y hy s X Y hX hY U e t ht v hv e1 _ hU
  have hne : ∀ r ∈ Icc (0:ℝ) 1, r ≠ t → X.run t ≠ X.run r := fun r hr' h h' => h (hX.simple (Ioo_subset_Icc_self ht) hr' h').symm
  rcases N7_3Fin.closed_cases (hX.half.2.2 ⟨t, Ioo_subset_Icc_self ht, rfl⟩) with h | h | ⟨z, h⟩
  · exact k1 x hx.1 y hy.1 s X Y (hX.mono fun _ _ => inter_subset_left) (hY.mono fun _ _ => inter_subset_left) U e t ht v hv e1 h hU
  · exact absurd (h.trans hX.half.2.1.symm) (hne 1 ⟨zero_le_one, le_rfl⟩ ht.2.ne')
  · refine k2 C x hx.2 y hy.2 s X Y (hX.mono fun _ _ => inter_subset_right) (hY.mono fun _ _ => inter_subset_right) U e t ht v hv e1 ⟨z, fun h0 => ?_, h.symm⟩ hU
    refine hne 0 ⟨le_rfl, zero_le_one⟩ ht.1.ne (h.trans (Eq.trans ?_ hX.half.1.symm))
    rw [h0]; exact congrArg pt Complex.ofReal_zero

/-- **`GoStep'` from G2 and `GoReal'`.** -/
theorem goStep'_of (h1 : GoOfRid) (h2 : GoReal') : GoStep' := goStep'_of_halves (goInner'_of h1) h2

end IGBlueprint.Lib.N72_8Fin
