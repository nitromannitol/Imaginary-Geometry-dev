import IGBlueprint.Lib.N50_2FinZSma

/-!
# Node 50.2, step `LastStep`: the marks at the place of the target

`Plm`: rays `A`, `B` from the place `p` with the marks of the contour: `p` is one of the marks, or it is a `Hub`. `place_ae`: they exist, with one list
of marks for each pair of labels. `markStep : MarkStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw Fit fld trv J Once)
open IGBlueprint.Lib.N32_3Fin (ctr)

variable {K k : ℝ} {u p : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {e e' : ℂ → PlaneRay} {A B : Ray}

/-- **The rays from the place**: the place is a mark, or it is a new point with small disks. -/
def Plm (k : ℝ) (q : ℕ → ℂ) (L R : ℕ → Ray) (c : Contour) (e e' : ℂ → PlaneRay) (p : ℂ) (A B : Ray) : Prop :=
  (∃ m, q m = p ∧ A = L m ∧ B = R m) ∨
    ∃ x y D 𝒱, Hub k e e' (range q) c c.through p x y D 𝒱 ∧ A = x.sequence ∧ B = (y.addIndex (-D)).sequence

/-- The marks with the place. -/
theorem Plm.marks {d : Host} {a : ℕ} (P : Plm d.k q L R d.c e e' p A B) (G : Gen d.k q L R d.c e e') (h2 : 2 < d.k) (hq : distinctDense q)
    (hD : dyadicSeeds ⊤ ⊆ range q) (ha : q a = d.z) (hw : wls (L a) (R a) = d.b.walls d.i) :
    ∃ q' L' R' a' b', Mk (pnt d p A B) q' L' R' a' b' ∧ Wo d.k (wls A B) := by
  rcases P with ⟨m, rfl, rfl, rfl⟩ | ⟨x, y, D, 𝒱, H, rfl, rfl⟩
  · exact ⟨q, L, R, a, m, ⟨⟨hq, hD, mem_range_self m⟩, G.geo, ha, rfl, hw, rfl⟩, wo_geo h2 G.geo hD m⟩
  · obtain ⟨s, g⟩ := H.gen G h2 hq
    exact ⟨_, _, _, a + 1, 0, ⟨s, g, ha, rfl, hw, rfl⟩, wo_geo h2 g s.dy 0⟩

/-- **The place of the target**, for one host. -/
theorem place_det {d : Host} {a b : ℕ} (M : Mk d q L R a b) (G : Gen d.k q L R d.c e e') (h2K : 2 < d.k) (hc : d.clean) (hu : u ∈ H)
    (ho : Once (upF d) u) (hn : Nst (upF d) u) : ∃ A B, Plm d.k q L R d.c e e' (plc d u) A B := by
  by_cases hp : plc d u ∈ range q
  · obtain ⟨m, hm⟩ := hp
    exact ⟨_, _, .inl ⟨m, hm, rfl, rfl⟩⟩
  obtain ⟨g, N⟩ : ∃ g, N36_2Fin.Lnk (upF d) d.inC (N36_2Fin.fw d.c d.z) (N36_2Fin.vis d.C d.z) g := by
    have := N36_2Fin.link M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.z] at this; exact this
  have hf : Extended d.inC half (N36_2Fin.vis d.C d.z) := by
    have := (N36_2Fin.disk_data M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)).1
    rw [M.z] at this; exact this
  obtain ⟨h, h1, h2, h3⟩ := exists_homeo hf.1 (hf.2.mono subset_closure) (N36_2Fin.pole_vis d.z)
  obtain ⟨T, hT⟩ := G.full.area.2.1 (plc d u)
  have once : ∀ r, d.c.η r = plc d u → r = T := fun r hr => once_plane M h2K hc hu ho hr hT
  have hth : d.c.through (plc d u) = T := by
    have : d.c.η ⁻¹' {plc d u} = {T} := by ext r; exact ⟨fun h => once r h, fun h => by rw [mem_singleton_iff.1 h]; exact hT⟩
    rw [Contour.through, this, csInf_singleton]
  have P : Pin (range q) d.c d.c.through (plc d u) := ⟨hp, by rw [hth]; exact hT, fun t ht => (once t ht).trans hth.symm⟩
  have S : Sm d.c (d.c.through (plc d u)) (plc d u) := (hn.nsc N (N36_2Fin.pole_vis d.z) h1 h2 hu (plc_mem hc hu).1 P.once).sm
  obtain ⟨x, y, D, 𝒱, H⟩ := exists_hub G h2K M.sites.dy P S
  exact ⟨_, _, .inr ⟨x, y, D, 𝒱, H, rfl, rfl⟩⟩

/-- **The marks at the place of a fixed target.** For each pair of labels one list of marks, all typical. -/
theorem place_ae (I : Inp) (hK : narrow K) (hu : u ∈ H) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hR : Rays K z L R) {i j : ℕ} (hzw : z i ≠ z j) :
    ∃ (q : ℕ → ℂ) (L' R' : ℕ → PlaneField → Ray) (a b : ℕ), Sites q (z j) ∧ (∀ m, Two (dual K) (q m) (L' m) (R' m)) ∧ q a = z i ∧ q b = z j ∧
      L' a = L i ∧ R' a = R i ∧ L' b = L j ∧ R' b = R j ∧ ∀ᵐ h ∂N28_4Fin.plaw (N28_4Fin.sd (dual K)), (hst K z L R h i j).clean →
        ∃ e e', Mk (hst K z L R h i j) q (L' · h) (R' · h) a b ∧ Gen (dual K) q (L' · h) (R' · h) (ctr (dual K) h) e e' ∧
          ∃ A B, Plm (dual K) q (L' · h) (R' · h) (ctr (dual K) h) e e' (plc (hst K z L R h i j) u) A B := by
  have hk := flw hK.1
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  have h2K := N48_1Fin.dual_wide hK
  have ho : ∀ᵐ g ∂J K, Once (N36_2Fin.plainFill K g) u ∧ Nst (N36_2Fin.plainFill K g) u := by
    obtain ⟨z, hz, i, hi⟩ := exists_inHalf_mem hu
    filter_upwards [hF.dense z hz, nst_ae I hK hu] with g h1 h2
    exact ⟨hi ▸ h1.1 i, h2⟩
  obtain ⟨q, L', R', a, b, hq, hT, ha, hb', e1, e2, e3, e4⟩ := exists_pair hk hzw (hR.two i) (hR.two j)
  refine ⟨q, L', R', a, b, hq, hT, ha, hb', e1, e2, e3, e4, ?_⟩
  filter_upwards [gen_ae I.h343 I.h344 hk hq.dense hq.dy hT, N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i),
    N36_2Fin.ae_fit I.h343 I.h344 hK.1 (hR.two i) ho] with h ⟨e, e', G⟩ t1 t2 hc
  have M : Mk (hst K z L R h i j) q (L' · h) (R' · h) a b := by
    refine ⟨hq, G.geo, ha, hb', ?_, ?_⟩
    · show wls (L' a h) (R' a h) = _
      rw [e1, e2]; rfl
    · show wls (L' b h) (R' b h) = _
      rw [e3, e4]; rfl
  have h3 : upF (hst K z L R h i j) = N36_2Fin.plainFill K (hst K z L R h i j).g := t1 _ ⟨hc.2.1, hc.2.2.1⟩
  have h4 := t2 _ ⟨hc.2.1, hc.2.2.1⟩
  obtain ⟨A, B, P⟩ := place_det M G h2K hc hu (h3 ▸ h4.1) (h3 ▸ h4.2)
  exact ⟨e, e', M, G, A, B, P⟩

end LastZ

open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N32_3Fin (ctr)

/-- **The marks at the place of the target.** -/
theorem markStep : MarkStep := by
  intro I K hK u hu z L R hR
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hzw : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
    rw [hzw]; exact lt_irrefl _
  obtain ⟨q, L', R', a, b, hq, -, ha, -, -, -, -, -, h⟩ := LastZ.place_ae I hK hu hR hzw
  filter_upwards [h] with h h1 hc
  obtain ⟨e, e', M, G, A, B, P⟩ := h1 hc
  obtain ⟨q', L'', R'', a', b', M', W⟩ := P.marks (d := hst K z L R h i j) G (N48_1Fin.dual_wide hK) hq.dense hq.dy M.z M.wz
  exact ⟨A, B, q', L'', R'', a', b', M', W⟩

end IGBlueprint.Lib.N50_2Fin
