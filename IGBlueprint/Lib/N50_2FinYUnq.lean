import IGBlueprint.Lib.N50_2FinZGen
import IGBlueprint.Lib.N32_3FinPa

/-!
# Node 50.2, step `LowStep`: the walls at a point are determined by the contour

`wls_uniq`: two lists of marks of one contour, both with all dyadic points, give the same walls at a common point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N50_2Fin.LastZ
open IGBlueprint.Lib.N32_1Fin (World)
open IGBlueprint.Lib.N34_5Fin (wls Geo)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S S' : Set ℂ} {c : Contour} {T : ℂ → ℝ}

theorem world_sub (W : World k e e' S) (h : S' ⊆ S) : World k e e' S' :=
  ⟨W.flow, fun u hu => W.nL u (h hu), fun u hu => W.nR u (h hu), fun u hu => W.alt u (h hu), fun u hu v hv => W.cL u (h hu) v (h hv),
    fun u hu v hv => W.cR u (h hu) v (h hv), fun u hu v hv => W.oL u (h hu) v (h hv), fun u hu v hv => W.oR u (h hu) v (h hv),
    fun u hu v hv => W.neL u (h hu) v (h hv), fun u hu v hv => W.neR u (h hu) v (h hv), fun u hu v hv => W.mL u (h hu) v (h hv),
    fun u hu v hv => W.mR u (h hu) v (h hv)⟩

theorem full_sub (F : N32_2Fin.Full e e' S c T) (h : S' ⊆ S) (hd : dyadicSeeds ⊤ ⊆ S') : N32_2Fin.Full e e' S' c T :=
  ⟨⟨F.thru.cont, by
      rw [dense_iff_inter_open]
      rintro O hO ⟨t, ht⟩
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO t ht
      obtain ⟨_, ⟨a1, a2⟩, u, hu, rfl⟩ := F.thru.dense.inter_open_nonempty (Ioo (t - ε) t) isOpen_Ioo ⟨t - ε / 2, by constructor <;> linarith⟩
      obtain ⟨_, ⟨b1, b2⟩, v, hv, rfl⟩ := F.thru.dense.inter_open_nonempty (Ioo t (t + ε)) isOpen_Ioo ⟨t + ε / 2, by constructor <;> linarith⟩
      have huv : T u < T v := a2.trans b1
      have hc := (F.cell u hu v hv ((F.thru.lt u hu v hv).2 huv)).1
      have hne : (interior (c.η '' Icc (T u) (T v))).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro h0
        rw [h0, closure_empty] at hc
        exact (hc ▸ mem_image_of_mem c.η (left_mem_Icc.2 huv.le) : c.η (T u) ∈ (∅ : Set ℂ))
      obtain ⟨w, hw, hwd⟩ := N32_1Fin.dense_dy.inter_open_nonempty _ isOpen_interior hne
      obtain ⟨r, hr, e⟩ := interior_subset hw
      have e1 := F.once w (h (hd hwd)) r e
      refine ⟨r, hb ?_, w, hd hwd, e1.symm⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2],
    fun u hu v hv => F.thru.lt u (h hu) v (h hv), fun u hu => F.thru.val u (h hu)⟩, F.area, F.zero, fun u hu => F.once u (h hu), fun u hu v hv => F.cell u (h hu) v (h hv)⟩

/-- **The walls at a common point.** -/
theorem wls_uniq (h2 : 2 < k) {q q' : ℕ → ℂ} {L R L' R' : ℕ → Ray} (G : Geo k q L R c) (G' : Geo k q' L' R' c) (hD : dyadicSeeds ⊤ ⊆ range q)
    (hD' : dyadicSeeds ⊤ ⊆ range q') {i j : ℕ} (h : q i = q' j) : wls (L i) (R i) = wls (L' j) (R' j) := by
  obtain ⟨E, E', W, F, hE, hE'⟩ := G.world
  obtain ⟨f, f', V, P, hf, hf'⟩ := G'.world
  have s1 : insert (q i) (dyadicSeeds ⊤) ⊆ range q := insert_subset (mem_range_self i) hD
  have s2 : insert (q i) (dyadicSeeds ⊤) ⊆ range q' := insert_subset (h ▸ mem_range_self j) hD'
  obtain ⟨u1, u2⟩ := N32_3Fin.pastStep k E E' f f' _ (world_sub W s1) (world_sub V s2) (subset_insert _ _) c _ c _
    (full_sub F s1 (subset_insert _ _)) (full_sub P s2 (subset_insert _ _)) (q i) (mem_insert _ _) rfl
  obtain ⟨D, hA⟩ := W.alt _ (mem_range_self i)
  obtain ⟨n, hn⟩ := hE i
  obtain ⟨m, hm⟩ := hE' i
  obtain ⟨n', hn'⟩ := hf j
  obtain ⟨m', hm'⟩ := hf' j
  have hA' := hA
  rw [u1, u2, h] at hA'
  rw [wls_wl W hD F hn hm (G.many h2 i .right) hA, wls_wl V hD' P hn' hm' (G'.many h2 j .right) hA', u1, u2, h]

end IGBlueprint.Lib.N50_2Fin.LowY
