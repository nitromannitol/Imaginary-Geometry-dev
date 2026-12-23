import IGBlueprint.Lib.N77_5FinPrdFgoLns
import IGBlueprint.Lib.N77_5FinPrdFgoAcc
import IGBlueprint.Lib.N77_5FinPrdFgoFil

/-!
# 77.5, the product clause: geometry given the first path (`FirstGeo`)

The disk of the second ribbon misses the first path `X` (its stubs, and its middle, which runs in the first ribbon), so it lies in one lens `l`
of `X` (`Cfg.exists_lens`). The pair `X'`, `Y'` made of the stubs and the models has the same stubs and the same integer, so the lifts of `X`
and `X'` agree on the stubs (`stubs_shift`). On the lift of `Y'` the model starts at a contact of the inner stub with its translate and ends at one
of the outer stub (`inner_ends`, `outer_ends`). The lift of the model in `l` is the one of these contacts (`Cfg.shift_eq`), so they are the two
ends of `l` (`Cfg.ends_eq`), and the model comes to them in the chart of `l`: this gives the two accesses. Near the flanks: `Sgo.near_of`.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5FinFst.Len

namespace Fgo

variable {A D E F : Curve} {x x' : DirectedPair} {a b a' b' : Passage} {n : ℤ} {T U T' U' σ₁ σ₂ : ℝ} {θ₁ θ₂ t : ℝ → ℝ} {l : Lens} {C : Ribbon}

/-- **The ribbon in the chart of its lens.** -/
theorem Cfg.sits (hC : C.valid) (he : endsFull C) (H : Cfg A D E C.model F C.outer x x' a b a' b' n T U T' U' σ₁ σ₂ θ₁ θ₂ t)
    (hl : l.incident a (a.translate 1)) (hsub : C.outer ⊆ pt '' l.physical)
    (hm : ∀ σ ∈ Ioo σ₁ σ₂, deck n (b'.pos (N29_5Fin.lt σ)) ∈ points l.dom) :
    ChordChart (lensMap l) (pt '' l.physical) C.entry C.exit ∧ C.access (lensMap l) (pt 0) (pt 0) ∧ C.access (lensMap l) pole pole := by
  obtain ⟨e0, e1, -⟩ := H.ends_eq hl hm
  have hf := chart_ext H.ho hl
  have z0 : pt 0 ∈ closure half := N17_2Chart.pt_zero_mem
  have z1 : pole ∈ closure half := N17_2Chart.pole_mem
  have hval : ∀ {σ : ℝ}, expPacked (pt (lineArc (deck n ∘ b'.pos) σ)) = ex b' σ := fun {σ} => ex_shift b' n σ
  obtain ⟨φ, hφ, hfac⟩ := N77_3Fin.Sup.factor hf hC.1.1 hsub
  obtain ⟨y, hy, y0, y1⟩ := near_ends hC he H.tm.h12 (fun σ hσ => (H.tm.tm σ hσ).1) H.tm.t0 H.tm.t1
  -- the points of the model in the chart of the lens
  have key : ∀ σ ∈ Ioo σ₁ σ₂, l.chart (φ (y σ)) = pt (lineArc (deck n ∘ b'.pos) σ) := by
    intro σ hσ
    have h1 := subset_closure (H.run_room hm hσ)
    rw [← N77_5Second.room_closed l hl.1] at h1
    obtain ⟨ζ, hζ, hζe⟩ := h1
    have h2 : lensMap l ζ = ex b' σ := by show expPacked (l.chart ζ) = _; rw [hζe, hval]
    have h3 : ζ ∈ half := by
      by_contra hn
      exact N77_3Fin.Sup.ext_out hf hζ hn (by rw [h2]; exact hsub (H.run_O hσ))
    have h4 : lensMap l (φ (y σ)) = ex b' σ := by rw [hfac _ (subset_closure (hy σ hσ).1), (hy σ hσ).2, (H.tm.tm σ hσ).2]
    rw [hf.1.2.2.1.injOn (hφ.up (hy σ hσ).1) h3 (h4.trans h2.symm), hζe]
  -- an end
  have fin : ∀ {p : Sph} {σ : ℝ} {L : Filter ℝ} [L.NeBot], p ∈ closure half → σ ∈ unitInterval → L ≤ 𝓝 σ → (∀ᶠ s in L, s ∈ Ioo σ₁ σ₂) →
      Tendsto y L (𝓝 p) → l.chart p = pt (lineArc (deck n ∘ b'.pos) σ) → φ p = p := by
    intro p σ L _ hp hσ hL hev hyp hep
    have a1 : Tendsto y L (𝓝[closure half] p) := tendsto_nhdsWithin_iff.2 ⟨hyp, hev.mono fun s hs => subset_closure (hy s hs).1⟩
    have a2 : Tendsto (fun s => φ (y s)) L (𝓝 (φ p)) := (hφ.cont p hp).tendsto.comp a1
    have hφp : φ p ∈ closure half := hφ.maps hp
    have a3 : Tendsto (fun s => φ (y s)) L (𝓝[closure half] (φ p)) :=
      tendsto_nhdsWithin_iff.2 ⟨a2, hev.mono fun s hs => subset_closure (hφ.up (hy s hs).1)⟩
    have a4 : Tendsto (fun s => l.chart (φ (y s))) L (𝓝 (l.chart (φ p))) := (hl.1.2.2.1 _ hφp).tendsto.comp a3
    have a5 : Tendsto (fun s => pt (lineArc (deck n ∘ b'.pos) s)) L (𝓝 (pt (lineArc (deck n ∘ b'.pos) σ))) :=
      (deck_line H.pb' n σ hσ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hL, hev.mono fun s hs => Ioo_subset_Icc_self (H.mem01 hs)⟩)
    have a6 := tendsto_nhds_unique (a4.congr' (hev.mono fun s hs => key s hs)) a5
    exact hl.1.2.2.2.1.injOn hφp hp (a6.trans hep.symm)
  have f0 : φ (pt 0) = pt 0 := fin (L := 𝓝[>] σ₁) z0 H.tm.h1 nhdsWithin_le_nhds (Ioo_mem_nhdsGT H.tm.h12) y0 e0
  have f1 : φ pole = pole := fin (L := 𝓝[<] σ₂) z1 H.tm.h2 nhdsWithin_le_nhds (Ioo_mem_nhdsLT H.tm.h12) y1 e1
  have g0 := access_fac hf hφ hfac z0
  have g1 := access_fac hf hφ hfac z1
  rw [f0] at g0
  rw [f1] at g1
  refine ⟨⟨hf, ?_, ?_⟩, g0, g1⟩
  · rw [← hC.1.2.1, ← hfac _ z0, f0]
  · rw [← hC.1.2.2, ← hfac _ z1, f1]

end Fgo

open Fgo in
/-- **5. Geometry given the first path.** -/
theorem firstGeo : FirstGeo := by
  intro A D j x B C hd hk hr hmid
  obtain ⟨hB, hC, -, hCf, hBC, hR, hBe, hBx, E, F, hE, hF, hEe, hFe, hk'⟩ := hr
  have hAD : Disjoint A.trace D.trace := hd.mono (trace_fill A) (trace_fill' D)
  have hCo := hC.1.1.1.2.1
  have hBA : Disjoint B.outer A.trace := hR.mono subset_union_left subset_union_left
  have hBD : Disjoint B.outer D.trace := hR.mono subset_union_left subset_union_right
  have hCA : Disjoint C.outer A.trace := hR.mono subset_union_right subset_union_left
  have hCD : Disjoint C.outer D.trace := hR.mono subset_union_right subset_union_right
  obtain ⟨n, T, U, T', U', θ₁, θ₂, S, S', s₁, s₂⟩ := stubs_shift hd hk hk'
  have ho := hk.2.2.2.2.2.2.2
  have ho' := hk'.2.2.2.2.2.2.2
  have hBm : B.model.openTrace ⊆ B.outer := hB.2.2.2.2.2.2.2.trans hB.2.1
  have hCm : C.model.openTrace ⊆ C.outer := hC.2.2.2.2.2.2.2.trans hC.2.1
  have mB : ∀ u ∈ Ioo T U, ex (heldLift x.1) u ∈ B.outer := outer_mid ho.1 S hmid
  have mB' := model_mid (by rw [hB.2.2.2.2.2.1, hBe]) (by rw [hB.2.2.2.2.2.2.1, hBx]) hB.2.2.2.2.1 ho'.1 S' hBm
  obtain ⟨σ₁, σ₂, t, tm⟩ := join_times (by rw [hEe, hC.2.2.2.2.2.1]) (by rw [hC.2.2.2.2.2.2.1, hFe]) hC.2.2.2.2.1 ho'.2.1
  -- the ends of the second ribbon and the fillings
  have cl : ∀ {u : Sph}, u ∈ closure half → C.chart u ∈ closure C.outer := fun {u} hu => by
    rw [N77_3Fin.closure_eq hC.1.1]; exact mem_image_of_mem _ hu
  have c0 : C.model.start ∈ closure C.outer := by rw [hC.2.2.2.2.2.1, ← hC.1.2.1]; exact cl N17_2Chart.pt_zero_mem
  have c1 : C.model.finish ∈ closure C.outer := by rw [hC.2.2.2.2.2.2.1, ← hC.1.2.2]; exact cl N17_2Chart.pole_mem
  have i0 : C.model.start ∈ innerFill A := by rw [hC.2.2.2.2.2.1, ← hEe]; exact hE (N14_2Fin.finish_mem E)
  have i1 : C.model.finish ∈ outerFill D := by rw [hC.2.2.2.2.2.2.1, ← hFe]; exact hF (N14_2Fin.start_mem F)
  have o0 : Disjoint C.outer (fil A pole) := fil_off hCo.2.isPreconnected hCA c1 fun h => Set.disjoint_left.1 hd h i1
  have o1 : Disjoint C.outer (fil D (pt 0)) := fil_off hCo.2.isPreconnected hCD c0 fun h => Set.disjoint_left.1 hd i0 h
  have tA : A.trace ⊆ ((A.join B.model).join D).trace := by
    rw [trace_ex ho'.1, ← S'.trA]; exact image_mono (Icc_subset_Icc_right S'.mT.2.le)
  have tD : D.trace ⊆ ((A.join B.model).join D).trace := by
    rw [trace_ex ho'.1, ← S'.trD]; exact image_mono (Icc_subset_Icc_left S'.mU.1.le)
  have H : Cfg A D E C.model F C.outer x ((A.join B.model).join D, (E.join C.model).join F) _ _ _ _ n T U T' U' σ₁ σ₂ θ₁ θ₂ t :=
    { ho := ho, ho' := ho', S := S, S' := S', s₁ := s₁, s₂ := s₂, tm := tm, opn := hCo.1, con := hCo.2.isPreconnected, sub := hCm
      off := by
        rw [Set.disjoint_left, trace_ex ho.1]
        rintro _ hp ⟨u, hu, rfl⟩
        rcases S.cases mB hu with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · exact Set.disjoint_left.1 hCA hp h
        · exact Set.disjoint_left.1 hBC h hp
        · exact Set.disjoint_left.1 hCD hp h
      c₁ := inner_ends ho' S' tm hCo.2.isPreconnected hCm tA hAD (fun u hu => Set.disjoint_left.1 hBA (mB' u hu)) hE o0 c0 i0
      c₂ := outer_ends ho' S' tm hCo.2.isPreconnected hCm tD hAD (fun u hu => Set.disjoint_left.1 hBD (mB' u hu)) hF o1 c1 i1
      tip := hk'.2.2.2.2.1
      sepF := fun σ hσ h => Set.disjoint_left.1 hd (trace_fill A h) (hF (tm.post σ hσ)) }
  obtain ⟨l, hl, hsub, m, hm⟩ := H.exists_lens
  obtain rfl := H.shift_eq hl hm
  obtain ⟨h1, h2, h3⟩ := H.sits hC hCf.1 hl hsub hm
  refine ⟨l, ⟨hl, (H.ends_eq hl hm).2.2⟩, h1, hsub, h2, h3, fun u hu z hb ha => ?_⟩
  -- the lens does not meet the stubs
  have hG : Disjoint (pt '' l.physical) (A.trace ∪ D.trace) := by
    have hX : A.trace ∪ D.trace ⊆ x.1.trace := by
      rw [trace_ex ho.1, ← S.trA, ← S.trD]
      exact union_subset (image_mono (Icc_subset_Icc_right S.mT.2.le)) (image_mono (Icc_subset_Icc_left S.mU.1.le))
    refine Disjoint.mono_right hX ?_
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine gap_off ho ?_
    obtain ⟨w', -, hdom⟩ := hl.2.1
    rw [hdom] at hw
    exact connectedComponentIn_subset _ _ hw
  exact Sgo.near_of hC.1.1 h1.1 hsub hG hCf.2.2 hu hb ha

end IGBlueprint.Lib.N77_5FinPrd
