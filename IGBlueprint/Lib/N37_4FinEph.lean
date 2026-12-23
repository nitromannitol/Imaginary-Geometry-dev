import IGBlueprint.Lib.N37_4FinEphTail
import IGBlueprint.Lib.N37_4FinEphSeg
import IGBlueprint.Lib.N37_4FinEphAux

/-!
# Node 37.4: the path after the stop

`endPath`: the statement `EndPath`. The chord `b` runs through the image of `d` on a clock `θ` (`launch_clk`), the image of `d` in the chart at `t` is the
path of `a` after `t` on a clock `g` (`tail_clk`), and the path of `a` is the ray on the clock `σ`. Before the edge of the inner cap of `N` the chord `d`
is in the open inner cap of `N₁` with its base, so `a` has not yet met the edge at the time `T'` (`lt_edge`). The two curves agree at the times at which
`d` is in the open half-plane; these are dense (`dns`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N28_2P2 (Inlay launchOf)
open IGBlueprint.Lib.StrongMarkov (GoodSt)

local notation "I" => unitInterval

namespace Eph

/-- The chord `a` after the time `t` does not meet the edge while its fresh part is in the smaller cap. -/
theorem off_edge {ρ : ℝ} {e : PlaneRay} {i : Chx} {T T' : ℝ} {a : Stage} {t : ℝ≥0} {σ : ℝ → ℝ} (hi : i.Ok) (hsT : (i.s : ℝ) < T) (ha : a ∈ GoodSt)
    (hP : PClk ρ e i T T' a t σ) (ht : 0 < t) (hz2 : ∀ z ∈ closure (kcap i.h i.a₁) ∩ H, a.unzip t z ∈ kcap i.h i.a₂) {w : ℂ}
    (hw : w ∈ kcap i.h i.a₁ ∪ Complex.ofReal '' Ioo (-(i.a₁ : ℝ)) i.a₁) : pt (a.η (σ T').toNNReal) ≠ a.zipChart t (pt w) := fun h => by
  have ha2 : (0:ℝ) < i.a₂ := hi.h₁.trans hi.h₂
  have hoff : ∀ z ∈ kcap i.h i.a₂, pt z ≠ pt (a.η (σ T').toNNReal) := fun z hz h1 =>
    off_arc hi.hh ha2 (Or.inl hz) (h1 ▸ hP.last)
  have hH : a.η (σ T').toNNReal ∈ H := (hP.ride T' ⟨hsT.trans hP.lt, le_rfl⟩).1.2
  have hwc : pt w ∈ closure half := by
    rcases hw with hw | ⟨x, -, rfl⟩
    · exact subset_closure ⟨w, hw.1, rfl⟩
    · exact frontier_subset_closure (N17_2Far.pt_real_mem x)
  have hwH : w ∉ H := fun h1 => by
    have h2 : w ∈ kcap i.h i.a₁ := hw.resolve_right (by
      rintro ⟨x, -, rfl⟩
      have h3 : (0:ℝ) < ((x : ℝ) : ℂ).im := h1
      simp at h3)
    rw [(LiftedFuture.zipChart_spec ha ht).2 w h1] at h
    exact hoff _ (hz2 w ⟨subset_closure h2, h1⟩) h.symm
  have hpast : pt (a.η (σ T').toNNReal) ∈ pt '' (a.η '' Icc 0 t) := by
    by_contra h1
    refine hwH (N53_4Fin.inner ha ht hwc ?_)
    rw [← h]
    exact ⟨⟨_, hH, rfl⟩, h1⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := hpast
  have hsub : Icc (i.s : ℝ) T ⊆ Icc i.s T' := Icc_subset_Icc le_rfl hP.lt.le
  obtain ⟨y, hy, hyr⟩ := intermediate_value_Icc hsT.le (hP.cont.mono hsub) (show (r : ℝ) ∈ Icc (σ i.s) (σ T) from
    ⟨by rw [hP.zero]; exact r.2, by rw [hP.stop]; exact hr.2⟩)
  have hyr' : (σ y).toNNReal = r := by rw [hyr, Real.toNNReal_coe]
  rcases hy.1.eq_or_lt with h2 | h2
  · rw [← h2, hP.zero, Real.toNNReal_zero] at hyr'
    rw [← hyr', ha.1.1.1] at h1
    rw [← OnePoint.coe_injective h1] at hH
    exact lt_irrefl (0:ℝ) hH
  · exact hoff _ (kcap_lt hi.hh hi.h₁ hi.h₂ (hyr' ▸ hP.first y ⟨h2, hy.2⟩)) h1

/-- **The chord `b` up to the edge**: it stays in the image of the smaller cap, and its clock on `d` stops before the end. -/
theorem lt_edge {N N₁ : Nest} (hN : N.valid) (hN₁ : N₁.valid) {τ : ℂ → ℂ} {β : ℂ → ℝ} {V K : Set ℂ} {z : ℂ} (hI : Inlay N₁ V z τ β) {b d : Curve}
    (hbc : halfChord b) (hd : d.Simple) (hdc : halfChord d)
    (hK : K ⊆ closure (points N₁.inner.inside)) (hKe : ∀ w ∈ K, pt w ∉ N₁.inner.edge.trace)
    (hcov : value '' (b.through N.inner.edge.trace).trace ⊆ τ '' K) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {θ : ℝ → ℝ}
    (h1 : ∀ x ∈ Ico 0 r, θ x ∈ Ico (0 : ℝ) 1)
    (h2 : ∀ x ∈ Icc 0 r, value (b.run x) = τ (value (d.run (θ x))) ∧ value (d.run (θ x)) ∈ closure (points N₁.inner.inside))
    (h3 : d.run (θ r) ∈ N₁.inner.edge.trace) :
    0 < b.firstTime N.inner.edge.trace ∧ b.firstTime N.inner.edge.trace < r ∧
      ∀ x ∈ Icc 0 (b.firstTime N.inner.edge.trace), ∃ w ∈ K, d.run (θ x) = pt w ∧ value (b.run x) = τ w := by
  set S := b.firstTime N.inner.edge.trace with hS
  have hSI : S ∈ I := N4_1.firstTime_mem b _
  have hEc : IsClosed N.inner.edge.trace := (N37_3.isCompact_trace _).isClosed
  have hKK : closure (points N₁.inner.inside) ⊆ closure (points N₁.outer.inside) := by
    have h4 : ∀ A : Cap, closure (points A.inside) = pt ⁻¹' closure (onSphere A.inside) := fun A =>
      OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image _
    rw [h4, h4]
    exact N4_1Chain.clos_inner_sub hN₁
  -- the values of `b`
  have hval : ∀ x ∈ Icc 0 S, ∃ w ∈ K, τ w = value (b.run x) := fun x hx => by
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ I, S * u = x := by
      rcases hSI.1.eq_or_lt with h | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mul_zero]; exact le_antisymm hx.1 (h ▸ hx.2)⟩
      · exact ⟨x / S, ⟨div_nonneg hx.1 h.le, (div_le_one h).2 hx.2⟩, mul_div_cancel₀ _ h.ne'⟩
    obtain ⟨w, hw, he⟩ := hcov ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨w, hw, he.trans ?_⟩
    rw [← hux]
    exact congrArg value (N1_1.part_run b hSI hu)
  have key : ∀ x ∈ Icc 0 S, x ≤ r → value (d.run (θ x)) ∈ K ∧ value (b.run x) = τ (value (d.run (θ x))) := fun x hx hxr => by
    obtain ⟨w, hw, he⟩ := hval x hx
    obtain ⟨h4, h5⟩ := h2 x ⟨hx.1, hxr⟩
    have h6 : w = value (d.run (θ x)) := hI.inj (hKK (hK hw)) (hKK h5) (he.trans h4)
    exact ⟨h6 ▸ hw, h4⟩
  have hSr : S < r := by
    by_contra hc
    obtain ⟨h4, -⟩ := key r ⟨hr.1.le, not_lt.1 hc⟩ le_rfl
    refine hKe _ h4 ?_
    have h5 : d.run (θ r) ≠ pole := fun h => by
      rw [h] at h3
      refine hN₁.1.2.2.2.2.2.2.2 (frontier_subset_closure ?_)
      rw [N4_1.frontier_of_valid hN₁.1]
      exact Or.inl h3
    rw [N17_2Chart.pt_value h5]
    exact h3
  refine ⟨lt_of_le_of_ne hSI.1 fun h => ?_, hSr, fun x hx => ?_⟩
  · have h4 : b.run S ∈ N.inner.edge.trace := N28_2P2b.first_hit hEc (hSr.trans hr.2)
    rw [← h, show b.run 0 = realPt 0 from hbc.1] at h4
    rcases N4_1Chain.real_edge hN.1 h4 with h5 | h5
    · exact hN.1.1.ne' h5
    · exact hN.1.2.1.ne h5
  · obtain ⟨h4, h5⟩ := key x hx (hx.2.trans hSr.le)
    have h6 := h1 x ⟨hx.1, hx.2.trans_lt hSr⟩
    refine ⟨_, h4, (N17_2Chart.pt_value fun h => ?_).symm, h5⟩
    exact h6.2.ne (hd ⟨h6.1, h6.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hdc.2.1.symm))

end Eph

open Eph in
/-- **The path after the stop**: `EndPath` holds. -/
theorem endPath : EndPath := by
  intro q ρ v C N i e T T' a t σ b d τ β hv hN hflat hi hsT ha hP hχ heta _ _ hb hbc hd hdc hpath hI hτN hτ hcov hz2 hseg
  have hg : a ∈ GoodSt := ha.2
  have hN₁ : i.N₁.valid := hi.valid₁
  have hVH : τ '' H ⊆ H := by
    rintro _ ⟨z, hz, rfl⟩; exact N4_1.inside_le_hWin hN.2.1 (hτN hz)
  have hsT' : (i.s : ℝ) < T' := hsT.trans hP.lt
  have ms : (i.s : ℝ) ∈ Icc (i.s : ℝ) T' := ⟨le_rfl, hsT'.le⟩
  have mT : T ∈ Icc (i.s : ℝ) T' := ⟨hsT.le, hP.lt.le⟩
  have mT' : T' ∈ Icc (i.s : ℝ) T' := ⟨hsT'.le, le_rfl⟩
  have ht : 0 < t := by
    have h1 := hP.mono ms mT hsT
    rw [hP.zero, hP.stop] at h1
    exact_mod_cast h1
  -- the two clocks
  obtain ⟨r, hr, θ, θc, θm, θ0, θI, θv, θe⟩ := launch_clk hN₁ hI hVH hb hbc hseg
  have hK : kcap i.h i.a₁ ∪ Complex.ofReal '' Ioo (-(i.a₁ : ℝ)) i.a₁ ⊆ closure (points i.N₁.inner.inside) := by
    have h1 := N27_1Fin.kcap_region hi.hh hi.h₁
    have h2 : points i.N₁.inner.inside = kcap i.h i.a₁ := N27_1Fin.points_win h1.op
    rw [h2, h1.bd]
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact Or.inl (Or.inl hz)
    · exact Or.inr ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  obtain ⟨hS0, hSr, hw⟩ := lt_edge hN hN₁ hI hbc hd hdc hK (fun w hw => off_arc hi.hh hi.h₁ hw) hcov hr θI θv θe
  obtain ⟨Φ, g, K, gc, gm, g0, g1, grun⟩ := tail_clk hg ht hd hdc hpath
  set S := b.firstTime N.inner.edge.trace with hS
  have hSI : S ∈ I := N4_1.firstTime_mem b _
  have m0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, hS0.le⟩
  have mS : S ∈ Icc 0 S := ⟨hS0.le, le_rfl⟩
  have hSs : Icc 0 S ⊆ Icc 0 r := Icc_subset_Icc le_rfl hSr.le
  have θIc : ∀ x ∈ Icc 0 S, θ x ∈ Ico (0:ℝ) 1 := fun x hx => θI x ⟨hx.1, hx.2.trans_lt hSr⟩
  have θI' : ∀ x ∈ Icc 0 S, θ x ∈ I := fun x hx => ⟨(θIc x hx).1, (θIc x hx).2.le⟩
  have θs : StrictMonoOn θ (Icc 0 S) := fun x hx y hy hxy => by
    refine lt_of_le_of_ne (θm (hSs hx) (hSs hy) hxy.le) fun h => hxy.ne ?_
    have hne : ∀ z ∈ Icc 0 S, z ∈ I ∧ b.run z ≠ pole := fun z hz => by
      have hz1 : z ∈ I := ⟨hz.1, hz.2.trans hSI.2⟩
      exact ⟨hz1, fun h1 => (hz.2.trans_lt (hSr.trans hr.2)).ne (hb hz1 ⟨zero_le_one, le_rfl⟩ (h1.trans hbc.2.1.symm))⟩
    refine hb (hne x hx).1 (hne y hy).1 ?_
    rw [← N17_2Chart.pt_value (hne x hx).2, ← N17_2Chart.pt_value (hne y hy).2, (θv x (hSs hx)).1, (θv y (hSs hy)).1, h]
  let G : ℝ → ℝ := fun x => g (θ x)
  have Gc : ContinuousOn G (Icc 0 S) := gc.comp (θc.mono hSs) θI'
  have Gm : StrictMonoOn G (Icc 0 S) := fun x hx y hy hxy => gm (θI' x hx) (θI' y hy) (θs hx hy hxy)
  have G0 : G 0 = Φ t := by show g (θ 0) = _; rw [θ0, g0]
  have Grun : ∀ x ∈ Icc 0 S, a.path.run (G x) = a.zipChart t (d.run (θ x)) := fun x hx => grun _ (θI' x hx)
  -- the clock of the ray
  have σ0 : ∀ y ∈ Icc (i.s : ℝ) T', 0 ≤ σ y := fun y hy => hP.zero ▸ hP.mono.monotoneOn ms hy hy.1
  let A : ℝ → ℝ := fun y => Φ (σ y).toNNReal
  have Am : StrictMonoOn A (Icc (i.s : ℝ) T') := fun x hx y hy hxy =>
    K.mono ((Real.toNNReal_lt_toNNReal_iff_of_nonneg (σ0 x hx)).2 (hP.mono hx hy hxy))
  have AT : A T = Φ t := by show Φ (σ T).toNNReal = _; rw [hP.stop, Real.toNNReal_coe]
  have hlt : G S < A T' := by
    by_contra hc
    have h1 : A T' ∈ Icc (G 0) (G S) := ⟨by rw [G0, ← AT]; exact Am.monotoneOn mT mT' hP.lt.le, not_lt.1 hc⟩
    obtain ⟨x, hx, hxA⟩ := intermediate_value_Icc hS0.le Gc h1
    obtain ⟨w, hwK, hwd, -⟩ := hw x hx
    refine off_edge hi hsT hg hP ht hz2 hwK ?_
    rw [← hwd, ← Grun x hx, hxA]
    exact (K.run _).symm
  have hex : ∀ x ∈ Icc 0 S, ∃ y ∈ Icc T T', A y = G x := fun x hx => by
    have h1 : Φ t ≤ G x := G0 ▸ Gm.monotoneOn m0 hx hx.1
    have h2 : G x < Φ (σ T').toNNReal := (Gm.monotoneOn hx mS hx.2).trans_lt hlt
    have h3 : 0 ≤ Φ t := by rw [← K.zero]; exact K.mono.monotone zero_le
    obtain ⟨p, hp⟩ := K.surj (G x) ⟨h3.trans h1, h2.trans (K.lt _)⟩
    rw [← hp] at h1 h2
    have h4 : (p : ℝ) ∈ Icc (σ T) (σ T') := by
      refine ⟨by rw [hP.stop]; exact K.mono.le_iff_le.1 h1, ?_⟩
      have := (K.mono.lt_iff_lt.1 h2).le
      rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ (σ0 T' mT')] at this
    obtain ⟨y, hy, hyp⟩ := intermediate_value_Icc hP.lt.le (hP.cont.mono (Icc_subset_Icc hsT.le le_rfl)) h4
    refine ⟨y, hy, ?_⟩
    show Φ (σ y).toNNReal = _
    rw [hyp, Real.toNNReal_coe, hp]
  choose! y hyT hyA using hex
  have hsub : Icc T T' ⊆ Icc (i.s : ℝ) T' := Icc_subset_Icc hsT.le le_rfl
  have yc : ContinuousOn y (Icc 0 S) := inv_cont (Am.mono hsub) hyT (Gc.congr hyA)
  have ym : StrictMonoOn y (Icc 0 S) := fun u hu w hw huw => by
    rw [← (Am.mono hsub).lt_iff_lt (hyT u hu) (hyT w hw), hyA u hu, hyA w hw]
    exact Gm hu hw huw
  have y0 : y 0 = T := (Am.mono hsub).injOn (hyT 0 m0) ⟨le_rfl, hP.lt.le⟩ (by rw [hyA 0 m0, G0, AT])
  have hT'' : T < y S := y0 ▸ ym m0 mS hS0
  have ec : ContinuousOn (fun x => pt (e.η (y x))) (Icc 0 S) :=
    OnePoint.continuous_coe.comp_continuousOn (heta.comp yc fun x hx => (hyT x hx).2)
  have hin : N.inner.flat ⊆ v.I := fun x hx => hflat
    ⟨(hN.2.2.2.2.1.trans hN.2.2.2.1.1).le.trans hx.1, hx.2.trans (hN.2.2.2.1.2.1.trans hN.2.2.2.2.2.1).le⟩
  -- the two curves agree
  have heq : EqOn (fun x => v.f (b.run x)) (fun x => pt (e.η (y x))) (Icc 0 S) := by
    refine EqOn.of_subset_closure (s := {x ∈ Icc 0 S | d.run (θ x) ∈ half}) ?_
      (view_cont hv hN.1 hin hbc) ec (fun x hx => hx.1)
      (dns hg ht hdc.2.2 K hS0 Gc Gm G0.ge ((Gm.monotoneOn mS mS le_rfl).trans (hlt.le.trans (K.lt _).le)) θI' Grun)
    · rintro x ⟨hx, hxH⟩
      obtain ⟨w, -, hwd, hwb⟩ := hw x hx
      rw [hwd] at hxH
      have hwH : w ∈ H := LiftedFuture.mem_half_pt.1 hxH
      have h1 : a.unzip t w = a.η (σ (y x)).toNNReal := by
        have h2 := Grun x hx
        rw [hwd, (LiftedFuture.zipChart_spec hg ht).2 w hwH, ← hyA x hx] at h2
        exact (OnePoint.coe_injective ((K.run _).symm.trans h2)).symm
      have h2 := (hP.ride (y x) ⟨hsT.trans_le (hyT x hx).1, (hyT x hx).2⟩).2
      have h3 : b.run x = pt (τ w) := by
        rw [← hwb]
        refine (N17_2Chart.pt_value fun h => ?_).symm
        exact (hx.2.trans_lt (hSr.trans hr.2)).ne (hb ⟨hx.1, hx.2.trans hSI.2⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hbc.2.1.symm))
      show v.f (b.run x) = pt (e.η (y x))
      rw [h2, ← h1, ← hτ w hwH, h3]
      refine (N17_2Chart.pt_value ?_).symm
      obtain ⟨z, -, hz⟩ := hv.2.2.2.2.1.2.2.1.mapsTo (show pt (τ w) ∈ half from ⟨_, hVH ⟨w, hwH, rfl⟩, rfl⟩)
      rw [← hz]; exact OnePoint.coe_ne_infty _
  refine ⟨y S, ⟨hT'', (hyT S mS).2⟩, ?_⟩
  have hd0 : 0 < y S - T := sub_pos.2 hT''
  have hSx : ∀ x ∈ Icc (0:ℝ) 1, S * x ∈ Icc 0 S := fun x hx => ⟨mul_nonneg hS0.le hx.1, mul_le_of_le_one_right hS0.le hx.2⟩
  have hyS : ∀ x ∈ Icc (0:ℝ) 1, y (S * x) ∈ Icc T (y S) := fun x hx =>
    ⟨(hyT _ (hSx x hx)).1, ym.monotoneOn (hSx x hx) mS (hSx x hx).2⟩
  refine N62_7Fin.ofFun_reparam (φ := fun x => (y (S * x) - T) / (y S - T)) ?_ ⟨fun x hx z hz hxz => ?_, fun x hx => ?_, ?_⟩ fun x hx => ?_
  · refine OnePoint.continuous_coe.comp_continuousOn (heta.comp (by fun_prop) fun x hx => ?_)
    have h1 := mul_le_of_le_one_right hd0.le hx.2
    exact (by linarith : T + (y S - T) * x ≤ y S).trans (hyT S mS).2
  · refine div_le_div_of_nonneg_right (sub_le_sub_right (ym.monotoneOn (hSx x hx) (hSx z hz) ?_) _) hd0.le
    exact mul_le_mul_of_nonneg_left hxz hS0.le
  · exact ⟨div_nonneg (sub_nonneg.2 (hyS x hx).1) hd0.le, (div_le_one hd0).2 (sub_le_sub_right (hyS x hx).2 _)⟩
  · have h1 : ContinuousOn (fun x => (y (S * x) - T) / (y S - T)) (Icc 0 1) :=
      ((yc.comp (by fun_prop) hSx).sub continuousOn_const).div_const _
    have h2 := intermediate_value_Icc zero_le_one h1
    simp only [mul_zero, y0, sub_self, zero_div, mul_one, div_self hd0.ne'] at h2
    exact h2
  · show pt (e.η (T + (y S - T) * ((y (S * x) - T) / (y S - T)))) = v.f ((b.part 0 S).run x)
    rw [mul_div_cancel₀ _ hd0.ne', add_sub_cancel, N1_1.part_run b hSI hx]
    exact (heq (hSx x hx)).symm

end IGBlueprint.Lib.N37_4Fin
