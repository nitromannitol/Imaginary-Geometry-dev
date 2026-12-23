import IGBlueprint.Lib.N77_5FinPrdCor
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N77_2FinNeg
import IGBlueprint.Lib.N46_2FinMeaA
import IGBlueprint.Lib.N64_8FinExt
import IGBlueprint.Lib.N60_1FinScrDet
import IGBlueprint.Lib.HydroTrack

/-!
# 77.5, the product clause: geometry given the second path (`SecondGeo`)

The stubs and the second path form a locally connected continuum `F`. The disk of the first ribbon lies in one component `G` of its
complement, which has both tips on its boundary (`exists_chordChart`).
* `once`: if `F` without a point is connected, a chart of a component reads that point at most once.
* `tip_conn`: a piece of a curve which ends at its only visit of a point is connected without that point. So `F` without a tip is
  connected, because the second path does not visit the tips.
* `access_of`, `near_of`: the ribbon has the same two accesses, and near its flanks `flankFull` gives all of `G`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

namespace Sgo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry (T T_image_half)

local notation "𝕀" => unitInterval

/-! ### One access -/

/-- **One access.** If `F` without `p` is connected, a chart of a component of the complement of `F` reads `p` at most once. -/
theorem once {F G : Region} {f : SphereMap} (hF : IsClosed F) (hG : IsComp Fᶜ G) (hf : Extended f half G) {p : Sph} (hp : p ∈ F)
    (hc : IsConnected (F \ {p})) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (h1 : f u = p) (h2 : f v = p) :
    u = v := by
  have hle := SectorSeparation.accesses_le hF hG (N46_2Fin.disc_ext hf) p
    (by rw [N20_2.componentsOf_eq_singleton hc]; exact finite_singleton _)
  rw [N20_2.componentsOf_eq_singleton hc, encard_singleton] at hle
  have hsub := Set.encard_le_one_iff_subsingleton.1 hle
  have hpG : p ∉ G := by
    obtain ⟨z, -, rfl⟩ := hG
    exact fun h => connectedComponentIn_subset _ _ h hp
  have key : ∀ {u : Sph}, u ∈ closure half → f u = p → T u ∈ accesses (f ∘ T.symm) p := fun {u} hu h => by
    refine ⟨?_, by rw [Function.comp_apply, T.symm_apply_apply]; exact h⟩
    have h3 : T u ∈ closure disc := by
      rw [← T_image_half, ← T.image_closure]; exact mem_image_of_mem T hu
    obtain ⟨z, hz, h4⟩ := SphereRiemann.closure_disc_subset h3
    refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h5 => ?_)), h4⟩
    have h6 : T u ∈ T '' half := by rw [T_image_half, ← h4]; exact ⟨z, mem_ball_zero_iff.2 h5, rfl⟩
    obtain ⟨u', hu', h7⟩ := h6
    rw [T.injective h7] at hu'
    have := hf.1.2.2.1.mapsTo hu'
    rw [h] at this
    exact hpG this
  exact T.injective (hsub (key hu h1) (key hv h2))

/-- A piece of a curve which visits `p` in one last interval only is connected without `p`. -/
theorem tip_conn (c : Curve) (d : ℝ) (p : Sph)
    (h : ∀ r m, 0 ≤ r → r ≤ m → m ≤ d → c.run r = p → c.run m = p) : IsPreconnected (c.run '' Icc 0 d \ {p}) := by
  have e : c.run '' Icc 0 d \ {p} = c.run '' {t | t ∈ Icc 0 d ∧ c.run t ≠ p} := by
    ext y
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hy⟩
      exact ⟨t, ⟨ht, hy⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hy⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, hy⟩
  rw [e]
  refine IsPreconnected.image (OrdConnected.isPreconnected ⟨?_⟩) _ (N17_2Window.continuous_run c).continuousOn
  rintro a ⟨ha, -⟩ b ⟨hb, hb'⟩ m hm
  exact ⟨⟨ha.1.trans hm.1, hm.2.trans hb.2⟩, fun hh => hb' (h m b (ha.1.trans hm.1) hm.2 hb.2 hh)⟩

variable {A D : Curve} {j : ℤ} {x : DirectedPair}

/-- The inner stub without its tip is connected. -/
theorem inner_conn (h : keepsStubs A D j x) : IsPreconnected (A.trace \ {A.finish}) := by
  obtain ⟨⟨a, ha, e⟩, -, v1, -⟩ := h
  have h1 : A.finish = x.1.run a := by rw [← e]; exact N31_6.finish_part _ _ _
  have h2 : A.trace = x.1.run '' Icc 0 a := by rw [← e]; exact N15_1.trace_part _ le_rfl ha.1 ha.2
  have h3 := one_time v1 ha h1.symm
  rw [h2]
  refine tip_conn _ _ _ fun r m hr hrm hm hh => ?_
  have h4 := one_time v1 ⟨hr, (hrm.trans hm).trans ha.2⟩ hh
  have h5 : m = a := le_antisymm hm (by rw [← h3, h4]; exact hrm)
  rw [h5, h1]

/-- The outer stub without its tip is connected. -/
theorem outer_conn (h : keepsStubs A D j x) : IsPreconnected (D.trace \ {D.start}) := by
  obtain ⟨-, ⟨d, hd, e⟩, -, v2, -⟩ := h
  have h1 : D.start = x.1.rev.run d := by rw [← N31_6.finish_rev, ← e]; exact N31_6.finish_part _ _ _
  have h2 : D.trace = x.1.rev.run '' Icc 0 d := by
    rw [← N14_1.trace_rev_eq, ← e]; exact N15_1.trace_part _ le_rfl hd.1 hd.2
  have hrun : ∀ u : 𝕀, N17_2Glue.partRaw x.1 1 0 u = x.1.run (1 - u) := fun u => by
    rw [N17_2Glue.partRaw_apply]; congr 1; ring
  have huniq : ∀ u : 𝕀, N17_2Glue.partRaw x.1 1 0 u = D.start → x.1.firstTime {D.start} = 1 - u := fun u hu =>
    one_time v2 ⟨by linarith [u.2.2], by linarith [u.2.1]⟩ ((hrun u).symm.trans hu)
  rw [h2]
  refine tip_conn _ _ _ fun r m hr hrm hm hh => ?_
  have hm' : m ∈ 𝕀 := ⟨hr.trans hrm, hm.trans hd.2⟩
  have hr' : r ∈ 𝕀 := ⟨hr, hrm.trans hm'.2⟩
  obtain ⟨u, v, huv, f1, f2, -, -, f3⟩ := pull (c := x.1.rev) (g := N17_2Glue.partRaw x.1 1 0) rfl
    (s := ⟨r, hr'⟩) (t := ⟨m, hm'⟩) hrm
  obtain ⟨w, hvw, f4⟩ := f3 ⟨d, hd⟩ hm
  rw [← N17_2Chart.run_coe] at f1 f2 f4
  have h3 := huniq u (f1.trans hh)
  have h4 := huniq w (f4.trans h1.symm)
  have h5 : (u : ℝ) ≤ v := huv
  have h6 : (v : ℝ) ≤ w := hvw
  have h7 : v = u := Subtype.ext (by linarith)
  exact (f2.symm.trans (by rw [h7, f1])).trans hh

/-! ### The continuum -/

/-- The stubs and the second path. -/
def cont (A D Y : Curve) : Region := A.trace ∪ D.trace ∪ Y.trace

theorem trace_conn (c : Curve) : IsConnected c.trace :=
  ⟨⟨_, N14_2Fin.start_mem c⟩, isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn⟩

theorem trace_comp (c : Curve) : IsCompact c.trace := isCompact_Icc.image (N17_2Window.continuous_run c)

theorem cont_comp (A D Y : Curve) : IsCompact (cont A D Y) := ((trace_comp A).union (trace_comp D)).union (trace_comp Y)

theorem cont_loc (A D Y : Curve) : SphereRiemann.LocConn (cont A D Y) :=
  HydroTrack.locConn_union ((trace_comp A).union (trace_comp D)).isClosed (trace_comp Y).isClosed
    (HydroTrack.locConn_union (trace_comp A).isClosed (trace_comp D).isClosed (N77_3Fin.locConn_trace A) (N77_3Fin.locConn_trace D))
    (N77_3Fin.locConn_trace Y)

/-- What the hypotheses say about the ends: the stubs begin at 0 and end at the pole, as the second path does. -/
theorem ends_of (h : keepsStubs A D j x) :
    pt 0 ∈ A.trace ∧ pole ∈ D.trace ∧ pt 0 ∈ x.2.trace ∧ pole ∈ x.2.trace := by
  obtain ⟨⟨a, ha, e⟩, ⟨d, hd, e'⟩, -, -, -, -, -, ho⟩ := h
  have h1 := N77_2Fin.proper_of_lift ho.1
  have h2 := N77_2Fin.proper_of_lift ho.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : A.start = pt 0 := by rw [← e, ← h1.1]; exact N31_6.start_part _ _ _
    rw [← this]; exact N14_2Fin.start_mem _
  · have : D.finish = pole := by
      rw [← N31_6.start_rev, ← e', ← h1.2.1, ← N31_6.start_rev]; exact N31_6.start_part _ _ _
    rw [← this]; exact N14_2Fin.finish_mem _
  · rw [← h2.1]; exact N14_2Fin.start_mem _
  · rw [← h2.2.1]; exact N14_2Fin.finish_mem _

theorem cont_conn (h : keepsStubs A D j x) : IsConnected (cont A D x.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := ends_of h
  have h5 : IsConnected (A.trace ∪ x.2.trace) := (trace_conn A).union ⟨_, h1, h3⟩ (trace_conn x.2)
  have h6 := h5.union ⟨_, .inr h4, h2⟩ (trace_conn D)
  rwa [union_right_comm] at h6

/-- The continuum without the inner tip is connected. -/
theorem cont_inner (hd : Disjoint (innerFill A) (outerFill D)) (h : keepsStubs A D j x) :
    IsConnected (cont A D x.2 \ {A.finish}) := by
  obtain ⟨h1, h2, h3, h4⟩ := ends_of h
  have n1 : A.finish ∉ x.2.trace := h.2.2.2.2.1
  have n2 : A.finish ∉ D.trace := fun hh => disjoint_left.1 hd (trace_fill A (N14_2Fin.finish_mem A)) (trace_fill' D hh)
  have h0 : pt 0 ∈ A.trace \ {A.finish} := ⟨h1, fun hh => n1 (hh ▸ h3)⟩
  have e : cont A D x.2 \ {A.finish} = A.trace \ {A.finish} ∪ x.2.trace ∪ D.trace := by
    unfold cont
    rw [union_sdiff_distrib, union_sdiff_distrib, sdiff_singleton_eq_self n1, sdiff_singleton_eq_self n2, union_right_comm]
  rw [e]
  have h5 : IsConnected (A.trace \ {A.finish} ∪ x.2.trace) := IsConnected.union ⟨_, h0, h3⟩ ⟨⟨_, h0⟩, inner_conn h⟩ (trace_conn x.2)
  exact h5.union ⟨_, .inr h4, h2⟩ (trace_conn D)

/-- The continuum without the outer tip is connected. -/
theorem cont_outer (hd : Disjoint (innerFill A) (outerFill D)) (h : keepsStubs A D j x) :
    IsConnected (cont A D x.2 \ {D.start}) := by
  obtain ⟨h1, h2, h3, h4⟩ := ends_of h
  have n1 : D.start ∉ x.2.trace := h.2.2.2.2.2.1
  have n2 : D.start ∉ A.trace := fun hh => disjoint_left.1 hd (trace_fill A hh) (trace_fill' D (N14_2Fin.start_mem D))
  have h0 : pole ∈ D.trace \ {D.start} := ⟨h2, fun hh => n1 (hh ▸ h4)⟩
  have e : cont A D x.2 \ {D.start} = A.trace ∪ x.2.trace ∪ D.trace \ {D.start} := by
    unfold cont
    rw [union_sdiff_distrib, union_sdiff_distrib, sdiff_singleton_eq_self n1, sdiff_singleton_eq_self n2, union_right_comm]
  rw [e]
  have h5 : IsConnected (A.trace ∪ x.2.trace) := (trace_conn A).union ⟨_, h1, h3⟩ (trace_conn x.2)
  exact h5.union ⟨_, .inr h4, h0⟩ ⟨⟨_, h0⟩, outer_conn h⟩

/-! ### The ribbon in the component -/

variable {B : Ribbon} {G : Region} {f : SphereMap}

theorem inv_spec (hf : Extended f half G) {y : Sph} (hy : y ∈ G) : InverseOn f half y ∈ half ∧ f (InverseOn f half y) = y := by
  obtain ⟨u, hu, e⟩ := hf.1.2.2.1.surjOn hy
  exact Classical.epsilon_spec (p := fun u => u ∈ half ∧ f u = y) ⟨u, hu, e⟩

/-- **The access of an end**: if `f` reads the point once, the ribbon reads it at the same place. -/
theorem access_of (hB : Extended B.chart half B.outer) (hf : Extended f half G) (hsub : B.outer ⊆ G) {u z : Sph}
    (hu : u ∈ closure half) (h1 : ∀ w ∈ closure half, f w = B.chart u → w = z) : B.access f u z := by
  have hc : Tendsto B.chart (𝓝[half] u) (𝓝 (B.chart u)) := (hB.2 u hu).mono_left (nhdsWithin_mono u subset_closure)
  unfold Ribbon.access
  rw [tendsto_iff_ultrafilter]
  intro 𝓤 h𝓤
  have h2 : ∀ᶠ y in (𝓤 : Filter Sph), InverseOn f half (B.chart y) ∈ half ∧ f (InverseOn f half (B.chart y)) = B.chart y := by
    filter_upwards [h𝓤 self_mem_nhdsWithin] with y hy using inv_spec hf (hsub (hB.1.2.2.1.mapsTo hy))
  obtain ⟨w, hw, h3⟩ := isClosed_closure.isCompact.ultrafilter_le_nhds (𝓤.map (InverseOn f half ∘ B.chart))
    (le_principal_iff.2 (h2.mono fun y hy => subset_closure (s := half) hy.1))
  have h3' : Tendsto (InverseOn f half ∘ B.chart) 𝓤 (𝓝 w) := h3
  have h4 : Tendsto (InverseOn f half ∘ B.chart) 𝓤 (𝓝[closure half] w) :=
    tendsto_nhdsWithin_iff.2 ⟨h3', h2.mono fun y hy => subset_closure hy.1⟩
  have h5 : Tendsto (f ∘ InverseOn f half ∘ B.chart) 𝓤 (𝓝 (f w)) := (hf.2 w hw).tendsto.comp h4
  have h6 : Tendsto (f ∘ InverseOn f half ∘ B.chart) 𝓤 (𝓝 (B.chart u)) :=
    (hc.mono_left h𝓤).congr' (h2.mono fun y hy => hy.2.symm)
  rw [← h1 w hw (tendsto_nhds_unique h5 h6)]
  exact h3'

/-- **Near the flanks** nothing of `G` is missing in the ribbon. -/
theorem near_of {R : Region} (hB : Extended B.chart half B.outer) (hf : Extended f half G) (hsub : B.outer ⊆ G) (hR : Disjoint G R)
    (hfl : flankFull B R) {u z : Sph} (hu : u ∈ closure half \ half) (hb : B.chart u ∈ B.endFlanks) (ha : B.access f u z) :
    ∀ᶠ y in 𝓝[half] z, f y ∈ B.outer := by
  obtain ⟨δ, hδ, h1⟩ := hfl u hu hb
  have hne : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu.1
  have h2 : ∀ᶠ y in 𝓝[half] u, InverseOn f half (B.chart y) ∈ half ∧ f (InverseOn f half (B.chart y)) = B.chart y := by
    filter_upwards [self_mem_nhdsWithin] with y hy using inv_spec hf (hsub (hB.1.2.2.1.mapsTo hy))
  have hz : z ∈ closure half := mem_closure_of_tendsto ha (h2.mono fun y hy => hy.1)
  have h3 : Tendsto (InverseOn f half ∘ B.chart) (𝓝[half] u) (𝓝[half] z) :=
    tendsto_nhdsWithin_iff.2 ⟨ha, h2.mono fun y hy => hy.1⟩
  have hfz : Tendsto f (𝓝[half] z) (𝓝 (f z)) := (hf.2 z hz).mono_left (nhdsWithin_mono z subset_closure)
  have h4 : f z = B.chart u := by
    refine tendsto_nhds_unique (hfz.comp h3) (Tendsto.congr' (h2.mono fun y hy => hy.2.symm) ?_)
    exact (hB.2 u hu.1).mono_left (nhdsWithin_mono u subset_closure)
  obtain ⟨N, hN, hNc, hNh, hNs⟩ := N64_8Fin.half_conn z (fun y => f y ∈ sBall (B.chart u) δ)
    (hfz.eventually (by rw [h4]; exact N60_1Fin.sBall_nhds hδ))
  obtain ⟨y, h5, h6, h7⟩ := (h1.and (h2.and (h3.eventually hN))).exists
  have h8 : f '' N ⊆ sBall (B.chart u) δ \ R := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hNs w hw, disjoint_left.1 hR (hf.1.2.2.1.mapsTo (hNh hw))⟩
  have h9 : f '' N ⊆ connectedComponentIn (sBall (B.chart u) δ \ R) (B.chart y) :=
    (hNc.image f (hf.1.2.2.2.1.mono hNh)).subset_connectedComponentIn ⟨_, h7, h6.2⟩ h8
  filter_upwards [hN] with w hw using h5 (h9 (mem_image_of_mem f hw))

end Sgo

open Sgo in
/-- **7. Geometry given the second path.** -/
theorem secondGeo : SecondGeo := by
  intro A D j x B C hd hk hr hY
  obtain ⟨hB, -, hBf, -, -, hBR, hBe, hBx, -⟩ := hr
  have hext := hB.1.1
  have hF := cont_comp A D x.2
  obtain ⟨h1, h2, h3, h4⟩ := ends_of hk
  have hin : Disjoint B.outer (cont A D x.2) := (hBR.mono_left subset_union_left).union_right hY.symm
  obtain ⟨p, hp⟩ := hext.1.2.1.2.nonempty
  have hpF : p ∈ (cont A D x.2)ᶜ := disjoint_left.1 hin hp
  set G := connectedComponentIn (cont A D x.2)ᶜ p with hGdef
  have hG : IsComp (cont A D x.2)ᶜ G := ⟨p, hpF, rfl⟩
  have hsub : B.outer ⊆ G := hext.1.2.1.2.isPreconnected.subset_connectedComponentIn hp fun y hy => disjoint_left.1 hin hy
  have hGF : Disjoint G (cont A D x.2) := disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy
  have hcl : ∀ u ∈ closure half, B.chart u ∈ closure G := fun u hu =>
    closure_mono hsub (by rw [N77_3Fin.closure_eq hext]; exact mem_image_of_mem _ hu)
  have hz0 : pt 0 ∈ closure half := N17_2Chart.pt_zero_mem
  have hzp : pole ∈ closure half := N17_2Chart.pole_mem
  have e0 : B.chart (pt 0) = A.finish := hB.1.2.1.trans hBe
  have e1 : B.chart pole = D.start := hB.1.2.2.trans hBx
  have mA : A.finish ∈ cont A D x.2 := .inl (.inl (N14_2Fin.finish_mem A))
  have mD : D.start ∈ cont A D x.2 := .inl (.inr (N14_2Fin.start_mem D))
  have hne : A.finish ≠ D.start := fun hh =>
    disjoint_left.1 hd (trace_fill A (N14_2Fin.finish_mem A)) (hh ▸ trace_fill' D (N14_2Fin.start_mem D))
  obtain ⟨f, hf⟩ := N77_3Fin.exists_chordChart hF (cont_conn hk) ⟨_, .inr h3, _, .inr h4, OnePoint.coe_ne_infty _⟩
    (cont_loc A D x.2) hG (a := A.finish) (b := D.start) ⟨e0 ▸ hcl _ hz0, fun hh => disjoint_left.1 hGF hh mA⟩
    ⟨e1 ▸ hcl _ hzp, fun hh => disjoint_left.1 hGF hh mD⟩ hne
  have o0 : ∀ z ∈ closure half, f z = A.finish → z = pt 0 := fun z hz hh =>
    once hF.isClosed hG hf.1 mA (cont_inner hd hk) hz hz0 hh hf.2.1
  have o1 : ∀ z ∈ closure half, f z = D.start → z = pole := fun z hz hh =>
    once hF.isClosed hG hf.1 mD (cont_outer hd hk) hz hzp hh hf.2.2
  refine ⟨G, f, ⟨hG, hf, o0, o1⟩, ?_, hsub, ?_, ?_, ?_⟩
  · rw [hBe, hBx]; exact hf
  · exact access_of hext hf.1 hsub hz0 (by rw [e0]; exact o0)
  · exact access_of hext hf.1 hsub hzp (by rw [e1]; exact o1)
  · intro u hu z hb ha
    exact near_of hext hf.1 hsub (hGF.mono_right subset_union_left) hBf.2.2 hu hb ha

end IGBlueprint.Lib.N77_5FinPrd
