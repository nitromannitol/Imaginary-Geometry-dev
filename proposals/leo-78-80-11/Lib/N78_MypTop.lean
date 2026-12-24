import IGBlueprint.Lib.N78_MypNst
import IGBlueprint.Lib.S2_N11_4Access
import IGBlueprint.Lib.N11_4AwsTop
import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N13_1FinUniq
import IGBlueprint.Lib.N7_4TwoWallOrderB

/-!
# Node 78.1, `SameStep`: the transition map of the two charts at the tip

`Pic`: a head `y` in the closed half plane, a closed edge `E` which does not meet `y` and is connected to infinity, the chart `f₁` of what `y` leaves and the chart `f` of what `y` and
`E` leave, both with the tip at 0. The transition map `φ` satisfies `f₁ ∘ φ = f` on the half plane. It is an edge map near every real point where `f` is off `E`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N37_4Fin (Edge)

structure Pic (y : Curve) (E D V : Set Sph) (f₁ f : SphereMap) : Prop where
  ys : y.Simple ∧ y.finish ∈ half ∨ y = Curve.const (pt 0)
  y0 : y.start = pt 0
  yc : y.trace ⊆ closure half
  Ec : IsClosed E
  yE : Disjoint y.trace E
  DC : IsComp (half \ y.trace) D
  VC : IsComp (half \ (E ∪ y.trace)) V
  e₁ : Extended f₁ half D
  e : Extended f half V
  h₁ : f₁ (pt 0) = y.finish
  h : f (pt 0) = y.finish
  h₁p : f₁ pole = pole
  fp : f pole ∈ E
  pE : pole ∈ E
  out : ∀ t t' : ℝ, realPt t ∈ E → (0 < t ∧ t ≤ t' ∨ t' ≤ t ∧ t < 0) → realPt t' ∈ E
  join : ∀ p ∈ closure half, p ∉ half → f p ∈ E → ∃ N ⊆ E, IsPreconnected N ∧ f p ∈ N ∧ pole ∈ N

theorem comp_closed {X : Type} [TopologicalSpace X] {A U : Set X} (h : IsComp A U) {p : X} (hp : p ∈ closure U) (hA : p ∈ A) : p ∈ U := by
  obtain ⟨z, hz, rfl⟩ := h
  have h1 : IsPreconnected (insert p (connectedComponentIn A z)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hz)) (insert_subset hA (connectedComponentIn_subset _ _)) (mem_insert _ _)

theorem comp_sub {X : Type} [TopologicalSpace X] {A U : Set X} (h : IsComp A U) : U ⊆ A := by
  obtain ⟨z, hz, rfl⟩ := h; exact connectedComponentIn_subset _ _

theorem comp_pre {X : Type} [TopologicalSpace X] {A U : Set X} (h : IsComp A U) : IsPreconnected U := by
  obtain ⟨z, hz, rfl⟩ := h; exact isPreconnected_connectedComponentIn

theorem comp_max {X : Type} [TopologicalSpace X] {A U S : Set X} (h : IsComp A U) (hS : IsPreconnected S) (hSA : S ⊆ A) (hm : (S ∩ U).Nonempty) : S ⊆ U := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨v, hv, hv'⟩ := hm
  rw [connectedComponentIn_eq hv']; exact hS.subset_connectedComponentIn hv hSA

theorem img_cl {f : SphereMap} {V : Set Sph} (e : Extended f half V) {u : Sph} (hu : u ∈ closure half) : f u ∈ closure V := by
  have h := ((e.2 u hu).mono subset_closure).mem_closure_image hu
  rwa [e.1.2.2.1.image_eq] at h

/-- The chart takes the boundary to the boundary. -/
theorem bdry {A V : Set Sph} {f : SphereMap} (hA : A ⊆ half) (hV : IsComp A V) (e : Extended f half V) {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : f u ∉ A := fun h =>
  hn (N36_2Fin.bd_of e (fun hp => by obtain ⟨z, -, h⟩ := hA (comp_sub hV hp); exact OnePoint.coe_ne_infty _ h) u hu (comp_closed hV (img_cl e hu) h))

theorem real_off (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, e⟩
  have hz : 0 < z.im := hz
  rw [OnePoint.coe_injective e, Complex.ofReal_im] at hz; exact lt_irrefl _ hz

theorem pole_off : pole ∉ half := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e

theorem real_cl (x : ℝ) : realPt x ∈ closure half := N2_9.realPt_mem_closure_half x

theorem zero_eq : pt 0 = realPt 0 := by unfold realPt; rw [Complex.ofReal_zero]

theorem cl_cases {p : Sph} (hp : p ∈ closure half) : p ∈ half ∨ p = pole ∨ ∃ t : ℝ, p = realPt t := by
  by_cases h : p ∈ half
  · exact Or.inl h
  · exact Or.inr (N17_2Far.frontier_half_cases (by rw [N7_4.frontier_half_eq]; exact ⟨hp, h⟩))

/-- `pt` as a map from the half plane to the sphere near a real point. -/
theorem pt_lim (x : ℝ) : Tendsto pt (𝓝[H] (x : ℂ)) (𝓝[closure half] (realPt x)) :=
  tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨z, hz, rfl⟩⟩

namespace Pic
variable {y : Curve} {E D V : Set Sph} {f₁ f : SphereMap}

theorem dh (P : Pic y E D V f₁ f) : D ⊆ half := (comp_sub P.DC).trans sdiff_subset
theorem vh (P : Pic y E D V f₁ f) : V ⊆ half := (comp_sub P.VC).trans sdiff_subset
theorem dp (P : Pic y E D V f₁ f) : pole ∉ D := fun h => pole_off (P.dh h)
theorem vp (P : Pic y E D V f₁ f) : pole ∉ V := fun h => pole_off (P.vh h)
theorem tipY (_ : Pic y E D V f₁ f) : y.finish ∈ y.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
theorem tipE (P : Pic y E D V f₁ f) : y.finish ∉ E := fun h => disjoint_left.1 P.yE P.tipY h
theorem ycl (_ : Pic y E D V f₁ f) : IsClosed y.trace := (N19_2.isCompact_trace _).isClosed

/-- Off the edge the boundary of the chart `f` is on the head or on the line. -/
theorem side (P : Pic y E D V f₁ f) {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : f u ∈ E ∨ f u ∈ y.trace ∨ f u ∉ half := by
  have h := bdry sdiff_subset P.VC P.e hu hn
  by_cases h1 : f u ∈ half
  · by_cases h2 : f u ∈ E
    · exact Or.inl h2
    · by_cases h3 : f u ∈ y.trace
      · exact Or.inr (Or.inl h3)
      · exact absurd ⟨h1, fun h => h.elim h2 h3⟩ h
  · exact Or.inr (Or.inr h1)

/-- Only 0 goes to the tip in the head chart. -/
theorem tip (P : Pic y E D V f₁ f) {ζ : Sph} (hζ : ζ ∈ closure half) (h : f₁ ζ = y.finish) : ζ = pt 0 := by
  have hl : y.finish ∉ pt '' {z : ℂ | z.im < 0} := by
    rintro ⟨z, hz, e⟩
    have h1 : 0 ≤ z.im := N1_1.mem_closure_half (by have := P.yc P.tipY; rw [← e] at this; exact this)
    exact absurd hz (not_lt.2 h1)
  have hR : N11_4.Reach y.finish y.trace := by
    rcases P.ys with ⟨hs, -⟩ | hc
    · exact N11_4.reach_simple hs (Or.inr ⟨rfl, by rw [P.y0, zero_eq]; exact real_off 0⟩)
    · intro z hz hne
      have h1 := P.tipY
      rw [hc, DefectA06.trace_const] at hz h1
      rw [hc] at hne
      exact absurd (hz.trans h1.symm) hne
  have hF := N11_4.punctured_preconnected hl (fun _ : Unit => y.trace) fun _ => hR
  rw [iUnion_const] at hF
  refine N11_4.preimage_unique (F := halfᶜ ∪ y.trace) (N17_2Far.isOpen_half.isClosed_compl.union P.ycl) ?_ P.e₁ (Or.inr P.tipY) hF hζ
    (by rw [zero_eq]; exact real_cl 0) h P.h₁
  rw [compl_union, compl_compl]; exact P.DC

/-- The component at the tip of the smaller set lies in the larger one. -/
theorem sub (P : Pic y E D V f₁ f) : V ⊆ D := by
  have hVA : V ⊆ half \ y.trace := (comp_sub P.VC).trans (sdiff_subset_sdiff_right subset_union_right)
  have hz : pt 0 ∈ closure half := by rw [zero_eq]; exact real_cl 0
  have hV := img_cl P.e hz
  have hD := img_cl P.e₁ hz
  rw [P.h] at hV; rw [P.h₁] at hD
  refine comp_max P.DC (comp_pre P.VC) hVA ?_
  rcases P.ys with ⟨hs, hf⟩ | hc
  · have hy := P.y0
    have m : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have himg : (fun t : ℝ => y.run (1 - t)) '' Icc 0 1 = y.trace := by
      apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩; exact ⟨1 - t, m ht, rfl⟩
      · rintro _ ⟨t, ht, rfl⟩; exact ⟨1 - t, m ht, by simp⟩
    have h1 := N11_4Aws.near_tip (T := halfᶜ ∪ y.trace) (B := halfᶜ) (D := D) (F := fun t => y.run (1 - t))
      ((N1_2.continuousOn_run y).comp (by fun_prop) m) (fun s hs' t ht e => by have := hs (m hs') (m ht) e; linarith)
      N17_2Far.isOpen_half.isClosed_compl (by rw [himg]) (by simpa [Curve.finish] using hf) (by simpa [Curve.finish] using hf)
      (by rw [compl_union, compl_compl]; exact P.DC) (by simpa [Curve.finish] using hD)
    have h1 : ∀ᶠ q in 𝓝 y.finish, q ∉ halfᶜ ∪ y.trace → q ∈ D := by simpa [Curve.finish] using h1
    obtain ⟨q, hq, hq'⟩ := (mem_closure_iff_frequently.1 hV |>.and_eventually h1).exists
    exact ⟨q, hq, hq' fun h => h.elim (fun h => h (hVA hq).1) (hVA hq).2⟩
  · have hh : half \ y.trace = half := by
      rw [hc, DefectA06.trace_const, sdiff_singleton_eq_self]; rw [zero_eq]; exact real_off 0
    have h2 : IsPreconnected half := N1_2.isRegion_half.2.isPreconnected
    obtain ⟨z, hz⟩ := P.e.1.2.1.2.nonempty
    obtain ⟨d, hd⟩ := P.e₁.1.2.1.2.nonempty
    exact ⟨z, hz, comp_max P.DC h2 hh.ge ⟨d, P.dh hd, hd⟩ (P.vh hz)⟩

/-- **The transition map.** -/
theorem exists_trans (P : Pic y E D V f₁ f) : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ H ∧ InjOn φ H ∧ MapsTo φ H H ∧ ∀ u ∈ H, f₁ (pt (φ u)) = f (pt u) := by
  have c₁ := N13_1Fin.cc_conformal P.dp (⟨P.e₁, rfl, rfl⟩ : ChordChart f₁ D _ _)
  have c := N13_1Fin.cc_conformal P.vp (⟨P.e, rfl, rfl⟩ : ChordChart f V _ _)
  have ci := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H c₁
  have hm : MapsTo (localCoord f) H {w | pt w ∈ D} := fun u hu => P.sub (c.2.mapsTo hu)
  refine ⟨Function.invFunOn (localCoord f₁) QuantumZipper.H ∘ localCoord f, ci.1.comp c.1 hm, ci.2.injOn.comp c.2.injOn hm, ci.2.mapsTo.comp hm, fun u hu => ?_⟩
  have h1 : localCoord f₁ (Function.invFunOn (localCoord f₁) QuantumZipper.H (localCoord f u)) = localCoord f u :=
    Function.invFunOn_eq (c₁.2.surjOn (hm hu))
  have h2 := ci.2.mapsTo (hm hu)
  rw [Function.comp_apply, N13_1Fin.cc_pt P.dp (⟨P.e₁, rfl, rfl⟩ : ChordChart f₁ D _ _) h2, h1]
  exact (N13_1Fin.cc_pt P.vp (⟨P.e, rfl, rfl⟩ : ChordChart f V _ _) hu).symm

/-- The transition map has only real cluster points at a real point where `f` is off the edge. -/
theorem clus (P : Pic y E D V f₁ f) {φ : ℂ → ℂ} (hφ : MapsTo φ H H) (he : ∀ u ∈ H, f₁ (pt (φ u)) = f (pt u)) {x : ℝ} (hx : f (realPt x) ∉ E)
    {U : Ultrafilter ℂ} (hU : (U : Filter ℂ) ≤ 𝓝[H] (x : ℂ)) : ∃ t : ℝ, Tendsto φ U (𝓝 (t : ℂ)) ∧ f₁ (realPt t) = f (realPt x) := by
  have hH : ∀ᶠ u in (U : Filter ℂ), u ∈ H := hU self_mem_nhdsWithin
  obtain ⟨ζ, hζ⟩ : ∃ ζ, Tendsto (fun u => pt (φ u)) U (𝓝 ζ) := ⟨_, (U.map fun u => pt (φ u)).le_nhds_lim⟩
  have hcl : ∀ᶠ u in (U : Filter ℂ), pt (φ u) ∈ closure half := hH.mono fun u hu => subset_closure ⟨_, hφ hu, rfl⟩
  have hζc : ζ ∈ closure half := isClosed_closure.mem_of_tendsto hζ hcl
  have h1 : Tendsto (fun u => f₁ (pt (φ u))) U (𝓝 (f₁ ζ)) := (P.e₁.2 ζ hζc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hζ, hcl⟩)
  have h2 : Tendsto (fun u => f (pt u)) U (𝓝 (f (realPt x))) := (P.e.2 _ (real_cl x)).tendsto.comp ((pt_lim x).mono_left hU)
  have h3 : f₁ ζ = f (realPt x) := tendsto_nhds_unique (h1.congr' (hH.mono fun u hu => he u hu)) h2
  rcases cl_cases hζc with hh | rfl | ⟨t, rfl⟩
  · have h4 := comp_sub P.DC (P.e₁.1.2.2.1.mapsTo hh)
    rw [h3] at h4
    rcases P.side (real_cl x) (real_off x) with h | h | h
    exacts [absurd h hx, absurd h h4.2, absurd h4.1 h]
  · rw [P.h₁p] at h3; exact absurd (h3 ▸ P.pE) hx
  · exact ⟨t, OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hζ, h3⟩
/-- Where `f` is off the edge the transition map is an edge map. -/
theorem edge (P : Pic y E D V f₁ f) {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hφ : MapsTo φ H H) (he : ∀ u ∈ H, f₁ (pt (φ u)) = f (pt u))
    {J : Set ℝ} (hJ : IsOpen J) (hc : OrdConnected J) (hE : ∀ x ∈ J, f (realPt x) ∉ E) : Edge φ J :=
  ⟨hJ, hc, hd, hi, hφ, fun x hx => (tendsto_iff_ultrafilter _ _ _).2 fun U hU => by
    obtain ⟨t, ht, -⟩ := P.clus hφ he (hE x hx) hU
    have h := (Complex.continuous_im.tendsto _).comp ht
    rwa [Complex.ofReal_im] at h⟩

theorem nb (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]; exact (Complex.ofReal_im x).ge

/-- The boundary value of the transition map. -/
theorem val (P : Pic y E D V f₁ f) {φ : ℂ → ℂ} (hφ : MapsTo φ H H) (he : ∀ u ∈ H, f₁ (pt (φ u)) = f (pt u)) {x t : ℝ} (hx : f (realPt x) ∉ E)
    (ht : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (t : ℂ))) : f₁ (realPt t) = f (realPt x) := by
  have := nb x
  obtain ⟨t', h1, h2⟩ := P.clus hφ he hx (Ultrafilter.of_le (𝓝[H] (x : ℂ)))
  have h3 := tendsto_nhds_unique (ht.mono_left (Ultrafilter.of_le _)) h1
  rwa [Complex.ofReal_injective h3]

/-- The real points where `f` is off the edge. -/
def Z (E : Set Sph) (f : SphereMap) : Set ℝ := {x | f (realPt x) ∉ E}

theorem Z_open (P : Pic y E D V f₁ f) : IsOpen (Z E f) := by
  have h : Continuous fun x : ℝ => f (realPt x) :=
    P.e.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_cl
  exact P.Ec.isOpen_compl.preimage h

/-- Only 0 goes to the tip, also in the second chart. -/
theorem tip' (P : Pic y E D V f₁ f) {x : ℝ} (h : f (realPt x) = y.finish) : x = 0 := by
  by_contra hne
  obtain ⟨φ, hd, hi, hφ, he⟩ := P.exists_trans
  have key : ∀ x : ℝ, f (realPt x) = y.finish → ∀ ρ > 0, ∃ δ > 0, ball (0 : ℂ) δ ∩ H ⊆ φ '' (ball (x : ℂ) ρ ∩ H) := fun x hx ρ hρ => by
    have hxZ : x ∈ Z E f := show f (realPt x) ∉ E by rw [hx]; exact P.tipE
    have hE := P.edge hd hi hφ he (J := connectedComponentIn (Z E f) x) P.Z_open.connectedComponentIn
      isPreconnected_connectedComponentIn.ordConnected fun t ht => connectedComponentIn_subset _ _ ht
    obtain ⟨g, -, -, hg⟩ := hE.exists_val
    obtain ⟨h1, -, h2⟩ := hg x (mem_connectedComponentIn hxZ)
    have h3 := P.tip (real_cl _) ((P.val hφ he hxZ (h1.mono_right nhdsWithin_le_nhds)).trans hx)
    have h4 : (g x : ℂ) = 0 := OnePoint.coe_injective h3
    rw [h4] at h2; exact h2 ρ hρ
  have hx0 : 0 < |x| / 2 := half_pos (abs_pos.2 hne)
  obtain ⟨δ, hδ, h1⟩ := key x h _ hx0
  obtain ⟨δ', hδ', h2⟩ := key 0 (by rw [← zero_eq]; exact P.h) _ hx0
  have hm : 0 < min δ δ' / 2 := half_pos (lt_min hδ hδ')
  have hn : ‖((min δ δ' / 2 : ℝ) : ℂ) * Complex.I‖ = min δ δ' / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
  have hH : ((min δ δ' / 2 : ℝ) : ℂ) * Complex.I ∈ H := show 0 < (((min δ δ' / 2 : ℝ) : ℂ) * Complex.I).im by
    simpa using hm
  obtain ⟨u, ⟨hu, huH⟩, e1⟩ := h1 ⟨mem_ball_zero_iff.2 (by rw [hn]; linarith [min_le_left δ δ']), hH⟩
  obtain ⟨u', ⟨hu', huH'⟩, e2⟩ := h2 ⟨mem_ball_zero_iff.2 (by rw [hn]; linarith [min_le_right δ δ']), hH⟩
  have e3 : u = u' := hi huH huH' (e1.trans e2.symm)
  subst e3
  rw [Complex.ofReal_zero] at hu'
  have h5 : ‖(x : ℂ)‖ < |x| := by
    have h6 := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) u 0
    rw [sub_zero, sub_zero] at h6
    rw [mem_ball, dist_eq_norm] at hu hu'
    rw [norm_sub_rev] at hu; rw [sub_zero] at hu'; linarith
  rw [Complex.norm_real, Real.norm_eq_abs] at h5; exact lt_irrefl _ h5

end Pic
end IGBlueprint.Lib.N78_Myp
