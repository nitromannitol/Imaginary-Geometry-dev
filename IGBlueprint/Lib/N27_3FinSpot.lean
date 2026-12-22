import IGBlueprint.Lib.N27_3FinRegs
import IGBlueprint.Lib.N27_3FinReaderB
import IGBlueprint.Lib.N27_3FinField
import IGBlueprint.Lib.N27_1FinPos

/-!
# Node 27.3: the nests at a new tip in the image of a gate chart

`Spot`: a gate chart anchored at the tip of a stopped ray, read in a valid opening with one far mark.
`exists_spot`: it exists at every new tip. `Spot.seat`: the caps of the chart are seats of the interior tests.
`Spot.ready`: the regions of `exists_regions` are ready for the reader. `Spot.back`: the inverse chart.
`Spot.push`: the field of a gate line, read in the nest, is the own field of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im
open IGBlueprint.Lib.N25_6Fin (fx tm)

theorem self_nst {G k₀ : ℂ → ℂ} {δ a d : ℝ} (h : CapChart G δ k₀) (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) :
    Nst G k₀ δ G k₀ δ a d :=
  ⟨h, h, ha, hd, hdδ, hdδ, by
    obtain ⟨ε, hε, H⟩ := fits_of_close h ha hd hdδ
    exact H G k₀ δ h hdδ fun z _ => by rw [dist_self]; exact hε⟩

theorem points_cap {G k₀ : ℂ → ℂ} {δ a d : ℝ} (h : CapChart G δ k₀) (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) :
    points (icap G k₀ a d).inside = G '' kcap a d := points_win (h.icap_region ha hd hdδ).op

/-- A gate chart at a new tip, read in a valid opening with one far mark. -/
structure Spot (k : ℝ) (V : Window) (e : PlaneRay) (τ T : ℝ) (z : ℂ) (C : GateChart) (x : ℝ) (o : Opening) (c : ℝ)
    (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (m : ℤ) : Prop where
  fit : Fit e τ z C x o G k₀ δ ℓ₁ ℓ₂ ℓ₃ m
  hg : e.geometricTo T
  hτ : τ ≤ T
  new : New e τ
  a : o.a = e.lifted (Seed.flow k 0 0).ρ τ
  valid : o.valid
  unf : o.unforced
  hc : 0 < c
  clear : Clear o.word c
  small : ∀ u ∈ ball (0 : ℂ) δ, ‖k₀ u‖ < c
  maps : closure ((fun u => phys (e.trace τ) o (G u)) '' H) ⊆ points V

theorem exists_spot {k : ℝ} (hk : flowing k) {V : Window} {e : PlaneRay} {τ T : ℝ} (hg : e.geometricTo T)
    (hτ : τ ≤ T) (hN : New e τ) {z : ℂ} {C : GateChart} (dC : DifferentiableOn ℂ C.map H) (iC : InjOn C.map H)
    (hoff : MapsTo C.map H (hul z (τ, e.absolute τ))ᶜ) {x : ℝ} (hA : Anchored C.map z (τ, e.absolute τ) x)
    (hL : Lift H C.map C.arg) (hV : closure ((fun u => C.map (u + x) - z) '' H) ⊆ points V) :
    ∃ (o : Opening) (c : ℝ) (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (m : ℤ),
      Spot k V e τ T z C x o c G k₀ δ ℓ₁ ℓ₂ ℓ₃ m := by
  have hρ : -2 < (Seed.flow k 0 0).ρ := (good_flow hk).2
  obtain ⟨o, hoa, hv, hu, c, hc, hcl⟩ := exists_opening (w := -e.U τ) hN.X hρ
  have hz : 0 < o.z.im := (N24_1Fin.geo_of_valid hv).z_pos
  have haw : o.a.w = -e.U τ := by rw [hoa]; rfl
  obtain ⟨G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, m, S⟩ := exists_fit hg hτ dC iC hoff hA hL hz haw
  have hkc : ContinuousAt k₀ 0 :=
    (S.tip.chart.flat.diff.continuousOn.mono (by rw [Complex.ofReal_zero])).continuousAt
      (ball_mem_nhds _ S.tip.chart.pos)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (hkc.norm.eventually (gt_mem_nhds (show ‖k₀ 0‖ < c by rw [S.tip.chart.zero, norm_zero]; exact hc)))
  have hm : 0 < min δ r := lt_min S.tip.chart.pos hr
  have hS0 : S0 (min δ r) ⊆ S0 δ := union_subset_union_right _ (ball_subset_ball (min_le_left _ _))
  refine ⟨o, c, G, k₀, min δ r, ℓ₁, ℓ₂, ℓ₃, m, ⟨S.tip.mono hm (min_le_left _ _), ⟨S.logs.d1.mono hS0,
    fun u hu => S.logs.e1 u (hS0 hu), S.logs.n1, S.logs.d2.mono hS0, fun u hu => S.logs.e2 u (hS0 hu), S.logs.n2,
    S.logs.d3.mono hS0, fun u hu => S.logs.e3 u (hS0 hu), S.logs.n3⟩, S.eq, S.arg⟩, hg, hτ, hN, ?_, hv, hu, hc, hcl,
    fun u hu => hb u (ball_subset_ball (min_le_right _ _) hu), ?_⟩
  · rw [hoa]
    show CircleWord.reciprocal (-e.U τ) (-e.U τ - e.X τ) _ = CircleWord.reciprocal (-e.U τ) (-e.V τ) _
    congr 1
    show _ = -(e.U τ + e.X τ)
    ring
  · rwa [image_congr S.eq]

variable {k : ℝ} {V : Window} {e : PlaneRay} {τ T : ℝ} {z : ℂ} {C : GateChart} {x : ℝ} {o : Opening} {c : ℝ}
  {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {m : ℤ} (S : Spot k V e τ T z C x o c G k₀ δ ℓ₁ ℓ₂ ℓ₃ m)
include S

theorem Spot.haw : o.a.w = -e.U τ := by rw [S.a]; rfl

theorem Spot.tip_mem : e.η τ ∈ points V := by
  have : (𝓝[H] (0 : ℂ)).NeBot := by
    have := mem_closure_iff_nhdsWithin_neBot.1 (real_closure_H 0); rwa [Complex.ofReal_zero] at this
  exact S.maps (mem_closure_of_tendsto (S.fit.tip.tip_at S.hg S.hτ S.haw)
    (eventually_mem_nhdsWithin.mono fun u hu => ⟨u, hu, rfl⟩))

/-- **The caps of the chart are seats.** -/
theorem Spot.seat {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) :
    Seat V e τ (Seed.flow k 0 0).ρ o (inest G k₀ a d) := by
  have C' := S.fit.tip
  have n := self_nst C'.chart ha hd hdδ
  refine ⟨S.a, ⟨S.valid, n.valid, fun h => ?_⟩, S.unf, ⟨c, S.hc, S.clear, fun y hy => ?_⟩, fun p hp => ?_, S.tip_mem⟩
  · obtain ⟨v, -, hv, he⟩ := n.outer_closure h
    refine C'.f_ne hv ?_
    rw [← he]; exact N24_1Fin.f_center
  · obtain ⟨t, ht, -, he⟩ := n.outer_flat hy
    have h1 : (t : ℂ) ∈ ball (0 : ℂ) δ := by rwa [mem_ball_zero_iff, Complex.norm_real]
    have h2 := S.small _ h1
    rw [← C'.chart.hat_ball h1, ← he, Complex.norm_real] at h2
    exact h2
  · obtain ⟨v, hv, hv0, rfl⟩ := n.outer_closure hp
    have him : 0 ≤ v.im := by
      rw [closure_kcap (by linarith) (by linarith)] at hv; exact hv.1
    have hcl : v ∈ closure H := by
      rcases eq_or_lt_of_le him with h | h
      · have : v = (v.re : ℂ) := by apply Complex.ext <;> simp [← h]
        rw [this]; exact real_closure_H _
      · exact subset_closure h
    have h1 := (C'.phys_hat_cont v ⟨hv0, him⟩).tendsto.mono_left
      (nhdsWithin_mono v (s := H) fun u hu => ⟨Or.inl hu, le_of_lt (show 0 < u.im from hu)⟩)
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact S.maps (mem_closure_of_tendsto h1
      (eventually_mem_nhdsWithin.mono fun u hu => ⟨u, hu, (Tip.phys_hat hu).symm⟩))

omit S in
theorem image_phys {K : Set ℂ} {s : Set ℂ} :
    phys K o '' (G '' s) = (fun u => phys K o (G u)) '' s := image_image _ _ _

/-- **The regions are ready.** -/
theorem Spot.ready {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) {D' D : Set ℂ}
    (h1 : D' \ e.trace τ ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap a (d / 4))
    (h2 : (fun u => phys (e.trace τ) o (G u)) '' kcap (a + 1) (d / 3) ⊆ D) :
    Ready V (Seed.flow k 0 0).ρ D' D e τ := by
  have h := S.fit.tip.chart
  refine ⟨o, inest G k₀ a d, S.seat ha hd hdδ, ?_, ?_⟩
  · show _ ⊆ phys (e.trace τ) o '' points (icap G k₀ a (d / 4)).inside
    rw [points_cap h ha (by positivity) (by linarith), image_phys]; exact h1
  · show phys (e.trace τ) o '' points (icap G k₀ (a + 1) (d / 3)).inside ⊆ _
    rw [points_cap h (by linarith) (by positivity) (by linarith), image_phys]; exact h2

theorem Spot.inner {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) {D' : Set ℂ}
    (h1 : D' \ e.trace τ ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap a (d / 4)) :
    D' \ e.trace τ ⊆ phys (e.trace τ) o '' points (inest G k₀ a d).inner.inside := by
  show _ ⊆ phys (e.trace τ) o '' points (icap G k₀ a (d / 4)).inside
  rw [points_cap S.fit.tip.chart ha (by positivity) (by linarith), image_phys]; exact h1

/-- The inverse of the physical chart. -/
theorem Spot.back {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) {W : Window}
    (h2 : points W ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap (a + 1) (d / 3)) :
    ∃ fi : ℂ → ℂ, DifferentiableOn ℂ fi (points W) ∧
      MapsTo fi (points W) (points (inest G k₀ a d).middle.inside) ∧
      ∀ w ∈ points W, phys (e.trace τ) o (fi w) = w := by
  have C' := S.fit.tip
  have hk := C'.hull
  have hJ : ∀ w ∈ points W, w ∈ ext (e.trace τ) := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := h2 hw; exact C'.phys_ext hu.1
  have hJD : ∀ w ∈ points W, J (e.trace τ) w ∈ D := fun w hw =>
    mem_ball_zero_iff.2 (mem_punc.1 (hk.J_mem (hJ w hw))).1
  refine ⟨fun w => o.inv (J (e.trace τ) w), (inv_diff o C'.hz).comp (hk.J_diff.mono hJ) hJD, fun w hw => ?_,
    fun w hw => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := h2 hw
    show _ ∈ points (icap G k₀ (a + 1) (d / 3)).inside
    rw [points_cap C'.chart (by linarith) (by positivity) (by linarith)]
    refine ⟨u, hu, ?_⟩
    show G u = o.inv (J (e.trace τ) (F (e.trace τ) (o.f (G u))))
    rw [hk.J_F (C'.punc_mem hu.1), N24_1Fin.inv_f C'.hz (le_of_lt (C'.chart.maps hu.1))]
  · show F (e.trace τ) (o.f (o.inv (J (e.trace τ) w))) = w
    rw [(N24_1Fin.f_inv_D C'.hz (hJD w hw)).1, hk.F_J (hJ w hw)]

/-- **The field of a gate line, read in the nest, is the own field of the ray.** -/
theorem Spot.push (hk : flowing k) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) (wd : Word) {Ob U : Window}
    (hU : U ≠ ⊤) (hOb : points Ob ⊆ H) (dC : DifferentiableOn ℂ C.map H) (iC : InjOn C.map H)
    (mC : MapsTo C.map H (points U)) (hL : Lift H C.map C.arg)
    (hsub : ∀ v ∈ closure (kcap (a + 3) (3 * d / 4)) ∩ H, v + x ∈ points Ob) {θ α : ℝ}
    (hα : -α * chi k = -θ * chi k + m * period k) {h : Fld U} {h₀ : HField}
    (hc : coordField Ob C.map C.arg (chi k) h = restrictField Ob h₀) :
    (lch wd G k₀ δ ℓ₃).localField (inest G k₀ a d) k
        (pullAdd hWin (fun y => y + (x : ℂ)) (fun _ => α * chi k) h₀) =
      pullAdd (inest G k₀ a d).middle.inside (phys (e.trace τ) o)
        (tm (Seed.flow k 0 0) e τ o (inest G k₀ a d)) (moveField (around U z) z (θ * chi k) h) := by
  have C' := S.fit.tip
  have n := self_nst C'.chart ha hd hdδ
  have hx : ∀ u : ℂ, u + x ∈ H ↔ u ∈ H := fun u => N27_3K4.add_mem x
  have hcx : Continuous fun u : ℂ => u + x := by fun_prop
  let Ob' : Window := ⟨(fun u : ℂ => u + x) ⁻¹' points Ob, Ob.isOpen.preimage hcx⟩
  have hO' : points Ob' ⊆ H := fun u hu => (hx u).1 (hOb hu)
  have hO'm : MapsTo (fun u : ℂ => u + x) (points Ob') (points Ob) := fun u hu => hu
  have hinj : InjOn (fun u : ℂ => u + x) (points Ob') := (add_left_injective (x : ℂ)).injOn
  have hdx : DifferentiableOn ℂ (fun u : ℂ => u + x) (points Ob') := by fun_prop
  have hcC : ContinuousOn (fun u => -chi k * C.arg u) H := continuousOn_const.mul hL.1
  have hm1 : MapsTo (fun u => phys (e.trace τ) o (G u)) (points Ob') (points (around U z)) := fun u hu => by
    show phys (e.trace τ) o (G u) ∈ _
    rw [N25_1Fin.mem_around, S.fit.eq u (hO' hu), sub_add_cancel]; exact mC (hOb hu)
  have hd1 := C'.phys_diff.mono hO'
  have hi1 := C'.phys_inj.mono hO'
  -- the field in the chart of the nest
  have key : coordField Ob' (fun u => phys (e.trace τ) o (G u)) (aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃) (chi k)
      (moveField (around U z) z (θ * chi k) h) =
        restrictField Ob' (pullAdd hWin (fun y => y + (x : ℂ)) (fun _ => α * chi k) h₀) := by
    have hle : Ob' ≤ hWin := hO'
    have h1 : restrictField Ob' (pullAdd hWin (fun y => y + (x : ℂ)) (fun _ => α * chi k) h₀) =
        pullAdd Ob' (fun y => y + (x : ℂ)) (fun _ => α * chi k) h₀ := by
      have h3 : MapsTo (fun y : ℂ => y + (x : ℂ)) (points hWin) (points hWin) := fun u hu =>
        (hx u).2 (show u ∈ H from hu)
      rw [← pullAdd_self hle, N4_6FieldCompose.pullAdd_comp (g := fun z => z) (by fun_prop) (add_left_injective (x : ℂ)).injOn
        h3 continuousOn_const differentiableOn_id (injOn_id _) (fun u hu => hle hu) continuousOn_const]
      exact N4_6FieldRead.pullAdd_congr_on _ (fun u _ => rfl) fun u _ => add_zero _
    have hca : ContinuousOn (fun u => -chi k * aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u) (points Ob') :=
      continuousOn_const.mul ((C'.aC_lift S.fit.logs).1.mono hO')
    have h2 : pullAdd Ob' (fun y => y + (x : ℂ)) (fun _ => α * chi k) h₀ =
        pullAdd Ob' (fun y => y + (x : ℂ)) (fun _ => α * chi k) (restrictField Ob h₀) :=
      (N25_6Fin.pullAdd_restr hdx hinj hO'm (show Ob ≤ hWin from hOb) continuousOn_const h₀).symm
    rw [h1, h2, ← hc]
    unfold coordField moveField
    rw [N4_6FieldCompose.pullAdd_comp (dC.mono hOb) (iC.mono hOb) (mC.mono_left hOb) (hcC.mono hOb) hdx hinj hO'm
        continuousOn_const,
      N4_6FieldCompose.pullAdd_comp (by fun_prop) (add_left_injective z).injOn
        (fun w hw => N25_1Fin.mem_around.1 hw) continuousOn_const hd1 hi1 hm1 hca]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun u hu => ?_) fun u hu => ?_
    · show phys (e.trace τ) o (G u) + z = C.map (u + x)
      rw [S.fit.eq u (hO' hu), sub_add_cancel]
    · show θ * chi k + -chi k * aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u = -chi k * C.arg (u + x) + α * chi k
      rw [S.fit.arg u (hO' hu)]
      have hp : period k = 2 * π * chi k := rfl
      have hf : fullTurn = 2 * π := rfl
      rw [hp] at hα
      rw [hf]
      linear_combination hα
  have hid := C'.field_id S.fit.logs n S.hg S.hτ rfl (p := Seed.flow k 0 0) (flat_flow hk.1)
    (by rw [S.a]; exact strength_lifted hk.1 e τ) wd (V := around U z) hO' hd1 hi1 hm1
    (fun v hv => hsub v hv) (moveField (around U z) z (θ * chi k) h)
  have e1 : (localCoord (e.inv τ) ∘ o.f) = phys (e.trace τ) o := funext fun z => inv_eq S.hg S.hτ _
  have hid' : pullAdd (inest G k₀ a d).middle.inside (localCoord (e.inv τ) ∘ o.f)
      (tm (Seed.flow k 0 0) e τ o (inest G k₀ a d)) (moveField (around U z) z (θ * chi k) h) = _ := hid
  rw [← e1, hid']
  show _ = coordField _ _ _ (chi k) (coordField Ob' _ _ (chi k) _)
  rw [key]
  have hmem : ∀ q ∈ points (inest G k₀ a d).middle.inside,
      ∃ u ∈ points Ob', u ∈ H ∧ q = hat G k₀ u ∧ N27_1Fin.back G k₀ δ q = u := fun q hq => by
    obtain ⟨v, hv, h1, h2, h3⟩ := n.outer_points (n.mid_sub hq)
    exact ⟨v, hsub v ⟨hv, h1⟩, h1, h3, by rw [h3]; exact n.h.back_hat (Or.inl h1)⟩
  refine (N25_6Fin.pullAdd_restr (f := N27_1Fin.back G k₀ δ) (fun q hq => ?_) (fun q hq q' hq' he => ?_) (fun q hq => ?_)
    (show Ob' ≤ hWin from hO') (fun q hq => ?_) _).symm
  · obtain ⟨u, -, h1, h2, -⟩ := hmem q hq
    rw [h2]; exact (n.h.hasDeriv_back (Or.inl h1)).differentiableAt.differentiableWithinAt
  · obtain ⟨u, -, -, h2, h4⟩ := hmem q hq
    obtain ⟨u', -, -, h2', h4'⟩ := hmem q' hq'
    rw [h4, h4'] at he
    rw [h2, h2', he]
  · obtain ⟨u, h0, -, -, h4⟩ := hmem q hq
    rw [h4]; exact h0
  · obtain ⟨u, -, h1, h2, h4⟩ := hmem q hq
    have h3 : ContinuousAt ℓ₃ (N27_1Fin.back G k₀ δ q) := by rw [h4]; exact contAt_S0 S.fit.logs.d3 (Or.inl h1)
    have h5 : ContinuousAt (N27_1Fin.back G k₀ δ) q := by rw [h2]; exact n.h.cont_back (Or.inl h1)
    exact (continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp (h3.comp h5)).neg).continuousWithinAt

end IGBlueprint.Lib.N27_3Fin
