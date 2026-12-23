import IGBlueprint.Lib.N50_2FinLam
import IGBlueprint.Lib.N50_2FinSte
import IGBlueprint.Lib.N11_1FinGeo

/-!
# Node 50.2: the map from the packed logarithmic plane to the cover

`lamMap h j`: the point `pk w` goes to the point `up t` of the cover with `Λ t = w + 2πij`, and the end `-1` goes to `0`. It is continuous and
injective over the closed disk and gives strip charts of the lenses inside the disk (`pct_of`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open Complex (exp)
open IGBlueprint.Lib.N62_7Fin (up up_cont up_inj up_half up_ne up_tendsto exchange_up)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

/-- An injective map which is conformal in the half-plane is a strip chart. -/
theorem strip_of_inj {g : SphereMap} (hc : ContinuousOn g (closure half)) (hi : InjOn g (closure half)) (hp : ∀ x ∈ half, g x ≠ pole)
    (hd : ∀ z ∈ H, DifferentiableAt ℂ (localCoord g) z) : StripChart g (g '' half) (g (pt 0)) (g pole) := by
  have hv : ∀ z ∈ H, g (pt z) = pt (localCoord g z) := fun z hz => (IGBlueprint.Lib.N11_1FinGeo.pt_value (hp _ ⟨z, hz, rfl⟩)).symm
  have hH : IsOpen H := N29_7Fin.H_open
  have hdo : DifferentiableOn ℂ (localCoord g) H := fun z hz => (hd z hz).differentiableWithinAt
  have hio : InjOn (localCoord g) H := fun x hx y hy e => OnePoint.coe_injective
    (hi (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨y, hy, rfl⟩) (by show g (pt x) = g (pt y); rw [hv x hx, hv y hy, e]))
  have himg : g '' half = pt '' (localCoord g '' H) := by
    ext p; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (hv z hz).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, hv z hz⟩
  have ho : IsOpen (localCoord g '' H) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have h2 := QuantumZipper.CA.deriv_ne_zero_of_injOn hH hdo hio hz
    rw [← ((hdo.analyticOnNhd hH) z hz).hasStrictDerivAt.map_nhds_eq h2]
    exact image_mem_map (hH.mem_nhds hz)
  have ho' : IsOpen (g '' half) := himg ▸ OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
  have hcn : IsConnected (g '' half) := N1_2.isRegion_half.2.image _ (hc.mono subset_closure)
  refine ⟨⟨⟨⟨N1_2.isRegion_half, ⟨ho', hcn⟩, (hi.mono subset_closure).bijOn_image, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, rfl, rfl⟩, hi⟩
  obtain ⟨w, hw, e⟩ := hz
  exact hd z (OnePoint.coe_injective e ▸ hw)

variable {M Λ : ℂ → ℂ} (h : Lam M Λ) (h0 : M 0 = 0)

/-- **The map to the cover.** -/
def lamMap (h : Lam M Λ) (j : ℤ) (p : Sph) : Sph := if p = pt (-1) then pt 0 else up (h.ri (unpack p + j * (2 * π * Complex.I)))

/-- A set over the closed disk. -/
def OverD (M : ℂ → ℂ) (K : Set Sph) : Prop := ∀ p ∈ K, p = pt (-1) ∨ ∃ w, p = pt (pk w) ∧ exp w ∈ M '' closedBall 0 1

theorem pk_ne (w : ℂ) : pt (pk w) ≠ pt (-1) := fun e => neg_one_notMem_Diam (OnePoint.coe_injective e ▸ pk_mem w)

theorem lamMap_pk (j : ℤ) (w : ℂ) : lamMap h j (pt (pk w)) = up (h.ri (w + j * (2 * π * Complex.I))) := by
  unfold lamMap; rw [ite_eq_right (pk_ne w), unpack_pk]

theorem lamMap_end (j : ℤ) : lamMap h j (pt (-1)) = pt 0 := ite_eq_left rfl

include h h0 in
theorem over_img {w : ℂ} (hw : exp w ∈ M '' closedBall 0 1) (j : ℤ) : w + j * (2 * π * Complex.I) ∈ Λ '' Lh := by
  obtain ⟨m, hm, e⟩ := hw
  obtain ⟨t, ht, e1, -⟩ := h.onto (w := w + j * (2 * π * Complex.I)) hm h0
    (by rw [show exp (w + j * (2 * π * Complex.I)) = exp w from Complex.exp_eq_exp_iff_exists_int.2 ⟨j, rfl⟩, e])
  exact ⟨t, ht, e1⟩

include h h0 in
theorem lamMap_inj (j : ℤ) {K : Set Sph} (hK : OverD M K) : InjOn (lamMap h j) K := by
  intro p hp q hq e
  rcases hK p hp with rfl | ⟨w, rfl, hw⟩ <;> rcases hK q hq with rfl | ⟨v, rfl, hv⟩
  · rfl
  · rw [lamMap_end, lamMap_pk] at e; exact absurd e.symm (up_ne _)
  · rw [lamMap_end, lamMap_pk] at e; exact absurd e (up_ne _)
  · rw [lamMap_pk, lamMap_pk] at e
    have e1 := congrArg Λ (up_inj e)
    rw [(h.ri_mem (over_img h h0 hw j)).2, (h.ri_mem (over_img h h0 hv j)).2] at e1
    rw [add_right_cancel e1]

include h h0 in
theorem lamMap_cont (j : ℤ) {K : Set Sph} (hK : OverD M K) : ContinuousOn (lamMap h j) K := by
  intro p hp
  have hsub : pt ⁻¹' K ⊆ insert (-1) (Diam ∩ (fun v => unpk v + j * (2 * π * Complex.I)) ⁻¹' (Λ '' Lh)) := fun v hv => by
    rcases hK _ hv with e | ⟨w, e, hw⟩
    · exact .inl (OnePoint.coe_injective e)
    · refine .inr ?_
      rw [show v = pk w from OnePoint.coe_injective e]
      refine ⟨pk_mem w, ?_⟩
      show unpk (pk w) + j * (2 * π * Complex.I) ∈ Λ '' Lh
      rw [unpk_pk]; exact over_img h h0 hw j
  have hf : ∀ v ∈ Diam, lamMap h j (pt v) = up (h.ri (unpk v + j * (2 * π * Complex.I))) := fun v hv => by
    rw [← pk_unpk hv, lamMap_pk, unpk_pk]
  rcases hK p hp with rfl | ⟨w, rfl, hw⟩
  · show Tendsto (lamMap h j) (𝓝[K] (pt (-1))) (𝓝 (lamMap h j (pt (-1))))
    rw [lamMap_end, show 𝓝[K] (pt (-1)) = map pt (𝓝[pt ⁻¹' K] (-1)) from OnePoint.nhdsWithin_coe K (-1), tendsto_map'_iff]
    refine Tendsto.mono_left ?_ (nhdsWithin_mono _ hsub)
    rw [nhdsWithin_insert, tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [tendsto_pure_left]; intro s hs
      show lamMap h j (pt (-1)) ∈ s
      rw [lamMap_end]; exact mem_of_mem_nhds hs
    · set F := 𝓝[Diam ∩ (fun v => unpk v + j * (2 * π * Complex.I)) ⁻¹' (Λ '' Lh)] (-1 : ℂ) with hF
      have h1 : Tendsto (fun v => (unpk v).re) F atBot := tendsto_unpk_neg_one.mono_left (nhdsWithin_mono _ inter_subset_left)
      have h2 : Tendsto (fun v => ‖unpk v + j * (2 * π * Complex.I)‖) F atTop := by
        refine tendsto_atTop_mono (fun v => ?_) (tendsto_neg_atBot_atTop.comp h1)
        have h3 := Complex.abs_re_le_norm (unpk v + j * (2 * π * Complex.I))
        have h4 : (unpk v + j * (2 * π * Complex.I)).re = (unpk v).re := by simp
        rw [h4] at h3
        exact (neg_le_abs _).trans h3
      have hm : ∀ᶠ v in F, v ∈ Diam ∩ (fun v => unpk v + j * (2 * π * Complex.I)) ⁻¹' (Λ '' Lh) := self_mem_nhdsWithin
      refine (up_tendsto (h.ri_far (hm.mono fun v hv => hv.2) h2)).congr' ?_
      filter_upwards [hm] with v hv
      exact (hf v hv.1).symm
  · show Tendsto (lamMap h j) (𝓝[K] (pt (pk w))) (𝓝 (lamMap h j (pt (pk w))))
    rw [show 𝓝[K] (pt (pk w)) = map pt (𝓝[pt ⁻¹' K] (pk w)) from OnePoint.nhdsWithin_coe K (pk w), tendsto_map'_iff]
    have hne : pk w ≠ -1 := fun e => pk_ne w (congrArg pt e)
    have hle : 𝓝[pt ⁻¹' K] (pk w) ≤ 𝓝[Diam ∩ (fun v => unpk v + j * (2 * π * Complex.I)) ⁻¹' (Λ '' Lh)] (pk w) := by
      refine nhdsWithin_le_iff.2 ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hne)] with v hv hv'
      exact (hsub hv).resolve_left hv'
    have hmw : pk w ∈ Diam ∩ (fun v => unpk v + j * (2 * π * Complex.I)) ⁻¹' (Λ '' Lh) :=
      ⟨pk_mem w, by show unpk (pk w) + j * (2 * π * Complex.I) ∈ Λ '' Lh; rw [unpk_pk]; exact over_img h h0 hw j⟩
    have hc : ContinuousOn (fun v => up (h.ri (unpk v + j * (2 * π * Complex.I)))) (Diam ∩ (fun v => unpk v + j * (2 * π * Complex.I)) ⁻¹' (Λ '' Lh)) :=
      up_cont.comp_continuousOn (h.ri_cont.comp ((continuousOn_unpk.mono inter_subset_left).add continuousOn_const) fun v hv => hv.2)
    refine ((hc _ hmw).mono_left hle).congr' ?_ |>.trans (by rw [hf _ (pk_mem w)])
    exact (eventually_of_mem (hle self_mem_nhdsWithin) fun v hv => (hf v hv.1).symm)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {Z : Side → Set ℝ} {u w : Side → Lens → ℝ}
    {P : Side → ℝ → ℝ} {V : Lens}

include h h0 in
/-- **The late part over the disk is mapped to the cover.** -/
theorem pct_of (H : Wls a c T B φ S Z u w P) (hV : V ∈ T) (j : ℤ) (hK : OverD M (H.lateK V))
    (hin : ∀ l ∈ lateT T φ V, ∀ w ∈ points l.dom, exp w ∈ M '' ball 0 1) : Pct (lamMap h j) H V := by
  have hc := lamMap_cont h h0 j hK
  have hi := lamMap_inj h h0 j hK
  refine ⟨hV, hc, hi, fun l hl => ?_⟩
  have hv := (H.run.inc l hl.1).1
  have hm : MapsTo l.chart (closure half) (H.lateK V) := fun x hx => H.late_cl hV hl.1 hl.2 (hv.2.2.2.1.mapsTo hx)
  have himg : lamMap h j '' l.room = (lamMap h j ∘ l.chart) '' half := by
    rw [image_comp]
    congr 1
    have h1 := fun {x : Sph} (hx : x ∈ closure half) => N48_4Fin.lens_point hv (H.run.cpt l hl.1) hx
    refine Subset.antisymm ?_ (image_subset_iff.2 hv.2.1)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, e⟩ := hv.1.2.2.1.surjOn (show pt w ∈ onSphere l.dom from ⟨w, hw, rfl⟩)
    refine ⟨x, hx, ?_⟩
    have e : unpack (l.chart x) = w := OnePoint.coe_injective e
    rw [← (h1 (subset_closure hx)).1, e]
  have hpt : ∀ z ∈ IGBlueprint.H, ∃ w ∈ points l.dom, unpack (l.chart (pt z)) = w ∧ l.chart (pt z) = pt (pk w) := fun z hz => by
    obtain ⟨w, hw, e⟩ := hv.2.1 (show pt z ∈ half from ⟨z, hz, rfl⟩)
    exact ⟨w, hw, by rw [← e]; exact unpack_pk w, e.symm⟩
  rw [himg]
  refine strip_of_inj (hc.comp hv.2.2.1 hm) (hi.comp hv.2.2.2.1.injOn hm) ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩ e
    obtain ⟨w, hw, -, e1⟩ := hpt z hz
    have e : lamMap h j (l.chart (pt z)) = pole := e
    rw [e1, lamMap_pk, ← N60_2Fin.up_zero] at e
    have e2 := up_inj e
    obtain ⟨m, hm, e3⟩ := hin l hl w hw
    obtain ⟨t, ht, e4, e5⟩ := h.onto (w := w + j * (2 * π * Complex.I)) (ball_subset_closedBall hm) h0
      (by rw [show exp (w + j * (2 * π * Complex.I)) = exp w from Complex.exp_eq_exp_iff_exists_int.2 ⟨j, rfl⟩, e3])
    rw [← e4, h.ri_eq ht] at e2
    rw [e2, Complex.exp_zero] at e5
    rw [← e5] at hm; simp at hm
  · obtain ⟨w, hw, e1, e2⟩ := hpt z hz
    obtain ⟨m, hm, e3⟩ := hin l hl w hw
    obtain ⟨t, ht, e4, e5⟩ := h.onto (w := w + j * (2 * π * Complex.I)) (ball_subset_closedBall hm) h0
      (by rw [show exp (w + j * (2 * π * Complex.I)) = exp w from Complex.exp_eq_exp_iff_exists_int.2 ⟨j, rfl⟩, e3])
    have ht' : t.re < 0 := by
      rw [← e5, mem_ball_zero_iff, Complex.norm_exp] at hm; exact Real.exp_lt_one_iff.1 hm
    have hu : DifferentiableAt ℂ (fun z => unpack (l.chart (pt z))) z := by
      have := hv.1.2.2.2.2 z ⟨z, hz, rfl⟩ (OnePoint.coe_ne_infty _)
      exact this
    have hr : DifferentiableAt ℂ (fun z => h.ri (unpack (l.chart (pt z)) + j * (2 * π * Complex.I))) z := by
      refine DifferentiableAt.comp (g := h.ri) z ?_ (hu.add_const _)
      show DifferentiableAt ℂ h.ri (unpack (l.chart (pt z)) + _)
      rw [e1, ← e4]; exact h.ri_dif ht'
    have hne : ∀ᶠ y in 𝓝 z, h.ri (unpack (l.chart (pt y)) + j * (2 * π * Complex.I)) ≠ 0 := by
      refine hr.continuousAt.eventually_ne ?_
      show h.ri (unpack (l.chart (pt z)) + _) ≠ 0
      rw [e1, ← e4, h.ri_eq ht]
      exact fun h => by rw [h] at ht'; simp at ht'
    have h5 : DifferentiableAt ℂ (fun y => -(-Complex.I * h.ri (unpack (l.chart (pt y)) + j * (2 * π * Complex.I)))⁻¹) z :=
      ((hr.const_mul _).inv (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hne.self_of_nhds)).neg
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [N29_7Fin.H_open.mem_nhds hz, hne] with y hy hy0
    obtain ⟨v, -, k1, k2⟩ := hpt y hy
    show value (lamMap h j (l.chart (pt y))) = _
    rw [k1] at hy0 ⊢
    rw [k2, lamMap_pk]
    show value (exchange (pt (-Complex.I * _))) = _
    rw [N6_3.exchange_pt (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hy0)]; rfl

end IGBlueprint.Lib.N50_2Fin
