import IGBlueprint.Lib.N6_3Arg
import IGBlueprint.Lib.N6_3Inv
import IGBlueprint.Lib.N6_3Zip
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N17_2Raw
import InteractingSLE.Spec.Sec7.A136BdryCont
import QuantumZipper.Proofs.RS.TraceShift

/-!
# Node 6.3: the segment of the chart launch is the conjugated unzipping map near `0`

The launch `chartLaunch W T u v` embeds the closed half disk by `hc = exchange ∘ f_T ∘ exchange`.
Its segment reads the chord until the image of the inner arc, through the inverse of the
embedding. Write `ψ = conjX (uzChart W T) = exchange ∘ F̄ ∘ exchange`, where `F̄` is the boundary
extension of the unzipping map.

* `embed_conj`: on the closed upper half, wherever `ψ` lands in the closed outer half disk,
  `hc ∘ ψ` is the identity. In `ℍ` this is `f_T ∘ f_T⁻¹ = id`; on the line it follows by
  continuity, since `F̄` lands far from the hull there.
* `trace_sub`: until the chord meets the image of the inner arc, `ψ` keeps it in the closed inner
  half disk. The path `ψ ∘ c` cannot leave the half disk without crossing the arc
  (`path_mem`, the argument of `N37_3.run_mem_closure` for any path).
* `segment_eq`: so the segment is the cut chord mapped by `ψ`, and `stub_eq` gives the stub
  clause of `ChartRest`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N6_3Rest

open IGBlueprint N6_3Launch N6_3Arg
open QuantumZipper (fwdMap fwdHull fwdMapInv Hbar)

local notation "HH" => QuantumZipper.H

variable {W : ℝ → ℝ} {T : ℝ}

/-- The boundary extension of the unzipping map. -/
abbrev ext (W : ℝ → ℝ) (T : ℝ) : ℂ → ℂ := extendFrom HH (fwdMapInv W T)

/-- The conjugated unzipping chart. -/
abbrev psi (W : ℝ → ℝ) (T : ℝ) : SphereMap := N6_3.conjX (N6_3Inv.uzChart W T)

theorem H_sub_Hbar : HH ⊆ Hbar := fun z (hz : 0 < z.im) => (le_of_lt hz : 0 ≤ z.im)

theorem neg_inv_mem_Hbar {z : ℂ} (hz : z ∈ Hbar) : -z⁻¹ ∈ Hbar := by
  show 0 ≤ (-z⁻¹).im
  rw [im_neg_inv]
  exact div_nonneg hz (Complex.normSq_nonneg z)

theorem neg_inv_neg_inv (z : ℂ) : -(-z⁻¹)⁻¹ = z := by rw [inv_neg, inv_inv, neg_neg]

section Core

variable {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W)
  (hW0 : W 0 = 0) (hT : 0 < T)

include hη hW hW0 hT in
theorem continuousOn_ext : ContinuousOn (ext W T) Hbar :=
  continuousOn_extendFrom (by rw [InteractingSLE.closure_H]) (hη.hasBdryLimits hW hW0 hT.le)

include hW hW0 hT in
theorem ext_of_mem {z : ℂ} (hz : z ∈ HH) : ext W T z = fwdMapInv W T z := by
  have hcz : ContinuousWithinAt (fwdMapInv W T) HH z :=
    QuantumZipper.E6.continuousOn_fwdMapInv_H hW hW0 hT.le z hz
  exact extendFrom_eq (subset_closure hz) hcz.tendsto

include hη hW hW0 hT in
theorem ext_mem {u : ℂ} (hu : u ∈ Hbar) : ext W T u ∈ Hbar := by
  have hc : ContinuousWithinAt (ext W T) HH u :=
    (continuousOn_ext hη hW hW0 hT u hu).mono H_sub_Hbar
  have hu' : u ∈ closure HH := by rw [InteractingSLE.closure_H]; exact hu
  have h1 := hc.mem_closure_image hu'
  have h2 : ext W T '' HH ⊆ HH := by
    rintro _ ⟨z, hz, rfl⟩
    rw [ext_of_mem hW hW0 hT hz]
    exact (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hT.le hz).1
  rw [← InteractingSLE.closure_H]
  exact closure_mono h2 h1

include hη hW hW0 hT in
theorem norm_ext_sub {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) T, |W s| ≤ M) {u : ℂ} (hu : u ∈ Hbar) :
    ‖ext W T u - u‖ ≤ 24 * M + 8 * √T :=
  InteractingSLE.Sec7.A136.norm_extendFrom_fwdMapInv_sub_le hW hW0 hT.le hM
    (hη.hasBdryLimits hW hW0 hT.le) hu

include hη hW hW0 hT in
/-- **The forward map undoes the extension where the extension lands far from the hull.** -/
theorem fwdMap_ext {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) T, |W s| ≤ M) {u : ℂ} (hu : u ∈ Hbar)
    (hfar : M + 3 * √T < ‖ext W T u‖) : fwdMap W T (ext W T u) = u := by
  rcases (show (0 : ℝ) ≤ u.im from hu).lt_or_eq with hpos | hzero
  · rw [ext_of_mem hW hW0 hT hpos]
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hT.le hpos
  · have hu' : u ∈ closure HH := by rw [InteractingSLE.closure_H]; exact hu
    have : (𝓝[HH] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu'
    have h1 : Tendsto (ext W T) (𝓝[HH] u) (𝓝 (ext W T u)) :=
      ((continuousOn_ext hη hW hW0 hT u hu).mono H_sub_Hbar).tendsto
    have h2 : Tendsto (fun z => fwdMap W T (ext W T z)) (𝓝[HH] u)
        (𝓝 (fwdMap W T (ext W T u))) :=
      (diffAt_far hW hW0 hT hM hfar).continuousAt.tendsto.comp h1
    have h3 : Tendsto (fun z => fwdMap W T (ext W T z)) (𝓝[HH] u) (𝓝 u) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [ext_of_mem hW hW0 hT hz, QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hT.le hz]
      rfl
    exact tendsto_nhds_unique h2 h3

end Core

/-! ### The conjugated chart on the sphere -/

theorem uz_pt {u : ℂ} (hu : u ∈ Hbar) : N6_3Inv.uzChart W T (pt u) = pt (ext W T u) := by
  have hf : N6_3Inv.foldI u = u := Complex.ext rfl (abs_of_nonneg hu)
  show pt (extendFrom HH (fwdMapInv W T) (N6_3Inv.foldI u)) = _
  rw [hf]

theorem uz_pole : N6_3Inv.uzChart W T pole = pole := rfl

theorem uz_ne_pole (z : ℂ) : N6_3Inv.uzChart W T (pt z) ≠ pole := OnePoint.coe_ne_infty _

theorem psi_zero : psi W T (pt 0) = pt 0 := by
  show exchange (N6_3Inv.uzChart W T (exchange (pt 0))) = pt 0
  rw [N6_3.exchange_zero, uz_pole, N6_3.exchange_pole]

theorem psi_pole : psi W T pole = exchange (pt (ext W T 0)) := by
  show exchange (N6_3Inv.uzChart W T (exchange pole)) = _
  rw [N6_3.exchange_pole, uz_pt (show (0 : ℂ) ∈ Hbar from le_refl (0 : ℝ))]

theorem psi_pt {z : ℂ} (hz : z ∈ Hbar) (hz0 : z ≠ 0) :
    psi W T (pt z) = exchange (pt (ext W T (-z⁻¹))) := by
  show exchange (N6_3Inv.uzChart W T (exchange (pt z))) = _
  rw [N6_3.exchange_pt hz0, uz_pt (neg_inv_mem_Hbar hz)]

theorem eq_zero_of_psi {y : Sph} (h : psi W T y = pt 0) : y = pt 0 := by
  have h1 : N6_3Inv.uzChart W T (exchange y) = pole := by
    have := congrArg exchange h
    change exchange (exchange (N6_3Inv.uzChart W T (exchange y))) = exchange (pt 0) at this
    rwa [N3_2.exchange_exchange, N6_3.exchange_zero] at this
  have h2 : exchange y = pole := by
    induction hq : exchange y using OnePoint.rec with
    | infty => rfl
    | coe u => rw [hq] at h1; exact absurd h1 (uz_ne_pole u)
  have := congrArg exchange h2
  rwa [N3_2.exchange_exchange, N6_3.exchange_pole] at this

section Chart

variable {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W)
  (hW0 : W 0 = 0) (hT : 0 < T) {M ρ : ℝ} (hg : Good W T M (3 * ρ))

include hη hW hW0 hT in
theorem continuous_psi : Continuous (psi W T) :=
  N6_3.continuous_conjX (N6_3Inv.continuous_uzChart hη hW hW0 hT)

include hη hW hW0 hT in
theorem psi_mem {y : Sph} (hy : y ∈ closure half) : psi W T y ∈ closure half := by
  have h1 : exchange y ∈ closure half := N17_2Raw.mapsTo_exchange hy
  have h2 : N6_3Inv.uzChart W T (exchange y) ∈ closure half := by
    induction hq : exchange y using OnePoint.rec with
    | infty => exact N1_1.pole_mem_closure_half
    | coe u =>
      rw [hq] at h1
      have hu : u ∈ Hbar := N1_1.mem_closure_half h1
      change N6_3Inv.uzChart W T (pt u) ∈ closure half
      rw [uz_pt hu]
      have := N6_3Inv.foldS_mem (pt (ext W T u))
      have hf : N6_3Inv.foldI (ext W T u) = ext W T u :=
        Complex.ext rfl (abs_of_nonneg (ext_mem hη hW hW0 hT hu))
      rwa [show N6_3Inv.foldS (pt (ext W T u)) = pt (N6_3Inv.foldI (ext W T u)) from rfl,
        hf] at this
  exact N17_2Raw.mapsTo_exchange h2

include hg in
theorem key {v : ℂ} (h : exchange (pt v) ∈ pt '' K (3 * ρ)) :
    v ≠ 0 ∧ M + 3 * √T < ‖v‖ ∧ 2 * (24 * M + 8 * √T) ≤ ‖v‖ ∧
      OnePoint.map (hc W T) (exchange (pt v)) = pt (-(fwdMap W T v)⁻¹) := by
  by_cases hv : v = 0
  · rw [hv, N6_3.exchange_zero] at h
    obtain ⟨x, -, hx⟩ := h
    exact absurd hx (OnePoint.coe_ne_infty x)
  rw [N6_3.exchange_pt hv] at h ⊢
  obtain ⟨x, hxK, hx⟩ := h
  have hxv : x = -v⁻¹ := OnePoint.coe_injective hx
  have hx0 : x ≠ 0 := by rw [hxv]; exact neg_ne_zero.2 (inv_ne_zero hv)
  have hgx := hg.2.2 x hx0 hxK.2
  rw [hxv, neg_inv_neg_inv] at hgx
  refine ⟨hv, hgx.1, hgx.2.2, ?_⟩
  show pt (hc W T (-v⁻¹)) = _
  rw [hc_of_ne (neg_ne_zero.2 (inv_ne_zero hv)), neg_inv_neg_inv]

include hη hW hW0 hT hg in
/-- **The embedding undoes the conjugated chart** wherever the chart lands in the closed outer
half disk. -/
theorem embed_conj {y : Sph} (hy : y ∈ closure half) (hK : psi W T y ∈ pt '' K (3 * ρ)) :
    OnePoint.map (hc W T) (psi W T y) = y := by
  have hB : 0 < 24 * M + 8 * √T := by
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hg.2.1 0 ⟨le_rfl, hT.le⟩)
    have := Real.sqrt_pos.2 hT
    positivity
  induction y using OnePoint.rec with
  | infty =>
    exfalso
    change psi W T pole ∈ pt '' K (3 * ρ) at hK
    rw [psi_pole] at hK
    obtain ⟨-, -, h2, -⟩ := key hg hK
    have h3 := norm_ext_sub hη hW hW0 hT hg.2.1 (show (0 : ℂ) ∈ Hbar from le_refl (0 : ℝ))
    rw [sub_zero] at h3
    linarith
  | coe z =>
    change OnePoint.map (hc W T) (psi W T (pt z)) = pt z
    change psi W T (pt z) ∈ pt '' K (3 * ρ) at hK
    have hz : z ∈ Hbar := N1_1.mem_closure_half hy
    by_cases hz0 : z = 0
    · rw [hz0, psi_zero]
      show pt (hc W T 0) = pt 0
      rw [hc_zero]
    rw [psi_pt hz hz0] at hK ⊢
    obtain ⟨-, hfar, -, hmap⟩ := key hg hK
    rw [hmap, fwdMap_ext hη hW hW0 hT hg.2.1 (neg_inv_mem_Hbar hz) hfar, neg_inv_neg_inv]

end Chart

/-! ### A path from `0` in the closed upper half stays in a cap until its edge -/

/-- `N37_3.run_mem_closure` for any continuous path. -/
theorem path_mem {A : Cap} (hA : A.valid) {γ : ℝ → Sph} (hγ : Continuous γ) (h0 : γ 0 = pt 0)
    {T : ℝ} (hT0 : 0 ≤ T) (hh : ∀ s ∈ Icc (0 : ℝ) T, γ s ∈ closure half)
    (hnE : ∀ s ∈ Ico (0 : ℝ) T, γ s ∉ A.edge.trace) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T) :
    γ t ∈ closure (onSphere A.inside) := by
  set F := closure (onSphere A.inside) with hF
  set E := A.edge.trace with hE
  have h0F : γ 0 ∈ F := by
    rw [h0]
    exact N37_3.realPt_mem_closure hA ⟨hA.1.le, hA.2.1.le⟩
  have hloc : ∀ p ∈ F, p ∉ E → ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧ V ∩ closure half ⊆ F := by
    intro p hpF hpE
    by_cases hpi : p ∈ onSphere A.inside
    · exact ⟨_, N37_3.isOpen_onSphere _, hpi, fun y hy => subset_closure hy.1⟩
    · have hfr : p ∈ frontier (onSphere A.inside) := by
        rw [(N37_3.isOpen_onSphere _).frontier_eq]
        exact ⟨hpF, hpi⟩
      rw [N37_3.frontier_of_valid hA] at hfr
      rcases hfr with hpE' | ⟨x, hx, rfl⟩
      · exact absurd hpE' hpE
      obtain ⟨ε, hε, hεF⟩ := N37_3.nhd_closure_inside hA hx hpE
      refine ⟨pt '' Metric.ball (x : ℂ) ε,
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
        ⟨x, Metric.mem_ball_self hε, rfl⟩, ?_⟩
      rintro _ ⟨⟨w, hw, rfl⟩, hwh⟩
      exact hεF w hw (N1_1.mem_closure_half hwh)
  set Wo := ⋃₀ {V : Set Sph | IsOpen V ∧ V ∩ closure half ⊆ F} with hWo
  have hWoo : IsOpen Wo := isOpen_sUnion fun V hV => hV.1
  have hWF : Wo ∩ closure half ⊆ F := by
    rintro y ⟨⟨V, hV, hyV⟩, hyh⟩
    exact hV.2 ⟨hyV, hyh⟩
  set S := γ '' Ico 0 T with hS
  have hSpre : IsPreconnected S := isPreconnected_Ico.image _ hγ.continuousOn
  have hSh : S ⊆ closure half := by
    rintro _ ⟨s, hs, rfl⟩
    exact hh s ⟨hs.1, hs.2.le⟩
  have hSWF : S ⊆ Wo ∪ Fᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hsF : γ s ∈ F
    · obtain ⟨V, hVo, hsV, hVF⟩ := hloc _ hsF (hnE s hs)
      exact Or.inl ⟨V, ⟨hVo, hVF⟩, hsV⟩
    · exact Or.inr hsF
  have hdisj : S ∩ (Wo ∩ Fᶜ) = ∅ := by
    ext y
    exact ⟨fun ⟨hyS, hyW, hyF⟩ => hyF (hWF ⟨hyW, hSh hyS⟩), fun h => h.elim⟩
  rcases eq_or_lt_of_le hT0 with hT00 | hTpos
  · have : t = 0 := le_antisymm (ht.trans hT00.symm.le) ht0
    rw [this]
    exact h0F
  have hSF : S ⊆ F := by
    rcases (isPreconnected_iff_subset_of_disjoint.1 hSpre) Wo Fᶜ hWoo
      isClosed_closure.isOpen_compl hSWF hdisj with hSW | hSF'
    · exact fun y hy => hWF ⟨hSW hy, hSh hy⟩
    · exact absurd h0F (hSF' ⟨0, ⟨le_rfl, hTpos⟩, rfl⟩)
  rcases eq_or_lt_of_le ht with htT | htT
  · have hcl : T ∈ closure (Ico (0 : ℝ) T) := by
      rw [closure_Ico hTpos.ne]
      exact ⟨hT0, le_rfl⟩
    have := image_closure_subset_closure_image hγ ⟨T, hcl, rfl⟩
    rw [htT]
    exact (isClosed_closure.closure_subset_iff.2 hSF) this
  · exact hSF ⟨t, ⟨ht0, htT⟩, rfl⟩

/-! ### The segment of the chart launch -/

section Segment

variable {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W)
  (hW0 : W 0 = 0) (hT : 0 < T) {M ρ : ℝ} (hg : Good W T M (3 * ρ))

/-- The image of the inner arc. -/
abbrev edgeImg (W : ℝ → ℝ) (T ρ : ℝ) : Set Sph :=
  OnePoint.map (hc W T) '' (N6_3Nest.semiNest ρ).inner.edge.trace

theorem closure_inner {ρ : ℝ} (hρ : 0 < ρ) :
    closure (onSphere (N6_3Nest.semiNest ρ).inner.inside) = pt '' K ρ := by
  show closure (onSphere (hCap ρ)) = _
  rw [N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi hρ]

theorem closure_outer {ρ : ℝ} (hρ : 0 < ρ) :
    closure (onSphere (N6_3Nest.semiNest ρ).outer.inside) = pt '' K (3 * ρ) := by
  show closure (onSphere (hCap (3 * ρ))) = _
  rw [N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi (by linarith)]

theorem inner_valid {ρ : ℝ} (hρ : 0 < ρ) : (N6_3Nest.semiNest ρ).inner.valid :=
  N6_3Nest.semiCap_valid hρ

theorem edge_sub {ρ : ℝ} (hρ : 0 < ρ) : (N6_3Nest.semiNest ρ).inner.edge.trace ⊆ pt '' K ρ := by
  intro x hx
  rw [← closure_inner hρ]
  refine frontier_subset_closure ?_
  rw [N37_3.frontier_of_valid (inner_valid hρ)]
  exact Or.inl hx

theorem K_mono {ρ : ℝ} (hρ : 0 < ρ) : pt '' K ρ ⊆ pt '' K (3 * ρ) :=
  image_mono fun z hz => ⟨hz.1, hz.2.trans (by linarith)⟩

include hη hW hW0 hT hg in
/-- **Until the image of the inner arc, the chord is the embedding of its conjugated image, and
that image stays in the closed inner half disk.** -/
theorem trace_sub (hρ : 0 < ρ) {c : Curve} (h0 : c.start = pt 0)
    (htr : c.trace ⊆ closure half) :
    ∀ y ∈ (c.through (edgeImg W T ρ)).trace,
      psi W T y ∈ pt '' K ρ ∧ OnePoint.map (hc W T) (psi W T y) = y := by
  intro y hy
  obtain ⟨t, ⟨ht0, htT⟩, rfl⟩ := N37_3.trace_through_subset c _ hy
  obtain ⟨hT0, hT1⟩ := N37_3.firstTime_mem c (edgeImg W T ρ)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, c.run s ∈ closure half := fun s hs => htr ⟨s, hs, rfl⟩
  have hψc := continuous_psi hη hW hW0 hT
  have hkey := path_mem (inner_valid hρ) (γ := fun s => psi W T (c.run s))
    (hψc.comp (N17_2Window.continuous_run c))
    (by show psi W T c.start = pt 0; rw [h0, psi_zero]) hT0
    (fun s hs => psi_mem hη hW hW0 hT (hin s ⟨hs.1, hs.2.trans hT1⟩)) ?_ ht0 htT
  · have hk : psi W T (c.run t) ∈ pt '' K ρ := by
      have := hkey
      rwa [closure_inner hρ] at this
    exact ⟨hk, embed_conj hη hW hW0 hT hg (hin t ⟨ht0, htT.trans hT1⟩) (K_mono hρ hk)⟩
  · intro s hs hsE
    have hsE' : psi W T (c.run s) ∈ (N6_3Nest.semiNest ρ).inner.edge.trace := hsE
    have he := embed_conj hη hW hW0 hT hg (hin s ⟨hs.1, hs.2.le.trans hT1⟩)
      (K_mono hρ (edge_sub hρ hsE'))
    have hmem : c.run s ∈ edgeImg W T ρ := ⟨_, hsE', he⟩
    exact absurd (N37_3.firstTime_le ⟨hs.1, hs.2.le.trans hT1⟩ hmem) (not_le.2 hs.2)

include hη hW hW0 hT hg in
/-- **The segment of the chart launch is the cut chord mapped by the conjugated chart.** -/
theorem segment_eq (hρ : 0 < ρ) {u v : ℝ} (hu : -2 < u) (hv : -2 < v) {c : Curve}
    (h0 : c.start = pt 0) (htr : c.trace ⊆ closure half) :
    (chartLaunch W T u v).segment (N6_3Nest.semiNest ρ) c =
      (c.through (edgeImg W T ρ)).map (psi W T) := by
  have hval := chartLaunch_valid hW hW0 hT hg hu hv
  have hinj : InjOn (OnePoint.map (hc W T)) (pt '' K (3 * ρ)) := by
    have := hval.2.2.2.1
    rwa [closure_outer hρ] at this
  show ((c.through (edgeImg W T ρ)).map (InverseOn (OnePoint.map (hc W T))
    (closure (onSphere (N6_3Nest.semiNest ρ).outer.inside)))) = _
  rw [closure_outer hρ]
  refine N17_2Chart.map_congr (K := (c.through (edgeImg W T ρ)).trace) subset_rfl ?_
  intro y hy
  obtain ⟨hk, he⟩ := trace_sub hη hW hW0 hT hg hρ h0 htr y hy
  have hex : ∃ x, x ∈ pt '' K (3 * ρ) ∧ OnePoint.map (hc W T) x = y :=
    ⟨psi W T y, K_mono hρ hk, he⟩
  have hs := Classical.epsilon_spec hex
  exact hinj hs.1 (K_mono hρ hk) (hs.2.trans he.symm)

/-- A compact set off `0` lies outside all small balls about `0`. -/
theorem exists_rad_compact {S : Set Sph} (hS : IsCompact S) (h0 : pt 0 ∉ S) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, S ⊆ N6_3.outside (pt 0) (N6_3.rad M) := by
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun M _ => by rw [he]; exact empty_subset _⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hS.exists_isMinOn hne (N6_3.continuous_sdist_map continuous_id (pt 0)).continuousOn
  have hpos : 0 < sdist (pt 0) x₀ := by
    rcases (IGBlueprint.Lib.sdist_nonneg (pt 0) x₀).lt_or_eq with h | h
    · exact h
    · have hx : x₀ = pt 0 := (N1_2.eq_of_sdist_eq_zero h.symm).symm
      exact absurd (hx ▸ hx₀) h0
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hpos
  refine ⟨M₀, fun M hM y hy => ?_⟩
  rw [N6_3.outside_eq]
  have h1 : sdist (pt 0) x₀ ≤ sdist (pt 0) y := isMinOn_iff.1 hmin y hy
  have h2 : N6_3.rad M ≤ N6_3.rad M₀ := N6_3.rad_anti hM
  have h3 : N6_3.rad M₀ < sdist (pt 0) x₀ := hM₀
  show N6_3.rad M ≤ sdist (pt 0) y
  linarith

include hη hW hW0 hT hg in
theorem isCompact_edgeImg (hρ : 0 < ρ) {u v : ℝ} (hu : -2 < u) (hv : -2 < v) :
    IsCompact (edgeImg W T ρ) := by
  have hval := chartLaunch_valid hW hW0 hT hg hu hv
  have hcont : ContinuousOn (OnePoint.map (hc W T)) (pt '' K (3 * ρ)) := by
    have := hval.2.2.1
    rwa [closure_outer hρ] at this
  exact (N37_3.isCompact_trace _).image_of_continuousOn
    (hcont.mono ((edge_sub hρ).trans (K_mono hρ)))

include hη hW hW0 hT hg in
theorem zero_not_mem_edgeImg (hρ : 0 < ρ) {u v : ℝ} (hu : -2 < u) (hv : -2 < v) :
    pt 0 ∉ edgeImg W T ρ := by
  have hval := chartLaunch_valid hW hW0 hT hg hu hv
  have hinj : InjOn (OnePoint.map (hc W T)) (pt '' K (3 * ρ)) := by
    have := hval.2.2.2.1
    rwa [closure_outer hρ] at this
  rintro ⟨x, hx, hx0⟩
  have h00 : OnePoint.map (hc W T) (pt 0) = pt 0 := by
    show pt (hc W T 0) = pt 0
    rw [hc_zero]
  have h0K : pt 0 ∈ pt '' K (3 * ρ) := ⟨0, ⟨le_rfl, by rw [norm_zero]; linarith⟩, rfl⟩
  have hxe : x = pt 0 := hinj (K_mono hρ (edge_sub hρ hx)) h0K (hx0.trans h00.symm)
  exact N6_3.zero_not_mem_edge (N6_3Nest.semiCap_valid hρ) (hxe ▸ hx)

include hη hW hW0 hT hg in
/-- **The stub clause of `ChartRest`.** -/
theorem stub_eq (hρ : 0 < ρ) {u v : ℝ} (hu : -2 < u) (hv : -2 < v) :
    ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
      ((chartLaunch W T u v).segment (N6_3Nest.semiNest ρ) c).stub (N6_3.rad M) =
        (c.map (psi W T)).stub (N6_3.rad M) := by
  set E := edgeImg W T ρ with hE
  have hEc := isCompact_edgeImg hη hW hW0 hT hg hρ hu hv
  have hψc := continuous_psi hη hW hW0 hT
  have hE0 := zero_not_mem_edgeImg hη hW hW0 hT hg hρ hu hv
  have hψE0 : pt 0 ∉ psi W T '' E := by
    rintro ⟨y, hy, hy0⟩
    exact hE0 (eq_zero_of_psi hy0 ▸ hy)
  obtain ⟨M₁, hM₁⟩ := exists_rad_compact (hEc.image hψc) hψE0
  refine ⟨M₁, fun M hM c h0 htr => ?_⟩
  rw [segment_eq hη hW hW0 hT hg hρ hu hv h0 htr]
  set p := c.rep with hpdef
  have hc' : Curve.ofRaw p = c := N17_2Chart.ofRaw_rep c
  have hp0 : p 0 = pt 0 := by rw [← N6_3.start_eq_rep]; exact h0
  have hmap : ∀ q : RawCurve, (Curve.ofRaw q).map (psi W T) =
      Curve.ofRaw (N17_2Chart.comp (psi W T) q (K := univ) hψc.continuousOn
        fun _ => mem_univ _) :=
    fun q => N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hψc.continuousOn
  by_cases hex : ∃ s, p s ∈ E
  · obtain ⟨σ, hσ, hmin⟩ := N6_3.exists_first_raw p hEc.isClosed hex
    have hne : p σ ≠ p 0 := fun h => hE0 (by rw [← hp0, ← h]; exact hσ)
    have hσpos : 0 < (σ : ℝ) := by
      rcases eq_or_lt_of_le σ.2.1 with h | h
      · exact absurd (by rw [show σ = 0 from Subtype.ext h.symm]) hne
      · exact h
    have ht : c.through E = Curve.ofRaw (N6_3.cutR p σ) := by
      rw [← hc']
      exact N6_3.through_ofRaw (N6_3.clock_pos_of_ne hne) hσ hmin
    rw [ht, hmap, ← hc', hmap]
    set q := N17_2Chart.comp (psi W T) p (K := univ) hψc.continuousOn fun _ => mem_univ _
      with hq
    have hcomm : N17_2Chart.comp (psi W T) (N6_3.cutR p σ) (K := univ) hψc.continuousOn
        (fun _ => mem_univ _) = N6_3.cutR q σ := ContinuousMap.ext fun _ => rfl
    rw [hcomm]
    refine N6_3.stub_cutR hσpos (N6_3.rad_pos M) ?_
    have hq0 : q 0 = pt 0 := by
      show psi W T (p 0) = pt 0
      rw [hp0, psi_zero]
    have hout := hM₁ M hM ⟨p σ, hσ, rfl⟩
    rw [N6_3.outside_eq] at hout
    rw [hq0]
    exact hout
  · have hall : ∀ s : unitInterval, c.rep s ∉ E := fun s hs => hex ⟨s, hs⟩
    have ht : c.through E = c := by
      show c.part 0 (c.firstTime E) = c
      rw [N2_9.firstTime_eq_one hall, N1_1.part_zero_one]
    rw [ht]

end Segment

end IGBlueprint.Lib.N6_3Rest
