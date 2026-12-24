import IGBlueprint.Lib.N77_4FinChtDefs
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N76_11

/-!
# Node 77.4, chart: the two fills on the sphere, and the outer one in the disc of the inner one

* `Fills K L`: what is used of the two fills;
* `Charts K L χ ψ`: extended disc charts of the two complements, centred at `pole` and at `pt 0`;
* `Mset χ L`: the outer fill in the coordinate of `χ`; `good_Mset`: it is `Good`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

structure Fills (K L : Region) : Prop where
  clK : IsClosed K
  clL : IsClosed L
  dis : Disjoint K L
  zero : pt 0 ∈ K
  pole : pole ∈ L
  conn : IsPreconnected L
  nontriv : L.Nontrivial

structure Charts (K L : Region) (χ ψ : SphereMap) : Prop where
  extK : Extended χ disc Kᶜ
  extL : Extended ψ disc Lᶜ
  cenK : χ (pt 0) = pole
  cenL : ψ (pt 0) = pt 0

theorem mem_disc {w : ℂ} : pt w ∈ disc ↔ w ∈ ball (0 : ℂ) 1 :=
  ⟨fun ⟨_, hv, h⟩ => SphereRiemann.pt_injective h ▸ hv, fun h => ⟨w, h, rfl⟩⟩

theorem cont_pt : Continuous pt := OnePoint.continuous_coe

theorem inv_mem {χ : SphereMap} {U : Region} (h : Extended χ disc U) {y : Sph} (hy : y ∈ U) :
    InverseOn χ disc y ∈ disc ∧ χ (InverseOn χ disc y) = y := by
  obtain ⟨x, hx, e⟩ := h.1.2.2.1.surjOn hy
  exact Classical.epsilon_spec (p := fun x => x ∈ disc ∧ χ x = y) ⟨x, hx, e⟩

/-- The inverse of a chart is continuous: the closed disc is compact and its boundary goes to the frontier. -/
theorem inv_cont {χ : SphereMap} {U : Region} (h : Extended χ disc U) : ContinuousOn (InverseOn χ disc) U := by
  intro y hy
  have hx := inv_mem h hy
  rw [ContinuousWithinAt, _root_.tendsto_nhds]
  intro V hV hxV
  have hc : IsClosed (χ '' (closure disc \ V)) :=
    ((isClosed_closure.isCompact.diff hV).image_of_continuousOn (h.2.mono sdiff_subset)).isClosed
  have hy' : y ∉ χ '' (closure disc \ V) := by
    rintro ⟨x, ⟨hx1, hx2⟩, hxy⟩
    by_cases hd : x ∈ disc
    · have : x = InverseOn χ disc y := h.1.2.2.1.injOn hd hx.1 (hxy.trans hx.2.symm)
      exact hx2 (this ▸ hxV)
    · have hcirc : x ∈ unitCircle := by
        rw [N76.closure_disc] at hx1
        obtain ⟨w, hw, rfl⟩ := hx1
        refine ⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h' => ?_)), rfl⟩
        exact hd (mem_disc.2 (mem_ball_zero_iff.2 h'))
      have h1 := ArcNonconstancy.mapsTo_frontier h hcirc
      rw [hxy, h.1.2.1.1.frontier_eq] at h1
      exact h1.2 hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hy'), self_mem_nhdsWithin] with z hz hzU
  by_contra hzV
  have h1 := inv_mem h hzU
  exact hz ⟨_, ⟨subset_closure h1.1, hzV⟩, h1.2⟩

/-- A chart of the disc is open. -/
theorem isOpen_chart {χ : SphereMap} {U : Region} (h : Extended χ disc U) {N : Region} (hN : IsOpen N) (hNd : N ⊆ disc) :
    IsOpen (χ '' N) := by
  have hUo : IsOpen U := h.1.2.1.1
  have e : χ '' N = U ∩ InverseOn χ disc ⁻¹' N := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hU := h.1.2.2.1.mapsTo (hNd hx)
      refine ⟨hU, ?_⟩
      have h1 := inv_mem h hU
      have : InverseOn χ disc (χ x) = x := h.1.2.2.1.injOn h1.1 (hNd hx) h1.2
      show InverseOn χ disc (χ x) ∈ N
      rw [this]; exact hx
    · rintro ⟨hy, hy'⟩
      exact ⟨_, hy', (inv_mem h hy).2⟩
  rw [e]
  exact (inv_cont h).isOpen_inter_preimage hUo hN

/-- A compact subset of the image comes from a smaller disc. -/
theorem compact_radius {χ : SphereMap} {U : Region} (h : Extended χ disc U) {N : Region} (hN : IsCompact N) (hNU : N ⊆ U) :
    ∃ r < (1 : ℝ), ∀ w ∈ ball (0 : ℂ) 1, χ (pt w) ∈ N → ‖w‖ ≤ r := by
  have hc : IsCompact (InverseOn χ disc '' N) := hN.image_of_continuousOn ((inv_cont h).mono hNU)
  have hd : InverseOn χ disc '' N ⊆ disc := by rintro _ ⟨y, hy, rfl⟩; exact (inv_mem h (hNU hy)).1
  have hp : IsCompact (pt ⁻¹' (InverseOn χ disc '' N)) := SphereRiemann.isCompact_preimage_pt hc.isClosed
    fun h => by obtain ⟨w, -, hw⟩ := hd h; exact SphereRiemann.pt_ne_pole w hw
  have key : ∀ w ∈ ball (0 : ℂ) 1, χ (pt w) ∈ N → w ∈ pt ⁻¹' (InverseOn χ disc '' N) := fun w hw hwN => by
    have h1 := inv_mem h (hNU hwN)
    exact ⟨_, hwN, h.1.2.2.1.injOn h1.1 (mem_disc.2 hw) h1.2⟩
  rcases (pt ⁻¹' (InverseOn χ disc '' N)).eq_empty_or_nonempty with he | hne
  · exact ⟨0, one_pos, fun w hw hwN => by have := key w hw hwN; rw [he] at this; exact this.elim⟩
  · obtain ⟨p, hp1, hpmax⟩ := hp.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖p‖, mem_ball_zero_iff.1 (mem_disc.1 (hd hp1)), fun w hw hwN => hpmax (key w hw hwN)⟩

def Mset (χ : SphereMap) (L : Region) : Set ℂ := {w | w ∈ ball (0 : ℂ) 1 ∧ χ (pt w) ∈ L}

variable {K L : Region} {χ ψ : SphereMap}

theorem Mset_eq (h : Fills K L) (c : Charts K L χ ψ) : Mset χ L = pt ⁻¹' (InverseOn χ disc '' L) := by
  have hLK : L ⊆ Kᶜ := h.dis.subset_compl_left
  ext w
  constructor
  · rintro ⟨hw, hwL⟩
    have h1 := inv_mem c.extK (hLK hwL)
    exact ⟨_, hwL, c.extK.1.2.2.1.injOn h1.1 (mem_disc.2 hw) h1.2⟩
  · rintro ⟨y, hy, hyw⟩
    have h1 := inv_mem c.extK (hLK hy)
    rw [hyw] at h1
    exact ⟨mem_disc.1 h1.1, by rw [h1.2]; exact hy⟩

theorem good_compl (h : Fills K L) (c : Charts K L χ ψ) (hr : ∃ r < (1 : ℝ), ∀ w ∈ Mset χ L, ‖w‖ ≤ r) :
    IsPreconnected (ball (0 : ℂ) 1 \ Mset χ L) := by
  obtain ⟨r₀, hr₀, hrM⟩ := hr
  set r := max r₀ 0 with hr
  have hr1 : r < 1 := max_lt hr₀ one_pos
  have hr0 : 0 ≤ r := le_max_right _ _
  set V := ball (0 : ℂ) 1 \ Mset χ L with hV
  have hVo : IsOpen V := by
    have : V = pt ⁻¹' (disc ∩ (χ ⁻¹' L)ᶜ) := by
      ext w
      simp only [hV, Mset, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, mem_preimage, mem_inter_iff, mem_disc, mem_compl_iff]
      exact ⟨fun hw => ⟨hw.1, hw.2 hw.1⟩, fun hw => ⟨hw.1, fun _ => hw.2⟩⟩
    rw [this]
    have hc := c.extK.1.2.2.2.1.isOpen_inter_preimage c.extK.1.1.1 h.clL.isOpen_compl
    exact hc.preimage cont_pt
  set R : Set ℂ := {w | r < ‖w‖ ∧ ‖w‖ < 1} with hRd
  have hRV : R ⊆ V := fun w hw => ⟨mem_ball_zero_iff.2 hw.2, fun hM => by
    have := hrM w hM; have := le_max_left r₀ 0; have := hw.1; linarith⟩
  have hRc : IsPreconnected R := by
    -- an annulus is the image of a rectangle
    have : R = (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo r 1 ×ˢ univ) := by
      ext w
      constructor
      · intro hw
        exact ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
        have e : ‖(a : ℂ) * Complex.exp (b * Complex.I)‖ = a := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr0.trans ha.1.le)]
        show r < _ ∧ _ < 1
        simp only [e]; exact ha
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  -- the main point: an open piece without the collar is empty
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → V ⊆ u ∪ v → V ∩ (u ∩ v) = ∅ → R ⊆ u → V ⊆ u := by
    intro u v hu hv huv hdis hRu
    by_contra hcon
    obtain ⟨w₀, hw₀, hw₀u⟩ := not_subset.1 hcon
    have hw₀v : w₀ ∈ v := (huv hw₀).resolve_left hw₀u
    set N := χ '' (pt '' (V ∩ v)) with hN
    have hNd : ∀ u' : Set ℂ, pt '' (V ∩ u') ⊆ disc := by rintro u' _ ⟨w, hw, rfl⟩; exact mem_disc.2 hw.1.1
    have hopen : ∀ u' : Set ℂ, IsOpen u' → IsOpen (χ '' (pt '' (V ∩ u'))) := fun u' hu' =>
      isOpen_chart c.extK (OnePoint.isOpen_image_coe.2 (hVo.inter hu')) (hNd u')
    have hNL : N ⊆ Lᶜ := by rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ h'; exact hw.1.2 ⟨hw.1.1, h'⟩
    have hNK : N ⊆ Kᶜ := by rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact c.extK.1.2.2.1.mapsTo (mem_disc.2 hw.1.1)
    have hLc : IsPreconnected Lᶜ := c.extL.1.2.1.2.isPreconnected
    have hcl : closure N ∩ Lᶜ ⊆ N := by
      rintro p ⟨hp, hpL⟩
      have hNc : N ⊆ χ '' (pt '' closedBall (0 : ℂ) r) := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        refine ⟨_, ⟨w, mem_closedBall_zero_iff.2 ?_, rfl⟩, rfl⟩
        by_contra hwr
        have h1 := hRu ⟨not_le.1 hwr, mem_ball_zero_iff.1 hw.1.1⟩
        exact (hdis.subset ⟨hw.1, h1, hw.2⟩ : _ ∈ (∅ : Set ℂ)).elim
      have hbd : pt '' closedBall (0 : ℂ) r ⊆ disc := by
        rintro _ ⟨w, hw, rfl⟩
        exact mem_disc.2 (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hr1))
      have hcomp : IsCompact (χ '' (pt '' closedBall (0 : ℂ) r)) :=
        ((isCompact_closedBall _ _).image cont_pt).image_of_continuousOn (c.extK.1.2.2.2.1.mono hbd)
      obtain ⟨_, ⟨w, hw, rfl⟩, hwp⟩ := closure_minimal hNc hcomp.isClosed hp
      have hwV : w ∈ V := ⟨mem_disc.1 (hbd ⟨w, hw, rfl⟩), fun hM => hpL (hwp ▸ hM.2)⟩
      rcases huv hwV with hwu | hwv
      · exfalso
        obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ :=
          mem_closure_iff.1 hp _ (hopen u hu) ⟨_, ⟨w, ⟨hwV, hwu⟩, rfl⟩, hwp⟩
        have := SphereRiemann.pt_injective (c.extK.1.2.2.1.injOn (mem_disc.2 hb.1.1) (mem_disc.2 ha.1.1) hab)
        subst this
        exact (hdis.subset ⟨ha.1, ha.2, hb.2⟩ : _ ∈ (∅ : Set ℂ)).elim
      · exact ⟨_, ⟨w, ⟨hwV, hwv⟩, rfl⟩, hwp⟩
    have hN0 : χ (pt w₀) ∈ N := ⟨_, ⟨w₀, ⟨hw₀, hw₀v⟩, rfl⟩, rfl⟩
    have := hLc.subset_of_closure_inter_subset (hopen v hv) ⟨_, hNL hN0, hN0⟩ hcl
    exact hNK (this (fun h0 => h.dis.le_bot ⟨h.zero, h0⟩)) h.zero
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hdis => ?_
  rcases isPreconnected_iff_subset_of_disjoint.1 hRc u v hu hv (hRV.trans huv)
    (subset_empty_iff.1 ((inter_subset_inter_left _ hRV).trans hdis.subset)) with h1 | h1
  · exact Or.inl (key u v hu hv huv hdis h1)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h1)

theorem good_Mset (h : Fills K L) (c : Charts K L χ ψ) : Good (Mset χ L) := by
  have hLK : L ⊆ Kᶜ := h.dis.subset_compl_left
  have hcont := (inv_cont c.extK).mono hLK
  have hcpt : IsCompact (InverseOn χ disc '' L) := h.clL.isCompact.image_of_continuousOn hcont
  have hd : InverseOn χ disc '' L ⊆ disc := by rintro _ ⟨y, hy, rfl⟩; exact (inv_mem c.extK (hLK hy)).1
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have himg : Mset χ L = value '' (InverseOn χ disc '' L) := by
    rw [Mset_eq h c]
    ext w
    constructor
    · intro hw; exact ⟨pt w, hw, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, -, rfl⟩ := hd hx
      exact hx
  refine ⟨?_, ?_, ⟨h00, by rw [c.cenK]; exact h.pole⟩, ?_, fun w hw => hw.1, good_compl h c ?_⟩
  · rw [Mset_eq h c]
    exact SphereRiemann.isCompact_preimage_pt hcpt.isClosed
      fun h => by obtain ⟨w, -, hw⟩ := hd h; exact SphereRiemann.pt_ne_pole w hw
  · rw [himg]
    refine (h.conn.image _ hcont).image _ fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := hd hx
    exact (SphereRiemann.continuousAt_value w).continuousWithinAt
  · obtain ⟨p, hp, hpp⟩ := h.nontriv.exists_ne pole
    have h1 := inv_mem c.extK (hLK hp)
    obtain ⟨w, hw, hwe⟩ := h1.1
    rw [← hwe] at h1
    refine ⟨0, ⟨h00, by rw [c.cenK]; exact h.pole⟩, w, ⟨hw, by rw [h1.2]; exact hp⟩, ?_⟩
    rintro rfl
    exact hpp (h1.2.symm.trans c.cenK)
  · obtain ⟨r, hr, hrL⟩ := compact_radius c.extK h.clL.isCompact hLK
    exact ⟨r, hr, fun w hw => hrL w hw.1 hw.2⟩

end IGBlueprint.Lib.N77_4Cht
