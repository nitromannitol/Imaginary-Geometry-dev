import IGBlueprint.Lib.N53_1FinEClk

/-!
# Node 53.1, `EraseStep`: the two physical pasts have the same component of zero

`Phy S x`: the physical past of the path `S` with the pole. `Zc C`: the component of zero off `C`. `cut_phys`: the image of a part of a cell whose boundary is
in the past misses the component of zero. `zc_eq`: the past of the filling path and the past of the strip path have the same component of zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (Past Prj isClosed_past Sv)
open IGBlueprint.Lib.N29_5Fin (lt Icc_cases)

variable {p : Seed} {d : Walls} {a c : Passage} {T : Set Lens} {B B' : Lens → Curve} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ} {l : Lens} {x : ℝ}

/-- The physical point of the path. -/
def phy (S : ℝ → ℂ) (y : ℝ) : Sph := pt (Complex.exp (S y))

/-- The physical past, with the pole. -/
def Phy (S : ℝ → ℂ) (x : ℝ) : Set Sph := insert pole (phy S '' Iic x)

/-- The component of zero. -/
def Zc (C : Set Sph) : Set Sph := connectedComponentIn Cᶜ (pt 0)

theorem phy_cont (h : Continuous S) : Continuous (phy S) := OnePoint.continuous_coe.comp (Complex.continuous_exp.comp h)

theorem phy_ne (S : ℝ → ℂ) (y : ℝ) : phy S y ≠ pt 0 := fun h => Complex.exp_ne_zero _ (OnePoint.coe_injective h)

theorem estp_sig (S : ℝ → ℂ) (y : ℝ) : estp S (Real.sigmoid y) = phy S y := by
  rw [estp_mid S (sig_mem y), lt_sig]; rfl

/-- The past in the time of the unit interval. -/
theorem phy_eq (S : ℝ → ℂ) (x : ℝ) : Phy S x = estp S '' Icc 0 (Real.sigmoid x) := by
  ext y
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨0, ⟨le_rfl, Real.sigmoid_nonneg _⟩, estp_zero S⟩
    · exact ⟨Real.sigmoid s, ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_iff.2 hs⟩, estp_sig S s⟩
  · rintro ⟨u, hu, rfl⟩
    rcases Icc_cases ⟨hu.1, hu.2.trans (sig_mem x).2.le⟩ with rfl | rfl | h
    · exact .inl (estp_zero S)
    · exact absurd hu.2 (not_le.2 (sig_mem x).2)
    · refine .inr ⟨lt u, Real.sigmoid_le_iff.1 (by rw [sig_lt h]; exact hu.2), ?_⟩
      rw [← estp_sig, sig_lt h]

theorem phy_closed (R : Run a c T B φ S) (x : ℝ) : IsClosed (Phy S x) := by
  rw [phy_eq]
  exact (isCompact_Icc.image_of_continuousOn ((estp_cont R.cS R.top R.bot).mono (Icc_subset_Icc_right (sig_mem x).2.le))).isClosed

theorem zero_off (S : ℝ → ℂ) (x : ℝ) : pt 0 ∉ Phy S x := by
  rintro (h | ⟨s, -, h⟩)
  · exact OnePoint.coe_ne_infty _ h
  · exact phy_ne S s h

theorem zc_sub (C : Set Sph) : Zc C ⊆ Cᶜ := connectedComponentIn_subset _ _

theorem zc_open {C : Set Sph} (h : IsClosed C) : IsOpen (Zc C) := by
  have : LocallyConnectedSpace Sph := inferInstance
  exact h.isOpen_compl.connectedComponentIn

theorem zc_anti {C C' : Set Sph} (h : C ⊆ C') (h0 : pt 0 ∉ C') : Zc C' ⊆ Zc C :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (F := C'ᶜ) h0) ((zc_sub C').trans (compl_subset_compl.2 h))

/-- The open rest at zero is the component of zero. -/
theorem active_zero {C : Set Sph} (hC : IsClosed C) (h0 : pt 0 ∉ C) : activeRegion univ (pt 0) C = Zc C := by
  unfold activeRegion
  rw [ite_eq_right h0, ← compl_eq_univ_sdiff]
  ext y
  constructor
  · rintro ⟨hy, h⟩
    have hz : pt 0 ∈ Zc C := mem_connectedComponentIn (F := Cᶜ) h0
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h _ (zc_open hC) hz
    show y ∈ connectedComponentIn Cᶜ (pt 0)
    rw [connectedComponentIn_eq (show w ∈ connectedComponentIn Cᶜ (pt 0) from hw), ← connectedComponentIn_eq hw']
    exact mem_connectedComponentIn hy
  · intro h
    refine ⟨zc_sub C h, ?_⟩
    rw [← connectedComponentIn_eq (show y ∈ connectedComponentIn Cᶜ (pt 0) from h)]
    exact subset_closure (mem_connectedComponentIn (F := Cᶜ) h0)

/-- The physical point of a point of the half-plane of a cell. -/
def im (l : Lens) (ζ : Sph) : Sph := pt (Complex.exp (unpack (l.chart (exchange ζ))))

theorem im_run (R : Run a c T B φ S) (hl : l ∈ T) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : phy S (φ l r) = im l ((B l).run r) := by
  unfold phy; rw [R.path l hl r hr]; rfl

theorem im_cont (R : Run a c T B φ S) (hl : l ∈ T) : ContinuousOn (im l) (closure half) :=
  (OnePoint.continuous_coe.comp Complex.continuous_exp).comp_continuousOn
    ((lens_cont (R.inc l hl).1 (R.cpt l hl)).comp N17_2Rev.continuous_exchange.continuousOn fun _ h => exch_closure h)

theorem im_ne (l : Lens) (ζ : Sph) : im l ζ ≠ pt 0 := fun h => Complex.exp_ne_zero _ (OnePoint.coe_injective h)

/-- The image of an open part of the half-plane is open. -/
theorem im_open (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hinj : InjOn Complex.exp (sectorInterior p d)) (hl : l ∈ T) {D : Set Sph}
    (hD : IsOpen D) (hs : D ⊆ half) : IsOpen (im l '' D) := by
  obtain ⟨c1, c2, -⟩ := N40_4Fin.project_conf (R.inc l hl) hinj
  set V : Set ℂ := {y | y ∈ H ∧ exchange (pt y) ∈ D} with hV
  have oV : IsOpen V := QuantumZipper.isOpen_H.inter (hD.preimage (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe))
  have sV : V ⊆ H := fun y hy => hy.1
  have e : im l '' D = pt '' (l.project '' V) := by
    ext y
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hs hζ
      refine ⟨_, ⟨-w⁻¹, ⟨(exch_H hw).1, ?_⟩, rfl⟩, ?_⟩
      · rw [← (exch_H hw).2, N3_2.exchange_exchange]; exact hζ
      · unfold im; rw [(exch_H hw).2]; rfl
    · rintro ⟨_, ⟨w, ⟨hw, hw'⟩, rfl⟩, rfl⟩
      refine ⟨_, hw', ?_⟩
      unfold im; rw [N3_2.exchange_exchange]; rfl
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn' oV (c1.mono sV) (c2.mono sV))

/-- **A part of a cell whose boundary is in the past is not in the component of zero.** -/
theorem cut_phys (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hinj : InjOn Complex.exp (sectorInterior p d)) (hl : l ∈ T) {C D E : Set Sph}
    (h1 : IsOpen D) (h2 : D ⊆ half) (h3 : closure D ⊆ D ∪ E) (h4 : im l '' E ⊆ C) : Disjoint (im l '' D) (Zc C) := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨y, hy, hyZ⟩
  have h0 : pt 0 ∈ Zc C := by
    have h : pt 0 ∈ Cᶜ := by
      by_contra h
      have h5 : y ∈ connectedComponentIn Cᶜ (pt 0) := hyZ
      rw [connectedComponentIn_eq_empty h] at h5; exact h5
    exact mem_connectedComponentIn h
  have h5 : closure (im l '' D) ⊆ im l '' D ∪ C := by
    have h6 : IsClosed (im l '' closure D) := (isClosed_closure.isCompact.image_of_continuousOn ((im_cont R hl).mono (closure_mono h2))).isClosed
    refine (closure_minimal (image_mono subset_closure) h6).trans ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    rcases h3 hζ with h | h
    · exact .inl ⟨ζ, h, rfl⟩
    · exact .inr (h4 ⟨ζ, h, rfl⟩)
  have h6 : Zc C ⊆ im l '' D := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (im_open R hinj hl h1 h2) isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) ⟨y, hyZ, hy⟩
    by_cases h : z ∈ closure (im l '' D)
    · exact .inl ((h5 h).resolve_right (zc_sub C hz))
    · exact .inr h
  obtain ⟨ζ, -, e⟩ := h6 h0
  exact im_ne l ζ e

/-- A closed set which contains the path in the cells contains the past. -/
theorem phy_sub (R : Run a c T B φ S) {C : Set Sph} (hC : IsClosed C) (hp : pole ∈ C) (h : ∀ l ∈ T, ∀ r ∈ Ioo (0:ℝ) 1, φ l r ≤ x → phy S (φ l r) ∈ C) :
    Phy S x ⊆ C := by
  rintro _ (rfl | ⟨y, hy, rfl⟩)
  · exact hp
  have h1 : IsClosed (phy S ⁻¹' C) := hC.preimage (phy_cont R.cS)
  refine h1.closure_subset (mem_closure_iff_nhds.2 fun O hO => ?_)
  obtain ⟨z, z', hz, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
  obtain ⟨l, hl, _, h3, r, hr, rfl⟩ := R.dens z y hz.1
  exact ⟨_, h2 ⟨h3.1, h3.2.trans hz.2⟩, h l hl r hr (h3.2.le.trans hy)⟩

/-- The projections in all cells. -/
structure Era (p : Seed) (d : Walls) (T : Set Lens) (B B' : Lens → Curve) (φ ψ : Lens → ℝ → ℝ) (S S' : ℝ → ℂ) (q : Lens → ℝ → ℝ) : Prop extends
    Two (wallLines p d).1 (wallLines p d).2 T B B' φ ψ S S' q where
  inj : InjOn Complex.exp (sectorInterior p d)
  prj : ∀ l ∈ T, Prj (B l) (B' l) pole 1 (q l)
  full : ∀ l ∈ T, (B l).trace = closure half
  hits : ∀ l ∈ T, ∀ a b : unitInterval, a < b → ∃ t, a < t ∧ t < b ∧ (B l).run t ∈ half

namespace Era

variable (H : Era p d T B B' φ ψ S S' q)
include H

/-- The time in a cell which has begun. -/
theorem stage (hl : l ∈ T) (h : φ l 0 ≤ x) : ∃ s ∈ Icc (0:ℝ) 1, φ l s ≤ x ∧ (∀ r ∈ Icc (0:ℝ) 1, φ l r ≤ x → r ≤ s) ∧
    ∀ r ∈ Icc (0:ℝ) 1, ψ l r ≤ ck T φ ψ q x → r ≤ q l s := by
  have h1 : q l 1 = 1 := by
    obtain ⟨y, hy, e⟩ := (H.img l hl).symm ▸ i1
    exact le_antisymm (H.toTwo.maps hl i1).2 (e.symm.le.trans (H.mono l hl hy i1 hy.2))
  rcases le_or_gt (φ l 1) x with h2 | h2
  · exact ⟨1, i1, h2, fun r hr _ => hr.2, fun r hr _ => hr.2.trans h1.ge⟩
  · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one (H.one.cont l hl) ⟨h, h2.le⟩
    refine ⟨s, hs, le_rfl, fun r hr h3 => ((H.one.mono l hl).le_iff_le hr hs).1 h3, fun r hr h3 => ?_⟩
    rw [H.toTwo.ck_cell hl hs] at h3
    exact ((H.two.mono l hl).le_iff_le hr (H.toTwo.maps hl hs)).1 h3

/-- **The past of the chords is a part of the past of the fillings.** -/
theorem phy_le (x : ℝ) : Phy S' (ck T φ ψ q x) ⊆ Phy S x := by
  refine phy_sub H.two (phy_closed H.one x) (.inl rfl) fun l hl r hr h => ?_
  have hrI := Ioo_subset_Icc_self hr
  have h0 : φ l 0 ≤ x := by
    by_contra hn
    have h1 := H.toTwo.ck_mono (not_le.1 hn).le
    have h2 : q l 0 = 0 := by
      obtain ⟨y, hy, e⟩ := (H.img l hl).symm ▸ i0
      exact le_antisymm ((H.mono l hl i0 hy hy.1).trans e.le) (H.toTwo.maps hl i0).1
    rw [H.toTwo.ck_cell hl i0, h2] at h1
    exact absurd (h.trans h1) (not_le.2 (H.two.mono l hl i0 hrI hr.1))
  obtain ⟨s, hs, h1, -, h3⟩ := H.stage hl h0
  obtain ⟨r', hr', e⟩ := (H.prj l hl).past_sub hs ⟨r, ⟨hr.1.le, h3 r hrI h⟩, rfl⟩
  have hr'I : r' ∈ Icc (0:ℝ) 1 := ⟨hr'.1, hr'.2.trans hs.2⟩
  refine .inr ⟨φ l r', ((H.one.mono l hl).monotoneOn hr'I hs hr'.2).trans h1, ?_⟩
  rw [im_run H.one hl hr'I, im_run H.two hl hrI, e]

/-- **The two pasts have the same component of zero.** -/
theorem zc_eq (x : ℝ) : Zc (Phy S x) = Zc (Phy S' (ck T φ ψ q x)) := by
  set C := Phy S' (ck T φ ψ q x) with hC
  have hCc : IsClosed C := phy_closed H.two _
  refine (zc_anti (H.phy_le x) (zero_off S x)).antisymm ?_
  have h1 : Phy S x ⊆ (Zc C)ᶜ := by
    refine phy_sub H.one (zc_open hCc).isClosed_compl (fun h => zc_sub C h (.inl rfl)) fun l hl r hr h => ?_
    have hrI := Ioo_subset_Icc_self hr
    obtain ⟨s, hs, h1, h2, -⟩ := H.stage hl (((H.one.mono l hl).monotoneOn i0 hrI hr.1.le).trans h)
    have hE : im l '' Past (B' l) (q l s) ⊆ C := by
      rintro _ ⟨_, ⟨r', hr', rfl⟩, rfl⟩
      have hr'I : r' ∈ Icc (0:ℝ) 1 := ⟨hr'.1, hr'.2.trans (H.toTwo.maps hl hs).2⟩
      refine .inr ⟨ψ l r', ?_, im_run H.two hl hr'I⟩
      refine ((H.two.mono l hl).monotoneOn hr'I (H.toTwo.maps hl hs) hr'.2).trans ?_
      rw [← H.toTwo.ck_cell hl hs]; exact H.toTwo.ck_mono h1
    rw [im_run H.one hl hrI]
    have hζ : (B l).run r ∈ Past (B l) s := ⟨r, ⟨hr.1.le, h2 r hrI h⟩, rfl⟩
    by_cases hn : (B l).run r ∈ Past (B' l) (q l s)
    · exact fun h' => zc_sub C h' (hE ⟨_, hn, rfl⟩)
    · have hb := H.two.ch l hl
      obtain ⟨g1, g2⟩ := cut_off hb (H.prj l hl) (H.hits l hl) (H.one.ch l hl).st (H.full l hl).subset hs hζ hn
      obtain ⟨D, k1, -, k3, k4, -, k6⟩ := pocket hb (H.toTwo.maps hl hs) g1 hn g2
      exact fun h' => disjoint_left.1 (cut_phys H.one H.inj hl k1 k4 k6 hE) ⟨_, k3, rfl⟩ h'
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (F := Cᶜ) (zero_off S' _))
    fun y hy h => h1 h hy

end Era

end IGBlueprint.Lib.N53_1Fin
