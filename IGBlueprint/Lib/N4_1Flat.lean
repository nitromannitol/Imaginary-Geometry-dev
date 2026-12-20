import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N4_1Refl

/-! # Node 4.1: boundary vanishing through a flat chart into the half-plane

* **`bv_hWin`**: statement V1 (`BV`) holds for the half-plane field and every chart `f` of a
  corridor `O ⊆ H` into `H` that near each contact point is continuous up to the real axis,
  real there, and injective on the closed half-disk. Schwarz reflection (`reflection_conj`,
  `injOn_reflection`) and the open mapping theorem show that the image of the corridor contains a
  half-disk at each boundary image, and Leo's Prop 3.3 (`ae_tendsto_markov_sub_frontier`, ℍ is
  simply connected) gives the vanishing there.
* **`equivalent_pull_hWin`**: so the half-plane field of mean `m`, read through such a chart, is
  equivalent to `ref O Ob (m ∘ f − σ a)` with no further hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2

theorem H_ne_univ : (QuantumZipper.H : Set ℂ) ≠ univ := fun h => by
  have h' : (-Complex.I) ∈ (Set.univ : Set ℂ) := trivial
  rw [← h] at h'
  have h2 : (0 : ℝ) < (-Complex.I).im := h'
  rw [Complex.neg_im, Complex.I_im] at h2
  norm_num at h2

/-- A chart that is flat at the contact points of `Ob`: continuous up to the axis, real there,
injective on the closed half-disk. -/
def FlatAt (O Ob : Window) (f : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ δ : ℝ, 0 < δ ∧ ball (x : ℂ) δ ∩ H ⊆ points O ∧
    ContinuousOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) ∧
    (∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (f z).im = 0) ∧
    InjOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im})

/-- **Statement V1 for the half-plane field through a flat chart.** -/
theorem bv_hWin {O Ob : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points O))
    (hi : InjOn f (points O)) (hfH : MapsTo f (points O) H) (hflat : FlatAt O Ob f) :
    BV hWin (imgWin O f hd hi) f Ob := by
  intro Ω _ P _ h hW hh hdec
  set W := imgWin O f hd hi
  have hWle : W ≤ hWin := by
    rintro _ ⟨z, hz, rfl⟩
    exact hfH hz
  filter_upwards [ae_tendsto_markov_sub_frontier hWle isConnected_H
    InteractingSLE.isSimplyConnected_H H_ne_univ hh hdec] with ω hω g hg hgr x hx
  obtain ⟨δ, hδ, hsub, hc, hr, hinj⟩ := hflat x hx
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have htb : (t : ℂ) ∈ ball (x : ℂ) δ := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hup : ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → 0 < (f z).im := fun z hz hzi =>
    hfH (hsub ⟨hz, hzi⟩)
  obtain ⟨G, hG, hGf, hGc⟩ := reflection_conj f x δ hδ hc
    (hd.mono fun z hz => hsub ⟨hz.1, hz.2⟩) hr
  have hGi : InjOn G (ball (x : ℂ) δ) := injOn_reflection hup hr hinj hGf hGc
  have hopen : IsOpen (G '' ball (x : ℂ) δ) :=
    QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hG hGi
  have ht0 : (t : ℂ).im = 0 := ofReal_im t
  set p : ℝ := (f t).re with hp
  have hfp : f t = (p : ℂ) := Complex.ext (by simp [hp]) (by simp [hr _ htb ht0])
  have hpG : (p : ℂ) ∈ G '' ball (x : ℂ) δ := ⟨t, htb, by rw [hGf t htb ht0.ge, hfp]⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hopen _ hpG
  have hball : ball (p : ℂ) ε ∩ H ⊆ points W := by
    rintro y ⟨hy, hyH⟩
    obtain ⟨z, hz, rfl⟩ := hεsub hy
    have hyH' : 0 < (G z).im := hyH
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · exact absurd hyH' (not_lt.2 (im_neg_of_lower hup hGc hz hneg).le)
    · rw [hGf z hz hzero.ge, hr z hz hzero] at hyH'
      exact absurd hyH' (lt_irrefl 0)
    · rw [hGf z hz hpos.le]
      exact ⟨z, hsub ⟨hz, hpos⟩, rfl⟩
  have hlim := hω g hg hgr (p : ℂ) ⟨mem_frontier_H p, notMem_closure_H_diff hε hball⟩
  have hmemH : ball (x : ℂ) δ ∩ H ∈ 𝓝[H] (t : ℂ) := by
    rw [mem_nhdsWithin]
    exact ⟨ball (x : ℂ) δ, isOpen_ball, htb, fun z hz => ⟨hz.1, hz.2⟩⟩
  have hft : Tendsto f (𝓝[H] (t : ℂ)) (𝓝[(W : Set ℂ)] (p : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcw : ContinuousWithinAt f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) (t : ℂ) :=
        hc t ⟨htb, ht0.ge⟩
      rw [← hfp]
      refine hcw.tendsto.mono_left (nhdsWithin_le_of_mem ?_)
      filter_upwards [hmemH] with z hz
      exact ⟨hz.1, le_of_lt (show (0 : ℝ) < z.im from hz.2)⟩
    · filter_upwards [hmemH] with z hz
      exact ⟨z, hsub hz, rfl⟩
  exact hlim.comp hft

/-- **The half-plane field through a flat chart.** -/
theorem equivalent_pull_hWin {O Ob : Window} {m : ℂ → ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ} {σ : ℝ}
    (hm : ContinuousOn m H)
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty)
    (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O))
    (hfH : MapsTo f (points O) H) (hd0 : ∀ z ∈ points O, deriv f z ≠ 0)
    (ha : ContinuousOn a (points O)) (hflat : FlatAt O Ob f) :
    Equivalent ((gffLaw hWin m).map (coordField Ob f a σ))
      (ref O Ob fun z => m (f z) - σ * a z) := by
  refine equivalent_pull (zbAdmissible_of_subset_H subset_rfl) hm hOH hObO hObc hclO hne
    (fun x hx => ?_) hd hi hfH hd0 ha (bv_hWin hd hi hfH hflat)
  obtain ⟨δ, hδ, hsub, -⟩ := hflat x hx
  exact ⟨δ, hδ, hsub⟩

end IGBlueprint.Lib.N4_1
