import IGBlueprint.Lib.N4_1DriverCorrection
import Mathlib.Topology.Instances.Real.Lemmas

/-! A compact rectangle in a moving holomorphic chart controls all
regularized divided differences in that rectangle. Local bounds on a
compact time interval then give one global bound. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N4_1

theorem ambient_rectangle_correction {J : Set ℝ} {O B : Set ℂ} (hJ : IsCompact J)
    (hB : IsCompact B) (hBO : B⊆O) (hO : IsOpen O) (hOc : Convex ℝ O)
    {w : ℝ → ℂ} (hw : Continuous w) (hwO : ∀ t∈J, w t∈O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t∈J, DifferentiableOn ℂ (f t) O ∧ InjOn (f t) O)
    (ha : ∀ t∈J, deriv (f t) (w t)≠0)
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O))
    (h₂ : ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (J ×ˢ O)) :
    ∃ K>0, ∀ t∈J, ∀ z∈B, ‖driverCorrection (f t) (w t) z‖≤K := by
  let X := ↥(J ×ˢ B)
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (hJ.prod hB)
  let g (p : X × ℂ) : ℝ × ℂ := (p.1.val.1,p.2)
  have hg : Continuous g := by
    dsimp [g,X]
    fun_prop
  have hgO : MapsTo g (univ ×ˢ O) (J ×ˢ O) := fun p hp => ⟨p.1.property.1,hp.2⟩
  obtain ⟨K,hK,hb⟩ := bounded_correction (X:=X) (f:=fun p => f p.val.1)
    (w:=fun p => w p.val.1) (v:=fun p => p.val.2) hO hOc
    (hw.comp (continuous_fst.comp continuous_subtype_val)) (continuous_snd.comp continuous_subtype_val)
    (fun p => hwO _ p.property.1) (fun p => hBO p.property.2)
    (fun p => (hf _ p.property.1).1) (fun p => (hf _ p.property.1).2) (fun p => ha _ p.property.1)
    (h₁.comp hg.continuousOn hgO) (h₂.comp hg.continuousOn hgO)
  exact ⟨K,hK,fun t ht z hz => hb ⟨(t,z),ht,hz⟩⟩

theorem ambient_compact_local_bound {I : Set ℝ} (hI : IsCompact I)
    {D : ℝ → Set ℂ} {F : ℝ → ℂ → ℂ} {w : ℝ → ℂ}
    (hlocal : ∀ t∈I, ∃ C : ℝ, ∀ᶠ u in 𝓝[I] t,
      ∀ z∈D u, ‖driverCorrection (F u) (w u) z‖≤C) :
    ∃ K>0, ∀ t∈I, ∀ z∈D t, ‖driverCorrection (F t) (w t) z‖≤K := by
  let X := ↥I
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hI
  let U (n : ℕ) : Set X := interior {t | ∀ z∈D t.val, ‖driverCorrection (F t.val) (w t.val) z‖≤(n:ℝ)}
  have hcover : (univ : Set X) ⊆ ⋃ n, U n := by
    intro t ht
    obtain ⟨C,hC⟩ := hlocal t t.property
    obtain ⟨n,hn⟩ := exists_nat_gt C
    refine mem_iUnion.2 ⟨n,mem_interior_iff_mem_nhds.2 ?_⟩
    have hm : Filter.Tendsto (Subtype.val : X → ℝ) (𝓝 t) (𝓝[I] t.val) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,Eventually.of_forall fun u => u.property⟩
    have he : ∀ᶠ u : X in 𝓝 t, ∀ z∈D u.val, ‖driverCorrection (F u.val) (w u.val) z‖≤C := hm hC
    exact he.mono fun u hu z hz => (hu z hz).trans hn.le
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior) hcover
  let K := 1+∑ n∈s,(n:ℝ)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro t ht z hz
  have hmem := hs (show (⟨t,ht⟩:X)∈univ from mem_univ _)
  obtain ⟨n,hn⟩ := mem_iUnion.1 hmem
  obtain ⟨hns,hnU⟩ := mem_iUnion.1 hn
  have hb := interior_subset hnU z hz
  exact hb.trans ((Finset.single_le_sum (fun n _ => Nat.cast_nonneg n) hns).trans (le_add_of_nonneg_left zero_le_one))

end IGBlueprint.Lib.N4_1
