import IGBlueprint.Lib.SphereTopology
import Mathlib.Analysis.Complex.Convex

/-! Compact connected cluster sets along buffered real contacts of a conformal corridor. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N4_1BVCluster

open IGBlueprint

/-- A decreasing closed exhaustion of a compact set is eventually contained in each open
neighborhood of its intersection. -/
theorem exists_nested_subset {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {K : ℕ → Set X} (hc : ∀ n, IsClosed (K n)) (hm : Antitone K)
    {U : Set X} (ho : IsOpen U) (h : (⋂ n, K n) ⊆ U) : ∃ n, K n ⊆ U := by
  by_contra! hn
  let L := fun n => K n ∩ Uᶜ
  have hne (n : ℕ) : (L n).Nonempty := by
    obtain ⟨x,hx,hy⟩ := not_subset.1 (hn n)
    exact ⟨x,hx,hy⟩
  have hcl (n : ℕ) : IsClosed (L n) := (hc n).inter ho.isClosed_compl
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed L
    (fun n => inter_subset_inter (hm (Nat.le_succ n)) subset_rfl) hne (hcl 0).isCompact hcl
  have hxK : x ∈ ⋂ n,K n := mem_iInter.2 fun n => (mem_iInter.1 hx n).1
  exact (mem_iInter.1 hx 0).2 (h hxK)

/-- The intersection of a nested sequence of nonempty compact connected sets is connected. -/
theorem connected_nested_inter {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {K : ℕ → Set X} (hc : ∀ n, IsClosed (K n)) (hm : Antitone K)
    (hconn : ∀ n, IsConnected (K n)) : IsConnected (⋂ n, K n) := by
  let S := ⋂ n, K n
  have hS : IsClosed S := isClosed_iInter hc
  refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n => hm (Nat.le_succ n)) (fun n => (hconn n).1) (hc 0).isCompact hc, ?_⟩
  refine isPreconnected_iff_subset_of_disjoint_closed.2 ?_
  intro A B hA hB hcover hdis
  have hd : Disjoint (S ∩ A) (S ∩ B) := by
    rw [disjoint_iff_inter_eq_empty, ← inter_inter_distrib_left]
    exact hdis
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := normal_separation (hS.inter hA) (hS.inter hB) hd
  have hSU : S ⊆ U ∪ V := by
    intro x hx
    rcases hcover hx with ha | hb
    · exact Or.inl (hAU ⟨hx,ha⟩)
    · exact Or.inr (hBV ⟨hx,hb⟩)
  obtain ⟨n,hn⟩ := exists_nested_subset hc hm (hU.union hV) hSU
  have hSK : S ⊆ K n := iInter_subset _ _
  rcases isPreconnected_iff_subset_of_disjoint.1 (hconn n).2 U V hU hV hn (by rw [hUV.inter_eq,inter_empty]) with hleft | hright
  · left
    intro x hx
    rcases hcover hx with ha | hb
    · exact ha
    · exact (disjoint_left.1 hUV (hleft (hSK hx)) (hBV ⟨hx,hb⟩)).elim
  · right
    intro x hx
    rcases hcover hx with ha | hb
    · exact (disjoint_left.1 hUV (hAU ⟨hx,ha⟩) (hright (hSK hx))).elim
    · exact hb

/-- The compact real segment, thickened vertically on its open upper side. -/
def contactStrip (l r δ : ℝ) : Set ℂ := {z | l ≤ z.re ∧ z.re ≤ r ∧ 0 < z.im ∧ z.im < δ}

theorem contactStrip_convex (l r δ : ℝ) : Convex ℝ (contactStrip l r δ) :=
  (convex_halfSpace_re_ge l).inter ((convex_halfSpace_re_le r).inter
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt δ)))

theorem contactStrip_nonempty {l r δ : ℝ} (hlr : l ≤ r) (hδ : 0 < δ) :
    (contactStrip l r δ).Nonempty := by
  refine ⟨(l : ℂ)+((δ/2 : ℝ) : ℂ)*I,?_⟩
  simp only [contactStrip,mem_setOf_eq,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,
    I_re,I_im,mul_zero,mul_one,zero_mul,zero_add,sub_zero,add_zero]
  exact ⟨le_rfl,hlr,by linarith,by linarith⟩

/-- A pointwise boundary avoidance property becomes uniform on a compact real segment. -/
theorem uniform_strip_avoidance {X : Type*} {f : ℂ → X} {K : Set X} {l r : ℝ}
    (h : ∀ t ∈ Icc l r, ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ K) :
    ∃ δ > 0, ∀ z ∈ contactStrip l r δ, f z ∉ K := by
  have hloc (t : ℝ) (ht : t ∈ Icc l r) :
      ∃ ε > 0, ∀ z ∈ H, z ∈ ball (t : ℂ) ε → f z ∉ K := by
    obtain ⟨ε,hε,hgood⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (h t ht))
    exact ⟨ε,hε,fun z hz hb => hgood hb hz⟩
  choose ε hε hgood using hloc
  let U := ⋃ t : ℝ, ⋃ ht : t ∈ Icc l r, ball (t : ℂ) (ε t ht)
  have hU : IsOpen U := isOpen_iUnion fun t => isOpen_iUnion fun ht => isOpen_ball
  let J := (fun t : ℝ => (t : ℂ)) '' Icc l r
  have hJ : IsCompact J := isCompact_Icc.image continuous_ofReal
  have hJU : J ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    exact mem_iUnion.2 ⟨t,mem_iUnion.2 ⟨ht,mem_ball_self (hε t ht)⟩⟩
  obtain ⟨δ,hδ,hδU⟩ := hJ.exists_thickening_subset_open hU hJU
  refine ⟨δ,hδ,?_⟩
  intro z hz
  have hdist : dist z (z.re : ℂ) = z.im := by
    rw [Complex.dist_eq, show z - (z.re : ℂ) = (z.im : ℂ) * I from Complex.ext (by simp) (by simp),
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.2.2.1]
  have hzU : z ∈ U := hδU (mem_thickening_iff.2 ⟨(z.re : ℂ),⟨z.re,⟨hz.1,hz.2.1⟩,rfl⟩,
    by rw [hdist]; exact hz.2.2.2⟩)
  obtain ⟨t,ht⟩ := mem_iUnion.1 hzU
  obtain ⟨ht',hz'⟩ := mem_iUnion.1 ht
  exact hgood t ht' z hz.2.2.1 hz'

/-- A continuous map on a buffered contact strip has a compact connected spherical
cluster set; every open neighborhood of the cluster set contains the images of some
thinner contact strip. -/
theorem exists_contact_cluster {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {f : ℂ → X} {l r δ : ℝ} (hlr : l ≤ r) (hδ : 0 < δ)
    (hf : ContinuousOn f (contactStrip l r δ)) :
    ∃ S : Set X, IsClosed S ∧ IsConnected S ∧
      (∀ U : Set X, IsOpen U → S ⊆ U → ∃ ρ > 0, MapsTo f (contactStrip l r ρ) U) ∧
      ∀ ρ > 0, S ⊆ closure (f '' contactStrip l r ρ) := by
  let d := fun n : ℕ => δ / (n+1 : ℝ)
  have hd (n : ℕ) : 0 < d n := by positivity
  have hdle (n : ℕ) : d n ≤ δ := by
    exact (div_le_iff₀ (by positivity : 0 < (n+1 : ℝ))).2 (by nlinarith [show 0 ≤ (n : ℝ) by positivity])
  have hda : Antitone d := by
    intro n m hnm
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  have hmono {a b : ℝ} (hab : a ≤ b) : contactStrip l r a ⊆ contactStrip l r b :=
    fun z hz => ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans_le hab⟩
  let K := fun n => closure (f '' contactStrip l r (d n))
  have hK : ∀ n, IsClosed (K n) := fun n => isClosed_closure
  have hKa : Antitone K := fun n m hnm => closure_mono (image_mono (hmono (hda hnm)))
  have hKc (n : ℕ) : IsConnected (K n) :=
    (((contactStrip_convex l r (d n)).isConnected (contactStrip_nonempty hlr (hd n))).image f
      (hf.mono (hmono (hdle n)))).closure
  let S := ⋂ n,K n
  refine ⟨S,isClosed_iInter hK,connected_nested_inter hK hKa hKc,?_,?_⟩
  · intro U ho hs
    obtain ⟨n,hn⟩ := exists_nested_subset hK hKa ho hs
    exact ⟨d n,hd n, fun z hz => hn (subset_closure ⟨z,hz,rfl⟩)⟩
  · intro ρ hρ
    obtain ⟨n,hn⟩ := exists_nat_gt (δ/ρ)
    have hn' : d n ≤ ρ := by
      refine (div_le_iff₀ (by positivity : 0 < (n+1 : ℝ))).2 ?_
      have h := (div_lt_iff₀ hρ).1 hn
      nlinarith
    exact (iInter_subset K n).trans (closure_mono (image_mono (hmono hn')))

end IGBlueprint.Lib.N4_1BVCluster
