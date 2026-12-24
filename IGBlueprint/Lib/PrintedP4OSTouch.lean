import IGBlueprint.Lib.PrintedP4OSCore
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N30_1ArcSphereChart

/-!
# A path which touches a simple arc from one side does not cross it

The complement of the arc in the sphere is a disc. A path which comes to every contact from one side lifts to a
continuous path in the closed unit disc, and pushing the lift inwards gives connected sets off the arc close to it.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedTouch

open Set Filter Topology Metric Complex IGBlueprint IGBlueprint.PrintedIV.OneSidedCore
  IGBlueprint.Lib.ArcNonconstancy IGBlueprint.Lib.SphereRiemann
open scoped Real ComplexConjugate

lemma cis_sub (x t : ℝ) : cis x - cis t
    = ((-2 * Real.sin ((x + t) / 2) * Real.sin ((x - t) / 2) : ℝ) : ℂ)
      + ((2 * Real.sin ((x - t) / 2) * Real.cos ((x + t) / 2) : ℝ) : ℂ) * I := by
  rw [← Real.cos_sub_cos, ← Real.sin_sub_sin, cis, cis, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  ring

/-- The side of the chord from `cis t₁` to `cis t₂` on which `cis x` lies. -/
lemma chord_im (x t1 t2 : ℝ) : ((cis x - cis t1) * conj (cis t2 - cis t1)).im
    = 4 * Real.sin ((x - t1) / 2) * Real.sin ((t2 - t1) / 2) * Real.sin ((x - t2) / 2) := by
  have h : Real.sin ((x - t2) / 2) = Real.sin ((x + t1) / 2) * Real.cos ((t2 + t1) / 2)
      - Real.cos ((x + t1) / 2) * Real.sin ((t2 + t1) / 2) := by
    rw [← Real.sin_sub]; ring_nf
  rw [cis_sub, cis_sub, h]
  simp only [map_add, map_mul, conj_ofReal, conj_I, mul_im, add_re, add_im, mul_re, ofReal_re, ofReal_im,
    I_re, I_im, neg_re, neg_im]
  ring

lemma sin_half_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * π) : 0 < Real.sin (x / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma sin_half_neg {x : ℝ} (h0 : x < 0) (h1 : -(2 * π) < x) : Real.sin (x / 2) < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

/-- A chart of the disc onto the complement of the arc `A`, as a map of the closed unit disc. -/
structure ArcChart (A : Set ℂ) (g : ℂ → Sph) : Prop where
  cont : ContinuousOn g (closedBall 0 1)
  off : ∀ z ∈ ball (0 : ℂ) 1, g z ∉ pt '' A
  onto : ∀ u ∉ A, ∃ z ∈ ball (0 : ℂ) 1, g z = pt u
  circ : ∀ z ∈ sphere (0 : ℂ) 1, g z ∈ pt '' A
  inj : InjOn g (ball 0 1)
  noconst : ∀ a b : ℝ, a < b → ∀ p : Sph, ∃ t ∈ Ioo a b, g (cis t) ≠ p

lemma exists_arcChart {α : ℝ → ℂ} (hc : ContinuousOn α (Icc 0 1)) (hi : InjOn α (Icc 0 1)) :
    ∃ g, ArcChart (α '' Icc 0 1) g := by
  set A := α '' Icc (0 : ℝ) 1 with hA
  set K : Set Sph := pt '' A with hK
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hKc : IsCompact K := (isCompact_Icc.image_of_continuousOn hc).image hptc
  have hconn : IsConnected K := ((isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).image _ hc).image _
    hptc.continuousOn
  have hnt : K.Nontrivial := by
    refine ⟨pt (α 0), mem_image_of_mem _ (mem_image_of_mem _ (by norm_num)), pt (α 1),
      mem_image_of_mem _ (mem_image_of_mem _ (by norm_num)), fun h => ?_⟩
    have := hi (by norm_num) (by norm_num) (pt_injective h)
    norm_num at this
  have hlc : LocallyConnectedSpace K := by
    have hf : ContinuousOn (pt ∘ α) (Icc 0 1) := hptc.comp_continuousOn hc
    have hm : MapsTo (pt ∘ α) (Icc 0 1) K := fun s hs => mem_image_of_mem _ (mem_image_of_mem _ hs)
    haveI : LocallyConnectedSpace (Icc (0 : ℝ) 1) := by
      haveI := (convex_Icc (0 : ℝ) 1).locPathConnectedSpace
      infer_instance
    haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    let f : Icc (0 : ℝ) 1 → K := hm.restrict (pt ∘ α) (Icc 0 1) K
    have hfc : Continuous f := hf.mapsToRestrict hm
    have hfs : Function.Surjective f := by
      rintro ⟨_, _, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    exact (hfc.isClosedMap.isQuotientMap hfc hfs).locallyConnectedSpace
  have hUc : IsConnected Kᶜ := IGBlueprint.Lib.N30_1ArcSphereChart.isConnected_sphere_compl_arc hc hi
  have hU : IsComp Kᶜ Kᶜ := by
    obtain ⟨z, hz⟩ := hUc.nonempty
    exact ⟨z, hz, (hUc.isPreconnected.subset_connectedComponentIn hz Subset.rfl).antisymm
      (connectedComponentIn_subset _ _) ▸ rfl⟩
  obtain ⟨G, hG⟩ := exists_extended hKc hconn hnt hlc hU
  have hmf := mapsTo_frontier hG
  have hnc := fun a b (hab : a < b) p => not_const_on_arc hG hab p
  obtain ⟨⟨hD, hUr, hbij, hcont, -⟩, hcl⟩ := hG
  have hsub : pt '' closedBall (0 : ℂ) 1 ⊆ closure disc := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image hptc
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => mem_image_of_mem pt hz
  refine ⟨G ∘ pt, hcl.comp hptc.continuousOn (fun z hz => hsub (mem_image_of_mem pt hz)),
    fun z hz => hbij.mapsTo (hmem z hz), ?_, ?_, ?_, ?_⟩
  · intro u hu
    have : pt u ∈ Kᶜ := fun ⟨v, hv, e⟩ => hu (pt_injective e ▸ hv)
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hbij.surjOn this
    exact ⟨z, hz, e⟩
  · intro z hz
    have := hmf (mem_image_of_mem pt (show z ∈ circle from hz))
    rw [hUr.1.frontier_eq] at this
    exact not_not.1 this.2
  · intro z hz w hw h
    exact pt_injective (hbij.injOn (hmem z hz) (hmem w hw) h)
  · intro a b hab p
    by_contra h
    push_neg at h
    exact hnc a b hab p fun t ht => h t ht

namespace ArcChart

variable {A : Set ℂ} {g : ℂ → Sph} (hg : ArcChart A g)

/-- The inverse of the chart off the arc. -/
def inv (_ : ArcChart A g) (u : ℂ) : ℂ := Classical.epsilon fun z => z ∈ ball (0 : ℂ) 1 ∧ g z = pt u

lemma inv_spec {u : ℂ} (hu : u ∉ A) : hg.inv u ∈ ball (0 : ℂ) 1 ∧ g (hg.inv u) = pt u :=
  Classical.epsilon_spec (hg.onto u hu)

include hg in
lemma cluster {β : Type*} {l : Filter β} {q : β → ℂ} {p : ℂ} (hq : Tendsto q l (𝓝 p))
    (hqA : ∀ᶠ x in l, q x ∉ A) {ξ : ℂ} (hξ : MapClusterPt ξ l (hg.inv ∘ q)) :
    ξ ∈ closedBall (0 : ℂ) 1 ∧ g ξ = pt p := by
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hξ
  have hev : ∀ᶠ x in (U : Filter β), hg.inv (q x) ∈ closedBall (0 : ℂ) 1 ∧ g (hg.inv (q x)) = pt (q x) :=
    (hqA.filter_mono hUl).mono fun x hx =>
      ⟨ball_subset_closedBall (hg.inv_spec hx).1, (hg.inv_spec hx).2⟩
  have hm : ξ ∈ closedBall (0 : ℂ) 1 :=
    isClosed_closedBall.mem_of_tendsto hU (hev.mono fun _ h => h.1)
  refine ⟨hm, tendsto_nhds_unique (f := fun x => g (hg.inv (q x))) (l := (U : Filter β)) ?_ ?_⟩
  · exact (hg.cont ξ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hU, hev.mono fun _ h => h.1⟩)
  · exact ((OnePoint.continuous_coe.tendsto p).comp (hq.mono_left hUl)).congr'
      (hev.mono fun x h => h.2.symm)

include hg in
lemma inside {p : ℂ} (hp : p ∉ A) {ξ : ℂ} (hξ : ξ ∈ closedBall (0 : ℂ) 1) (e : g ξ = pt p) :
    ξ ∈ ball (0 : ℂ) 1 := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hξ) with h | h
  · exact mem_ball_zero_iff.2 h
  · obtain ⟨v, hv, ev⟩ := hg.circ ξ (mem_sphere_zero_iff_norm.2 h)
    exact absurd (pt_injective (ev.trans e) ▸ hv) hp

include hg in
lemma continuousOn_inv (hA : IsClosed A) : ContinuousOn hg.inv Aᶜ := by
  intro u hu
  refine ContinuousAt.continuousWithinAt ?_
  have hev : ∀ᶠ v in 𝓝 u, v ∉ A := hA.isOpen_compl.mem_nhds hu
  refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
    (hev.mono fun v hv => ball_subset_closedBall (hg.inv_spec hv).1) fun ξ _ hξ => ?_
  obtain ⟨h1, h2⟩ := hg.cluster (q := id) (p := u) tendsto_id hev hξ
  exact hg.inj (hg.inside hu h1 h2) (hg.inv_spec hu).1 (h2.trans (hg.inv_spec hu).2.symm)

include hg in
/-- A point of the arc which is approached through small connected sets off the arc has only one preimage
among the limits. -/
lemma unique_end (hA : IsClosed A) {β : Type*} {l : Filter β} [l.NeBot] {q : β → ℂ} {p : ℂ} (hp : p ∈ A)
    (hq : Tendsto q l (𝓝 p)) (hqA : ∀ᶠ x in l, q x ∉ A)
    (hΩ : ∀ r > 0, ∃ Ω : Set ℂ, IsPreconnected Ω ∧ Disjoint Ω A ∧ Ω ⊆ ball p r ∧ ∀ᶠ x in l, q x ∈ Ω)
    {ξ1 ξ2 : ℂ} (h1 : MapClusterPt ξ1 l (hg.inv ∘ q)) (h2 : MapClusterPt ξ2 l (hg.inv ∘ q)) : ξ1 = ξ2 := by
  by_contra hne
  obtain ⟨b1, e1⟩ := hg.cluster hq hqA h1
  obtain ⟨b2, e2⟩ := hg.cluster hq hqA h2
  have hcirc : ∀ ξ ∈ closedBall (0 : ℂ) 1, g ξ = pt p → ‖ξ‖ = 1 := by
    intro ξ hξ e
    refine le_antisymm (mem_closedBall_zero_iff.1 hξ) (le_of_not_gt fun h => ?_)
    exact hg.off ξ (mem_ball_zero_iff.2 h) ⟨p, hp, e.symm⟩
  have hcis : ∀ ξ : ℂ, ‖ξ‖ = 1 → cis ξ.arg = ξ := fun ξ h => by
    have := Complex.norm_mul_exp_arg_mul_I ξ
    rwa [h, ofReal_one, one_mul] at this
  set a := ξ1.arg with ha
  set b := toIocMod Real.two_pi_pos a ξ2.arg with hb
  have hper : Function.Periodic cis (2 * π) := fun x => by
    rw [cis, cis]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have ca : cis a = ξ1 := hcis _ (hcirc _ b1 e1)
  have cb : cis b = ξ2 := by
    rw [hb, ← self_sub_toIocDiv_zsmul Real.two_pi_pos, hper.sub_zsmul_eq]
    exact hcis _ (hcirc _ b2 e2)
  have hbm := toIocMod_mem_Ioc Real.two_pi_pos a ξ2.arg
  rw [← hb] at hbm
  have hab : a < b := hbm.1
  have hba : b < a + 2 * π := by
    refine lt_of_le_of_ne hbm.2 fun h => hne ?_
    rw [← ca, ← cb, h, hper a]
  obtain ⟨t1, ht1, n1⟩ := hg.noconst a b hab (pt p)
  obtain ⟨t2, ht2, n2⟩ := hg.noconst b (a + 2 * π) hba (pt p)
  set f : ℂ → ℝ := fun z => ((z - cis t1) * conj (cis t2 - cis t1)).im with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have s3 : 0 < Real.sin ((t2 - t1) / 2) :=
    sin_half_pos (by linarith [ht1.2, ht2.1]) (by linarith [ht1.1, ht2.2])
  have fa : 0 < f ξ1 := by
    have s1 := sin_half_neg (x := a - t1) (by linarith [ht1.1]) (by linarith [ht1.2])
    have s2 := sin_half_neg (x := a - t2) (by linarith [ht2.1]) (by linarith [ht2.2])
    simp only [hf, ← ca, chord_im]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg four_pos s1) s3) s2
  have fb : f ξ2 < 0 := by
    have s1 := sin_half_pos (x := b - t1) (by linarith [ht1.2]) (by linarith [ht1.1])
    have s2 := sin_half_neg (x := b - t2) (by linarith [ht2.1]) (by linarith [ht2.2])
    simp only [hf, ← cb, chord_im]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos four_pos s1) s3) s2
  set T := closedBall (0 : ℂ) 1 ∩ {z | f z = 0} with hT
  have hTc : IsCompact T := (isCompact_closedBall 0 1).inter_right (isClosed_eq hfc continuous_const)
  have hgT : IsClosed (g '' T) := (hTc.image_of_continuousOn (hg.cont.mono inter_subset_left)).isClosed
  have hpT : pt p ∉ g '' T := by
    rintro ⟨z, ⟨hz, hz0⟩, e⟩
    have hn := hcirc z hz e
    have hcz := hcis z hn
    have h0 : f (cis z.arg) = 0 := by rw [hcz]; exact hz0
    simp only [hf, chord_im] at h0
    have hzero : ∀ t : ℝ, Real.sin ((z.arg - t) / 2) = 0 → cis z.arg = cis t := by
      intro t h
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
      have : z.arg = t + n * (2 * π) := by linarith
      rw [this]
      exact hper.int_mul n t
    rcases mul_eq_zero.1 h0 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact n1 (by rw [← hzero t1 ((mul_eq_zero.1 h).resolve_left four_ne_zero), hcz, e])
      · exact s3.ne' h
    · exact n2 (by rw [← hzero t2 h, hcz, e])
  have hN : pt ⁻¹' (g '' T)ᶜ ∈ 𝓝 p :=
    OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hgT.isOpen_compl.mem_nhds hpT)
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨Ω, hΩc, hΩA, hΩb, hΩq⟩ := hΩ r hr
  have hsub : Ω ⊆ Aᶜ := fun u hu h => Set.disjoint_left.1 hΩA hu h
  have hc : ContinuousOn (f ∘ hg.inv) Ω :=
    hfc.comp_continuousOn ((hg.continuousOn_inv hA).mono hsub)
  have get : ∀ ξ, MapClusterPt ξ l (hg.inv ∘ q) → ∀ s : Set ℝ, IsOpen s → f ξ ∈ s →
      ∃ u ∈ Ω, f (hg.inv u) ∈ s := by
    intro ξ hξ s hs hm
    have h3 : MapClusterPt (f ξ) l (f ∘ hg.inv ∘ q) := hξ.continuousAt_comp hfc.continuousAt
    obtain ⟨x, hx, hxΩ⟩ := ((mapClusterPt_iff_frequently.1 h3 s (hs.mem_nhds hm)).and_eventually hΩq).exists
    exact ⟨q x, hxΩ, hx⟩
  obtain ⟨u1, m1, p1⟩ := get ξ1 h1 (Ioi 0) isOpen_Ioi fa
  obtain ⟨u2, m2, p2⟩ := get ξ2 h2 (Iio 0) isOpen_Iio fb
  obtain ⟨u, mu, hu⟩ := hΩc.intermediate_value m2 m1 hc ⟨le_of_lt p2, le_of_lt p1⟩
  have huA : u ∉ A := hsub mu
  obtain ⟨hb3, he3⟩ := hg.inv_spec huA
  exact hrN (hΩb mu) ⟨hg.inv u, ⟨ball_subset_closedBall hb3, hu⟩, he3⟩

end ArcChart

/-- A path which comes to each contact with the arc from one side only does not cross the arc. -/
theorem nonCross_of_sides {α σ : ℝ → ℂ} (hαc : ContinuousOn α (Icc 0 1)) (hαi : InjOn α (Icc 0 1))
    {a0 a b b0 : ℝ} (ha : a0 < a) (hab : a < b) (hb : b < b0) (hσ : ContinuousOn σ (Ioo a0 b0))
    (hdense : ∀ c d, a0 < c → c < d → d < b0 → ∃ t ∈ Ioo c d, σ t ∉ α '' Icc 0 1)
    (hside : ∀ t ∈ Icc a b, σ t ∈ α '' Icc 0 1 → ∃ (F : ℂ ≃ₜ ℂ) (N : Set ℂ), F 0 = σ t ∧ IsOpen N ∧ F 0 ∈ N ∧
      (∀ z ∈ N, z ∈ α '' Icc 0 1 ↔ (F.symm z).im = 0) ∧
      ¬((∃ᶠ v in 𝓝[<] t, 0 < (F.symm (σ v)).im) ∧ ∃ᶠ v in 𝓝[>] t, (F.symm (σ v)).im < 0) ∧
      ¬((∃ᶠ v in 𝓝[<] t, (F.symm (σ v)).im < 0) ∧ ∃ᶠ v in 𝓝[>] t, 0 < (F.symm (σ v)).im)) :
    NonCross (α '' Icc 0 1) (σ '' Icc a b) := by
  set A := α '' Icc (0 : ℝ) 1 with hAdef
  have hA : IsClosed A := (isCompact_Icc.image_of_continuousOn hαc).isClosed
  obtain ⟨g, hg⟩ := exists_arcChart hαc hαi
  set S0 := {v ∈ Ioo a0 b0 | σ v ∉ A} with hS0
  have hI : ∀ t ∈ Icc a b, t ∈ Ioo a0 b0 := fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hσat : ∀ t ∈ Icc a b, ContinuousAt σ t := fun t ht =>
    hσ.continuousAt (isOpen_Ioo.mem_nhds (hI t ht))
  have hcl : Icc a b ⊆ closure S0 := by
    intro t ht
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have h1 := (hI t ht).1
    have h2 := (hI t ht).2
    have c1 : max ((a0 + t) / 2) (t - ε / 2) < t := max_lt (by linarith) (by linarith)
    have c2 : t < min ((t + b0) / 2) (t + ε / 2) := lt_min (by linarith) (by linarith)
    have e1 := le_max_left ((a0 + t) / 2) (t - ε / 2)
    have e2 := le_max_right ((a0 + t) / 2) (t - ε / 2)
    have e3 := min_le_left ((t + b0) / 2) (t + ε / 2)
    have e4 := min_le_right ((t + b0) / 2) (t + ε / 2)
    obtain ⟨v, hv, hvA⟩ := hdense _ _ (by linarith : a0 < max ((a0 + t) / 2) (t - ε / 2))
      (c1.trans c2) (by linarith : min ((t + b0) / 2) (t + ε / 2) < b0)
    refine ⟨v, ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hvA⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hlim : ∀ t ∈ Icc a b, ∃ y, Tendsto (hg.inv ∘ σ) (𝓝[S0] t) (𝓝 y) := by
    intro t ht
    haveI : (𝓝[S0] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl ht)
    have hq : Tendsto σ (𝓝[S0] t) (𝓝 (σ t)) := (hσat t ht).tendsto.mono_left nhdsWithin_le_nhds
    have hqA : ∀ᶠ v in 𝓝[S0] t, σ v ∉ A := eventually_mem_nhdsWithin.mono fun v hv => hv.2
    have hball : ∀ᶠ v in 𝓝[S0] t, (hg.inv ∘ σ) v ∈ closedBall (0 : ℂ) 1 :=
      hqA.mono fun v hv => ball_subset_closedBall (hg.inv_spec hv).1
    obtain ⟨ξ, -, hξ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt
      (f := 𝓝[S0] t) (u := hg.inv ∘ σ) (le_principal_iff.2 hball)
    refine ⟨ξ, (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hball fun η _ hη => ?_⟩
    by_cases hp : σ t ∈ A
    swap
    · obtain ⟨b1, e1⟩ := hg.cluster hq hqA hξ
      obtain ⟨b2, e2⟩ := hg.cluster hq hqA hη
      exact hg.inj (hg.inside hp b2 e2) (hg.inside hp b1 e1) (e2.trans e1.symm)
    refine hg.unique_end hA hp hq hqA (fun r hr => ?_) hη hξ
    obtain ⟨F, N, hF0, hNo, hFN, hiff, n1, n2⟩ := hside t ht hp
    have hsymm : F.symm (σ t) = 0 := by rw [← hF0, F.symm_apply_apply]
    have hNev : ∀ᶠ v in 𝓝 t, σ v ∈ N := (hσat t ht).preimage_mem_nhds (hNo.mem_nhds (hF0 ▸ hFN))
    have hflat : ∀ v, σ v ∈ N → (F.symm (σ v)).im = 0 → σ v ∈ A := fun v h h' => (hiff _ h).2 h'
    have hone : (∀ᶠ v in 𝓝 t, 0 ≤ (F.symm (σ v)).im) ∨ (∀ᶠ v in 𝓝 t, (F.symm (σ v)).im ≤ 0) := by
      by_contra hcon
      rw [not_or, not_eventually, not_eventually] at hcon
      have split : ∀ P : ℝ → Prop, ¬ P t → (∃ᶠ v in 𝓝 t, P v) →
          (∃ᶠ v in 𝓝[<] t, P v) ∨ ∃ᶠ v in 𝓝[>] t, P v := by
        intro P hPt h
        rw [← frequently_sup, nhdsLT_sup_nhdsGT]
        refine frequently_nhdsWithin_iff.2 (h.mono fun v hv => ⟨hv, fun e => hPt ?_⟩)
        rwa [mem_singleton_iff.1 e] at hv
      have hneg := split (fun v => (F.symm (σ v)).im < 0) (by simp [hsymm])
        (hcon.1.mono fun v hv => not_le.1 hv)
      have hpos := split (fun v => 0 < (F.symm (σ v)).im) (by simp [hsymm])
        (hcon.2.mono fun v hv => not_le.1 hv)
      have right : ¬ (¬ (∃ᶠ v in 𝓝[>] t, (F.symm (σ v)).im < 0) ∧
          ¬ ∃ᶠ v in 𝓝[>] t, 0 < (F.symm (σ v)).im) := by
        rintro ⟨m1, m2⟩
        rw [not_frequently] at m1 m2
        have : ∀ᶠ v in 𝓝[>] t, σ v ∈ A := by
          filter_upwards [m1, m2, hNev.filter_mono nhdsWithin_le_nhds] with v u1 u2 u3
          exact hflat v u3 (le_antisymm (not_lt.1 u2) (not_lt.1 u1))
        obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 this
        have ht1 := (hI t ht).2
        have m1' : min u ((t + b0) / 2) < b0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        obtain ⟨v, hv, hvA⟩ := hdense t _ (hI t ht).1 (lt_min hu (by linarith)) m1'
        exact hvA (hsub ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩)
      have left : ¬ (¬ (∃ᶠ v in 𝓝[<] t, (F.symm (σ v)).im < 0) ∧
          ¬ ∃ᶠ v in 𝓝[<] t, 0 < (F.symm (σ v)).im) := by
        rintro ⟨m1, m2⟩
        rw [not_frequently] at m1 m2
        have : ∀ᶠ v in 𝓝[<] t, σ v ∈ A := by
          filter_upwards [m1, m2, hNev.filter_mono nhdsWithin_le_nhds] with v u1 u2 u3
          exact hflat v u3 (le_antisymm (not_lt.1 u2) (not_lt.1 u1))
        obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 this
        have ht0 := (hI t ht).1
        have m1' : a0 < max u ((a0 + t) / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        obtain ⟨v, hv, hvA⟩ := hdense _ t m1' (max_lt hu (by linarith)) (hI t ht).2
        exact hvA (hsub ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩)
      rcases hneg with h1 | h1 <;> rcases hpos with h2 | h2
      · exact right ⟨fun h => n1 ⟨h2, h⟩, fun h => n2 ⟨h1, h⟩⟩
      · exact n2 ⟨h1, h2⟩
      · exact n1 ⟨h2, h1⟩
      · exact left ⟨fun h => n2 ⟨h, h2⟩, fun h => n1 ⟨h, h1⟩⟩
    obtain ⟨ρ, hρ, hρN⟩ : ∃ ρ > 0, ball (0 : ℂ) ρ ⊆ F ⁻¹' (N ∩ ball (σ t) r) :=
      Metric.mem_nhds_iff.1 (F.continuous.continuousAt.preimage_mem_nhds
        (hF0 ▸ inter_mem (hNo.mem_nhds hFN) (hF0 ▸ ball_mem_nhds _ hr)))
    have build : ∀ P : Set ℂ, Convex ℝ P → (∀ z ∈ P, z.im ≠ 0) →
        (∀ᶠ v in 𝓝 t, σ v ∈ N → σ v ∉ A → F.symm (σ v) ∈ P) →
        ∃ Ω : Set ℂ, IsPreconnected Ω ∧ Disjoint Ω A ∧ Ω ⊆ ball (σ t) r ∧ ∀ᶠ v in 𝓝[S0] t, σ v ∈ Ω := by
      intro P hPc hPim hPev
      refine ⟨F '' (ball 0 ρ ∩ P), ((convex_ball _ _).inter hPc).isPreconnected.image _ F.continuous.continuousOn,
        ?_, ?_, ?_⟩
      · rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ hzA
        have := (hiff _ (hρN hz.1).1).1 hzA
        rw [F.symm_apply_apply] at this
        exact hPim z hz.2 this
      · rintro _ ⟨z, hz, rfl⟩
        exact (hρN hz.1).2
      · have hb0 : ∀ᶠ v in 𝓝 t, F.symm (σ v) ∈ ball (0 : ℂ) ρ := by
          have : ContinuousAt (fun v => F.symm (σ v)) t := F.symm.continuous.continuousAt.comp (hσat t ht)
          exact this.preimage_mem_nhds (hsymm ▸ ball_mem_nhds _ hρ)
        filter_upwards [(hPev.and (hNev.and hb0)).filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with v h hv
        exact ⟨F.symm (σ v), ⟨h.2.2, h.1 h.2.1 hv.2⟩, F.apply_symm_apply _⟩
    have nz : ∀ v, σ v ∈ N → σ v ∉ A → (F.symm (σ v)).im ≠ 0 := fun v h h' e => h' (hflat v h e)
    rcases hone with h | h
    · exact build {z | 0 < z.im} (convex_halfSpace_im_gt 0) (fun z hz => ne_of_gt hz)
        (h.mono fun v hv hN hA' => lt_of_le_of_ne hv (nz v hN hA').symm)
    · exact build {z | z.im < 0} (convex_halfSpace_im_lt 0) (fun z hz => ne_of_lt hz)
        (h.mono fun v hv hN hA' => lt_of_le_of_ne hv (nz v hN hA'))
  set Λ := extendFrom S0 (hg.inv ∘ σ) with hΛ
  have hΛc : ContinuousOn Λ (Icc a b) := continuousOn_extendFrom hcl hlim
  have hΛg : ∀ t ∈ Icc a b, Λ t ∈ closedBall (0 : ℂ) 1 ∧ g (Λ t) = pt (σ t) := by
    intro t ht
    haveI : (𝓝[S0] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl ht)
    exact hg.cluster ((hσat t ht).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun v hv => hv.2) (tendsto_extendFrom (hlim t ht)).mapClusterPt
  intro ε hε
  set h : ℝ × ℝ → Sph := fun q => g ((q.1 : ℂ) * Λ q.2) with hh
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc a b with hQ
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, ‖(s : ℂ) * Λ t‖ ≤ s := by
    intro s hs t ht
    rw [norm_mul, Complex.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_right hs.1 (mem_closedBall_zero_iff.1 (hΛg t ht).1)
  have hhc : ContinuousOn h Q := by
    refine hg.cont.comp ((Complex.continuous_ofReal.comp_continuousOn continuousOn_fst).mul
      (hΛc.comp continuousOn_snd fun q hq => hq.2)) fun q hq => ?_
    exact mem_closedBall_zero_iff.2 ((hnorm _ hq.1 _ hq.2).trans hq.1.2)
  have h1 : ∀ t ∈ Icc a b, h (1, t) = pt (σ t) := fun t ht => by
    simp only [hh, ofReal_one, one_mul]; exact (hΛg t ht).2
  have hfin : ∃ s1 ∈ Ico (0 : ℝ) 1, ∀ q ∈ Q, s1 ≤ q.1 → h q ≠ pole := by
    set Bad := Q ∩ h ⁻¹' {pole} with hBad
    have hBc : IsCompact Bad := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hhc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_singleton) inter_subset_left
    rcases Bad.eq_empty_or_nonempty with he | hne
    · exact ⟨0, ⟨le_rfl, one_pos⟩, fun q hq _ e => (Set.eq_empty_iff_forall_notMem.1 he q) ⟨hq, e⟩⟩
    obtain ⟨m, hm, hmax⟩ := hBc.exists_isMaxOn hne continuous_fst.continuousOn
    have hm1 : m.1 < 1 := by
      refine lt_of_le_of_ne hm.1.1.2 fun e => ?_
      have : h (1, m.2) = pole := by rw [← e]; exact hm.2
      rw [h1 _ hm.1.2] at this
      exact OnePoint.coe_ne_infty _ this
    have hm0 := hm.1.1.1
    refine ⟨(m.1 + 1) / 2, ⟨by linarith, by linarith⟩, fun q hq hs e => ?_⟩
    have : q.1 ≤ m.1 := hmax ⟨hq, e⟩
    linarith
  obtain ⟨s1, hs1, hfin⟩ := hfin
  set Q1 := Icc s1 1 ×ˢ Icc a b with hQ1
  have hQ1Q : Q1 ⊆ Q := prod_mono (Icc_subset_Icc_left hs1.1) Subset.rfl
  have hvc : ContinuousOn (value ∘ h) Q1 := by
    intro q hq
    have hne : h q ≠ pole := hfin q (hQ1Q hq) hq.1.1
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hv : ContinuousAt value (h q) := by rw [← hw]; exact continuousAt_value w
    exact hv.comp_continuousWithinAt ((hhc q (hQ1Q hq)).mono hQ1Q)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hvc) ε hε
  set s := max s1 (1 - δ / 2) with hs
  have hs1' : s < 1 := max_lt hs1.2 (by linarith)
  have hs0 : 0 ≤ s := hs1.1.trans (le_max_left _ _)
  have hsQ : ∀ t ∈ Icc a b, (s, t) ∈ Q1 := fun t ht => ⟨⟨le_max_left _ _, hs1'.le⟩, ht⟩
  have h1Q : ∀ t ∈ Icc a b, ((1 : ℝ), t) ∈ Q1 := fun t ht => ⟨⟨hs1.2.le, le_rfl⟩, ht⟩
  have hclose : ∀ t ∈ Icc a b, dist (value (h (s, t))) (σ t) < ε := by
    intro t ht
    have hd : dist (s, t) ((1 : ℝ), t) < δ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ (by simpa using hδ)
      rw [Real.dist_eq, abs_lt]
      have := le_max_right s1 (1 - δ / 2)
      exact ⟨by linarith, by linarith⟩
    have := huc _ (hsQ t ht) _ (h1Q t ht) hd
    simpa only [Function.comp_apply, h1 t ht, value_pt] using this
  refine ⟨(fun t => value (h (s, t))) '' Icc a b, ?_, ?_, ?_, ?_⟩
  · exact isPreconnected_Icc.image _ (hvc.comp (by fun_prop) fun t ht => hsQ t ht)
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hA'
    have hin : (s : ℂ) * Λ t ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 ((hnorm _ ⟨hs0, hs1'.le⟩ _ ht).trans_lt hs1')
    have hne : h (s, t) ≠ pole := hfin _ (hQ1Q (hsQ t ht)) (le_max_left _ _)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
    refine hg.off _ hin ⟨value (h (s, t)), hA', ?_⟩
    change pt (value (h (s, t))) = h (s, t)
    rw [← hw]
    rfl
  · rintro _ ⟨t, ht, rfl⟩
    exact mem_thickening_iff.2 ⟨σ t, mem_image_of_mem σ ht, hclose t ht⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ht, by rw [dist_comm]; exact hclose t ht⟩

end IGBlueprint.PrintedIV.OneSidedTouch
