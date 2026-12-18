import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.N74_1Cross
import InteractingSLE.Foundations.Topology.ThetaCurve
import Mathlib.Analysis.Normed.Module.RCLike.Real

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)

/-- Equal circle coordinates in a closed single turn are equal
angles or are its two endpoints. -/
theorem cis_eq_of_single_turn {x y : ℝ} (hxy : x ≤ y) (hyx : y ≤ x+2*π)
    (he : cis x = cis y) : y = x ∨ y = x+2*π := by
  obtain ⟨k,hk⟩ := (N21_1.cis_eq_one_iff (y-x)).1 ((N21_1.cis_sub_eq_one_iff y x).2 he.symm)
  have hp := Real.pi_pos
  have hk0 : (0 : ℤ) ≤ k := by
    by_contra! hn
    have hn' : (k : ℝ) < 0 := by exact_mod_cast hn
    nlinarith [mul_neg_of_pos_of_neg hp hn']
  have hk1 : k ≤ 1 := by
    by_contra! hn
    have hn' : (1 : ℝ) < k := by exact_mod_cast hn
    nlinarith [mul_pos hp (sub_pos.2 hn')]
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl <;> push_cast at hk
  · left; linarith
  · right; linarith

/-- The complementary arc of the original circle is disjoint from
a simple prefix with strictly ordered contacts, except at its initial
and last-contact points. Their union is a Jordan curve. -/
theorem jordan_spine {γ : ℝ → ℂ} {u a : ℝ} (hua : u < a) (hau : a < u+2*π)
    (hγ : IsArcFrom γ (cis u) (cis a))
    (hcontacts : arc γ ∩ circle ⊆ cis '' Icc u a) :
    IsJordanCurve (arc γ ∪ cis '' Icc a (u+2*π)) := by
  let σ : ℝ → ℂ := fun t => cis (u+2*π+(a-(u+2*π))*t)
  have hσa (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : u+2*π+(a-(u+2*π))*t ∈ Icc a (u+2*π) := by
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hau.le) ht.1,
      mul_nonneg (sub_nonneg.2 hau.le) (sub_nonneg.2 ht.2)]
  have hcis : Continuous cis := by
    unfold cis
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hσ : IsArcFrom σ (cis u) (cis a) := by
    refine ⟨(hcis.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn,?_,?_,?_⟩
    · intro t ht v hv he
      let x := u+2*π+(a-(u+2*π))*t
      let y := u+2*π+(a-(u+2*π))*v
      have hx := hσa t ht
      have hy := hσa v hv
      change cis x = cis y at he
      have hxy : x = y := by
        rcases le_total x y with h | h
        · rcases cis_eq_of_single_turn h (show y ≤ x+2*π by linarith [hx.1,hy.2]) he with h' | h'
          · exact h'.symm
          · exfalso; linarith [hx.1,hy.2]
        · rcases cis_eq_of_single_turn h (show x ≤ y+2*π by linarith [hy.1,hx.2]) he.symm with h' | h'
          · exact h'
          · exfalso; linarith [hy.1,hx.2]
      change u+2*π+(a-(u+2*π))*t = u+2*π+(a-(u+2*π))*v at hxy
      have hprod : (a-(u+2*π))*(t-v) = 0 := by linear_combination hxy
      exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 hau.ne))
    · change cis (u+2*π+(a-(u+2*π))*0) = cis u
      rw [mul_zero,add_zero,N21_1.cis_add,show cis (2*π)=1 by simpa using N21_1.cis_int 1,mul_one]
    · change cis (u+2*π+(a-(u+2*π))*1) = cis a
      congr 1
      ring
  have hσimg : arc σ = cis '' Icc a (u+2*π) := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,hσa t ht,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      let t := (u+2*π-y)/(u+2*π-a)
      have hd : 0 < u+2*π-a := sub_pos.2 hau
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hy.2) hd.le,
        (div_le_one hd).2 (by linarith [hy.1])⟩
      refine ⟨t,ht,?_⟩
      change cis (u+2*π+(a-(u+2*π))*t) = cis y
      congr 1
      dsimp [t]
      field_simp [hd.ne']
      ring
  rw [←hσimg]
  apply isJordanCurve_arc_union hγ hσ
  intro z hz
  obtain ⟨y,hy,hyz⟩ := hσimg ▸ hz.2
  have hzc : z ∈ circle := by rw [←hyz]; exact mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I y)
  obtain ⟨x,hx,hxz⟩ := hcontacts ⟨hz.1,hzc⟩
  have hxy := hx.2.trans hy.1
  have hyx : y ≤ x+2*π := by linarith [hx.1,hy.2]
  rcases cis_eq_of_single_turn hxy hyx (hxz.trans hyz.symm) with h | h
  · have hx' : x = a := by linarith [hx.2,hy.1]
    rw [hx'] at hxz
    exact Or.inr hxz.symm
  · have hx' : x = u := by linarith [hx.1,hy.2]
    rw [hx'] at hxz
    exact Or.inl hxz.symm

/-- A Jordan curve in the closed disk has its bounded component
inside the open disk. -/
theorem jordanIn_subset_disk {J : Set ℂ} (hJ : IsJordanCurve J) (hJd : J ⊆ closure D) :
    jordanIn J ⊆ D := by
  have hclosed : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have hExt : IsPreconnected (closure D)ᶜ := by
    rw [hclosed]
    exact N74_1Cross.isPreconnected_compl_closedBall 0 zero_le_one
  have hunb : ¬ IsBounded (closure D)ᶜ := by
    intro h
    obtain ⟨R,hR⟩ := h.exists_norm_le
    let x : ℝ := max R 1+1
    have hx : (1 : ℝ) < x := by dsimp [x]; linarith [le_max_right R 1]
    have hxd : (x : ℂ) ∈ (closure D)ᶜ := by
      rw [hclosed,mem_compl_iff,mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hx] : 0 < x)]
      exact not_le.2 hx
    have hh := hR _ hxd
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hx] : 0 < x)] at hh
    dsimp [x] at hh
    linarith [le_max_left R 1]
  have ho : (closure D)ᶜ ⊆ jordanOut J := subset_jordanOut_of_not_isBounded hExt
    (compl_subset_compl.2 hJd) hunb
  have hsub : jordanIn J ⊆ closure D := fun z hz => by
    by_contra h
    exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hz (ho h)
  have hi := interior_maximal hsub (InteractingSLE.WangWu.isOpen_jordanIn hJ)
  rwa [hclosed,interior_closedBall _ one_ne_zero] at hi

/-- The Jordan spine containing an untouched circle arc encloses the
surviving component of the disk when that arc is joined to the center
through an open convex neighborhood missing the new trace. -/
theorem jordan_survivor {K B : Set ℂ} (hK : K ⊆ closure D) (hB : B ⊆ circle)
    (hJ : IsJordanCurve (K ∪ B)) {Q : Set ℂ} (hQo : IsOpen Q) (hQc : Convex ℝ Q)
    (hQ0 : (0 : ℂ) ∈ Q) (hQK : Disjoint Q K) (hQB : (Q ∩ B).Nonempty) :
    connectedComponentIn (D \ K) 0 = jordanIn (K ∪ B) := by
  let J := K ∪ B
  have hJd : J ⊆ closure D := union_subset hK (fun z hz => by
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,mem_sphere_zero_iff_norm.1 (hB hz)])
  have hD := jordanIn_subset_disk hJ hJd
  have hJcomp : jordanIn J ⊆ D \ K := fun z hz => ⟨hD hz,fun h => hz.1 (Or.inl h)⟩
  have hQsub : Q ∩ D ⊆ Jᶜ := fun z hz h => by
    rcases h with h | h
    · exact Set.disjoint_left.1 hQK hz.1 h
    · have hnorm := mem_sphere_zero_iff_norm.1 (hB h)
      have hlt := mem_ball_zero_iff.1 hz.2
      linarith
  have hQp : IsPreconnected (Q ∩ D) := (hQc.inter (convex_ball 0 1)).isPreconnected
  obtain ⟨p,hpQ,hpB⟩ := hQB
  have hpcl : p ∈ closure (jordanIn J) := InteractingSLE.WangWu.mem_closure_jordanIn hJ (Or.inr hpB)
  obtain ⟨z,hzQ,hzI⟩ := mem_closure_iff.1 hpcl Q hQo hpQ
  have hQI : Q ∩ D ⊆ jordanIn J := InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ hQp
    (Set.subset_compl_iff_disjoint_right.1 hQsub) ⟨z,⟨hzQ,hD hzI⟩,hzI⟩
  have h0I : (0 : ℂ) ∈ jordanIn J := hQI ⟨hQ0,mem_ball_self one_pos⟩
  refine le_antisymm ?_ ((InteractingSLE.WangWu.isPreconnected_jordanIn hJ).subset_connectedComponentIn h0I hJcomp)
  rw [←connectedComponentIn_eq_jordanIn hJ h0I]
  exact connectedComponentIn_mono 0 (fun z hz h => by
    rcases h with h | h
    · exact hz.2 h
    · have hnorm := mem_sphere_zero_iff_norm.1 (hB h)
      have hlt := mem_ball_zero_iff.1 hz.1
      linarith)

end IGBlueprint.Lib.N23_1
