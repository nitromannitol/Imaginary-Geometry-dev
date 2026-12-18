import IGBlueprint.Lib.N23_1DiskNoncut
import IGBlueprint.Lib.N23_1LiftRecords
import InteractingSLE.Spec.Sec7.Lemma77Lens

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)

/-- A circle contact of a generated radial trace lies on the real
boundary of the normalized cover. -/
theorem cover_real_of_radial_circle {W : Angle} {t : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W t) (ht : radialTip W t ∈ circle) : (radialCoverTip W t).im = 0 := by
  have h := congrArg norm (radialCoverTip_exp hW hg)
  rw [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
    mem_sphere_zero_iff_norm.1 ht,←Real.exp_zero] at h
  have hh := Real.exp_strictMono.injective h
  linarith

/-- A Jordan prefix with an untouched opposite circle point has
its bounded component as the actual small-cap radial survivor. -/
theorem radial_jordan_contact_frontier {W : Angle} {τ : ℝ≥0} {u : ℝ} {B : Set ℂ}
    (hW : Continuous W) (hg : ∀ t ≤ τ, diskGenerated W t)
    (hB : B ⊆ circle) (hJ : IsJordanCurve (radialTip W '' Icc 0 τ ∪ B))
    (hopp : -cis u ∈ B) (hcap : ∀ t ≤ τ, dist (radialTip W t) (cis u) < 1/2) :
    IsJordanCurve (frontier (radialDomain W τ)) ∧ frontier (radialDomain W τ) = radialTip W '' Icc 0 τ ∪ B := by
  let K := radialTip W '' Icc 0 τ
  have hK : K ⊆ closure D := by
    rintro _ ⟨t,ht,rfl⟩
    exact RadSew.tip_mem_closure hW (hg t ht.2)
  let c := cis u
  let Q := ball (-c/2) (3/4)
  have hcn : ‖c‖ = 1 := norm_cis _
  have hdist (z : ℂ) : dist z (-c/2) = ‖z+c/2‖ := by rw [dist_eq_norm]; congr 1; ring
  have h0Q : (0 : ℂ) ∈ Q := by
    change dist (0 : ℂ) (-c/2) < 3/4
    rw [hdist,zero_add,norm_div,hcn]
    norm_num
  have hQK : Disjoint Q K := by
    refine Set.disjoint_left.2 ?_
    rintro z hz ⟨t,ht,rfl⟩
    have hc0 := hcap t ht.2
    have hq : dist (radialTip W t) (-c/2) < 3/4 := hz
    have hsep : dist c (-c/2) = 3/2 := by
      rw [hdist,show c+c/2 = (3/2 : ℂ)*c by ring,norm_mul,hcn,mul_one]
      norm_num
    have htri := dist_triangle c (radialTip W t) (-c/2)
    rw [hsep,dist_comm c] at htri
    change dist (radialTip W t) c < _ at hc0
    linarith
  have hQB : (Q ∩ B).Nonempty := by
    refine ⟨-c,?_,hopp⟩
    change dist (-c) (-c/2) < 3/4
    rw [hdist,show -c+c/2 = -(c/2) by ring,norm_neg,norm_div,hcn]
    norm_num
  have hsurv := jordan_survivor hK hB hJ (isOpen_ball : IsOpen Q) (convex_ball _ _) h0Q hQK hQB
  have hdom : radialDomain W τ = connectedComponentIn (D \ K) 0 := (hg τ le_rfl).2.2.2.2.2
  rw [hsurv] at hdom
  have hfr : frontier (radialDomain W τ) = K ∪ B := by
    rw [hdom,InteractingSLE.WangWu.frontier_jordanIn hJ]
  exact ⟨by rwa [hfr],hfr⟩

/-- At a positive rightward contact, the actual small-cap prefix
and the untouched long arc of the original circle form precisely
the Jordan frontier of the radial survivor. -/
theorem radial_right_contact_frontier {W : Angle} {τ : ℝ≥0} {u a : ℝ}
    (hW : Continuous W) (hτ : 0 < τ) (hg : ∀ t ≤ τ, diskGenerated W t)
    (hc : ContinuousOn (radialTip W) (Icc 0 τ)) (hi : InjOn (radialTip W) (Icc 0 τ))
    (h0 : radialTip W 0 = cis u) (ha : radialTip W τ = cis a)
    (hua : u < a) (hau : a < u+π)
    (horder : ∀ t ≤ τ, radialTip W t ∈ circle → radialTip W t ∈ cis '' Icc u a)
    (hcap : ∀ t ≤ τ, dist (radialTip W t) (cis u) < 1/2) :
    IsJordanCurve (frontier (radialDomain W τ)) ∧
    frontier (radialDomain W τ) = radialTip W '' Icc 0 τ ∪ cis '' Icc a (u+2*π) := by
  let γ := InteractingSLE.Sec7.segArc (radialTip W) 0 τ
  have hγ := InteractingSLE.Sec7.isArcFrom_segArc hτ hc hi
  rw [h0,ha] at hγ
  have himg : arc γ = radialTip W '' Icc 0 τ := InteractingSLE.Sec7.arc_segArc hτ.le
  let K := radialTip W '' Icc 0 τ
  let B := cis '' Icc a (u+2*π)
  have hJ : IsJordanCurve (K ∪ B) := by
    have hj := jordan_spine hua (by linarith [Real.pi_pos] : a < u+2*π) hγ
      (fun z hz => by obtain ⟨t,ht,rfl⟩ := (himg ▸ hz.1); exact horder t ht.2 hz.2)
    rwa [himg] at hj
  have hB : B ⊆ circle := by rintro _ ⟨v,hv,rfl⟩; exact mem_sphere_zero_iff_norm.2 (norm_cis v)
  have hOpp : -cis u ∈ B := by
    refine ⟨u+π,⟨hau.le,by linarith [Real.pi_pos]⟩,?_⟩
    rw [N21_1.cis_add,show cis π = -1 from Complex.exp_pi_mul_I,mul_neg,mul_one]
  exact radial_jordan_contact_frontier hW hg hB hJ hOpp hcap

/-- The leftward contact has the same Jordan survivor description,
with the complementary circle arc chosen in the positive direction. -/
theorem radial_left_contact_frontier {W : Angle} {τ : ℝ≥0} {u a : ℝ}
    (hW : Continuous W) (hτ : 0 < τ) (hg : ∀ t ≤ τ, diskGenerated W t)
    (hc : ContinuousOn (radialTip W) (Icc 0 τ)) (hi : InjOn (radialTip W) (Icc 0 τ))
    (h0 : radialTip W 0 = cis u) (ha : radialTip W τ = cis a)
    (hau : a < u) (hua : u < a+π)
    (horder : ∀ t ≤ τ, radialTip W t ∈ circle → radialTip W t ∈ cis '' Icc a u)
    (hcap : ∀ t ≤ τ, dist (radialTip W t) (cis u) < 1/2) :
    IsJordanCurve (frontier (radialDomain W τ)) ∧
    frontier (radialDomain W τ) = radialTip W '' Icc 0 τ ∪ cis '' Icc u (a+2*π) := by
  let δ := InteractingSLE.Sec7.segArc (radialTip W) 0 τ
  have hδ := InteractingSLE.Sec7.isArcFrom_segArc hτ hc hi
  rw [h0,ha] at hδ
  let γ : ℝ → ℂ := fun t => δ (1-t)
  have hm : MapsTo (fun t : ℝ => 1-t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hγ : IsArcFrom γ (cis a) (cis u) := by
    refine ⟨hδ.1.comp (continuous_const.sub continuous_id).continuousOn hm,?_,?_,?_⟩
    · intro t ht v hv he
      have h := hδ.2.1 (hm ht) (hm hv) he
      linarith
    · simpa [γ] using hδ.2.2.2
    · simpa [γ] using hδ.2.2.1
  have hrev : arc γ = arc δ := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨1-t,hm ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨1-t,hm ht,by dsimp [γ]; congr 1; ring⟩
  have himg : arc γ = radialTip W '' Icc 0 τ := hrev.trans (InteractingSLE.Sec7.arc_segArc hτ.le)
  let K := radialTip W '' Icc 0 τ
  let B := cis '' Icc u (a+2*π)
  have hJ : IsJordanCurve (K ∪ B) := by
    have hj := jordan_spine hau (by linarith [Real.pi_pos] : u < a+2*π) hγ
      (fun z hz => by obtain ⟨t,ht,rfl⟩ := (himg ▸ hz.1); exact horder t ht.2 hz.2)
    rwa [himg] at hj
  have hB : B ⊆ circle := by rintro _ ⟨v,hv,rfl⟩; exact mem_sphere_zero_iff_norm.2 (norm_cis v)
  have hOpp : -cis u ∈ B := by
    refine ⟨u+π,⟨by linarith [Real.pi_pos],by linarith⟩,?_⟩
    rw [N21_1.cis_add,show cis π = -1 from Complex.exp_pi_mul_I,mul_neg,mul_one]
  exact radial_jordan_contact_frontier hW hg hB hJ hOpp hcap

/-- A rightward last-contact survivor therefore has an injective
closed-circle inverse chart. -/
theorem radial_right_contact_injOn {W : Angle} {τ : ℝ≥0} {u a : ℝ}
    (hW : Continuous W) (hτ : 0 < τ) (hg : ∀ t ≤ τ, diskGenerated W t)
    (hc : ContinuousOn (radialTip W) (Icc 0 τ)) (hi : InjOn (radialTip W) (Icc 0 τ))
    (h0 : radialTip W 0 = cis u) (ha : radialTip W τ = cis a) (hua : u < a) (hau : a < u+π)
    (horder : ∀ t ≤ τ, radialTip W t ∈ circle → radialTip W t ∈ cis '' Icc u a)
    (hcap : ∀ t ≤ τ, dist (radialTip W t) (cis u) < 1/2) : InjOn (radialInv W τ) circle :=
  radialInv_injOn_circle_of_jordan hW (hg τ le_rfl)
    (radial_right_contact_frontier hW hτ hg hc hi h0 ha hua hau horder hcap).1

end IGBlueprint.Lib.N23_1
