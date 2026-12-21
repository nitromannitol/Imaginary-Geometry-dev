import InteractingSLE.Foundations.Loewner.ConformalImageReflect

/-! A common spatial Lipschitz bound extends time continuity from a
dense set to the closed upper collar. Reflection gives joint
continuity on the complete open disk through the real wall. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem continuousOn_family_of_dense {J : Set ℝ} {D O : Set ℂ} (hDO : D ⊆ O)
    (hD : O ⊆ closure D) {f : ℝ → ℂ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ t ∈ J, ∀ z ∈ O, ∀ w ∈ O, dist (f t z) (f t w) ≤ L * dist z w)
    (hc : ∀ z ∈ D, ContinuousOn (fun t => f t z) J) :
    ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ O) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  let δ := ε / (4 * (L+1))
  have hδ : 0 < δ := by positivity
  obtain ⟨w,hw,hwz⟩ := Metric.mem_closure_iff.1 (hD hz) δ hδ
  obtain ⟨η,hη,hcont⟩ := Metric.continuousWithinAt_iff.1 (hc w hw t ht) (ε/4) (by positivity)
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  rintro ⟨s,y⟩ ⟨hs,hy⟩ hdist
  rw [Prod.dist_eq,max_lt_iff,lt_min_iff,lt_min_iff] at hdist
  have hdy : dist y z < δ := hdist.2.1
  have hds : dist s t < η := hdist.1.2
  change dist z w < δ at hwz
  have hyw : dist y w < 2*δ := by
    linarith [dist_triangle y z w]
  have hwz' : dist w z < δ := by rwa [dist_comm]
  have h₁ := hl s hs y hy w (hDO hw)
  have h₂ := hcont hs hds
  have h₃ := hl t ht w (hDO hw) z hz
  have htri : dist (f s y) (f t z) ≤ dist (f s y) (f s w) + (dist (f s w) (f t w) + dist (f t w) (f t z)) := by
    linarith [dist_triangle (f s y) (f s w) (f t z),dist_triangle (f s w) (f t w) (f t z)]
  have hA : L*δ ≤ ε/4 := by
    have he : δ * (4*(L+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [hδ.le]
  calc dist (f s y) (f t z) ≤ dist (f s y) (f s w) + (dist (f s w) (f t w) + dist (f t w) (f t z)) := htri
    _ < ε := by
      have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hyw.le hL)
      have h₃' := h₃.trans (mul_le_mul_of_nonneg_left hwz'.le hL)
      linarith

theorem reflected_joint_continuity {J : Set ℝ} {x r : ℝ} {f : ℝ → ℂ → ℂ} {L : ℝ}
    (hL : 0 ≤ L)
    (hupper : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ (ball (x : ℂ) r ∩ H)))
    (hl : ∀ t ∈ J, ∀ z ∈ ball (x : ℂ) r ∩ Hbar, ∀ w ∈ ball (x : ℂ) r ∩ Hbar,
      ‖f t z - f t w‖ ≤ L * ‖z-w‖)
    (href : ∀ t ∈ J, ∀ z ∈ ball (x : ℂ) r, f t (conj z) = conj (f t z)) :
    ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ ball (x : ℂ) r) := by
  let O := ball (x : ℂ) r
  let U := O ∩ Hbar
  let D := O ∩ H
  have hDO : D ⊆ U := fun z hz => ⟨hz.1,(show 0 < z.im from hz.2).le⟩
  have hD : U ⊆ closure D := subset_closure_ball_inter_H _ _
  have htime : ∀ z ∈ D, ContinuousOn (fun t => f t z) J := fun z hz =>
    hupper.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht,hz⟩
  have hu : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ U) :=
    continuousOn_family_of_dense hDO hD hL (by
      intro t ht z hz w hw
      rw [dist_eq_norm,dist_eq_norm]
      exact hl _ ht _ hz _ hw) htime
  let B := O ∩ {z : ℂ | z.im ≤ 0}
  have hconj : MapsTo (fun p : ℝ × ℂ => (p.1,conj p.2)) (J ×ˢ B) (J ×ˢ U) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    refine ⟨ht,?_,?_⟩
    · have he : conj (x : ℂ) = (x : ℂ) := conj_ofReal x
      change dist (conj z) (x : ℂ) < r
      rw [← he,dist_conj_conj]
      exact hz.1
    · change 0 ≤ (conj z).im
      rw [conj_im]
      exact neg_nonneg.2 hz.2
  have hb : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ B) := by
    have h := (continuous_conj.comp_continuousOn (hu.comp
      (continuous_fst.prodMk (continuous_conj.comp continuous_snd)).continuousOn hconj))
    refine h.congr ?_
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change f t z = conj (f t (conj z))
    rw [href t ht z hz.1,conj_conj]
  let P := ↥(J ×ˢ O)
  let Pu : Set P := {p | 0 ≤ p.1.2.im}
  let Pb : Set P := {p | p.1.2.im ≤ 0}
  have hPu : IsClosed Pu := isClosed_le continuous_const (continuous_im.comp (continuous_snd.comp continuous_subtype_val))
  have hPb : IsClosed Pb := isClosed_le (continuous_im.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hpu : ContinuousOn (fun p : P => f p.1.1 p.1.2) Pu := hu.comp continuous_subtype_val.continuousOn
    fun p hp => ⟨p.2.1,p.2.2,hp⟩
  have hpb : ContinuousOn (fun p : P => f p.1.1 p.1.2) Pb := hb.comp continuous_subtype_val.continuousOn
    fun p hp => ⟨p.2.1,p.2.2,hp⟩
  have hall : Pu ∪ Pb = univ := by
    apply eq_univ_of_forall
    intro p
    exact le_total 0 p.1.2.im
  apply continuousOn_iff_continuous_domRestrict.2
  exact continuousOn_univ.1 (hall ▸ hpu.union_of_isClosed hpb hPu hPb)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continuousOn_family_of_dense
#print axioms IGBlueprint.Lib.N4_1.reflected_joint_continuity
