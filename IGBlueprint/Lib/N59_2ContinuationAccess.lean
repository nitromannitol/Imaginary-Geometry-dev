import InteractingSLE.Foundations.Loewner.HullBasic
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- A compact connected continuation in the closed half-plane can be pushed
slightly upwards, preserving clearance from the old trace. Its initial
interior point therefore lies in the unbounded component whenever the
continuation reaches beyond a ball containing the old trace. -/
theorem continuation_reaches_exterior {A C : Set ℂ} (hA : IsClosed A)
    (hC : IsCompact C) (hCc : IsPreconnected C) (hdis : Disjoint C A)
    (hCH : C⊆Hbar) {R : ℝ} (hR : 0<R) (hAR : A⊆ball 0 R)
    {p q : ℂ} (hp : p∈C) (hpH : p∈H) (hq : q∈C) (hqR : R<‖q‖) :
    p∈H\fillH A := by
  obtain ⟨r,hr,hrd⟩ := Metric.exists_pos_forall_lt_edist hC hA hdis
  let d : ℝ := min (r:ℝ) (‖q‖-R)/2
  have hd : 0<d := div_pos (lt_min (by exact_mod_cast hr) (sub_pos.2 hqR)) (by norm_num)
  have hdr : d<(r:ℝ) := by
    have hh : 0<(r:ℝ) := by exact_mod_cast hr
    dsimp [d]
    linarith [min_le_left (r:ℝ) (‖q‖-R)]
  have hdR : d<‖q‖-R := by
    dsimp [d]
    linarith [min_le_right (r:ℝ) (‖q‖-R)]
  have hclear (x : ℂ) (hx : x∈C) (y : ℂ) (hy : ‖y-x‖≤d) : y∉A := by
    intro hyA
    have h := hrd x hx y hyA
    rw [edist_dist,dist_comm,dist_eq_norm] at h
    have he : ENNReal.ofReal (‖y-x‖)≤(r:ℝ≥0∞) :=
      by simpa using ENNReal.ofReal_le_ofReal (hy.trans hdr.le)
    exact (not_lt_of_ge he) h
  let T := (fun x : ℂ => x+(d:ℂ)*I) '' C
  let J := (fun t : ℝ => p+(t:ℂ)*I) '' Icc 0 d
  have hT : IsPreconnected T := hCc.image _ (continuous_id.add continuous_const).continuousOn
  have hJ : IsPreconnected J := isPreconnected_Icc.image _ (by fun_prop)
  have hTJ : (T∩J).Nonempty := ⟨p+(d:ℂ)*I,⟨p,hp,rfl⟩,⟨d,⟨hd.le,le_rfl⟩,rfl⟩⟩
  have hsub : T∪J⊆H\A := by
    rintro y (⟨x,hx,rfl⟩|⟨t,ht,rfl⟩)
    · refine ⟨?_,hclear x hx _ ?_⟩
      · change 0<(x+(d:ℂ)*I).im
        simp only [add_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
        exact add_pos_of_nonneg_of_pos (hCH hx) hd
      · rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    · refine ⟨?_,hclear p hp _ ?_⟩
      · change 0<(p+(t:ℂ)*I).im
        simp only [add_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
        exact add_pos_of_pos_of_nonneg hpH ht.1
      · rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact ht.2
  have hpJ : p∈J := ⟨0,⟨le_rfl,hd.le⟩,by simp⟩
  have hqT : q+(d:ℂ)*I∈T := ⟨q,hq,rfl⟩
  have hqfar : R<‖q+(d:ℂ)*I‖ := by
    have hh := norm_sub_norm_le q (q+(d:ℂ)*I)
    rw [show q-(q+(d:ℂ)*I)= -((d:ℂ)*I) by ring,norm_neg,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at hh
    linarith
  have hcomp := (IsPreconnected.union' hTJ hT hJ).subset_connectedComponentIn (Or.inr hpJ) hsub (Or.inl hqT)
  have hqcomp : ¬ Bornology.IsBounded (connectedComponentIn (H\A) (q+(d:ℂ)*I)) :=
    by
      have hqmem := mem_connectedComponentIn_of_le_norm hR hAR
        (hsub (Or.inl hqT)).1 hqfar.le
      change ¬ Bornology.IsBounded (connectedComponentIn (QuantumZipper.H\A) (q+(d:ℂ)*I))
      rw [←connectedComponentIn_eq hqmem]
      exact not_isBounded_connectedComponentIn_of_lt hR hAR
  have hpcomp : ¬ Bornology.IsBounded (connectedComponentIn (H\A) p) := by
    rw [connectedComponentIn_eq hcomp]
    exact hqcomp
  refine ⟨hpH,?_⟩
  intro h
  rw [fillH,hA.closure_eq] at h
  exact h.2.elim (fun h => (disjoint_left.1 hdis hp h)) hpcomp

end IGBlueprint.Lib.N59_2
