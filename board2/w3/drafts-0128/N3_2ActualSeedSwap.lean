import IGBlueprint.Lib.N3_2OneSeedTwoView
import IGBlueprint.Lib.N3_2SecondSeedAccess
import IGBlueprint.Lib.N3_2ZhanCornerGeometry

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper QuantumZipper.RS

/-- Translation preserves the genuine integrated seed relation, including
the singular but integrable drift at the initial time. -/
theorem seed_coordinate_sub_const {W V : ℝ→ℝ} {T c : ℝ}
    (h : IsSeedCoordinate W V T) :
    IsSeedCoordinate (fun t=>W t-c) (fun t=>V t-c) T := by
  have he : (fun r : ℝ=>2/((V r-c)-(W r-c))) = fun r=>2/(V r-W r) := by
    funext r
    congr 1
    ring
  refine ⟨h.cont.sub continuousOn_const,by rw [h.zero],fun t ht=>?_,?_,?_⟩
  · intro heq
    exact h.ne t ht (by linarith)
  · simpa only [he] using h.integrable
  · intro t ht
    rw [he]
    linarith [h.eq t ht]

namespace OneSeedViewSetup

variable {H₁ H₂ : Set ℂ} {δ p q d Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ}
    (h : OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)

/-- Both original seed intervals are uniformly protected from the
other hull in their own coordinates, on the complete closed rectangle. -/
theorem uniform_both_seed_interval_bounds (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q d) :
    ∃ r₁ r₂ L₁ L₂ : ℝ, 0<r₁ ∧ 0<r₂ ∧ 0≤L₁ ∧ 0≤L₂ ∧
      ∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ},
      OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T →
      IsSeedCoordinate W₁ V₁ S → IsSeedCoordinate W₂ V₂ T →
      (∀ x∈Icc (0:ℝ) S,∀ y∈Icc (0:ℝ) T,∀ v∈uIcc (W₁ x) (V₁ x),
        Disjoint (ball (v:ℂ) r₁) ((fun z=>fwdMap W₁ x z+W₁ x) '' fwdHull W₂ y) ∧
        deriv (fun w : ℝ=>(ownExt W₁
          (sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y)
          (sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y)
          (frzChart W₂ y) x w).re) v∈Icc (Real.exp (-L₁)) (Real.exp L₁)) ∧
      (∀ x∈Icc (0:ℝ) S,∀ y∈Icc (0:ℝ) T,∀ v∈uIcc (W₂ y-W₂ 0) (V₂ y-W₂ 0),
        Disjoint (ball (v:ℂ) r₂)
        ((fun z=>fwdMap (fun u=>W₂ u-W₂ 0) y z+((W₂ y-W₂ 0:ℝ):ℂ)) ''
          fwdHull (fun u=>W₁ u-W₂ 0) x) ∧
        deriv (fun w : ℝ=>(ownExt (fun u=>W₂ u-W₂ 0)
          (tSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x)
          (tSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x)
          (frzChart (fun u=>W₁ u-W₂ 0) x) y w).re) v∈Icc (Real.exp (-L₂)) (Real.exp L₂)) := by
  obtain ⟨r₁,L₁,hr₁,hL₁,h₁⟩ := exists_one_seed_interval_own_bounds_right
    hp.hull₁ hp.hull₂ hp.sep_pos hp.sep hp.rad_pos hp.prot Tm
  let c := p
  let G := transl (-c) H₂
  let F := transl (-c) H₁
  have hsep : ∀ a∈F,∀ z∈G,2*δ≤‖a-z‖ :=
    sep_transl (fun a ha z hz=>by rw [norm_sub_rev];exact hp.sep z hz a ha) (-c)
  have hqH : Disjoint (ball ((q-c:ℝ):ℂ) (2*d)) (G∪F) := by
    have he := disjoint_ball_transl hp.prot (-c)
    simpa [G,F,transl,Set.image_union,Set.union_comm,sub_eq_add_neg] using he
  obtain ⟨r₂,L₂,hr₂,hL₂,h₂⟩ := exists_one_seed_interval_own_bounds_left
    (isHPHull_transl hp.hull₂ (-c)) (isHPHull_transl hp.hull₁ (-c))
    hp.sep_pos hsep hp.rad_pos hqH Tm
  refine ⟨r₁,r₂,L₁,L₂,hr₁,hr₂,hL₁,hL₂,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂
  have hc := h.zero₂
  subst p
  have hstart₁ := start_mem_closure_fwdHull h.cont₁ h.pos₁
  have hstart₁ : ((W₁ 0:ℝ):ℂ)∈closure H₁ := closure_mono h.K₁ hstart₁
  have hstart₂ : ((W₂ 0:ℝ):ℂ)∈closure H₂ := h.pp.src
  refine ⟨?_,?_⟩
  · intro x hx y hy v hv
    rcases hy.1.eq_or_lt with he|hp
    · have h₀ := (h.sOwn hy).1
      rw [←he,fwdHull_zero_eq_empty h.cont₂,frzChart_zero_eq_id W₂] at h₀
      have hid := h₀.ownExt_eq_of_empty hx
      rw [←he,fwdHull_zero_eq_empty h.cont₂,Set.image_empty,frzChart_zero_eq_id W₂,hid]
      simp only [id_eq,ofReal_re,deriv_id']
      exact ⟨disjoint_empty _,(Real.exp_le_one_iff.2 (neg_nonpos.2 hL₁)),Real.one_le_exp hL₁⟩
    obtain ⟨hown,-⟩ := h.sOwn hy
    exact (h₁ W₁ W₂ V₁ S y _ _ hown h.cont₂ hp hstart₁ hstart₂
      (by rw [h.zero₁];exact h.pp.prot_pos) h.pp.prot_lt
      (hy.2.trans h.le₂) h.K₁ (((fwdHull_mono).1 hy.2).trans h.K₂)
      hV₁ x hx v hv)
  · intro x hx y hy v hv
    rcases hx.1.eq_or_lt with he|hp
    · have h₀ := (h.tOwn hx).1
      rw [←he,fwdHull_zero_eq_empty (h.cont₁.sub continuous_const),
        frzChart_zero_eq_id (fun u=>W₁ u-W₂ 0)] at h₀
      have hid := h₀.ownExt_eq_of_empty hy
      rw [←he,fwdHull_zero_eq_empty (h.cont₁.sub continuous_const),Set.image_empty,
        frzChart_zero_eq_id (fun u=>W₁ u-W₂ 0),hid]
      simp only [id_eq,ofReal_re,deriv_id']
      exact ⟨disjoint_empty _,(Real.exp_le_one_iff.2 (neg_nonpos.2 hL₂)),Real.one_le_exp hL₂⟩
    obtain ⟨hown,-⟩ := h.tOwn hx
    have hs₁ : (((W₁ 0-c:ℝ):ℂ))∈closure F := by
      simpa [F,sub_eq_add_neg] using mem_closure_transl hstart₁ (-c)
    have hs₂ : (((W₂ 0-c:ℝ):ℂ))∈closure G := by
      simpa [G,sub_eq_add_neg] using mem_closure_transl hstart₂ (-c)
    exact (h₂ _ _ _ T x _ _ hown (h.cont₁.sub continuous_const) hp hs₂ hs₁
      (by have := h.pp.prot_pos;rw [h.zero₁];linarith)
      (by have := h.pp.prot_lt;linarith)
      (hx.2.trans h.le₁) (fwdHull_sub_const_subset h.K₂)
      (fwdHull_sub_const_subset (((fwdHull_mono).1 hx.2).trans h.K₁))
      (seed_coordinate_sub_const (c:=c) hV₂) y hy v hv)



/-- The same uniform intervals instantiated at the actual rectangle. -/
theorem both_seed_interval_bounds :
    ∃ r₁ r₂ L₁ L₂ : ℝ, 0<r₁ ∧ 0<r₂ ∧ 0≤L₁ ∧ 0≤L₂ ∧
      (∀ x∈Icc (0:ℝ) S,∀ y∈Icc (0:ℝ) T,∀ v∈uIcc (W₁ x) (V₁ x),
        Disjoint (ball (v:ℂ) r₁) ((fun z=>fwdMap W₁ x z+W₁ x) '' fwdHull W₂ y) ∧
        deriv (fun w : ℝ=>(ownExt W₁
          (sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y)
          (sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y)
          (frzChart W₂ y) x w).re) v∈Icc (Real.exp (-L₁)) (Real.exp L₁)) ∧
      (∀ x∈Icc (0:ℝ) S,∀ y∈Icc (0:ℝ) T,∀ v∈uIcc (W₂ y-W₂ 0) (V₂ y-W₂ 0),
        Disjoint (ball (v:ℂ) r₂)
        ((fun z=>fwdMap (fun u=>W₂ u-W₂ 0) y z+((W₂ y-W₂ 0:ℝ):ℂ)) ''
          fwdHull (fun u=>W₁ u-W₂ 0) x) ∧
        deriv (fun w : ℝ=>(ownExt (fun u=>W₂ u-W₂ 0)
          (tSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x)
          (tSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x)
          (frzChart (fun u=>W₁ u-W₂ 0) x) y w).re) v∈Icc (Real.exp (-L₂)) (Real.exp L₂)) := by
  obtain ⟨r₁,r₂,L₁,L₂,hr₁,hr₂,hL₁,hL₂,hb⟩ :=
    uniform_both_seed_interval_bounds (Tm:=Tm) h.pp
  exact ⟨r₁,r₂,L₁,L₂,hr₁,hr₂,hL₁,hL₂,hb h hV₁ hV₂⟩

/-- Uniform disc clearance in both views, including the entrance axes. -/
theorem both_seed_clearances :
    ∃ r₁ r₂ : ℝ, 0<r₁ ∧ 0<r₂ ∧
      (∀ x∈Icc (0:ℝ) S,∀ y∈Icc (0:ℝ) T,∀ v∈uIcc (W₁ x) (V₁ x),
        Disjoint (ball (v:ℂ) r₁) ((fun z=>fwdMap W₁ x z+W₁ x) '' fwdHull W₂ y)) ∧
      (∀ x∈Icc (0:ℝ) S,∀ y∈Icc (0:ℝ) T,∀ v∈uIcc (W₂ y-W₂ 0) (V₂ y-W₂ 0),
        Disjoint (ball (v:ℂ) r₂)
        ((fun z=>fwdMap (fun u=>W₂ u-W₂ 0) y z+((W₂ y-W₂ 0:ℝ):ℂ)) ''
          fwdHull (fun u=>W₁ u-W₂ 0) x)) := by
  obtain ⟨r₁,r₂,L₁,L₂,hr₁,hr₂,-,-,h₁,h₂⟩ := h.both_seed_interval_bounds hV₁ hV₂
  exact ⟨r₁,r₂,hr₁,hr₂,fun x hx y hy v hv=>(h₁ x hx y hy v hv).1,
    fun x hx y hy v hv=>(h₂ x hx y hy v hv).1⟩

/-- The corner identity for the actual two one-force paths. Both remote
seed accesses follow from the uniform geometric intervals above. -/
theorem actual_seed_corner_swap {x y : ℝ} (hx : x∈Icc (0:ℝ) S) (hy : y∈Icc (0:ℝ) T) :
    intermediateCornerAt (fun u=>W₂ u-W₂ 0)
      (tSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x)
      (tSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x)
      (fun u=>V₂ u-W₂ 0) (frzChart (fun u=>W₁ u-W₂ 0) x)
      (V₁ x-W₂ 0) (W₁ x-W₂ 0) y =
    (intermediateCornerAt W₁
      (sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y)
      (sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y) V₁ (frzChart W₂ y)
      (V₂ y) (W₂ y) x).swap (W₂ 0) := by
  obtain ⟨r₁,r₂,hr₁,hr₂,hclear₁,hclear₂⟩ := h.both_seed_clearances hV₁ hV₂
  obtain ⟨hs,v₁,hv₁⟩ := h.sOwn hy
  obtain ⟨ht,v₂,hv₂⟩ := h.tOwn hx
  obtain ⟨u₁,hu₁,hread₁⟩ := OwnData.seed_access_value_deriv_translated
    (fun t ht=>(h.sOwn ht).1) hx ht hr₁
    (fun t ht=>hclear₁ x hx t ht (V₁ x) right_mem_uIcc)
  obtain ⟨u₂,hu₂,hread₂⟩ := second_seed_access_value_deriv hs
    (fun s hs=>(h.tOwn hs).1) hy hr₂
    (fun s hs=>hclear₂ s hs y hy (V₂ y-W₂ 0) right_mem_uIcc)
  exact intermediate_actual_corner_swap (h.twoViewRect.mono hx hy) hs hx ht hy hv₁ hv₂
    (hread₁ y hy).1 (hread₁ y hy).2 (hread₂ x hx).1 (hread₂ x hx).2

end OneSeedViewSetup
end IGBlueprint.Lib.N3_2
