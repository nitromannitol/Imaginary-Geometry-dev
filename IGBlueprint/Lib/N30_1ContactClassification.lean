import IGBlueprint.Lib.N30_1FiniteArcInduction

/-! At a regular old prime end, a one-sided contact either lies
locally in a common recorded interval or the off-bank visits are
locally dense. Together with finite physical exceptional values
these local side tests give the precise visit-time inputs of the
finite-arc induction. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open scoped Classical

namespace IGBlueprint.Lib.N30_1ContactClassification

/-- The limit points of the inverse chart lift select one of the
actual finitely many old incident accesses at a contact. If the
physical point is outside the old exceptional values, this access
has a genuine recorded half-disk. -/
theorem exists_cluster_access {m : ℕ} {c : Fin m → Curve} {S : Finset (Fin m)}
    {A O : Set ℂ} {F : SphereMap} (hF : Extended F (pt '' O) (pt '' A))
    (hAc : IsCompact (closure A)) (hOc : IsCompact (closure O))
    {w : ℝ → ℂ} {U : Set ℝ} {τ : ℝ} (hτ : τ ∈ closure U)
    (hwA : MapsTo w U A) (hwlim : Tendsto w (𝓝[U] τ) (𝓝 (w τ)))
    (hpA : w τ ∉ A)
    (hgood : ∀ y ∈ frontier O, localCoord F y = w τ →
      ∃ i ∈ S, oneSidedAccess (c i) A O (localCoord F) y) :
    ∃ g : ℂ → ℂ, MapsTo g A O ∧ EqOn (localCoord F ∘ g) id A ∧
      ∃ y ∈ frontier O, localCoord F y = w τ ∧ MapClusterPt y (𝓝[U] τ) (g ∘ w) ∧
        ∃ i ∈ S, oneSidedAccess (c i) A O (localCoord F) y := by
  let f := localCoord F
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  obtain ⟨-,hfc,hfb,hfd⟩ := N30_1Chart.coordinate_data hF hAc
  let C := QuantumZipper.CA.univalentOPH hOo hfd hfb.injOn
  let g := C.symm
  have hCA : C.target = A := hfb.image_eq
  have hgO : MapsTo g A O := fun z hz => C.map_target (hCA.symm ▸ hz)
  have hfg : EqOn (f ∘ g) id A := fun z hz => C.right_inv (hCA.symm ▸ hz)
  let l := 𝓝[U] τ
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.1 hτ
  have hgK : ∀ᶠ z in l, g (w z) ∈ closure O :=
    mem_of_superset self_mem_nhdsWithin (fun z hz => subset_closure (hgO (hwA hz)))
  obtain ⟨y,hy,hycl⟩ := hOc.exists_mapClusterPt
    (le_principal_iff.2 (mem_map.2 hgK))
  have hle : 𝓝 y ⊓ map (g ∘ w) l ≤ 𝓝[closure O] y :=
    le_inf inf_le_left (inf_le_right.trans (le_principal_iff.2 (mem_map.2 hgK)))
  have : NeBot (𝓝 y ⊓ map (g ∘ w) l) := hycl
  have hlim : Tendsto (f ∘ (g ∘ w)) l (𝓝 (w τ)) := by
    apply hwlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hfg (hwA hz)).symm
  have hyEq := tendsto_nhds_unique ((hfc y hy).mono_left hle)
    ((tendsto_map'_iff.mpr hlim).mono_left inf_le_right)
  have hyFr : y ∈ frontier O := by
    refine hOo.frontier_eq.symm ▸ ⟨hy,?_⟩
    intro hyO
    exact hpA (hyEq ▸ hfb.mapsTo hyO)
  exact ⟨g,hgO,hfg,y,hyFr,hyEq,hycl,hgood y hyFr hyEq⟩

/-- A local one-sided test at the chosen cluster access implies that
the entire nearby off-bank traversal is in its retained side. The
opposite orientation cannot be the selected side of a cluster lift. -/
theorem eventually_retained_side_of_cluster {X : Type*} [TopologicalSpace X]
    {A O K : Set ℂ} {U : Set X} {f g : ℂ → ℂ} {w : X → ℂ}
    {p y : ℂ} {τ : X} (hτ : τ ∈ closure U)
    (hwA : MapsTo w U A) (hgO : MapsTo g A O) (hfg : EqOn (f ∘ g) id A)
    (hcluster : MapClusterPt y (𝓝[U] τ) (g ∘ w))
    (hwlim : Tendsto w (𝓝 τ) (𝓝 p))
    (E : ℂ ≃ₜ ℂ) (hE0 : E 0 = p)
    (hEbank : E '' (Complex.ofReal '' Ioo (-1) 1) ⊆ K)
    (hEapp : ∀ᶠ z in 𝓝[O] y, f z ∈ E '' (H ∩ D))
    (hside : (∀ᶠ z in 𝓝 τ, 0 ≤ (E.symm (w z)).im) ∨
      ∀ᶠ z in 𝓝 τ, (E.symm (w z)).im ≤ 0) :
    ∀ᶠ z in 𝓝 τ, w z ∉ K → w z ∈ E '' (H ∩ D) := by
  let l := 𝓝[U] τ
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.1 hτ
  have : NeBot (𝓝 y ⊓ map (g ∘ w) l) := hcluster
  have hgo : ∀ᶠ z in l, g (w z) ∈ O :=
    mem_of_superset self_mem_nhdsWithin (fun _ hz => hgO (hwA hz))
  have hle : 𝓝 y ⊓ map (g ∘ w) l ≤ 𝓝[O] y :=
    le_inf inf_le_left (inf_le_right.trans (le_principal_iff.2 (mem_map.2 hgo)))
  have hpos : ∀ᶠ z in 𝓝 τ, 0 ≤ (E.symm (w z)).im := by
    rcases hside with h | h
    · exact h
    · exfalso
      have hneg : ∀ᶠ z in map (g ∘ w) l, (E.symm (f z)).im ≤ 0 := by
        apply mem_map.2
        filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzU
        change (E.symm (f (g (w z)))).im ≤ 0
        rwa [show f (g (w z)) = w z from hfg (hwA hzU)]
      have hpos := hEapp.filter_mono hle
      obtain ⟨z,hz,hz'⟩ := (hpos.and (hneg.filter_mono inf_le_right)).exists
      obtain ⟨u,hu,he⟩ := hz
      rw [← he,E.symm_apply_apply] at hz'
      exact not_lt_of_ge hz' hu.1
  have hnear : ∀ᶠ z in 𝓝 τ, E.symm (w z) ∈ D := by
    have hlim := E.symm.continuous.continuousAt.tendsto.comp hwlim
    rw [← hE0,E.symm_apply_apply] at hlim
    exact hlim.eventually (ball_mem_nhds _ one_pos)
  filter_upwards [hnear,hpos] with z hz hzpos hzK
  let q := E.symm (w z)
  have hq : E q = w z := E.apply_symm_apply _
  refine ⟨q,⟨lt_of_le_of_ne hzpos ?_,hz⟩,hq⟩
  intro he
  have he' : q = (q.re : ℂ) := Complex.ext rfl (by simp [show q.im = 0 from he.symm])
  have hqr : q.re ∈ Ioo (-1 : ℝ) 1 := by
    have hh := mem_ball_zero_iff.1 hz
    change ‖q‖ < 1 at hh
    rw [he',Complex.norm_real,Real.norm_eq_abs,abs_lt] at hh
    exact hh
  exact hzK (hEbank ⟨q,⟨q.re,hqr,he'.symm⟩,hq⟩)

/-- Finite physical crossing and common-interval endpoints, together
with the local one-sided or coincident-bank tests, produce the actual
finite visit frontier and retained-side limit conditions. The old
regular accesses are required to use records already observed in the
face. -/
theorem exists_visit_contact_data {m : ℕ} {c : Fin m → Curve} {S : Finset (Fin m)}
    {V : Window} {A O : Set ℂ} {F : SphereMap}
    (hF : Extended F (pt '' O) (pt '' A)) (hAc : IsCompact (closure A))
    (hOc : IsCompact (closure O)) (hA : IsComp (points V \ ⋃ i ∈ S, (c i).finiteTrace) A)
    (hOld : {x ∈ frontier O | localCoord F x ∉ frontier (points V) ∧
      ¬∃ i ∈ S, oneSidedAccess (c i) A O (localCoord F) x}.Finite)
    {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hwV : arc w ⊆ points V) {Bad : Set ℂ} (hBad : Bad.Finite)
    (hLocal : ∀ τ ∈ Ioo (0 : ℝ) 1, w τ ∉ Bad →
      ∀ i ∈ S, ∀ (E : ℂ ≃ₜ ℂ) (s t : ℝ), 0 ≤ s → s < t → t ≤ 1 →
        (c i |>.part s t).Simple → E 0 = w τ →
        E '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' ((c i).part s t).openTrace →
        (∀ᶠ z in 𝓝 τ, w z ∈ (c i).finiteTrace) ∨
        ((∀ᶠ z in 𝓝 τ, z ∈ closure {v | w v ∉ (c i).finiteTrace}) ∧
          ((∀ᶠ z in 𝓝 τ, 0 ≤ (E.symm (w z)).im) ∨
            ∀ᶠ z in 𝓝 τ, (E.symm (w z)).im ≤ 0))) :
    ∃ E : Set ℝ, E.Finite ∧ frontier (closure (Ioo 0 1 ∩ w ⁻¹' A)) ⊆ E ∧
      ∀ τ ∈ Ioo 0 1 ∩ closure (Ioo 0 1 ∩ w ⁻¹' A), τ ∉ E → w τ ∉ A →
        ∃ x ∈ frontier O, localCoord F x = w τ ∧
          ∃ H₀ : ℂ ≃ₜ ℂ, H₀ 0 = localCoord F x ∧ H₀ '' (H ∩ D) ⊆ A ∧
            (∀ᶠ z in 𝓝[O] x, localCoord F z ∈ H₀ '' (H ∩ D)) ∧
            ∀ᶠ v in 𝓝[Ioo 0 1 ∩ w ⁻¹' A] τ, w v ∈ H₀ '' (H ∩ D) := by
  let U := Ioo 0 1 ∩ w ⁻¹' A
  let f := localCoord F
  let OldBad := {x ∈ frontier O | f x ∉ frontier (points V) ∧
    ¬∃ i ∈ S, oneSidedAccess (c i) A O f x}
  let B := Bad ∪ f '' OldBad
  let E := insert (0 : ℝ) (insert 1 (Icc 0 1 ∩ w ⁻¹' B))
  have hB : B.Finite := hBad.union (hOld.image f)
  have hE : E.Finite := (N30_1TimeBlocks.finite_exceptional_times hwi hB).insert 1 |>.insert 0
  have hAo := OnePoint.isOpen_image_coe.1 hF.1.2.1.1
  have hUo : IsOpen U := (hwc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hAo
  have hUsub : U ⊆ Icc (0 : ℝ) 1 := inter_subset_left.trans Ioo_subset_Icc_self
  have hCl : closure U ⊆ Icc (0 : ℝ) 1 := closure_minimal hUsub isClosed_Icc
  have hUA : MapsTo w U A := inter_subset_right
  have hcontact (τ : ℝ) (hτ : τ ∈ Ioo 0 1 ∩ closure U) (hτE : τ ∉ E) (hτA : w τ ∉ A) :
      (∀ᶠ z in 𝓝 τ, z ∈ closure U) ∧
        ∃ x ∈ frontier O, f x = w τ ∧
          ∃ H₀ : ℂ ≃ₜ ℂ, H₀ 0 = f x ∧ H₀ '' (H ∩ D) ⊆ A ∧
            (∀ᶠ z in 𝓝[O] x, f z ∈ H₀ '' (H ∩ D)) ∧
            ∀ᶠ v in 𝓝[U] τ, w v ∈ H₀ '' (H ∩ D) := by
    have hτI := Ioo_subset_Icc_self hτ.1
    have hτB : w τ ∉ B := fun h => hτE (Or.inr (Or.inr ⟨hτI,h⟩))
    have hpV : w τ ∉ frontier (points V) := fun h =>
      h.2 (V.isOpen.interior_eq.symm ▸ hwV (mem_image_of_mem w hτI))
    have hwτ : ContinuousAt w τ :=
      ((hwc τ hτI).mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hτ.1)
    have hgood (y : ℂ) (hy : y ∈ frontier O) (hyEq : f y = w τ) :
        ∃ i ∈ S, oneSidedAccess (c i) A O f y := by
      by_contra hn
      exact hτB (Or.inr ⟨y,⟨hy,fun h => hpV (hyEq ▸ h),hn⟩,hyEq⟩)
    obtain ⟨g,hgO,hfg,y,hy,hyEq,hcl,i,hi,haccess⟩ :=
      exists_cluster_access hF hAc hOc hτ.2 hUA hwτ.continuousWithinAt.tendsto hτA hgood
    obtain ⟨H₀,s,t,hs,hst,ht,hsimple,hH0,hHd,hHs,hHapp⟩ := haccess
    have hNot (z : ℝ) (hz : z ∈ U) : w z ∉ (c i).finiteTrace := fun h =>
      (SphereTopology.isComp_subset hA hz.2).2 (mem_iUnion₂.2 ⟨i,hi,h⟩)
    have : NeBot (𝓝[U] τ) := mem_closure_iff_nhdsWithin_neBot.1 hτ.2
    rcases hLocal τ hτ.1 (fun h => hτB (Or.inl h)) i hi H₀ s t hs hst ht hsimple
      (hH0.trans hyEq) hHd with hcommon | ⟨hdense,hside⟩
    · exfalso
      have hcommon' : ∀ᶠ z in 𝓝[U] τ, w z ∈ (c i).finiteTrace := hcommon.filter_mono nhdsWithin_le_nhds
      obtain ⟨v,hv,hvU⟩ := (hcommon'.and (self_mem_nhdsWithin (s := U) (a := τ))).exists
      exact hNot v hvU hv
    · have hbank : H₀ '' (Complex.ofReal '' Ioo (-1) 1) ⊆ (c i).finiteTrace := by
        rw [hHd]
        exact preimage_mono (fun z hz => N30_1Subparts.trace_part_subset hs hst.le ht
          (image_mono Ioo_subset_Icc_self hz))
      have hApp := eventually_retained_side_of_cluster hτ.2 hUA hgO hfg hcl
        hwτ.tendsto H₀ (hH0.trans hyEq) hbank hHapp hside
      have happU : ∀ᶠ v in 𝓝[U] τ, w v ∈ H₀ '' (H ∩ D) := by
        filter_upwards [hApp.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzU
        exact hz (hNot z hzU)
      refine ⟨?_,y,hy,hyEq,H₀,hH0,hHs,hHapp,happU⟩
      let Off := {v : ℝ | w v ∉ (c i).finiteTrace}
      have hvisit : ∀ᶠ z in 𝓝 τ, z ∈ Off → z ∈ U := by
        filter_upwards [hApp,isOpen_Ioo.mem_nhds hτ.1] with z hz hzI hzOff
        exact ⟨hzI,hHs (hz hzOff)⟩
      obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.1 hvisit
      have hsub : ball τ r ∩ Off ⊆ U := fun z hz => hrsub hz.1 hz.2
      filter_upwards [ball_mem_nhds τ hr,hdense] with z hz hzcl
      exact closure_mono hsub (isOpen_ball.inter_closure ⟨hz,hzcl⟩)
  refine ⟨E,hE,N30_1TimeBlocks.frontier_closure_subset_of_local_contacts ?_,?_⟩
  · intro τ hτE
    by_cases hτ : τ ∈ closure U
    · have hτI : τ ∈ Ioo (0 : ℝ) 1 := by
        have h := hCl hτ
        exact ⟨lt_of_le_of_ne h.1 (fun he => hτE (Or.inl he.symm)),
          lt_of_le_of_ne h.2 (fun he => hτE (Or.inr (Or.inl he)))⟩
      by_cases hτA : w τ ∈ A
      · exact Or.inl (mem_of_superset (hUo.mem_nhds ⟨hτI,hτA⟩) subset_closure)
      · exact Or.inl (hcontact τ ⟨hτI,hτ⟩ hτE hτA).1
    · exact Or.inr (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hτ)
        (fun z hz h => hz (subset_closure h)))
  · intro τ hτ hτE hτA
    exact (hcontact τ hτ hτE hτA).2


end IGBlueprint.Lib.N30_1ContactClassification
