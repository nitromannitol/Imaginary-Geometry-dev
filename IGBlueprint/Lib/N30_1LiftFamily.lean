import IGBlueprint.Lib.N30_1CanonicalChartBlock
import IGBlueprint.Lib.N30_1BlockRefinement
import IGBlueprint.Lib.N30_1Chart
import IGBlueprint.Lib.N30_1DiskExceptions

/-! Turn finitely many lifted visit intervals of one simple actual
record into a finite family of canonical simple blocks, each meeting
at most one circular boundary. Their projected union is exactly the
record inside the old face. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1LiftFamily

/-- A finite family of compact lifts covering all visits can be refined
and reparametrized into the precise input of the lifted-cut induction. -/
theorem exists_canonical_block_family {d : Curve} (hd : d.Simple)
    (hdFin : d.trace ⊆ pt '' (univ : Set ℂ))
    {A O : Set ℂ} {F : SphereMap} (hF : Extended F (pt '' O) (pt '' A))
    (hAc : IsCompact (closure A))
    {l : ℕ} (a : Fin l → ℂ) (R : Fin l → ℝ) (hR : ∀ j, closedBall (a j) (R j) ⊆ D)
    (hdis : ∀ i j, i ≠ j → Disjoint (closedBall (a i) (R i)) (closedBall (a j) (R j)))
    {T : Set (ℝ × ℝ)} (hT : T.Finite)
    (hTprop : ∀ q ∈ T, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1)
    (hTpair : ∀ q ∈ T, ∀ r ∈ T, q ≠ r → (Icc q.1 q.2 ∩ Icc r.1 r.2).Finite)
    (v : T → ℝ → ℂ)
    (hvc : ∀ q : T, ContinuousOn (v q) (Icc q.1.1 q.1.2))
    (hvi : ∀ q : T, InjOn (v q) (Icc q.1.1 q.1.2))
    (hvO : ∀ q : T, MapsTo (v q) (Icc q.1.1 q.1.2) (closure O))
    (hvproj : ∀ q : T, EqOn ((localCoord F) ∘ v q) (value ∘ d.run) (Icc q.1.1 q.1.2))
    (hcover : ∀ t ∈ Icc (0 : ℝ) 1, value (d.run t) ∈ A → ∃ q ∈ T, t ∈ Icc q.1 q.2) :
    ∃ (n : ℕ) (s t : Fin n → ℝ) (u : Fin n → ℝ → ℂ),
      (∀ i, 0 ≤ s i ∧ s i < t i ∧ t i ≤ 1 ∧ (d.part (s i) (t i)).Simple) ∧
      (∀ i, ContinuousOn (u i) (Icc 0 1) ∧ InjOn (u i) (Icc 0 1) ∧
        arc (u i) ⊆ closure O ∧
        EqOn ((localCoord F) ∘ u i) (value ∘ (d.part (s i) (t i)).run) (Icc 0 1)) ∧
      (∀ i, (∀ j, Disjoint (arc (u i)) (sphere (a j) (R j))) ∨
        ∃ j, Disjoint (arc (u i)) (sphere (0 : ℂ) 1) ∧
          ∀ k, k ≠ j → Disjoint (arc (u i)) (sphere (a k) (R k))) ∧
      (∀ i j, i ≠ j → (arc (u i) ∩ arc (u j)).Finite) ∧
      (∀ z ∈ O, localCoord F z ∈ d.finiteTrace ↔ z ∈ ⋃ i, arc (u i)) := by
  let f := localCoord F
  let w := value ∘ d.run
  obtain ⟨-,hwc,hwi,-,hwTrace,-⟩ := N30_1DiskExceptions.planar_record_data hd hdFin
  let C : Option (Fin l) → Set ℂ := fun j => j.elim (sphere 0 1) (fun i => sphere (a i) (R i))
  obtain ⟨hCc,hCd⟩ := N30_1BlockRefinement.circular_boundary_pairwise a R hR hdis
  have hRef (q : T) := N30_1BlockRefinement.exists_refinement C hCc hCd
    (hTprop q.1 q.2).2.1 (hvc q)
  choose B hB hBprop hBpair hBcover using hRef
  letI : Fintype T := hT.fintype
  letI (q : T) : Fintype (B q) := (hB q).fintype
  let J := Σ q : T, B q
  let s' (i : J) := i.2.1.1
  let t' (i : J) := i.2.1.2
  have hsub (i : J) : Icc (s' i) (t' i) ⊆ Icc i.1.1.1 i.1.1.2 :=
    Icc_subset_Icc (hBprop i.1 i.2.1 i.2.2).1 (hBprop i.1 i.2.1 i.2.2).2.2.1
  have htime (i : J) : 0 ≤ s' i ∧ s' i < t' i ∧ t' i ≤ 1 :=
    ⟨(hTprop i.1.1 i.1.2).1.trans (hBprop i.1 i.2.1 i.2.2).1,
      (hBprop i.1 i.2.1 i.2.2).2.1,
      (hBprop i.1 i.2.1 i.2.2).2.2.1.trans (hTprop i.1.1 i.1.2).2.2⟩
  have htimeI (i : J) : Icc (s' i) (t' i) ⊆ Icc 0 1 :=
    Icc_subset_Icc (htime i).1 (htime i).2.2
  have hcan (i : J) := N30_1CanonicalChartBlock.exists_canonical_part_lift hd
    (htime i).1 (htime i).2.1 (htime i).2.2 ((hvc i.1).mono (hsub i))
    ((hvi i.1).mono (hsub i)) ((hvproj i.1).mono (hsub i))
  choose u' hu'c hu'i hu'Arc hu'Proj using hcan
  have hUO (i : J) : arc (u' i) ⊆ closure O := by
    rw [hu'Arc i]
    exact image_subset_iff.2 ((hvO i.1).mono_left (hsub i))
  have hOne (i : J) (j k : Option (Fin l)) (hj : (arc (u' i) ∩ C j).Nonempty)
      (hk : (arc (u' i) ∩ C k).Nonempty) : j = k := by
    rw [hu'Arc i] at hj hk
    obtain ⟨_,⟨x,hx,rfl⟩,hxj⟩ := hj
    obtain ⟨_,⟨y,hy,rfl⟩,hyk⟩ := hk
    exact (hBprop i.1 i.2.1 i.2.2).2.2.2 x y hx hy j k hxj hyk
  have hblock (i : J) : (∀ j, Disjoint (arc (u' i)) (sphere (a j) (R j))) ∨
      ∃ j, Disjoint (arc (u' i)) (sphere (0 : ℂ) 1) ∧
        ∀ k, k ≠ j → Disjoint (arc (u' i)) (sphere (a k) (R k)) := by
    by_cases h : ∃ j, (arc (u' i) ∩ sphere (a j) (R j)).Nonempty
    · obtain ⟨j,hj⟩ := h
      right
      refine ⟨j,disjoint_left.2 (fun p hp hps => ?_),fun k hk => disjoint_left.2 (fun p hp hps => ?_)⟩
      · have he := hOne i none (some j) ⟨p,hp,hps⟩ hj
        cases he
      · have he := hOne i (some k) (some j) ⟨p,hp,hps⟩ hj
        exact hk (Option.some.inj he)
    · exact Or.inl (fun j => disjoint_left.2 (fun p hp hp' => h ⟨j,p,hp,hp'⟩))
  have hIpair (i j : J) (hij : i ≠ j) : (Icc (s' i) (t' i) ∩ Icc (s' j) (t' j)).Finite := by
    rcases i with ⟨q,b⟩
    rcases j with ⟨r,c⟩
    by_cases he : q = r
    · subst r
      have hbc : b.1 ≠ c.1 := by
        intro h
        have h' : b = c := Subtype.ext h
        subst c
        exact hij rfl
      exact hBpair q b.1 b.2 c.1 c.2 hbc
    · exact (hTpair q.1 q.2 r.1 r.2 (fun h => he (Subtype.ext h))).subset
        (inter_subset_inter (hsub ⟨q,b⟩) (hsub ⟨r,c⟩))
  have hpair (i j : J) (hij : i ≠ j) : (arc (u' i) ∩ arc (u' j)).Finite := by
    have hfInj : InjOn f (arc (u' i)) := by
      intro p hp q hq he
      rw [hu'Arc i] at hp hq
      obtain ⟨x,hx,rfl⟩ := hp
      obtain ⟨y,hy,rfl⟩ := hq
      have hxy : x = y := hwi (htimeI i hx) (htimeI i hy)
        (((hvproj i.1 (hsub i hx)).symm.trans he).trans (hvproj i.1 (hsub i hy)))
      exact congrArg (v i.1) hxy
    refine Set.Finite.of_finite_image (((hIpair i j hij).image w).subset ?_) (hfInj.mono inter_subset_left)
    rintro _ ⟨p,⟨hp,hp'⟩,rfl⟩
    rw [hu'Arc i] at hp
    rw [hu'Arc j] at hp'
    obtain ⟨x,hx,he⟩ := hp
    obtain ⟨y,hy,he'⟩ := hp'
    have hxy : x = y := hwi (htimeI i hx) (htimeI j hy) (by
      rw [← hvproj i.1 (hsub i hx),← hvproj j.1 (hsub j hy)]
      exact congrArg f (he.trans he'.symm))
    refine ⟨x,⟨hx,hxy.symm ▸ hy⟩,?_⟩
    exact (hvproj i.1 (hsub i hx)).symm.trans (congrArg f he)
  let n := Fintype.card J
  let e := Fintype.equivFin J
  let s (i : Fin n) := s' (e.symm i)
  let t (i : Fin n) := t' (e.symm i)
  let u (i : Fin n) := u' (e.symm i)
  refine ⟨n,s,t,u,?_,?_,fun i => hblock (e.symm i),fun i j h => hpair _ _ (fun he => h (e.symm.injective he)),?_⟩
  · intro i
    obtain ⟨hs,hst,ht⟩ := htime (e.symm i)
    exact ⟨hs,hst,ht,N4_5B.simple_part hd hs hst ht⟩
  · intro i
    exact ⟨hu'c (e.symm i),hu'i (e.symm i),hUO (e.symm i),hu'Proj (e.symm i)⟩
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  have hAo := OnePoint.isOpen_image_coe.1 hF.1.2.1.1
  obtain ⟨-,hfc,hfb,-⟩ := N30_1Chart.coordinate_data hF hAc
  intro z hz
  constructor
  · intro hz'
    obtain ⟨x,hx,he⟩ := hwTrace.symm ▸ hz'
    have hxA : value (d.run x) ∈ A := by
      have he' : value (d.run x) = localCoord F z := he
      rw [he']
      exact hfb.mapsTo hz
    obtain ⟨q,hq,hxq⟩ := hcover x hx hxA
    let q' : T := ⟨q,hq⟩
    obtain ⟨b,hb,hxb⟩ := mem_iUnion₂.1 (hBcover q' ▸ hxq)
    let i : J := ⟨q',⟨b,hb⟩⟩
    have hproj : f (v q' x) = f z := (hvproj q' (hsub i hxb)).trans he
    have hyO : v q' x ∈ O := by
      by_contra hn
      have hfr : v q' x ∈ frontier O := hOo.frontier_eq.symm ▸ ⟨hvO q' hxq,hn⟩
      have hfr' := N30_1Chart.mapsTo_frontier hF hOo hAo hAc hfr
      have hproj' : localCoord F (v q' x) = localCoord F z := hproj
      have hpA' : localCoord F (v q' x) ∈ A := by rw [hproj']; exact hfb.mapsTo hz
      exact hfr'.2 (hAo.interior_eq.symm ▸ hpA')
    have heq : v q' x = z := hfb.injOn hyO hz hproj
    refine mem_iUnion.2 ⟨e i,?_⟩
    change z ∈ arc (u' (e.symm (e i)))
    rw [e.symm_apply_apply,hu'Arc i]
    exact ⟨x,hxb,heq⟩
  · intro hz'
    obtain ⟨i,hi⟩ := mem_iUnion.1 hz'
    change z ∈ arc (u' (e.symm i)) at hi
    rw [hu'Arc (e.symm i)] at hi
    obtain ⟨x,hx,rfl⟩ := hi
    exact hwTrace ▸ ⟨x,htimeI (e.symm i) hx,(hvproj (e.symm i).1 (hsub (e.symm i) hx)).symm⟩

end IGBlueprint.Lib.N30_1LiftFamily
