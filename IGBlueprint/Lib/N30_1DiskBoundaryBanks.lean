import IGBlueprint.Lib.N30_1BoundaryContacts
import IGBlueprint.Lib.N30_1LocalBank

/-! The middle traversal between the first and last circle contacts
displays the Jordan bank of every disk face at its boundary contacts.
The interior tails have positive clearance off their attachment points.
This is the one-circle block geometry needed for repeated tangencies. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn JordanSides)

namespace IGBlueprint.Lib.N30_1DiskBoundaryBanks

/-- Shrink an incident half-disk avoiding an additional closed set.
The given component approaches its center from that side, so the
entire shrunken side belongs to the component. -/
theorem exists_shrunk_approach_side {X : Type*} {l : Filter X} [NeBot l]
    {v : X → ℂ} {V K A : Set ℂ} {w : ℝ → ℂ} {p : ℂ}
    (hA : IsComp (V \ K) A) (hK : IsClosed K) (hpK : p ∉ K)
    (E : ℂ ≃ₜ ℂ) (hE0 : E 0 = p)
    (hdiam : E '' (Complex.ofReal '' Ioo (-1) 1) ⊆ arcInt w)
    (hside : E '' (H ∩ D) ⊆ V)
    (hlim : Tendsto v l (𝓝 p)) (hAs : ∀ᶠ z in l, v z ∈ E '' (H ∩ D))
    (hvisit : ∀ᶠ z in l, v z ∈ A) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = p ∧
      MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) ∧
      G '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in l, v z ∈ G '' (H ∩ D) := by
  have hp0 : (0 : ℂ) ∈ E ⁻¹' Kᶜ := by change E 0 ∉ K; rwa [hE0]
  obtain ⟨ρ,hρ,hρK⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage E.continuous) 0 hp0
  let r := min ρ 1 / 2
  have hr : 0 < r := div_pos (lt_min hρ one_pos) (by norm_num)
  have hrρ : r ≤ ρ := by dsimp [r]; linarith [min_le_left ρ (1 : ℝ)]
  have hr1 : r < 1 := by dsimp [r]; linarith [min_le_right ρ (1 : ℝ)]
  let G := (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans E
  have hG0 : G 0 = p := by change E ((r : ℂ)*0) = _; rw [mul_zero,hE0]
  have hGs : G '' (H ∩ D) = E '' (H ∩ ball (0 : ℂ) r) := by
    calc
      _ = E '' ((fun z : ℂ => (r : ℂ)*z) '' (H ∩ D)) := (image_image E _ _).symm
      _ = _ := by rw [N30_1ShrinkAccess.image_halfDisk_mul hr]
  have hGd : MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) := by
    intro t ht
    apply hdiam
    refine ⟨(r*t : ℝ),⟨r*t,?_,rfl⟩,?_⟩
    · have hl := mul_le_mul_of_nonneg_left ht.1 hr.le
      have hh := mul_le_mul_of_nonneg_left ht.2 hr.le
      constructor <;> linarith
    · change E ((r*t : ℝ) : ℂ) = E ((r : ℂ)*(t : ℂ))
      simp
  have hGsub : G '' (H ∩ D) ⊆ V \ K := by
    rw [hGs]
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨hside (mem_image_of_mem E ⟨hu.1,ball_subset_ball hr1.le hu.2⟩),
      hρK (ball_subset_ball hrρ hu.2)⟩
  have hnear : ∀ᶠ z in l, E.symm (v z) ∈ ball (0 : ℂ) r := by
    have ht := E.symm.continuous.continuousAt.tendsto.comp hlim
    have he : E.symm p = 0 := by rw [← hE0,E.symm_apply_apply]
    rw [he] at ht
    exact ht.eventually (ball_mem_nhds _ hr)
  have happ : ∀ᶠ z in l, v z ∈ G '' (H ∩ D) := by
    rw [hGs]
    filter_upwards [hnear,hAs] with z hz hzA
    obtain ⟨u,hu,he⟩ := hzA
    refine ⟨u,⟨hu.1,?_⟩,he⟩
    rwa [← he,E.symm_apply_apply] at hz
  obtain ⟨z,hz,hzA⟩ := (happ.and hvisit).exists
  obtain ⟨q,hq,rfl⟩ := hA
  have hpre : IsPreconnected (G '' (H ∩ D)) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image G G.continuous.continuousOn
  refine ⟨G,hG0,hGd,?_,happ⟩
  rw [connectedComponentIn_eq hzA]
  exact hpre.subset_connectedComponentIn hz hGsub

/-- Shrink an incident half-disk avoiding an additional closed set.
The given component approaches its center from that side, so the
entire shrunken side belongs to the component. -/
theorem exists_shrunk_side {V K A : Set ℂ} {w : ℝ → ℂ} {p : ℂ}
    (hA : IsComp (V \ K) A) (hK : IsClosed K) (hp : p ∈ closure A) (hpK : p ∉ K)
    (E : ℂ ≃ₜ ℂ) (hE0 : E 0 = p)
    (hdiam : E '' (Complex.ofReal '' Ioo (-1) 1) ⊆ arcInt w)
    (hside : E '' (H ∩ D) ⊆ V) (hAs : A ⊆ E '' (H ∩ D)) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = p ∧
      MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) ∧
      G '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in 𝓝[A] p, z ∈ G '' (H ∩ D) := by
  have : NeBot (𝓝[A] p) := mem_closure_iff_nhdsWithin_neBot.1 hp
  exact exists_shrunk_approach_side hA hK hpK E hE0 hdiam hside (v := id)
    nhdsWithin_le_nhds (mem_of_superset self_mem_nhdsWithin hAs) self_mem_nhdsWithin

/-- Each disk face has finitely many exceptional physical values on
the original circle. At every other circle contact, even if contacts
accumulate, there is a full incident half-disk along the original
simple arc and the face approaches through it. -/
theorem exists_boundary_banks {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) (hwD : arc w ⊆ closedBall (0 : ℂ) 1)
    {A : Set ℂ} (hA : IsComp (D \ arc w) A) :
    ∃ E : Set ℂ, E.Finite ∧
      ∀ p ∈ frontier A ∩ arc w ∩ sphere (0 : ℂ) 1, p ∉ E →
        ∃ G : ℂ ≃ₜ ℂ, G 0 = p ∧
          MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) ∧
          G '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in 𝓝[A] p, z ∈ G '' (H ∩ D) := by
  rcases N30_1BoundaryContacts.split_at_boundary_contacts hwc hwD with h | ⟨s,t,hs,hst,ht,h0,h1,hinside,hsplit⟩
  · refine ⟨∅,finite_empty,fun p hp _ => ?_⟩
    exact ((mem_ball_zero_iff.1 (h hp.1.2)).ne (mem_sphere_zero_iff_norm.1 hp.2)).elim
  have hmiddle : ∀ p ∈ arc w ∩ sphere (0 : ℂ) 1, p ∈ w '' Icc s t := by
    rintro _ ⟨⟨u,hu,rfl⟩,huS⟩
    refine ⟨u,⟨?_,?_⟩,rfl⟩
    · by_contra! h
      exact (mem_ball_zero_iff.1 (hinside (Or.inl ⟨hu.1,h⟩))).ne (mem_sphere_zero_iff_norm.1 huS)
    · by_contra! h
      exact (mem_ball_zero_iff.1 (hinside (Or.inr ⟨h,hu.2⟩))).ne (mem_sphere_zero_iff_norm.1 huS)
  rcases hst.lt_or_eq with hst | rfl
  · let m := N30_1Disk.sub w s t
    let T := w '' Icc 0 s ∪ w '' Icc t 1
    have hT : IsClosed T :=
      ((isCompact_Icc.image_of_continuousOn (hwc.mono (Icc_subset_Icc le_rfl (hst.le.trans ht)))).isClosed).union
      ((isCompact_Icc.image_of_continuousOn (hwc.mono (Icc_subset_Icc (hs.trans hst.le) le_rfl))).isClosed)
    have hm : IsArcFrom m (w s) (w t) := N30_1Disk.isArcFrom_sub hwc hwi hs hst ht
    have hmSub : arc m ⊆ arc w := by
      rw [show arc m = w '' Icc s t from N30_1Disk.arc_sub hst.le]
      exact image_mono (Icc_subset_Icc hs ht)
    have hmD := hmSub.trans hwD
    have he : D \ arc w = (D \ arc m) \ T := by
      rw [hsplit,N30_1Disk.arc_sub hs,N30_1Disk.arc_sub ht]
      ext z
      dsimp [m,T]
      simp only [Set.mem_sdiff,mem_union]
      tauto
    obtain ⟨z,hz,rfl⟩ := hA
    let A := connectedComponentIn (D \ arc w) z
    let B := connectedComponentIn (D \ arc m) z
    have hzB : z ∈ D \ arc m := ⟨hz.1,fun h => hz.2 (hmSub h)⟩
    have hB : IsComp (D \ arc m) B := ⟨z,hzB,rfl⟩
    have hAB : A ⊆ B := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) ((connectedComponentIn_subset _ _).trans (fun _ h => ⟨h.1,fun hn => h.2 (hmSub hn)⟩))
    obtain ⟨a,b,I,ha,hab,hb,hI,hIs,hId,hBface⟩ :=
      N30_1Disk.faces_of_disk_arc hm.1 hm.2.1 hmD (hm.2.2.1.symm ▸ h0) (hm.2.2.2.symm ▸ h1) hB
    let u := N30_1Disk.sub m a b
    have hu : IsArcFrom u (m a) (m b) := N30_1Disk.isArcFrom_sub hm.1 hm.2.1 ha hab hb
    have huSub : arc u ⊆ arc m := by
      rw [show arc u = m '' Icc a b from N30_1Disk.arc_sub hab.le]
      exact image_mono (Icc_subset_Icc ha hb)
    have huI : arc u ∩ arc I ⊆ {m a,m b} := by
      rintro p ⟨hp,hpI⟩
      rcases hI.mem_arc hpI with h | rfl | rfl
      · exact (disjoint_left.1 hId h (huSub hp)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hInt : arcInt u ⊆ arcInt w := by
      rw [show arcInt u = m '' Ioo a b from N30_1BankShrink.arcInt_sub hab]
      have hu' : m '' Ioo a b ⊆ arcInt m := image_mono (Ioo_subset_Ioo ha hb)
      refine hu'.trans ?_
      rw [show arcInt m = w '' Ioo s t from N30_1BankShrink.arcInt_sub hst]
      exact image_mono (Ioo_subset_Ioo hs ht)
    let E : Set ℂ := {w s,w t} ∪ {m a,m b}
    have hE : E.Finite := (finite_insert.mpr (finite_singleton _)).union (finite_insert.mpr (finite_singleton _))
    refine ⟨E,hE,fun p hp hpE => ?_⟩
    have hpM : p ∈ arc m := (N30_1Disk.arc_sub hst.le).symm ▸ hmiddle p ⟨hp.1.2,hp.2⟩
    have hpB : p ∈ frontier B := by
      refine ⟨closure_mono hAB (frontier_subset_closure hp.1.1),?_⟩
      exact fun h => (connectedComponentIn_subset _ _ (interior_subset h)).2 hpM
    have hB' : B = jordanIn (arc u ∪ arc I) := by rw [union_comm,hBface]
    obtain ⟨-,_,_,_,_,_,_,hfr0,_⟩ := JordanSides (isJordanCurve_arc_union hu hI huI)
    have hfr : frontier B = arc u ∪ arc I := hB'.symm ▸ hfr0
    have hpU : p ∈ arc u := by
      rcases hfr ▸ hpB with h | h
      · exact h
      · rcases hI.mem_arc h with h | he | he
        · exact (disjoint_left.1 hId h hpM).elim
        · exact he.symm ▸ hu.left_mem
        · exact he.symm ▸ hu.right_mem
    have hpInt : p ∈ arcInt u := (hu.mem_arc hpU).resolve_right
      (fun h => hpE (Or.inr h))
    have hpT : p ∉ T := by
      rintro (⟨v,hv,he⟩ | ⟨v,hv,he⟩)
      · have he' : v = s := by
          by_contra hn
          exact (mem_ball_zero_iff.1 (hinside (Or.inl ⟨hv.1,lt_of_le_of_ne hv.2 hn⟩))).ne
            (mem_sphere_zero_iff_norm.1 (he.symm ▸ hp.2))
        exact hpE (Or.inl (Or.inl (he.symm.trans (congrArg w he'))))
      · have he' : v = t := by
          by_contra hn
          exact (mem_ball_zero_iff.1 (hinside (Or.inr ⟨lt_of_le_of_ne hv.1 (Ne.symm hn),hv.2⟩))).ne
            (mem_sphere_zero_iff_norm.1 (he.symm ▸ hp.2))
        exact hpE (Or.inl (Or.inr (he.symm.trans (congrArg w he'))))
    obtain ⟨G,hG0,hGd,hGs⟩ := N30_1Straighten.exists_straighten_at hu hI huI hpInt
    have hGs' : G '' (H ∩ D) = B := hGs.trans hB'.symm
    have hA' : IsComp ((D \ arc m) \ T) A := by
      have hOld : IsComp (D \ arc w) A := ⟨z,hz,rfl⟩
      rwa [he] at hOld
    exact exists_shrunk_side hA' hT (frontier_subset_closure hp.1.1) hpT G hG0
      (hGd.subset.trans hInt) (by rw [hGs']; exact connectedComponentIn_subset _ _) (hGs'.symm ▸ hAB)
  · refine ⟨{w s},finite_singleton _,fun p hp hn => ?_⟩
    obtain ⟨u,hu,he⟩ := hmiddle p ⟨hp.1.2,hp.2⟩
    have hu' : u = s := le_antisymm hu.2 hu.1
    exact (hn (he.symm.trans (congrArg w hu'))).elim

end IGBlueprint.Lib.N30_1DiskBoundaryBanks
