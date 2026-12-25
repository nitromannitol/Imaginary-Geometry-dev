import MoT.S13S1A

/-!
# 13.S1, part B: the pieces inside one larger piece

`F` is a chart of the domain `W` of the larger piece. `Arc F W A' A lo hi`: the wall `A'` of the half-plane is, seen through `F`, the part of the wall
`A` between the times `lo`, `hi`, and `A` meets the closure of `W` at no other time.
`up`, `exists_down`: the pieces between the walls `A'` are, through `F`, the pieces between the walls `A` whose domain lies in `W`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib

namespace MoT.S13S1

structure Arc (F : SphereMap) (W : Region) (A' A : Curve) (lo hi : ℝ) : Prop where
  simple' : A'.Simple
  simple : A.Simple
  le : 0 ≤ lo
  lt : lo < hi
  le' : hi ≤ 1
  sub : A'.trace ⊆ closure half
  img : F '' A'.trace = A.run '' Icc lo hi
  start : F (A'.run 0) = A.run lo
  finish : F (A'.run 1) = A.run hi
  only : ∀ t ∈ Icc (0 : ℝ) 1, A.run t ∈ closure W → t ∈ Icc lo hi

/-- The change of clock between a wall and its image. -/
structure Clocks (F : SphereMap) (A' A : Curve) (lo hi : ℝ) (θ η : ℝ → ℝ) : Prop where
  c : Continuous θ
  c' : Continuous η
  m : StrictMonoOn θ (Icc 0 1)
  m' : StrictMonoOn η (Icc lo hi)
  t : MapsTo θ (Icc 0 1) (Icc lo hi)
  t' : MapsTo η (Icc lo hi) (Icc 0 1)
  inv : ∀ u ∈ Icc (0 : ℝ) 1, η (θ u) = u
  inv' : ∀ u ∈ Icc lo hi, θ (η u) = u
  run : ∀ u ∈ Icc (0 : ℝ) 1, F (A'.run u) = A.run (θ u)

variable {F : SphereMap} {W : Region} {x y : Sph}

theorem Arc.clocks {A' A : Curve} {lo hi : ℝ} (h : Arc F W A' A lo hi) (hF : StripChart F W x y) :
    ∃ θ η, Clocks F A' A lo hi θ η := by
  have hJ : Icc lo hi ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h.le h.le'
  let g : Icc lo hi → Sph := fun u => A.run u
  have hgi : Function.Injective g := fun u v e => Subtype.ext (h.simple (hJ u.2) (hJ v.2) e)
  have hg : IsClosedEmbedding g :=
    Continuous.isClosedEmbedding ((N17_2Window.continuous_run A).comp continuous_subtype_val) hgi
  have hex : ∀ t : Icc (0 : ℝ) 1, ∃ u : Icc lo hi, g u = F (A'.run t) := fun t => by
    obtain ⟨u, hu, e⟩ := h.img ▸ mem_image_of_mem F (mem_image_of_mem A'.run t.2 : A'.run t ∈ A'.trace)
    exact ⟨⟨u, hu⟩, e⟩
  choose m hm using hex
  have hcl : ∀ t : Icc (0 : ℝ) 1, A'.run t ∈ closure half := fun t => h.sub (mem_image_of_mem _ t.2)
  have hmc : Continuous m := hg.isEmbedding.continuous_iff.2 <| by
    rw [show g ∘ m = fun t : Icc (0 : ℝ) 1 => F (A'.run t) from funext hm]
    exact hF.1.1.2.comp_continuous ((N17_2Window.continuous_run A').comp continuous_subtype_val) hcl
  have hmi : Function.Injective m := fun t r e =>
    Subtype.ext (h.simple' t.2 r.2 (hF.2 (hcl t) (hcl r) ((hm t).symm.trans ((congrArg g e).trans (hm r)))))
  let θ : ℝ → ℝ := fun t => m (projIcc 0 1 zero_le_one t)
  have hθ : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), θ t = m ⟨t, ht⟩ := fun t ht => by simp only [θ, projIcc_of_mem _ ht]
  have hθc : Continuous θ := continuous_subtype_val.comp (hmc.comp continuous_projIcc)
  have h0 : θ 0 = lo := by
    rw [hθ 0 ⟨le_rfl, zero_le_one⟩]
    exact congrArg Subtype.val (hgi ((hm _).trans h.start : g (m _) = g ⟨lo, le_rfl, h.lt.le⟩))
  have h1 : θ 1 = hi := by
    rw [hθ 1 ⟨zero_le_one, le_rfl⟩]
    exact congrArg Subtype.val (hgi ((hm _).trans h.finish : g (m _) = g ⟨hi, h.lt.le, le_rfl⟩))
  have hθm : StrictMonoOn θ (Icc 0 1) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by rw [h0, h1]; exact h.lt.le) hθc.continuousOn ?_
    intro t ht r hr e
    rw [hθ t ht, hθ r hr] at e
    exact congrArg Subtype.val (hmi (Subtype.ext e))
  have hmm : StrictMono m := fun t r htr => by
    have := hθm t.2 r.2 htr
    rwa [hθ t t.2, hθ r r.2] at this
  have hms : Function.Surjective m := fun u => by
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h.img.symm ▸ mem_image_of_mem A.run u.2
    exact ⟨⟨t, ht⟩, hgi ((hm _).trans e)⟩
  let e := hmm.orderIsoOfSurjective m hms
  have hle : lo ≤ hi := h.lt.le
  let η : ℝ → ℝ := fun u => e.symm (projIcc lo hi hle u)
  have hη : ∀ u (hu : u ∈ Icc lo hi), η u = e.symm ⟨u, hu⟩ := fun u hu => by simp only [η, projIcc_of_mem _ hu]
  refine ⟨θ, η, hθc, continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc), hθm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    rw [hη u hu, hη v hv]
    exact e.symm.strictMono (show (⟨u, hu⟩ : Icc lo hi) < ⟨v, hv⟩ from huv)
  · intro t ht; rw [hθ t ht]; exact (m _).2
  · intro u hu; rw [hη u hu]; exact (e.symm _).2
  · intro t ht
    have h2 : θ t ∈ Icc lo hi := by rw [hθ t ht]; exact (m _).2
    rw [hη _ h2]
    have h3 : (⟨θ t, h2⟩ : Icc lo hi) = e ⟨t, ht⟩ := Subtype.ext (hθ t ht)
    rw [h3, OrderIso.symm_apply_apply]
  · intro u hu
    have h2 : η u ∈ Icc (0 : ℝ) 1 := by rw [hη u hu]; exact (e.symm _).2
    rw [hθ _ h2]
    have h3 : (⟨η u, h2⟩ : Icc (0 : ℝ) 1) = e.symm ⟨u, hu⟩ := Subtype.ext (hη u hu)
    rw [h3]; exact congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
  · intro t ht; rw [hθ t ht]; exact (hm ⟨t, ht⟩).symm

theorem closed_image (hF : StripChart F W x y) : F '' closure half = closure W := by
  rw [← hF.1.1.1.2.2.1.image_eq]
  exact Subset.antisymm hF.1.1.2.image_closure (closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn hF.1.1.2).isClosed)

theorem inverse_at (hF : StripChart F W x y) {z : Sph} (hz : z ∈ closure half) :
    InverseOn F (closure half) (F z) = z := by
  have hs := Classical.epsilon_spec (show ∃ w, w ∈ closure half ∧ F w = F z from ⟨z, hz, rfl⟩)
  exact hF.2 hs.1 hz hs.2

theorem inverse_continuous (hF : StripChart F W x y) : ContinuousOn (InverseOn F (closure half)) (closure W) := by
  rw [← closed_image hF]
  exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hF.1.1.2 hF.2

theorem pole_off (hW : W ⊆ half) : pole ∉ W := fun h => N17_2Comp.pole_not_mem_half (hW h)

variable {A' A : Side → Curve} {lo hi : Side → ℝ} {θ η : Side → ℝ → ℝ}

theorem push_up (hF : StripChart F W x y) (hW : W ⊆ half) (h : ∀ σ, Arc F W (A' σ) (A σ) (lo σ) (hi σ))
    (hc : ∀ σ, Clocks F (A' σ) (A σ) (lo σ) (hi σ) (θ σ) (η σ)) : Push F half A' A (fun _ => 0) (fun _ => 1) θ where
  sub := Subset.rfl
  cont := hF.1.1.2
  inj := hF.2
  maps := fun _ hz => hW (hF.1.1.1.2.2.1.mapsTo hz)
  opens _ hS ho := N17_2Comp.isOpen_image (pole_off hW) hF ho hS
  diff := (S13C0.chart_fin hF.1 (pole_off hW)).2.1.mono fun _ hz => S13C0.pt_mem.1 hz
  only _ t ht _ := ht
  clock σ := (hc σ).c
  mono σ := (hc σ).m
  into σ t ht := Icc_subset_Icc (h σ).le (h σ).le' ((hc σ).t ht)
  run σ := (hc σ).run
  back σ t ht hm := by
    rw [hF.1.1.1.2.2.1.image_eq] at hm
    have ht' := (h σ).only t ht (subset_closure hm)
    have h1 := (hc σ).t' ht'
    exact ⟨η σ t, h1, (h σ).sub (mem_image_of_mem _ h1), by rw [(hc σ).run _ h1, (hc σ).inv' t ht']⟩

theorem push_down (hF : StripChart F W x y) (hW : W ⊆ half) (h : ∀ σ, Arc F W (A' σ) (A σ) (lo σ) (hi σ))
    (hc : ∀ σ, Clocks F (A' σ) (A σ) (lo σ) (hi σ) (θ σ) (η σ)) :
    Push (InverseOn F (closure half)) W A A' lo hi η where
  sub := hW
  cont := inverse_continuous hF
  inj := by
    rw [← closed_image hF]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [inverse_at hF hz, inverse_at hF hw] at e; rw [e]
  maps := by
    rw [← hF.1.1.1.2.2.1.image_eq]
    rintro _ ⟨z, hz, rfl⟩
    rw [inverse_at hF (subset_closure hz)]; exact hz
  opens S hS ho := by
    have e : InverseOn F (closure half) '' S = half ∩ F ⁻¹' S := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hF.1.1.1.2.2.1.surjOn (hS hw)
        rw [inverse_at hF (subset_closure hz)]; exact ⟨hz, hw⟩
      · rintro ⟨hz, hw⟩; exact ⟨F z, hw, inverse_at hF (subset_closure hz)⟩
    rw [e]
    exact hF.1.1.1.2.2.2.1.isOpen_inter_preimage region_half.1 ho
  diff := by
    obtain ⟨l1, d1, b1⟩ := S13C0.chart_fin hF.1 (pole_off hW)
    have hi := N79_1Ring.differentiableOn_invFunOn QuantumZipper.isOpen_H d1 b1.injOn
    rw [show localCoord F '' QuantumZipper.H = pt ⁻¹' W from b1.image_eq] at hi
    refine hi.congr fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := b1.surjOn hw
    have e1 : Function.invFunOn (localCoord F) QuantumZipper.H (localCoord F z) = z := b1.injOn.leftInvOn_invFunOn hz
    refine Eq.trans ?_ e1.symm
    show value (InverseOn F (closure half) (pt (localCoord F z))) = z
    rw [← l1 z hz, inverse_at hF (subset_closure (S13C0.pt_mem.2 hz))]; rfl
  only σ := (h σ).only
  clock σ := (hc σ).c'
  mono σ := (hc σ).m'
  into σ := (hc σ).t'
  run σ t ht := by
    have h1 := (hc σ).t' ht
    have h2 := (hc σ).run _ h1
    rw [(hc σ).inv' t ht] at h2
    rw [← h2, inverse_at hF ((h σ).sub (mem_image_of_mem _ h1))]
  back σ t ht _ := by
    have h1 : (A' σ).run t ∈ closure half := (h σ).sub (mem_image_of_mem _ ht)
    have h2 := (hc σ).run t ht
    refine ⟨θ σ t, Icc_subset_Icc (h σ).le (h σ).le' ((hc σ).t ht), ?_, ?_⟩
    · rw [← h2, ← closed_image hF]; exact mem_image_of_mem _ h1
    · rw [← h2, inverse_at hF h1]

/-- A piece between the inner walls is a piece between the walls `A`. -/
theorem up (hF : StripChart F W x y) (hW : W ⊆ half) (h : ∀ σ, Arc F W (A' σ) (A σ) (lo σ) (hi σ)) {p : Piece}
    (hp : IsPiece half A' p) : ∃ p', IsPiece half A p' ∧ p'.U = F '' p.U := by
  choose θ η hc using fun σ => (h σ).clocks hF
  have hsub : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  exact ⟨_, (push_up hF hW h hc).piece hp hsub, rfl⟩

/-- A piece between the walls `A` in `W`, read in the chart `F`, is a piece between the inner walls. -/
theorem exists_down (hF : StripChart F W x y) (hW : W ⊆ half) (h : ∀ σ, Arc F W (A' σ) (A σ) (lo σ) (hi σ)) :
    ∃ D : Piece → Piece, (∀ p, IsPiece half A p → p.U ⊆ W → IsPiece half A' (D p) ∧ F '' (D p).U = p.U ∧
        EqOn p.F (F ∘ (D p).F) (closure half) ∧ ∀ σ, p.a σ ∈ Ico (lo σ) (hi σ)) ∧
      ∀ p p', IsPiece half A p → IsPiece half A p' → p.U ⊆ W → p'.U ⊆ W → ∀ σ, ((D p).a σ < (D p').a σ ↔ p.a σ < p'.a σ) := by
  choose θ η hc using fun σ => (h σ).clocks hF
  have hd := push_down hF hW h hc
  have hinv : ∀ z ∈ closure W, F (InverseOn F (closure half) z) = z := fun z hz => by
    rw [← closed_image hF] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [inverse_at hF hw]
  refine ⟨Push.image (InverseOn F (closure half)) η, fun p hp hU => ⟨hd.piece hp hU, ?_, fun z hz => ?_, fun σ => ?_⟩,
    fun p p' hp hp' hU hU' σ => (hc σ).m'.lt_iff_lt (hd.times hp hU σ).1 (hd.times hp' hU' σ).1⟩
  · show F '' (InverseOn F (closure half) '' p.U) = p.U
    rw [image_image]
    exact (image_congr fun z hz => hinv z (subset_closure (hU hz))).trans (image_id' _)
  · exact (hinv _ (closure_mono hU (Push.chart_closure (hp.2 .left).1 hz))).symm
  · obtain ⟨h1, h2⟩ := hd.times hp hU σ
    exact ⟨h1.1, (hp.2 σ).2.2.1.trans_le h2.2⟩

end MoT.S13S1
