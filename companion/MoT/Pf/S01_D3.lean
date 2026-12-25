import MoT.Pf.S01_D1
import MoT.Pf.S01_M1
import MoT.Pf.S01_M4

/-!
# The classes on the collapsed sphere do not separate

A class off the boundary is a vertical, or a maximal horizontal segment together with the at most
three verticals which reach it. Its image is an arc, or arcs joined one at a time at single points,
so that neither arcs nor Janiszewski's property let it separate two points.
-/

open Set Function Topology MoT.Top MoT.Top.Moore MoT.Pf.S01_D1
open scoped unitInterval

namespace MoT.Pf.S01_D3

variable {T : ℝ} {x y : ℝ → ℝ} {C : ℝ}

/-- Arcs do not separate the sphere. -/
theorem arc_off_S2 {A : Set S2} {p q a b : S2} (hA : IsArc A p q) (ha : a ∉ A) (hb : b ∉ A) :
    Off A a b := by
  have hs : ∀ a : S2, {b | (⊥ : Setoid S2) a b} = {a} := fun a => by
    ext b
    exact ⟨fun h => (Eq.symm h : b = a), fun h => (Eq.symm h : a = b)⟩
  have h₀ : SphereLike (Quotient (⊥ : Setoid S2)) :=
    MoT.Pf.S01_M1.sphereLike_quotient ⊥ isClosed_diagonal (fun a => hs a ▸ isConnected_singleton)
      (fun a => hs a ▸ MoT.Pf.S01_M1.isConnected_compl_point a)
  let e : S2 ≃ₜ Quotient (⊥ : Setoid S2) :=
    { toFun := Quotient.mk ⊥
      invFun := Quotient.lift id fun _ _ h => h
      left_inv := fun _ => rfl
      right_inv := fun z => by
        obtain ⟨w, rfl⟩ := Quotient.mk_surjective z
        rfl
      continuous_toFun := continuous_quotient_mk'
      continuous_invFun := continuous_id.quotient_lift _ }
  obtain ⟨γ, hγc, hγi, h0, h1, hr⟩ := hA
  have hA' : IsArc (e '' A) (e p) (e q) :=
    ⟨e ∘ γ, e.continuous.comp hγc, e.injective.comp hγi, by simp [h0], by simp [h1],
      by rw [range_comp, hr]⟩
  have key := MoT.Pf.S01_M4.SphereLike.arc_off h₀ hA' (a := e a) (b := e b)
    (e.injective.mem_set_image.not.2 ha) (e.injective.mem_set_image.not.2 hb)
  have himg := e.image_connectedComponentIn (s := Aᶜ) ha
  rw [image_compl_eq e.bijective] at himg
  unfold Off at key ⊢
  rw [← himg] at key
  exact e.injective.mem_set_image.1 key

/-- A compact set of times containing an interval has a largest interval about it. -/
theorem exists_max {G : Set ℝ} (hG : IsCompact G) {a0 b0 : ℝ} (hab : a0 ≤ b0)
    (hsub : Icc a0 b0 ⊆ G) :
    ∃ A B, Icc a0 b0 ⊆ Icc A B ∧ Icc A B ⊆ G ∧
      ∀ a b, Icc a b ⊆ G → (Icc a b ∩ Icc A B).Nonempty → Icc a b ⊆ Icc A B := by
  have ha0 : a0 ∈ G := hsub (left_mem_Icc.2 hab)
  set K := connectedComponentIn G a0 with hK
  have haK : a0 ∈ K := mem_connectedComponentIn ha0
  have hKG : K ⊆ G := connectedComponentIn_subset _ _
  have hKcl : IsClosed K := by
    refine closure_subset_iff_isClosed.1 ?_
    exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure haK) (closure_minimal hKG hG.isClosed)
  have e : K = Icc (sInf K) (sSup K) := eq_Icc_of_connected_compact
    ⟨⟨a0, haK⟩, isPreconnected_connectedComponentIn⟩ (hG.of_isClosed_subset hKcl hKG)
  refine ⟨sInf K, sSup K, e ▸ isPreconnected_Icc.subset_connectedComponentIn
    (left_mem_Icc.2 hab) hsub, e ▸ hKG, fun a b h hne => ?_⟩
  rw [← e] at hne ⊢
  obtain ⟨z, hz, hzK⟩ := hne
  exact subset_union_left.trans ((isPreconnected_Icc.union z hz hzK
    isPreconnected_connectedComponentIn).subset_connectedComponentIn (Or.inr haK)
      (union_subset h hKG))

/-- A segment at level `k` extends to a largest one. -/
theorem exists_max_horiz (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) {a0 b0 k : ℝ}
    (hH : Horiz T x y C a0 b0 k) (hab : a0 < b0) :
    ∃ A B, Horiz T x y C A B k ∧ Icc a0 b0 ⊆ Icc A B ∧
      ∀ a b, Horiz T x y C a b k → (Icc a b ∩ Icc A B).Nonempty → Icc a b ⊆ Icc A B := by
  have bounds : ∀ {G : Set ℝ}, G ⊆ Icc 0 T → ∀ {A B : ℝ}, Icc a0 b0 ⊆ Icc A B → Icc A B ⊆ G →
      0 ≤ A ∧ A ≤ B ∧ B ≤ T := by
    intro G hG A B h1 h2
    have hAB : A ≤ B := (h1 (left_mem_Icc.2 hab.le)).1.trans (h1 (left_mem_Icc.2 hab.le)).2
    exact ⟨(hG (h2 (left_mem_Icc.2 hAB))).1, hAB, (hG (h2 (right_mem_Icc.2 hAB))).2⟩
  have hlt : ∀ u ∈ Icc 0 T, k ≤ x u → C - y u ≤ k → False := fun u hu h1 h2 => by
    linarith [hC u hu]
  rcases hH with ⟨ha, -, hb, hk, hx⟩ | ⟨ha, -, hb, hk, hy⟩
  · have hG : IsCompact (Icc 0 T ∩ x ⁻¹' Ici k) := isCompact_Icc.of_isClosed_subset
      (h.contx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨A, B, h1, h2, h3⟩ := exists_max hG hab.le fun u hu =>
      ⟨Icc_subset_Icc ha hb hu, hx u hu⟩
    obtain ⟨b1, b2, b3⟩ := bounds inter_subset_left h1 h2
    refine ⟨A, B, Or.inl ⟨b1, b2, b3, hk, fun u hu => (h2 hu).2⟩, h1, fun a b hH' hne => ?_⟩
    rcases hH' with ⟨ha', -, hb', -, hx'⟩ | ⟨ha', -, hb', -, hy'⟩
    · exact h3 a b (fun u hu => ⟨Icc_subset_Icc ha' hb' hu, hx' u hu⟩) hne
    · obtain ⟨z, hz, hzAB⟩ := hne
      exact (hlt z (h2 hzAB).1 (h2 hzAB).2 (hy' z hz)).elim
  · have hG : IsCompact (Icc 0 T ∩ (fun u => C - y u) ⁻¹' Iic k) := isCompact_Icc.of_isClosed_subset
      ((continuousOn_const.sub h.conty).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
    obtain ⟨A, B, h1, h2, h3⟩ := exists_max hG hab.le fun u hu =>
      ⟨Icc_subset_Icc ha hb hu, hy u hu⟩
    obtain ⟨b1, b2, b3⟩ := bounds inter_subset_left h1 h2
    refine ⟨A, B, Or.inr ⟨b1, b2, b3, hk, fun u hu => (h2 hu).2⟩, h1, fun a b hH' hne => ?_⟩
    rcases hH' with ⟨ha', -, hb', -, hx'⟩ | ⟨ha', -, hb', -, hy'⟩
    · obtain ⟨z, hz, hzAB⟩ := hne
      exact (hlt z (h2 hzAB).1 (hx' z hz) (h2 hzAB).2).elim
    · exact h3 a b (fun u hu => ⟨Icc_subset_Icc ha' hb' hu, hy' u hu⟩) hne

/-- A segment which reaches `p` on its vertical meets that vertical. -/
theorem onv {a b k : ℝ} {p : ℝ × ℝ} (hpv : p ∈ vert x y C p.1) (hm : Meets x y C a b k p) :
    p.1 ∈ Icc a b ∧ (p.1, k) ∈ vert x y C p.1 := by
  rcases hm with ⟨hpa, hpk : p.2 = k⟩ | ⟨s, hs, hps, hsk⟩
  · refine ⟨hpa, ?_⟩
    have : (p.1, k) = p := Prod.ext rfl hpk.symm
    exact this.symm ▸ hpv
  · have e : p.1 = s := hps.1
    exact ⟨e.symm ▸ hs, e.symm ▸ hsk⟩

/-- All that is in the class of `p` reaches the largest segment which `p` reaches. -/
theorem meets_of_class (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) {A B k : ℝ}
    (hH : Horiz T x y C A B k) (hAB : A < B)
    (hmax : ∀ a b, Horiz T x y C a b k → (Icc a b ∩ Icc A B).Nonempty → Icc a b ⊆ Icc A B)
    {p q : ℝ × ℝ} (hp : p.1 ∈ Ioo 0 T) (hmp : Meets x y C A B k p) (hc : Class T x y C p q) :
    Meets x y C A B k q := by
  have vertical : ∀ s, p ∈ vert x y C s → q ∈ vert x y C s → Meets x y C A B k q := by
    intro s hps hqs
    obtain rfl : p.1 = s := hps.1
    obtain ⟨h1, h2⟩ := onv hps hmp
    exact Or.inr ⟨p.1, h1, hqs, h2⟩
  rcases hc with ⟨s, -, hps, hqs⟩ | ⟨a, b, k', hH', hmp', hmq⟩
  · exact vertical s hps hqs
  by_cases hab : a < b
  swap
  · have hone : ∀ u ∈ Icc a b, u = a := fun u hu => le_antisymm (hu.2.trans (not_lt.1 hab)) hu.1
    have pt : ∀ z : ℝ × ℝ, z ∈ hseg a b k' → z = (a, k') := fun z hz =>
      Prod.ext (hone _ hz.1) hz.2
    rcases hmq with hq | ⟨s, hs, hqs, hsk⟩
    · rcases hmp' with hp' | ⟨s, hs, hps, hsk⟩
      · rw [pt q hq, ← pt p hp']
        exact hmp
      · exact vertical s hps (by rw [pt q hq, ← hone s hs]; exact hsk)
    · rcases hmp' with hp' | ⟨s', hs', hps, -⟩
      · have : p = (s, k') := by rw [pt p hp', hone s hs]
        exact vertical s (this ▸ hsk) hqs
      · exact vertical s ((hone s' hs').trans (hone s hs).symm ▸ hps) hqs
  -- both segments are nondegenerate
  have join : ∀ z : ℝ, z ∈ Icc a b → z ∈ Icc A B → k' = k → Meets x y C A B k q := by
    rintro z hz hz' rfl
    exact meets_mono (hmax a b hH' ⟨z, hz, hz'⟩) hmq
  by_cases hdir : p ∈ hseg A B k ∧ p ∈ hseg a b k'
  · exact join p.1 hdir.2.1 hdir.1.1 (hdir.2.2.symm.trans hdir.1.2)
  have hpv : p ∈ vert x y C p.1 := by
    rcases hmp with h1 | ⟨s, -, hps, -⟩
    · rcases hmp' with h2 | ⟨s, -, hps, -⟩
      · exact absurd ⟨h1, h2⟩ hdir
      · obtain rfl : p.1 = s := hps.1
        exact hps
    · obtain rfl : p.1 = s := hps.1
      exact hps
  obtain ⟨hta, htk⟩ := onv hpv hmp
  obtain ⟨hta', htk'⟩ := onv hpv hmp'
  have ends : ∀ a b k, Horiz T x y C a b k → p.1 ∈ Icc a b → (p.1, k) ∈ vert x y C p.1 →
      (LowerHoriz T x a b k ∧ k = x p.1) ∨ (UpperHoriz T y C a b k ∧ k = C - y p.1) := by
    rintro a b k (hL | hU) hta htk
    · exact Or.inl ⟨hL, le_antisymm (hL.2.2.2.2 _ hta) htk.2.1⟩
    · exact Or.inr ⟨hU, le_antisymm htk.2.2 (hU.2.2.2.2 _ hta)⟩
  have two := (MoT.Pf.S01_D0.GoodPair.lemma_1_2 h hC).1 p.1 hp
  rcases ends A B k hH hta htk with ⟨hL, e⟩ | ⟨hU, e⟩ <;>
    rcases ends a b k' hH' hta' htk' with ⟨hL', e'⟩ | ⟨hU', e'⟩
  · exact join p.1 hta' hta (e'.trans e.symm)
  · exact (two ⟨⟨A, B, k, hAB, hL, hta, e.symm⟩, ⟨a, b, k', hab, hU', hta', e'.symm⟩⟩).elim
  · exact (two ⟨⟨a, b, k', hab, hL', hta', e'.symm⟩, ⟨A, B, k, hAB, hU, hta, e.symm⟩⟩).elim
  · exact join p.1 hta' hta (e'.trans e.symm)

theorem vert_eq_segment {t : ℝ} (ht : x t ≤ C - y t) :
    vert x y C t = segment ℝ (t, x t) (t, C - y t) := by
  rw [← Prod.image_mk_segment_right, segment_eq_Icc ht, vert, singleton_prod]

theorem hseg_eq_segment {a b k : ℝ} (hab : a ≤ b) : hseg a b k = segment ℝ (a, k) (b, k) := by
  rw [← Prod.image_mk_segment_left, segment_eq_Icc hab, hseg, prod_singleton]

/-- The points of one step lie on a connected set of points one step from its first end. -/
theorem exists_seg (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) {a b : ℝ × ℝ}
    (hab : Joined T x y C a b) : ∃ S ⊆ Rect T C, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧
      ∀ c ∈ S, Joined T x y C a c := by
  rcases hab with ⟨t, ht, ha, hb⟩ | ⟨c, d, k, hH, ha, hb⟩
  · exact ⟨vert x y C t, vert_subset h ht, isPreconnected_singleton.prod isPreconnected_Icc, ha, hb,
      fun c hc => Or.inl ⟨t, ht, ha, hc⟩⟩
  · refine ⟨hseg c d k, ?_, isPreconnected_Icc.prod isPreconnected_singleton, ha, hb,
      fun e he => Or.inr ⟨c, d, k, hH, ha, he⟩⟩
    rintro z ⟨hz1, hz2 : z.2 = k⟩
    have hzT := seg_subset hH hz1
    refine ⟨hzT, ?_⟩
    have hx0 := x_nonneg h hzT
    have hy0 := y_nonneg h hzT
    have hlt := hC _ hzT
    rw [hz2]
    rcases hH with ⟨-, -, -, hk, hx⟩ | ⟨-, -, -, hk, hy⟩
    · exact ⟨hk, by linarith [hx _ hz1]⟩
    · exact ⟨by linarith [hy _ hz1], hk⟩

/-- **D3.** A class in the open rectangle is an arc, or the union of a horizontal segment with at
most three verticals; its image on the sphere is connected and does not separate, and the same is
true of the boundary point. -/
theorem GoodPair.classes (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C)
    {f : Rect T C → S2} (hf : Continuous f) (hs : Function.Surjective f)
    (hff : ∀ p q, f p = f q ↔ p = q ∨ (p.1 ∈ bdryRect T C ∧ q.1 ∈ bdryRect T C)) (p : Rect T C) :
    IsConnected (f '' {q | matingSetoid T x y C p q}) ∧
      IsConnected (f '' {q | matingSetoid T x y C p q})ᶜ := by
  have hT := h.pos.le
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hC0 : 0 < C := by
    have := hC 0 h0T
    rwa [h.x0, h.y0, add_zero] at this
  by_cases hp : p.1 ∈ bdryRect T C
  · have hcl : f '' {q | matingSetoid T x y C p q} = {f p} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨p, (matingSetoid T x y C).refl' p, rfl⟩)
      rintro _ ⟨q, hq, rfl⟩
      have hqb : q.1 ∈ bdryRect T C := by
        rcases (MoT.Pf.S01_D1.GoodPair.rel_iff h hC p q).1 hq with ⟨-, hq⟩ | ⟨r, s, h1, h2, h3⟩
        · exact hq
        exact bdry_of_joined h hC q.2 h3 (bdry_of_joined h hC s.2 h2
          (bdry_of_joined h hC r.2 h1 hp))
      exact (hff _ _).2 (Or.inr ⟨hqb, hp⟩)
    rw [hcl]
    exact ⟨isConnected_singleton, MoT.Pf.S01_M1.isConnected_compl_point _⟩
  -- a point off the boundary
  have nb : ∀ {a b : ℝ × ℝ}, a ∈ Rect T C → Joined T x y C a b → a ∉ bdryRect T C →
      b ∉ bdryRect T C := fun ha hj hna hb => hna (bdry_of_joined h hC ha (joined_symm hj) hb)
  have hclass : ∀ q : Rect T C, matingSetoid T x y C p q ↔
      q.1 ∉ bdryRect T C ∧ Class T x y C p q := by
    intro q
    constructor
    · intro hq
      rcases (MoT.Pf.S01_D1.GoodPair.rel_iff h hC p q).1 hq with ⟨hpb, -⟩ | ⟨r, s, h1, h2, h3⟩
      · exact absurd hpb hp
      have hr := nb p.2 h1 hp
      have hs' := nb r.2 h2 hr
      exact ⟨nb s.2 h3 hs', class_trans h hC r.2 hr (class_of_joined h1)
        (class_trans h hC s.2 hs' (class_of_joined h2) (class_of_joined h3))⟩
    · rintro ⟨-, hc⟩
      obtain ⟨r, hr, s, hs', h1⟩ := chain_of_class h p.2 q.2 hc
      exact (MoT.Pf.S01_D1.GoodPair.rel_iff h hC p q).2 (Or.inr ⟨⟨r, hr⟩, ⟨s, hs'⟩, h1⟩)
  set K : Set (Rect T C) := {q | matingSetoid T x y C p q} with hK
  refine ⟨IsConnected.image ?_ f hf.continuousOn, ?_⟩
  · refine ⟨⟨p, (matingSetoid T x y C).refl' p⟩, isPreconnected_of_forall p fun q hq => ?_⟩
    rcases (MoT.Pf.S01_D1.GoodPair.rel_iff h hC p q).1 hq with ⟨hpb, -⟩ | ⟨r, s, h1, h2, h3⟩
    · exact absurd hpb hp
    obtain ⟨S1, s1, c1, a1, b1, j1⟩ := exists_seg h hC h1
    obtain ⟨S2', s2, c2, a2, b2, j2⟩ := exists_seg h hC h2
    obtain ⟨S3, s3, c3, a3, b3, j3⟩ := exists_seg h hC h3
    have hU : S1 ∪ S2' ∪ S3 ⊆ Rect T C := union_subset (union_subset s1 s2) s3
    refine ⟨Subtype.val ⁻¹' (S1 ∪ S2' ∪ S3), ?_, Or.inl (Or.inl a1), Or.inr b3, ?_⟩
    · have go : ∀ a b : Rect T C, matingSetoid T x y C p a → Joined T x y C a b →
          matingSetoid T x y C p b := fun a b ha hab => Setoid.trans' _ ha (.rel _ _ hab)
      rintro z ((hz | hz) | hz)
      · exact go p z ((matingSetoid T x y C).refl' p) (j1 _ hz)
      · exact go r z (go p r ((matingSetoid T x y C).refl' p) h1) (j2 _ hz)
      · exact go s z (go r s (go p r ((matingSetoid T x y C).refl' p) h1) h2) (j3 _ hz)
    · refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hU]
      exact (c1.union _ b1 a2 c2).union _ (Or.inr b2) a3 c3
  -- the complement
  set F : Set (ℝ × ℝ) → Set S2 := fun S => f '' (Subtype.val ⁻¹' S) with hF
  have hinj : ∀ q q' : Rect T C, q.1 ∉ bdryRect T C → f q = f q' → q = q' := fun q q' hq e =>
    ((hff q q').1 e).resolve_right fun c => hq c.1
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Rect T C := ⟨h0T, left_mem_Icc.2 hC0.le⟩
  have hne : ((f '' K)ᶜ).Nonempty := by
    refine ⟨f ⟨_, h00⟩, ?_⟩
    rintro ⟨q, hq, e⟩
    have hqn := ((hclass q).1 hq).1
    rw [hinj q _ hqn e] at hqn
    exact hqn ⟨h00, Or.inl rfl⟩
  have hclosedF : ∀ S : Set (ℝ × ℝ), IsClosed S → IsClosed (F S) := by
    intro S hS
    have : CompactSpace (Rect T C) :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    exact ((hS.preimage continuous_subtype_val).isCompact.image hf).isClosed
  -- the image of a segment off the boundary is an arc
  have harc : ∀ v w : ℝ × ℝ, v ≠ w → segment ℝ v w ⊆ Rect T C →
      (∀ z ∈ segment ℝ v w, z ∉ bdryRect T C) → ∀ a b, a ∉ F (segment ℝ v w) →
      b ∉ F (segment ℝ v w) → Off (F (segment ℝ v w)) a b := by
    intro v w hvw hsub hoff a b ha hb
    have hmem : ∀ u : I, AffineMap.lineMap v w (u : ℝ) ∈ segment ℝ v w := fun u => by
      rw [segment_eq_image_lineMap]
      exact ⟨u, u.2, rfl⟩
    set γ : I → Rect T C := fun u => ⟨AffineMap.lineMap v w (u : ℝ), hsub (hmem u)⟩ with hγ
    have hγc : Continuous γ :=
      (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
    have hγi : Injective (f ∘ γ) := by
      intro u u' e
      have := hinj _ _ (hoff _ (hmem u)) e
      exact Subtype.ext (AffineMap.lineMap_injective ℝ hvw (congrArg Subtype.val this))
    refine arc_off_S2 (p := f (γ 0)) (q := f (γ 1))
      ⟨f ∘ γ, hf.comp hγc, hγi, rfl, rfl, ?_⟩ ha hb
    rw [range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact hmem u
    · intro hz
      have hz' : z.1 ∈ segment ℝ v w := hz
      rw [segment_eq_image_lineMap] at hz'
      obtain ⟨u, hu, e⟩ := hz'
      exact ⟨⟨u, hu⟩, Subtype.ext e⟩
  have hxy : ∀ t ∈ Icc 0 T, x t < C - y t := fun t ht => by linarith [hC t ht]
  have voff : ∀ t ∈ Ioo 0 T, ∀ z ∈ vert x y C t, z ∉ bdryRect T C := by
    rintro t ht z ⟨hz1, hz2⟩ ⟨-, hb⟩
    obtain rfl : z.1 = t := hz1
    have hx := h.xpos _ ht
    have hy := h.ypos _ ht
    rcases hb with hb | hb | hb | hb
    · exact ht.1.ne' hb
    · exact ht.2.ne hb
    · linarith [hz2.1]
    · linarith [hz2.2]
  have varc : ∀ t ∈ Ioo 0 T, ∀ a b, a ∉ F (vert x y C t) → b ∉ F (vert x y C t) →
      Off (F (vert x y C t)) a b := by
    intro t ht a b
    have htT := Ioo_subset_Icc_self ht
    rw [vert_eq_segment (hxy t htT).le]
    refine harc _ _ (fun e => (hxy t htT).ne (congrArg Prod.snd e)) ?_ ?_ a b
    · rw [← vert_eq_segment (hxy t htT).le]
      exact vert_subset h htT
    · rw [← vert_eq_segment (hxy t htT).le]
      exact voff t ht
  have hp1 : p.1.1 ∈ Ioo 0 T :=
    ⟨lt_of_le_of_ne p.2.1.1 fun e => hp ⟨p.2, Or.inl e.symm⟩,
      lt_of_le_of_ne p.2.1.2 fun e => hp ⟨p.2, Or.inr (Or.inl e)⟩⟩
  refine ⟨hne, isPreconnected_of_forall_pair fun a ha b hb => ?_⟩
  refine ⟨connectedComponentIn (f '' K)ᶜ a, connectedComponentIn_subset _ _,
    mem_connectedComponentIn ha, ?_, isPreconnected_connectedComponentIn⟩
  show Off (f '' K) a b
  by_cases hbar : ∃ a0 b0 k, a0 < b0 ∧ Horiz T x y C a0 b0 k ∧ Meets x y C a0 b0 k p.1
  swap
  · -- the class is a vertical
    have nobar : ∀ a0 b0 k, a0 < b0 → Horiz T x y C a0 b0 k → p.1.1 ∈ Icc a0 b0 → p.1.2 = k →
        False := fun a0 b0 k h1 h2 h3 h4 => hbar ⟨a0, b0, k, h1, h2, Or.inl ⟨h3, h4⟩⟩
    have near : ∀ P : ℝ → Prop, (∀ᶠ u in 𝓝 p.1.1, P u) →
        ∃ a0 b0, a0 < b0 ∧ p.1.1 ∈ Icc a0 b0 ∧ 0 ≤ a0 ∧ b0 ≤ T ∧ ∀ u ∈ Icc a0 b0, P u := by
      intro P hP
      obtain ⟨l, r, hlr, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.1 (Filter.inter_mem hP (Ioo_mem_nhds hp1.1 hp1.2))
      obtain ⟨a0, hla, hap⟩ := exists_between hlr.1
      obtain ⟨b0, hpb, hbr⟩ := exists_between hlr.2
      have hin : ∀ u ∈ Icc a0 b0, u ∈ Ioo l r := fun u hu =>
        ⟨hla.trans_le hu.1, hu.2.trans_lt hbr⟩
      exact ⟨a0, b0, hap.trans hpb, ⟨hap.le, hpb.le⟩,
        (hsub (hin a0 (left_mem_Icc.2 (hap.trans hpb).le))).2.1.le,
        (hsub (hin b0 (right_mem_Icc.2 (hap.trans hpb).le))).2.2.le, fun u hu => (hsub (hin u
            hu)).1⟩
    have hIcc : Icc 0 T ∈ 𝓝 p.1.1 := Icc_mem_nhds hp1.1 hp1.2
    have hpv : p.1 ∈ vert x y C p.1.1 := by
      refine ⟨rfl, not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
      · obtain ⟨a0, b0, hab, hmem, ha, hb, hP⟩ := near (fun u => p.1.2 < x u)
          ((h.contx.continuousAt hIcc).eventually (lt_mem_nhds hlt))
        exact nobar a0 b0 p.1.2 hab
          (Or.inl ⟨ha, hab.le, hb, p.2.2.1, fun u hu => (hP u hu).le⟩) hmem rfl
      · obtain ⟨a0, b0, hab, hmem, ha, hb, hP⟩ := near (fun u => C - y u < p.1.2)
          (((continuousAt_const.sub (h.conty.continuousAt hIcc))).eventually (gt_mem_nhds hlt))
        exact nobar a0 b0 p.1.2 hab
          (Or.inr ⟨ha, hab.le, hb, p.2.2.2, fun u hu => (hP u hu).le⟩) hmem rfl
    have hKv : K = Subtype.val ⁻¹' vert x y C p.1.1 := by
      ext q
      constructor
      · intro hq
        obtain ⟨-, hc⟩ := (hclass q).1 hq
        show q.1 ∈ vert x y C p.1.1
        rcases hc with ⟨s, -, hps, hqs⟩ | ⟨a0, b0, k, hH, hmp, hmq⟩
        · obtain rfl : p.1.1 = s := hps.1
          exact hqs
        have hab : ¬ a0 < b0 := fun hab => hbar ⟨a0, b0, k, hab, hH, hmp⟩
        have hone : ∀ u ∈ Icc a0 b0, u = a0 := fun u hu =>
          le_antisymm (hu.2.trans (not_lt.1 hab)) hu.1
        have hpa : p.1.1 = a0 ∧ (p.1.1, k) ∈ vert x y C p.1.1 := by
          obtain ⟨h1, h2⟩ := onv hpv hmp
          exact ⟨hone _ h1, h2⟩
        rcases hmq with ⟨hqa, hqk : q.1.2 = k⟩ | ⟨s, hs', hqs, -⟩
        · have : q.1 = (p.1.1, k) := Prod.ext ((hone _ hqa).trans hpa.1.symm) hqk
          exact this.symm ▸ hpa.2
        · have : p.1.1 = s := hpa.1.trans (hone s hs').symm
          exact this.symm ▸ hqs
      · intro hq
        exact .rel _ _ (Or.inl ⟨p.1.1, Ioo_subset_Icc_self hp1, hpv, hq⟩)
    rw [hKv] at ha hb ⊢
    exact varc _ hp1 a b ha hb
  -- the class is a segment and the verticals which reach it
  obtain ⟨a0, b0, k, hab0, hH0, hm0⟩ := hbar
  obtain ⟨A, B, hH, hsub0, hmax⟩ := exists_max_horiz h hC hH0 hab0
  have hAB : A < B := (hsub0 (left_mem_Icc.2 hab0.le)).1.trans_lt
    (hab0.trans_le (hsub0 (right_mem_Icc.2 hab0.le)).2)
  have hmp : Meets x y C A B k p.1 := meets_mono hsub0 hm0
  have hABT := seg_subset hH
  have hpx := h.xpos _ hp1
  have hpy := h.ypos _ hp1
  -- the level is strictly inside
  have hk : 0 < k ∧ k < C := by
    have hpk : p.1.2 = k → 0 < k ∧ k < C := by
      intro e
      refine ⟨lt_of_le_of_ne (e ▸ p.2.2.1) fun c => hp ⟨p.2, Or.inr (Or.inr (Or.inl ?_))⟩,
        lt_of_le_of_ne (e ▸ p.2.2.2) fun c => hp ⟨p.2, Or.inr (Or.inr (Or.inr ?_))⟩⟩
      exacts [e.trans c.symm, e.trans c]
    rcases hmp with ⟨-, e⟩ | ⟨s, -, hps, hsk⟩
    · exact hpk e
    obtain rfl : p.1.1 = s := hps.1
    have h1 : x p.1.1 ≤ k := hsk.2.1
    have h2 : k ≤ C - y p.1.1 := hsk.2.2
    exact ⟨by linarith, by linarith⟩
  have hABo : Icc A B ⊆ Ioo 0 T := by
    intro u hu
    have huT := hABT hu
    have hside : u = 0 ∨ u = T → False := by
      intro e
      have h0 : x u = 0 ∧ y u = 0 := by
        rcases e with e | e <;> rw [e]
        exacts [⟨h.x0, h.y0⟩, ⟨h.xT, h.yT⟩]
      rcases hH with ⟨-, -, -, -, hx⟩ | ⟨-, -, -, -, hy⟩
      · linarith [hx u hu, hk.1]
      · linarith [hy u hu, hk.2]
    exact ⟨lt_of_le_of_ne huT.1 fun e => hside (Or.inl e.symm),
      lt_of_le_of_ne huT.2 fun e => hside (Or.inr e)⟩
  have hoffH : ∀ z ∈ hseg A B k, z ∉ bdryRect T C := by
    rintro z ⟨hz1, hz2 : z.2 = k⟩ ⟨-, hb⟩
    have := hABo hz1
    rcases hb with hb | hb | hb | hb
    · exact this.1.ne' hb
    · exact this.2.ne hb
    · exact hk.1.ne' (hz2.symm.trans hb)
    · exact hk.2.ne (hz2.symm.trans hb)
  set V : Set ℝ := {t | t ∈ Icc A B ∧ (t, k) ∈ vert x y C t} with hV
  have hVfin : V.Finite := by
    refine (finite_of_encard_le_coe (k := 3) ((MoT.Pf.S01_D0.GoodPair.lemma_1_2 h hC).2 A B k hAB
      hk.1 hk.2 hH)).subset ?_
    rintro t ⟨h1, h2⟩
    exact ⟨hABT h1, (t, k), h2, h1, rfl⟩
  set U : Finset ℝ → Set (ℝ × ℝ) := fun s => hseg A B k ∪ ⋃ t ∈ s, vert x y C t with hU
  have hKU : K = Subtype.val ⁻¹' U hVfin.toFinset := by
    ext q
    constructor
    · intro hq
      obtain ⟨-, hc⟩ := (hclass q).1 hq
      rcases meets_of_class h hC hH hAB hmax hp1 hmp hc with hm | ⟨s, hs', hqs, hsk⟩
      · exact Or.inl hm
      · exact Or.inr (mem_iUnion₂.2 ⟨s, hVfin.mem_toFinset.2 ⟨hs', hsk⟩, hqs⟩)
    · intro hq
      refine (hclass q).2 ?_
      rcases (hq : q.1 ∈ U hVfin.toFinset) with hq | hq
      · exact ⟨hoffH _ hq, Or.inr ⟨A, B, k, hH, hmp, Or.inl hq⟩⟩
      · obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.1 hq
        obtain ⟨h1, h2⟩ := hVfin.mem_toFinset.1 ht
        exact ⟨voff t (hABo h1) _ hqt, Or.inr ⟨A, B, k, hH, hmp, Or.inr ⟨t, h1, hqt, h2⟩⟩⟩
  rw [hKU] at ha hb ⊢
  change a ∉ F (U hVfin.toFinset) at ha
  change b ∉ F (U hVfin.toFinset) at hb
  show Off (F (U hVfin.toFinset)) a b
  have hmono : ∀ s ⊆ hVfin.toFinset, F (U s) ⊆ F (U hVfin.toFinset) := fun s hs' =>
    image_mono (preimage_mono (union_subset_union_right _ (biUnion_subset_biUnion_left hs')))
  have main : ∀ s ⊆ hVfin.toFinset, Off (F (U s)) a b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro hs'
      have e : U ∅ = segment ℝ (A, k) (B, k) := by
        rw [hU, ← hseg_eq_segment hAB.le]
        simp
      have ha' := fun c => ha (hmono ∅ hs' c)
      have hb' := fun c => hb (hmono ∅ hs' c)
      rw [e] at ha' hb' ⊢
      refine harc _ _ (fun c => hAB.ne (congrArg Prod.fst c)) ?_ ?_ a b ha' hb'
      · rw [← hseg_eq_segment hAB.le]
        rintro z ⟨hz1, hz2 : z.2 = k⟩
        exact ⟨hABT hz1, hz2 ▸ ⟨hk.1.le, hk.2.le⟩⟩
      · rw [← hseg_eq_segment hAB.le]
        exact hoffH
    | insert t s hts ih =>
      intro hs'
      have hs'' : s ⊆ hVfin.toFinset := (Finset.subset_insert _ _).trans hs'
      obtain ⟨htAB, htk⟩ := hVfin.mem_toFinset.1 (hs' (Finset.mem_insert_self _ _))
      have e : F (U (insert t s)) = F (U s) ∪ F (vert x y C t) := by
        simp only [hU, hF, Finset.set_biUnion_insert]
        rw [← image_union, ← preimage_union, union_left_comm, union_comm (vert x y C t)]
      have ha' : a ∉ F (U s) ∪ F (vert x y C t) := e ▸ fun c => ha (hmono _ hs' c)
      have hb' : b ∉ F (U s) ∪ F (vert x y C t) := e ▸ fun c => hb (hmono _ hs' c)
      rw [e]
      have hcv : ∀ t, IsClosed (vert x y C t) := fun t => isClosed_singleton.prod isClosed_Icc
      refine MoT.Pf.S01_M1.jan_S2 (hclosedF _ ?_) (hclosedF _ (hcv t)) ?_ (ih hs'')
        (varc t (hABo htAB) a b (fun c => ha' (Or.inr c)) fun c => hb' (Or.inr c))
      · exact (isClosed_Icc.prod isClosed_singleton).union
          (s.finite_toSet.isClosed_biUnion fun t _ => hcv t)
      -- the two meet at one point only
      refine Set.Subsingleton.isPreconnected ?_
      have one : ∀ z ∈ F (U s) ∩ F (vert x y C t),
          ∃ w : Rect T C, w.1 = (t, k) ∧ f w = z := by
        rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, e⟩⟩
        have hvn := voff t (hABo htAB) _ hv
        obtain rfl := hinj v u hvn e
        refine ⟨v, ?_, e⟩
        have hvt : v.1.1 = t := hv.1
        rcases (hu : v.1 ∈ U s) with hu | hu
        · exact Prod.ext hvt hu.2
        · obtain ⟨t', ht', hvt'⟩ := mem_iUnion₂.1 hu
          have : v.1.1 = t' := hvt'.1
          exact absurd (this.symm.trans hvt ▸ ht') hts
      intro z hz z' hz'
      obtain ⟨w, hw, rfl⟩ := one z hz
      obtain ⟨w', hw', rfl⟩ := one z' hz'
      rw [Subtype.ext (hw.trans hw'.symm)]
  exact main _ Subset.rfl

end MoT.Pf.S01_D3
