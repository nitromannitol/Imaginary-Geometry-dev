import IGBlueprint.Lib.N11_4SqnThk

/-! # Node 11.4, the two strands lie on one face: the crossing in the chart

`Ray`: from the time `s₁` on the path `c` is the image under `φ` of the path `l` on the boundary of the half plane. `tset`: the times of the turns from `N` to `N` off `C`.
`crossing`: two such paths begin on a connected set `M` over `N` and end on a connected set `D` over `C`. Then a strand of each of them from `N` to `C` can be
joined in the half plane off the points over `N` and `C`. Proof: let `K` be the component of the points over `N` and of the turns which holds `M`. After its last
visit of `K` a path goes to `C` before it comes back to `N`. A part of the points over `N` and the turns which is open and closed in it holds `K` and misses the
rest of the two paths; `joined`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- The path `c`, seen on the boundary of the half plane from the time `s₁` on. -/
structure Ray (φ : SphereMap) (N C : Set Sph) (c l : ℝ → Sph) (s₁ : ℝ) : Prop where
  lt : s₁ < 1
  cc : ContinuousOn c (Icc s₁ 1)
  ci : InjOn c (Icc s₁ 1)
  lc : ContinuousOn l (Icc s₁ 1)
  lh : ∀ s ∈ Icc s₁ 1, l s ∈ closure half
  eq : ∀ s ∈ Icc s₁ 1, φ (l s) = c s
  inN : c s₁ ∈ N
  inC : c 1 ∈ C

/-- The times of the turns from `N` to `N` off `C`. -/
def tset (N C : Set Sph) (c : ℝ → Sph) (s₁ : ℝ) : Set ℝ :=
  {s | ∃ r t, s₁ ≤ r ∧ r ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ c r ∈ N ∧ c t ∈ N ∧ ∀ v ∈ Icc s₁ 1, c v ∈ C → v ≤ r ∨ t ≤ v}

/-- `(s, r)` is a strand after which the path does not come back to `K`. -/
structure Tip (N C K F : Set Sph) (c l : ℝ → Sph) (s₁ s r : ℝ) : Prop where
  lo : s₁ ≤ s
  lt : s < r
  hi : r ≤ 1
  inN : c s ∈ N
  inC : c r ∈ C
  off : ∀ v ∈ Ioo s r, c v ∉ N ∪ C ∧ l v ∉ F
  inK : l s ∈ K
  last : ∀ v ∈ Ioc s 1, l v ∉ K

theorem closed_comp {F : Set Sph} (hF : IsClosed F) (x : Sph) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · refine closure_subset_iff_isClosed.1 (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) hF))
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

namespace Ray
variable {φ : SphereMap} {N C : Set Sph} {c l : ℝ → Sph} {s₁ : ℝ} (P : Ray φ N C c l s₁)
include P

theorem pre {S : Set Sph} (hS : IsClosed S) : IsClosed (Icc s₁ 1 ∩ c ⁻¹' S) := P.cc.preimage_isClosed_of_isClosed isClosed_Icc hS

omit P in
theorem tset_sub : tset N C c s₁ ⊆ Icc s₁ 1 := fun _ ⟨_, _, h1, h2, h3, h4, _⟩ => ⟨h1.trans h2, h3.trans h4⟩

omit P in
theorem tset_off (hd : Disjoint N C) {s : ℝ} (h : s ∈ tset N C c s₁) : c s ∉ C := fun k => by
  have hs := Ray.tset_sub h
  obtain ⟨r, t, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases h7 s hs k with h | h
  · exact disjoint_left.1 hd h5 (le_antisymm h h2 ▸ k)
  · exact disjoint_left.1 hd h6 (le_antisymm h h3 ▸ k)

theorem tset_compact (hN : IsClosed N) : IsCompact (tset N C c s₁) := by
  let R : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Icc s₁ 1 ∩ c ⁻¹' N ∧ q.2.2 ∈ Icc s₁ 1 ∩ c ⁻¹' N ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧
    ∀ v ∈ Icc s₁ 1, c v ∈ C → v ≤ q.1 ∨ q.2.2 ≤ v}
  have hR : IsCompact R := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact (Icc s₁ 1 ×ˢ (Icc s₁ 1 ×ˢ Icc s₁ 1))).of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {q : ℝ × ℝ × ℝ | ∀ v ∈ Icc s₁ 1, c v ∈ C → v ≤ q.1 ∨ q.2.2 ≤ v} := by
        simp only [ofPred_forall]
        refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
        exact (isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_snd.snd continuous_const)
      exact ((P.pre hN).preimage continuous_fst).inter (((P.pre hN).preimage continuous_snd.snd).inter
        ((isClosed_le continuous_fst continuous_snd.fst).inter ((isClosed_le continuous_snd.fst continuous_snd.snd).inter h1)))
    · rintro q ⟨h1, h2, h3, h4, -⟩
      exact ⟨h1.1, ⟨h1.1.1.trans h3, h4.trans h2.1.2⟩, h2.1⟩
  have e : tset N C c s₁ = (fun q : ℝ × ℝ × ℝ => q.2.1) '' R := by
    ext s; constructor
    · rintro ⟨r, t, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨(r, s, t), ⟨⟨⟨h1, h2.trans (h3.trans h4)⟩, h5⟩, ⟨⟨h1.trans (h2.trans h3), h4⟩, h6⟩, h2, h3, h7⟩, rfl⟩
    · rintro ⟨⟨r, s, t⟩, ⟨h1, h2, h3, h4, h7⟩, rfl⟩
      exact ⟨r, t, h1.1.1, h3, h4, h2.1.2, h1.2, h2.2, h7⟩
  rw [e]; exact hR.image (by fun_prop)

/-- **The last strand on the component.** -/
theorem tip (hC : IsClosed C) (hd : Disjoint N C) {F : Set Sph} {x : Sph} (hF : IsClosed F) (h1 : l s₁ ∈ connectedComponentIn F x)
    (h2 : l '' tset N C c s₁ ⊆ F) (h3 : ∀ s ∈ Icc s₁ 1, l s ∈ F → c s ∉ C ∧ (c s ∈ N ∨ s ∈ tset N C c s₁)) :
    ∃ s r, Tip N C (connectedComponentIn F x) F c l s₁ s r := by
  set K := connectedComponentIn F x with hK
  have hKF : K ⊆ F := connectedComponentIn_subset _ _
  have s1 : s₁ ∈ Icc s₁ 1 := ⟨le_rfl, P.lt.le⟩
  -- a turn which begins on the component ends there
  have go : ∀ r t, s₁ ≤ r → r ≤ t → t ≤ 1 → c r ∈ N → c t ∈ N → (∀ v ∈ Icc s₁ 1, c v ∈ C → v ≤ r ∨ t ≤ v) → ∀ v ∈ Icc r t, l v ∈ K → l t ∈ K := by
    intro r t hr hrt ht h4 h5 h6 v hv hvK
    have a1 : IsPreconnected (l '' Icc r t) := isPreconnected_Icc.image _ (P.lc.mono (Icc_subset_Icc hr ht))
    have a2 : l '' Icc r t ⊆ F := by
      rintro _ ⟨u, hu, rfl⟩
      exact h2 ⟨u, ⟨r, t, hr, hu.1, hu.2, ht, h4, h5, h6⟩, rfl⟩
    have a3 := a1.subset_connectedComponentIn (show l v ∈ l '' Icc r t from ⟨v, hv, rfl⟩) a2
    rw [hK, connectedComponentIn_eq hvK]
    exact a3 ⟨t, ⟨hrt, le_rfl⟩, rfl⟩
  have hS : IsCompact (Icc s₁ 1 ∩ l ⁻¹' K) := isCompact_Icc.of_isClosed_subset (P.lc.preimage_isClosed_of_isClosed isClosed_Icc (closed_comp hF x)) inter_subset_left
  obtain ⟨s, ⟨s2, s3⟩, s4⟩ := hS.exists_isGreatest ⟨s₁, (⟨s1, h1⟩ : s₁ ∈ Icc s₁ 1 ∩ l ⁻¹' K)⟩
  have hsN : c s ∈ N := by
    rcases (h3 s s2 (hKF s3)).2 with h | ⟨r, t, b1, b2, b3, b4, b5, b6, b7⟩
    · exact h
    · have : t ≤ s := s4 (show t ∈ Icc s₁ 1 ∩ l ⁻¹' K from ⟨⟨b1.trans (b2.trans b3), b4⟩, go r t b1 (b2.trans b3) b4 b5 b6 b7 s ⟨b2, b3⟩ s3⟩)
      rwa [le_antisymm b3 this]
  have s5 : s < 1 := s2.2.lt_of_ne fun e => disjoint_left.1 hd hsN (e ▸ P.inC)
  have hE : IsCompact (Icc s 1 ∩ c ⁻¹' C) :=
    isCompact_Icc.of_isClosed_subset ((P.cc.mono (Icc_subset_Icc s2.1 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc hC) inter_subset_left
  obtain ⟨r, ⟨r1, r2⟩, r3⟩ := hE.exists_isLeast ⟨1, (⟨⟨s5.le, le_rfl⟩, P.inC⟩ : (1 : ℝ) ∈ Icc s 1 ∩ c ⁻¹' C)⟩
  have r4 : s < r := r1.1.lt_of_ne fun e => disjoint_left.1 hd hsN (e ▸ r2)
  have last : ∀ v ∈ Ioc s 1, l v ∉ K := fun v hv k => not_lt.2 (s4 (show v ∈ Icc s₁ 1 ∩ l ⁻¹' K from ⟨⟨s2.1.trans hv.1.le, hv.2⟩, k⟩)) hv.1
  have offC : ∀ v ∈ Ico s r, c v ∉ C := fun v hv k => not_lt.2 (r3 (show v ∈ Icc s 1 ∩ c ⁻¹' C from ⟨⟨hv.1, hv.2.le.trans r1.2⟩, k⟩)) hv.2
  have offN : ∀ v ∈ Ioo s r, c v ∉ N := fun v hv k => by
    refine last v ⟨hv.1, hv.2.le.trans r1.2⟩ (go s v s2.1 hv.1.le (hv.2.le.trans r1.2) hsN k (fun w hw hwC => ?_) s ⟨le_rfl, hv.1.le⟩ s3)
    by_contra q
    push Not at q
    exact offC w ⟨q.1.le, q.2.trans hv.2⟩ hwC
  refine ⟨s, r, s2.1, r4, r1.2, hsN, r2, fun v hv => ⟨fun k => k.elim (offN v hv) (offC v ⟨hv.1.le, hv.2⟩), fun k => ?_⟩, s3, last⟩
  have hv' : v ∈ Icc s₁ 1 := ⟨s2.1.trans hv.1.le, hv.2.le.trans r1.2⟩
  rcases (h3 v hv' k).2 with h | ⟨p, t, b1, b2, b3, b4, b5, b6, b7⟩
  · exact offN v hv h
  · have htr : r ≤ t := not_lt.1 fun q => offN t ⟨hv.1.trans_le b3, q⟩ b6
    rcases b7 r ⟨s2.1.trans r1.1, r1.2⟩ r2 with h | h
    · exact not_lt.2 (h.trans b2) hv.2
    · exact disjoint_left.1 hd b6 (le_antisymm h htr ▸ r2)

end Ray

/-- What the crossing gives on one path: a strand and a time on it. -/
structure Mark (N C : Set Sph) (c : ℝ → Sph) (s₁ s r p : ℝ) : Prop where
  lo : s₁ ≤ s
  mem : p ∈ Ioo s r
  hi : r ≤ 1
  inN : c s ∈ N
  inC : c r ∈ C
  off : ∀ v ∈ Ioo s r, c v ∉ N ∪ C

/-- **The crossing.** -/
theorem crossing {φ : SphereMap} {N C M D : Set Sph} {a b l m : ℝ → Sph} {s₁ s₂ : ℝ} (hφ : ContinuousOn φ (closure half)) (hN : IsClosed N) (hC : IsClosed C)
    (hd : Disjoint N C) (P : Ray φ N C a l s₁) (Q : Ray φ N C b m s₂) (hab : ∀ s ∈ Icc s₁ 1, ∀ t ∈ Icc s₂ 1, a s = b t → a s ∈ C)
    (Mc : IsPreconnected M) (Mh : M ⊆ closure half) (MN : ∀ p ∈ M, φ p ∈ N) (Ml : l s₁ ∈ M) (Mm : m s₂ ∈ M)
    (Dc : IsPreconnected D) (Dh : D ⊆ closure half) (DC : ∀ p ∈ D, φ p ∈ C) (Dl : l 1 ∈ D) (Dm : m 1 ∈ D) :
    ∃ s r p s' r' q, Mark N C a s₁ s r p ∧ Mark N C b s₂ s' r' q ∧
      ∃ Z, IsPreconnected Z ∧ Z ⊆ half ∧ (∀ z ∈ Z, φ z ∉ N ∪ C) ∧ Z ∈ 𝓝[half] (l p) ∧ Z ∈ 𝓝[half] (m q) := by
  set F₀ : Set Sph := closure half ∩ φ ⁻¹' N with hF₀
  set E : Set Sph := closure half ∩ φ ⁻¹' C with hE
  set F : Set Sph := F₀ ∪ l '' tset N C a s₁ ∪ m '' tset N C b s₂ with hF
  have cE : IsClosed E := hφ.preimage_isClosed_of_isClosed isClosed_closure hC
  have cF : IsClosed F := ((hφ.preimage_isClosed_of_isClosed isClosed_closure hN).union ((P.tset_compact hN).image_of_continuousOn (P.lc.mono Ray.tset_sub)).isClosed).union
    ((Q.tset_compact hN).image_of_continuousOn (Q.lc.mono Ray.tset_sub)).isClosed
  have FC : ∀ z ∈ F, φ z ∉ C := by
    rintro z ((h | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact disjoint_left.1 hd h.2
    · rw [P.eq s (Ray.tset_sub hs)]; exact Ray.tset_off hd hs
    · rw [Q.eq s (Ray.tset_sub hs)]; exact Ray.tset_off hd hs
  have s1 : s₁ ∈ Icc s₁ 1 := ⟨le_rfl, P.lt.le⟩
  have s2 : s₂ ∈ Icc s₂ 1 := ⟨le_rfl, Q.lt.le⟩
  have MF : M ⊆ F := fun p hp => Or.inl (Or.inl ⟨Mh hp, MN p hp⟩)
  have MK : M ⊆ connectedComponentIn F (l s₁) := Mc.subset_connectedComponentIn Ml MF
  obtain ⟨s, r, T⟩ := P.tip (x := l s₁) hC hd cF (MK Ml) (fun p hp => Or.inl (Or.inr hp)) fun s hs h => by
    have h0 := FC _ h
    rw [P.eq s hs] at h0
    refine ⟨h0, ?_⟩
    rcases h with (h | ⟨t, ht, e⟩) | ⟨t, ht, e⟩
    · exact Or.inl (P.eq s hs ▸ h.2)
    · have := P.ci (Ray.tset_sub ht) hs (by rw [← P.eq t (Ray.tset_sub ht), ← P.eq s hs, e])
      exact Or.inr (this ▸ ht)
    · exact absurd (hab s hs t (Ray.tset_sub ht) (by rw [← P.eq s hs, ← Q.eq t (Ray.tset_sub ht), e])) h0
  obtain ⟨s', r', T'⟩ := Q.tip (x := l s₁) hC hd cF (MK Mm) (fun p hp => Or.inr hp) fun s hs h => by
    have h0 := FC _ h
    rw [Q.eq s hs] at h0
    refine ⟨h0, ?_⟩
    rcases h with (h | ⟨t, ht, e⟩) | ⟨t, ht, e⟩
    · exact Or.inl (Q.eq s hs ▸ h.2)
    · have e' : a t = b s := by rw [← P.eq t (Ray.tset_sub ht), ← Q.eq s hs, e]
      exact absurd (e' ▸ hab t (Ray.tset_sub ht) s hs e') h0
    · have := Q.ci (Ray.tset_sub ht) hs (by rw [← Q.eq t (Ray.tset_sub ht), ← Q.eq s hs, e])
      exact Or.inr (this ▸ ht)
  obtain ⟨p, hp⟩ := exists_between T.lt
  obtain ⟨q, hq⟩ := exists_between T'.lt
  set K₀ := connectedComponentIn F (l s₁) with hK₀
  have lp : Icc p 1 ⊆ Icc s₁ 1 := Icc_subset_Icc (T.lo.trans hp.1.le) le_rfl
  have lq : Icc q 1 ⊆ Icc s₂ 1 := Icc_subset_Icc (T'.lo.trans hq.1.le) le_rfl
  have lp' : Icc s p ⊆ Icc s₁ 1 := Icc_subset_Icc T.lo (hp.2.le.trans T.hi)
  have lq' : Icc s' q ⊆ Icc s₂ 1 := Icc_subset_Icc T'.lo (hq.2.le.trans T'.hi)
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := split (J := l '' Icc p 1 ∪ m '' Icc q 1) cF
    ((isCompact_Icc.image_of_continuousOn (P.lc.mono lp)).isClosed.union (isCompact_Icc.image_of_continuousOn (Q.lc.mono lq)).isClosed) (MF Ml) (by
      refine disjoint_left.2 ?_
      rintro z hz (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact T.last v ⟨hp.1.trans_le hv.1, hv.2⟩ hz
      · exact T'.last v ⟨hq.1.trans_le hv.1, hv.2⟩ hz)
  have K0F : K₀ ⊆ F := connectedComponentIn_subset _ _
  have p1 : p ≤ 1 := hp.2.le.trans T.hi
  have q1 : q ≤ 1 := hq.2.le.trans T'.hi
  have FE : ∀ z ∈ F, z ∉ E := fun z hz k => FC z hz k.2
  have offl : ∀ v ∈ Ioc s p, l v ∉ (F \ K) ∪ E := fun v hv k => by
    have h := T.off v ⟨hv.1, hv.2.trans_lt hp.2⟩
    refine k.elim (fun k => h.2 k.1) fun k => h.1 (Or.inr ?_)
    rw [← P.eq v (lp' ⟨hv.1.le, hv.2⟩)]; exact k.2
  have offm : ∀ v ∈ Ioc s' q, m v ∉ (F \ K) ∪ E := fun v hv k => by
    have h := T'.off v ⟨hv.1, hv.2.trans_lt hq.2⟩
    refine k.elim (fun k => h.2 k.1) fun k => h.1 (Or.inr ?_)
    rw [← Q.eq v (lq' ⟨hv.1.le, hv.2⟩)]; exact k.2
  have K0S : ∀ z ∈ K₀, z ∉ (F \ K) ∪ E := fun z hz k => k.elim (fun k => k.2 (k3 hz)) (FE z (K0F hz))
  have Fh : F ⊆ closure half := by
    rintro z ((h | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact h.1
    · exact P.lh s (Ray.tset_sub hs)
    · exact Q.lh s (Ray.tset_sub hs)
  obtain ⟨Z, z1, z2, z3, z4⟩ := joined (X := l '' Icc p 1 ∪ D ∪ m '' Icc q 1) (Y := l '' Icc s p ∪ K₀ ∪ m '' Icc s' q) (x := l p) (y := m q) k1 (k2.union cE)
    (disjoint_left.2 fun z hz k => k.elim (fun k => k.2 hz) (FE z (k4 hz)))
    (((isPreconnected_Icc.image _ (P.lc.mono lp)).union (l 1) (show l 1 ∈ l '' Icc p 1 from ⟨1, ⟨p1, le_rfl⟩, rfl⟩) Dl Dc).union (m 1) (Or.inr Dm) (show m 1 ∈ m '' Icc q 1 from ⟨1, ⟨q1, le_rfl⟩, rfl⟩)
      (isPreconnected_Icc.image _ (Q.lc.mono lq)))
    (((isPreconnected_Icc.image _ (P.lc.mono lp')).union (l s) (show l s ∈ l '' Icc s p from ⟨s, ⟨le_rfl, hp.1.le⟩, rfl⟩) T.inK isPreconnected_connectedComponentIn).union (m s') (Or.inr T'.inK)
      (show m s' ∈ m '' Icc s' q from ⟨s', ⟨le_rfl, hq.1.le⟩, rfl⟩) (isPreconnected_Icc.image _ (Q.lc.mono lq')))
    (by
      rintro z ((⟨v, hv, rfl⟩ | h) | ⟨v, hv, rfl⟩)
      exacts [P.lh v (lp hv), Dh h, Q.lh v (lq hv)])
    (by
      rintro z ((⟨v, hv, rfl⟩ | h) | ⟨v, hv, rfl⟩)
      exacts [P.lh v (lp' hv), Fh (K0F h), Q.lh v (lq' hv)])
    (by
      refine disjoint_left.2 ?_
      rintro z ((h | h) | h) hk
      · exact disjoint_left.1 k5 hk (Or.inl h)
      · exact FC z (k4 hk) (DC z h)
      · exact disjoint_left.1 k5 hk (Or.inr h))
    (by
      refine disjoint_left.2 ?_
      rintro z ((⟨v, hv, rfl⟩ | h) | ⟨v, hv, rfl⟩)
      · rcases hv.1.eq_or_lt with e | e
        · rw [← e]; exact K0S _ T.inK
        · exact offl v ⟨e, hv.2⟩
      · exact K0S z h
      · rcases hv.1.eq_or_lt with e | e
        · rw [← e]; exact K0S _ T'.inK
        · exact offm v ⟨e, hv.2⟩)
    (Or.inl (Or.inl ⟨p, ⟨le_rfl, p1⟩, rfl⟩)) (Or.inl (Or.inl ⟨p, ⟨hp.1.le, le_rfl⟩, rfl⟩)) (Or.inr ⟨q, ⟨le_rfl, q1⟩, rfl⟩) (Or.inr ⟨q, ⟨hq.1.le, le_rfl⟩, rfl⟩)
  refine ⟨s, r, p, s', r', q, ⟨T.lo, hp, T.hi, T.inN, T.inC, fun v hv => (T.off v hv).1⟩, ⟨T'.lo, hq, T'.hi, T'.inN, T'.inC, fun v hv => (T'.off v hv).1⟩,
    Z, z1, fun z hz => (z2 hz).1, fun z hz k => (z2 hz).2 ?_, z3, z4⟩
  have hzc := subset_closure (z2 hz).1
  rcases k with k | k
  · by_cases hzK : z ∈ K
    · exact Or.inl hzK
    · exact Or.inr (Or.inl ⟨Or.inl (Or.inl ⟨hzc, k⟩), hzK⟩)
  · exact Or.inr (Or.inr ⟨hzc, k⟩)

end IGBlueprint.Lib.N11_4Sqn
