import IGBlueprint.Lib.N11_4SqjFat
import IGBlueprint.Lib.N11_4SqjCnt
import IGBlueprint.Lib.N11_4TfaCpt
import IGBlueprint.Lib.N11_4RflPath

/-! # Node 11.4, the middle of a walk: `CoverStep` (R2 of `GateStep`)

`coverStep`: finitely many larger pairs and closed sets `S`, `T` serve all arcs of two compact families. Of a chain of pairs, each strictly inside the next one, a curve
spoils only boundedly many (`few`); for a pair which is not spoiled all pairs (turn of `N`, turn of `C`) lie in a closed set off the diagonal, and `mesh` gives `S`, `T`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Tfa

local notation "I" => unitInterval

/-! ## Initial parts -/

theorem ini_turns {N C : Set Sph} {a c : Curve} (h : a.Prefix c) : N11_4Sqg.turns N C a ⊆ N11_4Sqg.turns N C c := by
  obtain ⟨τ, hτ, rfl⟩ := h
  rintro _ ⟨r, s, t, hr, hrs, hst, ht, rfl, hN, hN', hC⟩
  have run : ∀ v ∈ I, (c.part 0 τ).run v = c.run (τ * v) := fun v hv => N1_1.part_run c hτ hv
  have hsI : s ∈ I := ⟨hr.trans hrs, hst.trans ht⟩
  have hrI : r ∈ I := ⟨hr, hrs.trans hsI.2⟩
  have htI : t ∈ I := ⟨hsI.1.trans hst, ht⟩
  refine ⟨τ * r, τ * s, τ * t, mul_nonneg hτ.1 hr, mul_le_mul_of_nonneg_left hrs hτ.1, mul_le_mul_of_nonneg_left hst hτ.1, (mul_le_of_le_one_left htI.1 hτ.2).trans ht,
    (run s hsI).symm, by rw [← run r hrI]; exact hN, by rw [← run t htI]; exact hN', fun u hu => ?_⟩
  rcases hτ.1.eq_or_lt with h0 | h0
  · subst h0
    rw [zero_mul, zero_mul] at hu
    have := hC r ⟨le_rfl, hrs.trans hst⟩
    rwa [run r hrI, zero_mul, ← le_antisymm hu.2 hu.1] at this
  · have m : u / τ ∈ Icc r t := ⟨(le_div_iff₀' h0).2 hu.1, (div_le_iff₀' h0).2 hu.2⟩
    have := hC _ m
    rwa [run _ ⟨hr.trans m.1, m.2.trans ht⟩, mul_div_cancel₀ _ h0.ne'] at this

theorem ini_trace {a c : Curve} (h : a.Prefix c) : a.trace ⊆ c.trace := by
  obtain ⟨τ, hτ, rfl⟩ := h
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨τ * v, ⟨mul_nonneg hτ.1 hv.1, (mul_le_of_le_one_left hv.1 hτ.2).trans hv.2⟩, (N1_1.part_run c hτ hv).symm⟩

/-! ## Spoiled pairs -/

/-- `c` has a turn of `N`, off `C`, which comes to the larger set `C'`. -/
def Bad (N C C' : Set Sph) (c : Curve) : Prop :=
  ∃ r s t : ℝ, 0 ≤ r ∧ r ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ c.run r ∈ N ∧ c.run t ∈ N ∧ c.run s ∈ C' ∧ ∀ u ∈ Icc r t, c.run u ∉ C

/-- **A curve spoils boundedly many pairs of a chain.** -/
theorem few_bad {K : Set Curve} (hK : compactCurves K) (hs : ∀ c ∈ K, c.Simple) {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    {P Q : ℕ → Set Sph} (hQ : Monotone Q) (hPA : ∀ j, P j ⊆ A) (hQB : ∀ j, Q j ⊆ B) :
    ∃ M : ℕ, ∀ c ∈ K, ∀ J : Finset ℕ, (∀ j ∈ J, Bad (P j) (Q j) (Q (j + 1)) c) → J.card ≤ M := by
  obtain ⟨M, hM⟩ := few hK hs hA hB hd
  refine ⟨M, fun c hc J hJ => ?_⟩
  choose! r s t h1 h2 h3 h4 h5 h6 h7 h8 using hJ
  refine hM c hc J s (fun j hj => ⟨⟨(h1 j hj).trans (h2 j hj), (h3 j hj).trans (h4 j hj)⟩, hQB _ (h7 j hj)⟩) fun j hj j' hj' hjj => ?_
  have h9 : s j ∉ Icc (r j') (t j') := fun h => h8 j' hj' _ h (hQ (Nat.succ_le_of_lt hjj) (h7 j hj))
  rcases lt_or_ge (s j) (r j') with h | h
  · exact ⟨r j', by rw [uIcc_of_le (h.le.trans (h2 j' hj'))]; exact ⟨h.le, h2 j' hj'⟩, hPA _ (h5 j' hj')⟩
  · have h' : t j' < s j := not_le.1 fun k => h9 ⟨h, k⟩
    exact ⟨t j', by rw [uIcc_of_ge ((h3 j' hj').trans h'.le)]; exact ⟨h3 j' hj', h'.le⟩, hPA _ (h6 j' hj')⟩

/-! ## One pair -/

/-- The part of the closed half plane off `B`, closed. -/
def off (B : Set Sph) : Set Sph := closure (closure half \ B)

theorem off_closed (B : Set Sph) : IsClosed (off B) := isClosed_closure

theorem mem_off {B : Set Sph} {p : Sph} (h : p ∈ closure half) (h' : p ∉ B) : p ∈ off B := subset_closure ⟨h, h'⟩

/-- Pairs of points of one curve with a point of `N` between them, the second one off `N'`. -/
def Sep (K : Set Curve) (N N' : Set Sph) : Set (Sph × Sph) := (fun z : Sph × Sph × Sph => (z.1, z.2.2)) '' (trip K ∩ {z | z.2.1 ∈ N ∧ z.2.2 ∈ off N'})

theorem sep_closed {K : Set Curve} (hK : compactCurves K) {N : Set Sph} (hN : IsClosed N) (N' : Set Sph) : IsClosed (Sep K N N') := by
  refine (IsCompact.image ?_ (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).isClosed
  exact ((closed_triples hK).inter ((hN.preimage (continuous_fst.comp continuous_snd)).inter
    ((off_closed N').preimage (continuous_snd.comp continuous_snd)))).isCompact

theorem sep_off {K : Set Curve} (hs : ∀ c ∈ K, c.Simple) {N N' : Set Sph} (hR : Room N N') : ∀ p ∈ Sep K N N', p.1 ≠ p.2 := by
  rintro _ ⟨z, ⟨⟨y, hy, a, b, c, ha, hc, hab, hbc, e1, e2, e3⟩, h1, h2⟩, rfl⟩ e
  have h3 : a = c := hs y hy ha hc (by rw [e1, e3]; exact e)
  have h4 : b = c := le_antisymm hbc (by rw [← h3]; exact hab)
  exact disjoint_left.1 hR h1 (by rw [← e2, h4, e3]; exact h2)

/-- A turn of `N` and a turn of `C` of one curve are parted by a point of `N` or of `C`. -/
theorem turns_sep {K : Set Curve} {c : Curve} (hc : c ∈ K) (hcl : c.trace ⊆ closure half) {N C N' C' : Set Sph} (b1 : ¬ Bad N C C' c) (b2 : ¬ Bad C N N' c) {p q : Sph}
    (hp : p ∈ N11_4Sqg.turns N C c) (hq : q ∈ N11_4Sqg.turns C N c) : (p, q) ∈ Sep K N N' ∨ (q, p) ∈ Sep K C C' := by
  obtain ⟨r, s, t, h1, h2, h3, h4, rfl, h6, h7, h8⟩ := hp
  obtain ⟨r', s', t', k1, k2, k3, k4, rfl, k6, k7, k8⟩ := hq
  have sI : s ∈ I := ⟨h1.trans h2, h3.trans h4⟩
  have sI' : s' ∈ I := ⟨k1.trans k2, k3.trans k4⟩
  have o1 : c.run s ∈ off C' := mem_off (hcl ⟨s, sI, rfl⟩) fun h => b1 ⟨r, s, t, h1, h2, h3, h4, h6, h7, h, h8⟩
  have o2 : c.run s' ∈ off N' := mem_off (hcl ⟨s', sI', rfl⟩) fun h => b2 ⟨r', s', t', k1, k2, k3, k4, k6, k7, h, k8⟩
  rcases le_total s s' with h | h
  · have : t ≤ s' := not_lt.1 fun h' => by
      rcases le_total r r' with h'' | h''
      · exact h8 r' ⟨h'', k2.trans h'.le⟩ k6
      · exact k8 r ⟨h'', (h2.trans h).trans k3⟩ h6
    exact .inl ⟨(c.run s, c.run t, c.run s'), ⟨⟨c, hc, s, t, s', sI, sI', h3, this, rfl, rfl, rfl⟩, h7, o2⟩, rfl⟩
  · have : t' ≤ s := not_lt.1 fun h' => by
      rcases le_total r r' with h'' | h''
      · exact h8 r' ⟨h'', (k2.trans h).trans h3⟩ k6
      · exact k8 r ⟨h'', h2.trans h'.le⟩ h6
    exact .inr ⟨(c.run s', c.run t', c.run s), ⟨⟨c, hc, s', t', s, sI', sI, k3, this, rfl, rfl, rfl⟩, k7, o1⟩, rfl⟩

/-- The pairs of points of the two families, the first one off `B`. -/
def Off₂ (K₁ K₂ : Set Curve) (B : Set Sph) : Set (Sph × Sph) := {p | (∃ c ∈ K₁, p.1 ∈ c.trace) ∧ (∃ c ∈ K₂, p.2 ∈ c.trace) ∧ p.1 ∈ off B}

theorem off₂_closed {K₁ K₂ : Set Curve} (h1 : compactCurves K₁) (h2 : compactCurves K₂) (B : Set Sph) : IsClosed (Off₂ K₁ K₂ B) :=
  ((N11_4Rfl.isClosed_traces h1).preimage continuous_fst).inter
    (((N11_4Rfl.isClosed_traces h2).preimage continuous_snd).inter ((off_closed B).preimage continuous_fst))

theorem off₂_off {C₀ : Set Sph} {K₁ K₂ : Set Curve} (h : ∀ c ∈ K₁, ∀ c' ∈ K₂, c.trace ∩ c'.trace ⊆ C₀) {B : Set Sph} (hR : Room C₀ B) :
    ∀ p ∈ Off₂ K₁ K₂ B, p.1 ≠ p.2 := by
  rintro ⟨p, q⟩ ⟨⟨c, hc, h1⟩, ⟨c', hc', h2⟩, h3⟩ e
  have e' : p = q := e
  subst e'
  exact disjoint_left.1 hR (h c hc c' hc' ⟨h1, h2⟩) h3

/-- A turn of `N` which does not spoil the pair lies off the larger set. -/
theorem turn_off {N C C' : Set Sph} {c : Curve} (hcl : c.trace ⊆ closure half) (b : ¬ Bad N C C' c) {p : Sph} (hp : p ∈ N11_4Sqg.turns N C c) :
    p ∈ c.trace ∧ p ∈ off C' := by
  obtain ⟨r, s, t, h1, h2, h3, h4, rfl, h6, h7, h8⟩ := hp
  have m : c.run s ∈ c.trace := ⟨s, ⟨h1.trans h2, h3.trans h4⟩, rfl⟩
  exact ⟨m, mem_off (hcl m) fun h => b ⟨r, s, t, h1, h2, h3, h4, h6, h7, h, h8⟩⟩

/-- **One pair which is not spoiled**: finitely many closed sets `S`, `T` serve all curves which do not spoil it. -/
theorem one_pair {N₀ C₀ : Set Sph} {K₁ K₂ : Set Curve} (h : Setup N₀ C₀ K₁ K₂) {N C N' C' : Set Sph} (hP : Pair N C) (hC : C₀ ⊆ C) (hN' : Room N N') (hC' : Room C C') :
    ∃ (ι : Type) (_ : Finite ι) (S T : ι → Set Sph), (∀ i, IsClosed (S i) ∧ IsClosed (T i) ∧ Disjoint (S i) (T i)) ∧
      ∀ a ∈ K₁, ∀ b ∈ K₂, ¬ Bad N C C' a → ¬ Bad C N N' a → ¬ Bad N C C' b → ¬ Bad C N N' b →
        ∃ i, N ∪ N11_4Sqg.turns N C a ∪ N11_4Sqg.turns N C b ⊆ S i ∧ C ∪ N11_4Sqg.turns C N a ∪ N11_4Sqg.turns C N b ⊆ T i := by
  have sw : Continuous (Prod.swap : Sph × Sph → Sph × Sph) := continuous_swap
  have hR : Room C₀ C' := hC'.mono hC Subset.rfl
  have s1 := fun c hc => (h.mem₁ c hc).1
  have s2 := fun c hc => (h.mem₂ c hc).1
  obtain ⟨ι, hι, S, T, h1, h2⟩ := mesh (Q := N ×ˢ C ∪ (N ×ˢ off N' ∪ (off C' ×ˢ C ∪ ((Sep K₁ N N' ∪ Prod.swap ⁻¹' Sep K₁ C C') ∪
      ((Sep K₂ N N' ∪ Prod.swap ⁻¹' Sep K₂ C C') ∪ (Off₂ K₁ K₂ C' ∪ Off₂ K₂ K₁ C'))))))
    ((hP.nClosed.prod hP.cClosed).union ((hP.nClosed.prod (off_closed _)).union (((off_closed _).prod hP.cClosed).union
      (((sep_closed h.comp₁ hP.nClosed _).union ((sep_closed h.comp₁ hP.cClosed _).preimage sw)).union
        (((sep_closed h.comp₂ hP.nClosed _).union ((sep_closed h.comp₂ hP.cClosed _).preimage sw)).union
          ((off₂_closed h.comp₁ h.comp₂ _).union (off₂_closed h.comp₂ h.comp₁ _))))))) (by
    rintro p (k | k | k | (k | k) | (k | k) | k | k) e
    · exact disjoint_left.1 hP.disj k.1 (by rw [e]; exact k.2)
    · exact disjoint_left.1 hN' k.1 (by rw [e]; exact k.2)
    · exact disjoint_left.1 hC' k.2 (by rw [← e]; exact k.1)
    · exact sep_off s1 hN' p k e
    · exact sep_off s1 hC' _ k e.symm
    · exact sep_off s2 hN' p k e
    · exact sep_off s2 hC' _ k e.symm
    · exact off₂_off h.meet hR p k e
    · exact off₂_off (fun c hc c' hc' => by rw [inter_comm]; exact h.meet c' hc' c hc) hR p k e)
  refine ⟨ι, hι, S, T, h1, fun a ha b hb a1 a2 b1 b2 => h2 _ _ ?_⟩
  have ca := (h.mem₁ a ha).2
  have cb := (h.mem₂ b hb).2
  rintro p ((hp | hp) | hp) q ((hq | hq) | hq)
  · exact .inl ⟨hp, hq⟩
  · exact .inr (.inl ⟨hp, (turn_off ca a2 hq).2⟩)
  · exact .inr (.inl ⟨hp, (turn_off cb b2 hq).2⟩)
  · exact .inr (.inr (.inl ⟨(turn_off ca a1 hp).2, hq⟩))
  · exact .inr (.inr (.inr (.inl (turns_sep ha ca a1 a2 hp hq))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨a, ha, (turn_off ca a1 hp).1⟩, ⟨b, hb, (turn_off cb b2 hq).1⟩, (turn_off ca a1 hp).2⟩)))))
  · exact .inr (.inr (.inl ⟨(turn_off cb b1 hp).2, hq⟩))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨b, hb, (turn_off cb b1 hp).1⟩, ⟨a, ha, (turn_off ca a2 hq).1⟩, (turn_off cb b1 hp).2⟩)))))
  · exact .inr (.inr (.inr (.inr (.inl (turns_sep hb cb b1 b2 hp hq)))))

/-- The end of a strand in `C` is a limit of points off `C`. -/
theorem end_off {N C : Set Sph} {a : Curve} (ha : a.trace ⊆ closure half) {s₀ s₁ : ℝ} (h : Str N C a s₀ s₁) : a.run s₁ ∈ a.trace ∧ a.run s₁ ∈ off C := by
  refine ⟨⟨s₁, ⟨h.lo.trans h.lt.le, h.hi⟩, rfl⟩, ?_⟩
  have h1 : s₁ ∈ closure (Ioo s₀ s₁) := by rw [closure_Ioo h.lt.ne]; exact ⟨h.lt.le, le_rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image (N17_2Window.continuous_run a) (mem_image_of_mem _ h1))
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨ha ⟨r, ⟨h.lo.trans hr.1.le, hr.2.le.trans h.hi⟩, rfl⟩, fun k => h.off r hr (.inr k)⟩

/-! ## The node -/

/-- **`CoverStep`.** -/
theorem coverStep : CoverStep := by
  classical
  intro N C K₁ K₂ S
  obtain ⟨A, B, P, Q, hA, hB, hAB, rfl, rfl, hP, mP, mQ, rP, rQ, pA, qB⟩ := exists_chain S.pair
  have s1 := fun c hc => (S.mem₁ c hc).1
  have s2 := fun c hc => (S.mem₂ c hc).1
  obtain ⟨M₁, hM₁⟩ := few_bad S.comp₁ s1 hA hB hAB mQ pA qB
  obtain ⟨M₂, hM₂⟩ := few_bad S.comp₁ s1 hB hA hAB.symm mP qB pA
  obtain ⟨M₃, hM₃⟩ := few_bad S.comp₂ s2 hA hB hAB mQ pA qB
  obtain ⟨M₄, hM₄⟩ := few_bad S.comp₂ s2 hB hA hAB.symm mP qB pA
  set m := M₁ + M₂ + M₃ + M₄ + 1 with hm
  have room : ∀ j : ℕ, Room (Q 0) (Q (j + 1)) := fun j => (rQ 0).mono Subset.rfl (mQ (by omega))
  choose ι hι X Y h1 h2 using fun j : Fin m => one_pair S (hP (j + 1)) (mQ (Nat.zero_le (j + 1))) (rP (j + 1)) (rQ (j + 1))
  let _ := CurveBorel.sphMetric
  choose d hd h3 using fun j : Fin m => off_diag (off₂_closed S.comp₁ S.comp₂ (Q (j + 1))) (off₂_off S.meet (room j))
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min d
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ j, ι j)
  refine ⟨n, fun i => P ((e.symm i).1 + 1), fun i => Q ((e.symm i).1 + 1), fun i => X _ (e.symm i).2, fun i => Y _ (e.symm i).2, d j₀, hd j₀,
    fun i => ⟨hP _, mP (Nat.zero_le _), mQ (Nat.zero_le _), h1 _ _⟩, fun a b ha hb _ _ => ?_⟩
  obtain ⟨c, hc, ac⟩ := ha
  obtain ⟨c', hc', bc⟩ := hb
  obtain ⟨j, g1, g2, g3, g4⟩ : ∃ j : Fin m, ¬ Bad (P (j + 1)) (Q (j + 1)) (Q (j + 1 + 1)) c ∧ ¬ Bad (Q (j + 1)) (P (j + 1)) (P (j + 1 + 1)) c ∧
      ¬ Bad (P (j + 1)) (Q (j + 1)) (Q (j + 1 + 1)) c' ∧ ¬ Bad (Q (j + 1)) (P (j + 1)) (P (j + 1 + 1)) c' := by
    by_contra hcon
    push Not at hcon
    let F : (ℕ → Prop) → Finset ℕ := fun p => (Finset.Icc 1 m).filter p
    have f1 := hM₁ c hc (F fun j => Bad (P j) (Q j) (Q (j + 1)) c) fun j hj => (Finset.mem_filter.1 hj).2
    have f2 := hM₂ c hc (F fun j => Bad (Q j) (P j) (P (j + 1)) c) fun j hj => (Finset.mem_filter.1 hj).2
    have f3 := hM₃ c' hc' (F fun j => Bad (P j) (Q j) (Q (j + 1)) c') fun j hj => (Finset.mem_filter.1 hj).2
    have f4 := hM₄ c' hc' (F fun j => Bad (Q j) (P j) (P (j + 1)) c') fun j hj => (Finset.mem_filter.1 hj).2
    have sub : Finset.Icc 1 m ⊆ ((F fun j => Bad (P j) (Q j) (Q (j + 1)) c) ∪ F fun j => Bad (Q j) (P j) (P (j + 1)) c) ∪
        ((F fun j => Bad (P j) (Q j) (Q (j + 1)) c') ∪ F fun j => Bad (Q j) (P j) (P (j + 1)) c') := fun j hj => by
      obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' k1
      have := hcon ⟨i, by omega⟩
      simp only [Finset.mem_union, F, Finset.mem_filter]
      by_cases a1 : Bad (P (i + 1)) (Q (i + 1)) (Q (i + 1 + 1)) c
      · exact .inl (.inl ⟨hj, a1⟩)
      by_cases a2 : Bad (Q (i + 1)) (P (i + 1)) (P (i + 1 + 1)) c
      · exact .inl (.inr ⟨hj, a2⟩)
      by_cases a3 : Bad (P (i + 1)) (Q (i + 1)) (Q (i + 1 + 1)) c'
      · exact .inr (.inl ⟨hj, a3⟩)
      exact .inr (.inr ⟨hj, this a1 a2 a3⟩)
    have u1 := Finset.card_le_card sub
    have u2 : ∀ a b c d : Finset ℕ, ((a ∪ b) ∪ (c ∪ d)).card ≤ a.card + b.card + (c.card + d.card) := fun a b c d =>
      (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
    rw [Nat.card_Icc] at u1
    have := u1.trans (u2 _ _ _ _)
    omega
  obtain ⟨i, i1, i2⟩ := h2 j c hc c' hc' g1 g2 g3 g4
  have ca := (ini_trace ac).trans (S.mem₁ c hc).2
  have cb := (ini_trace bc).trans (S.mem₂ c' hc').2
  suffices H : ∀ x : (Σ j, ι j), x = ⟨j, i⟩ → Tame (P (x.1 + 1)) (Q (x.1 + 1)) (X _ x.2) (Y _ x.2) (d j₀) a b from ⟨e ⟨j, i⟩, H _ (e.symm_apply_apply _)⟩
  rintro _ rfl
  refine ⟨(union_subset_union (union_subset_union Subset.rfl (ini_turns ac)) (ini_turns bc)).trans i1,
    (union_subset_union (union_subset_union Subset.rfl (ini_turns ac)) (ini_turns bc)).trans i2, fun p hp q hq hpT _ => ?_, fun s₀ s₁ t₀ t₁ u v huv => ?_⟩
  · refine (hj₀ j).trans ((h3 j (p, q) ⟨⟨c, hc, ini_trace ac hp⟩, ⟨c', hc', ini_trace bc hq⟩, mem_off (ca hp) fun k => hpT (i2 (.inl (.inl k)))⟩).trans ?_)
    exact CurveBorel.dist_le_sdist p q
  · obtain ⟨w1, w2⟩ := end_off ca u
    obtain ⟨w3, -⟩ := end_off cb v
    exact disjoint_left.1 (room j) (S.meet c hc c' hc' ⟨ini_trace ac w1, by rw [huv]; exact ini_trace bc w3⟩) w2

end IGBlueprint.Lib.N11_4Sqj
