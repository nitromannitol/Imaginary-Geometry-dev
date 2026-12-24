import IGBlueprint.Lib.S2_N11_4Access
import IGBlueprint.Lib.N11_4SqiUnl

/-! # Node 11.4, the chart of a face: the pair and the two arcs as functions

`Cfg` is symmetric: `Cfg.flip` exchanges `N` with `C` and turns the time of both arcs, `Cfg.swap` exchanges the arcs. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

variable {N C : Set Sph} {a b : ℝ → Sph}

/-- Turns and strands of a function. -/
def tr (N C : Set Sph) (c : ℝ → Sph) : Set Sph :=
  {p | ∃ r s t : ℝ, 0 ≤ r ∧ r ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ c s = p ∧ c r ∈ N ∧ c t ∈ N ∧ ∀ u ∈ Icc r t, c u ∉ C}

structure St (N C : Set Sph) (c : ℝ → Sph) (s₀ s₁ : ℝ) : Prop where
  lo : 0 ≤ s₀
  lt : s₀ < s₁
  hi : s₁ ≤ 1
  inN : c s₀ ∈ N
  inC : c s₁ ∈ C
  off : ∀ r ∈ Ioo s₀ s₁, c r ∉ N ∪ C

def back (c : ℝ → Sph) : ℝ → Sph := fun t => c (1 - t)

theorem back_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩

theorem back_back (c : ℝ → Sph) : back (back c) = c := by ext t; simp [back]

theorem tr_back_sub (c : ℝ → Sph) : tr N C (back c) ⊆ tr N C c := by
  rintro p ⟨r, s, t, h0, h1, h2, h3, e, m1, m2, h⟩
  refine ⟨1 - t, 1 - s, 1 - r, by linarith, by linarith, by linarith, by linarith, e, m2, m1, fun u hu => ?_⟩
  have := h (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simpa [back] using this

theorem tr_back (c : ℝ → Sph) : tr N C (back c) = tr N C c :=
  (tr_back_sub c).antisymm (by simpa only [back_back] using tr_back_sub (N := N) (C := C) (back c))

theorem St.flip {c : ℝ → Sph} {s₀ s₁ : ℝ} (h : St N C c s₀ s₁) : St C N (back c) (1 - s₁) (1 - s₀) where
  lo := by linarith [h.hi]
  lt := by linarith [h.lt]
  hi := by linarith [h.lo]
  inN := by simpa [back] using h.inC
  inC := by simpa [back] using h.inN
  off r hr := by
    rw [union_comm]
    exact h.off (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- Two connected sets which reach the line, and two arcs between them. -/
structure Cfg (N C : Set Sph) (a b : ℝ → Sph) : Prop where
  nCl : IsClosed N
  cCl : IsClosed C
  nCo : IsPreconnected N
  cCo : IsPreconnected C
  nSub : N ⊆ closure half
  cSub : C ⊆ closure half
  disj : Disjoint N C
  nL : ∃ p ∈ N, p ∉ half
  cL : ∃ p ∈ C, p ∉ half
  ac : ContinuousOn a (Icc 0 1)
  bc : ContinuousOn b (Icc 0 1)
  ai : InjOn a (Icc 0 1)
  bi : InjOn b (Icc 0 1)
  aSub : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ closure half
  bSub : ∀ t ∈ Icc (0 : ℝ) 1, b t ∈ closure half
  a0 : a 0 ∈ N
  a1 : a 1 ∈ C
  b0 : b 0 ∈ N
  b1 : b 1 ∈ C
  meet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, a s = b t → a s ∈ N ∪ C

/-- What is cut out. -/
def cut (N C : Set Sph) (a b : ℝ → Sph) : Set Sph := halfᶜ ∪ N ∪ C ∪ a '' Icc 0 1 ∪ b '' Icc 0 1

theorem back_image (c : ℝ → Sph) : back c '' Icc 0 1 = c '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, back_mem ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, back_mem ht, by simp [back]⟩

theorem cut_flip : cut C N (back a) (back b) = cut N C a b := by
  unfold cut; rw [back_image, back_image, union_right_comm halfᶜ C N]

theorem cut_swap : cut N C b a = cut N C a b := by
  unfold cut; rw [union_right_comm]

namespace Cfg
variable (G : Cfg N C a b)
include G

theorem swap : Cfg N C b a :=
  ⟨G.nCl, G.cCl, G.nCo, G.cCo, G.nSub, G.cSub, G.disj, G.nL, G.cL, G.bc, G.ac, G.bi, G.ai, G.bSub, G.aSub, G.b0, G.b1, G.a0, G.a1,
    fun s hs t ht e => e ▸ G.meet t ht s hs e.symm⟩

theorem flip : Cfg C N (back a) (back b) where
  nCl := G.cCl
  cCl := G.nCl
  nCo := G.cCo
  cCo := G.nCo
  nSub := G.cSub
  cSub := G.nSub
  disj := G.disj.symm
  nL := G.cL
  cL := G.nL
  ac := G.ac.comp (by fun_prop) fun _ h => back_mem h
  bc := G.bc.comp (by fun_prop) fun _ h => back_mem h
  ai s hs t ht e := by have := G.ai (back_mem hs) (back_mem ht) e; linarith
  bi s hs t ht e := by have := G.bi (back_mem hs) (back_mem ht) e; linarith
  aSub t ht := G.aSub _ (back_mem ht)
  bSub t ht := G.bSub _ (back_mem ht)
  a0 := by simpa [back] using G.a1
  a1 := by simpa [back] using G.a0
  b0 := by simpa [back] using G.b1
  b1 := by simpa [back] using G.b0
  meet s hs t ht e := by rw [union_comm]; exact G.meet _ (back_mem hs) _ (back_mem ht) e

theorem cut_closed : IsClosed (cut N C a b) :=
  (((N15_3Acc.isClosed_compl_half.union G.nCl).union G.cCl).union (isCompact_Icc.image_of_continuousOn G.ac).isClosed).union
    (isCompact_Icc.image_of_continuousOn G.bc).isClosed

/-- The turns are closed: the image of a compact set of triples of times. -/
theorem tr_closed : IsClosed (N ∪ tr N C a) := by
  have g1 : IsClosed (Icc (0 : ℝ) 1 ∩ a ⁻¹' N) := G.ac.preimage_isClosed_of_isClosed isClosed_Icc G.nCl
  set M : Set (ℝ × ℝ × ℝ) := (((Icc (0 : ℝ) 1 ∩ a ⁻¹' N) ×ˢ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∩ a ⁻¹' N)) ∩ {q | q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2}) ∩
    ⋂ u ∈ {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ a u ∈ C}, {q | u ≤ q.1 ∨ q.2.2 ≤ u} with hM
  have cM : IsClosed M := ((g1.prod (isClosed_Icc.prod g1)).inter
    ((isClosed_le continuous_fst continuous_snd.fst).inter (isClosed_le continuous_snd.fst continuous_snd.snd))).inter
    (isClosed_biInter fun u _ => (isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_snd.snd continuous_const))
  have kM : IsCompact M := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset cM
    fun q hq => ⟨hq.1.1.1.1, hq.1.1.2.1, hq.1.1.2.2.1⟩
  have e : tr N C a = (fun q : ℝ × ℝ × ℝ => a q.2.1) '' M := by
    ext p
    constructor
    · rintro ⟨r, s, t, h0, h1, h2, h3, rfl, m1, m2, h⟩
      refine ⟨(r, s, t), ⟨⟨⟨⟨⟨h0, by linarith⟩, m1⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, h3⟩, m2⟩, h1, h2⟩, ?_⟩, rfl⟩
      refine mem_iInter₂.2 fun u hu => ?_
      by_contra k
      simp only [mem_ofPred_eq, not_or, not_le] at k
      exact h u ⟨k.1.le, k.2.le⟩ hu.2
    · rintro ⟨⟨r, s, t⟩, ⟨⟨⟨⟨m1, n1⟩, m2, m3, n3⟩, h1, h2⟩, h⟩, rfl⟩
      refine ⟨r, s, t, m1.1, h1, h2, m3.2, rfl, n1, n3, fun u hu hC => ?_⟩
      rcases mem_iInter₂.1 h u ⟨⟨m1.1.trans hu.1, hu.2.trans m3.2⟩, hC⟩ with k | k
      · exact disjoint_left.1 G.disj n1 ((show u = r from le_antisymm k hu.1) ▸ hC)
      · exact disjoint_left.1 G.disj n3 ((show u = t from le_antisymm hu.2 k) ▸ hC)
  rw [e]
  exact G.nCl.union (kM.image_of_continuousOn (G.ac.comp (by fun_prop) fun q hq => hq.1.1.2.1)).isClosed

omit G in
theorem tr_sub (c : ℝ → Sph) : tr N C c ⊆ c '' Icc 0 1 := by
  rintro _ ⟨r, s, t, h0, h1, h2, h3, rfl, -⟩
  exact ⟨s, ⟨h0.trans h1, h2.trans h3⟩, rfl⟩

omit G in
theorem tr_off (c : ℝ → Sph) : Disjoint (tr N C c) C := disjoint_left.2 (by
  rintro _ ⟨r, s, t, h0, h1, h2, h3, rfl, -, -, h⟩
  exact h s ⟨h1, h2⟩)

/-- `N` with the turns of `a` is connected. -/
theorem tr_conn : IsPreconnected (N ∪ tr N C a) := by
  obtain ⟨n, hn, -⟩ := G.nL
  refine isPreconnected_of_forall n fun y hy => ?_
  rcases hy with h | ⟨r, s, t, h0, h1, h2, h3, rfl, m1, m2, h⟩
  · exact ⟨N, subset_union_left, hn, h, G.nCo⟩
  · refine ⟨N ∪ a '' Icc r t, union_subset subset_union_left ?_, Or.inl hn, Or.inr ⟨s, ⟨h1, h2⟩, rfl⟩,
      G.nCo.union _ m1 ⟨r, ⟨le_rfl, h1.trans h2⟩, rfl⟩ (isPreconnected_Icc.image _ (G.ac.mono (Icc_subset_Icc h0 h3)))⟩
    rintro _ ⟨u, hu, rfl⟩
    exact Or.inr ⟨r, u, t, h0, hu.1, hu.2, h3, rfl, m1, m2, h⟩

end Cfg

end IGBlueprint.Lib.N11_4Sqi
