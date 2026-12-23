import IGBlueprint.Lib.N77_5FinPrdFgoPin
import IGBlueprint.Lib.N77_5FinPrdFgoSpl
import IGBlueprint.Lib.N40_4FinVis

/-!
# 77.5, geometry given the first path: one lens and one lift

`Cfg`: the first path `x.1`, another pair `x'` with the same stubs, and a disk `O` off both first paths with the middle `M` of the second path
`x'.2`. `exists_lens`: the disk `O` lies in one lens `l` of `x.1`. `exists_deck`: one lift of `M` runs in `l`. `shift_eq`: this lift is the one
which belongs to the lift of `x'.1` agreeing with the lift of `x.1` on the stubs.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Fgo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc Below)
open IGBlueprint.Lib.N77_5FinFst.Len
open IGBlueprint.Lib.N77_5Second (gap Triple)

local notation "𝕀" => unitInterval

/-- Two pairs with the same stubs and the middle of the second path of `x'` in a disk off both first paths. -/
structure Cfg (A D E M F : Curve) (O : Set Sph) (x x' : DirectedPair) (a b a' b' : Passage) (n : ℤ) (T U T' U' σ₁ σ₂ : ℝ)
    (θ₁ θ₂ t : ℝ → ℝ) : Prop where
  ho : orderedLifts a b x
  ho' : orderedLifts a' b' x'
  S : Stb A D a T U
  S' : Stb A D a' T' U'
  s₁ : Same a (a'.translate n) 0 T 0 T' θ₁
  s₂ : Same a (a'.translate n) U 1 U' 1 θ₂
  tm : Tms E M F b' σ₁ σ₂ t
  opn : IsOpen O
  con : IsPreconnected O
  off : Disjoint O x.1.trace
  sub : M.openTrace ⊆ O
  c₁ : ∀ i : ℤ, i = 0 ∨ i = 1 → ∃ u ∈ Icc 0 T', lineArc b'.pos σ₁ = lineArc (a'.translate i).pos u
  c₂ : ∀ i : ℤ, i = 0 ∨ i = 1 → ∃ u ∈ Icc U' 1, lineArc b'.pos σ₂ = lineArc (a'.translate i).pos u
  tip : A.finish ∉ x'.2.trace
  sepF : ∀ σ ∈ Icc σ₂ 1, ex b' σ ∉ A.trace

variable {A D E M F : Curve} {O : Set Sph} {x x' : DirectedPair} {a b a' b' : Passage} {n : ℤ} {T U T' U' σ₁ σ₂ : ℝ} {θ₁ θ₂ t : ℝ → ℝ}

theorem lineArc_deck {f g : ℝ → ℂ} {r s : ℝ} (hr : r ∈ 𝕀) (hs : s ∈ 𝕀) (h : lineArc f r = lineArc g s) (k : ℤ) :
    lineArc (deck k ∘ f) r = lineArc (deck k ∘ g) s := by
  rcases N29_5Fin.Icc_cases hr with rfl | rfl | hr'
  · rw [N29_5Fin.lineArc_zero] at h ⊢
    rw [zero_of hs h.symm, N29_5Fin.lineArc_zero]
  · rw [N29_5Fin.lineArc_one] at h ⊢
    rw [one_of hs h.symm, N29_5Fin.lineArc_one]
  · have hs' := N29_5Fin.mem_Ioo_of_Diam hs (h ▸ N29_5Fin.lineArc_mem hr')
    rw [N29_5Fin.lineArc_mid hr', N29_5Fin.lineArc_mid hs'] at h ⊢
    exact congrArg N29_5Fin.pk (congrArg (deck k) (N29_5Fin.pk_injective h))

/-- Equal places of two lines are equal in the sphere, whatever the deck shifts are. -/
theorem ex_of_arc {c d : Passage} {k m : ℤ} {r s : ℝ} (h : lineArc (deck k ∘ c.pos) r = lineArc (deck m ∘ d.pos) s) : ex c r = ex d s := by
  rw [← ex_shift c k, ← ex_shift d m]
  exact congrArg (fun z => expPacked (pt z)) h

namespace Cfg

variable (H : Cfg A D E M F O x x' a b a' b' n T U T' U' σ₁ σ₂ θ₁ θ₂ t)
include H

theorem pa : ProperLine a.pos := (N77_2Fin.proper_of_line H.ho.1.1).1
theorem pa' : ProperLine a'.pos := (N77_2Fin.proper_of_line H.ho'.1.1).1
theorem pb' : ProperLine b'.pos := (N77_2Fin.proper_of_line H.ho'.2.1.1).1
theorem hT : T ∈ 𝕀 := Ioo_subset_Icc_self H.S.mT
theorem hU : U ∈ 𝕀 := Ioo_subset_Icc_self H.S.mU

theorem run_O {σ : ℝ} (hσ : σ ∈ Ioo σ₁ σ₂) : ex b' σ ∈ O := by
  obtain ⟨h1, h2⟩ := H.tm.tm σ hσ
  rw [h2]; exact H.sub ⟨_, h1, rfl⟩

theorem mem01 {σ : ℝ} (hσ : σ ∈ Ioo σ₁ σ₂) : σ ∈ Ioo (0 : ℝ) 1 := ⟨H.tm.h1.1.trans_lt hσ.1, hσ.2.trans_le H.tm.h2.2⟩

/-- **The disk `O` lies in one lens.** -/
theorem exists_lens : ∃ l : Lens, l.incident a (a.translate 1) ∧ O ⊆ pt '' l.physical ∧
    ∃ m : ℤ, ∀ σ ∈ Ioo σ₁ σ₂, deck m (b'.pos (N29_5Fin.lt σ)) ∈ points l.dom := by
  obtain ⟨Tr, -, hlp⟩ := N77_5Second.triple_of H.ho
  have hbij := gap_bij H.ho
  have hOf : ∀ {z : ℂ}, pt z ∈ O → z ∈ a.slitRegion := by
    rintro z hz (rfl | ⟨_, ⟨s, rfl⟩, rfl⟩)
    · exact Set.disjoint_left.1 H.off hz (by rw [trace_ex H.ho.1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, ex_zero a⟩)
    · obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt s
      exact Set.disjoint_left.1 H.off hz (by rw [trace_ex H.ho.1]; exact ⟨u, Ioo_subset_Icc_self hu, ex_mid hu⟩)
  have hOp : O ⊆ range pt := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact absurd (by rw [trace_ex H.ho.1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, ex_one a⟩) (Set.disjoint_left.1 H.off hp)
    | coe z => exact ⟨z, rfl⟩
  have hpre : IsPreconnected (pt ⁻¹' O) := by
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, show (OnePoint.some '' (pt ⁻¹' O) : Set Sph) = O from
      image_preimage_eq_of_subset hOp]
    exact H.con
  obtain ⟨σ, hσ⟩ : (Ioo σ₁ σ₂).Nonempty := nonempty_Ioo.2 H.tm.h12
  have hz : ∀ {σ}, σ ∈ Ioo σ₁ σ₂ → pt (Complex.exp (b'.pos (N29_5Fin.lt σ))) ∈ O := fun {σ} hσ => by
    rw [← ex_mid (H.mem01 hσ)]; exact H.run_O hσ
  obtain ⟨w, hw, hwe⟩ := hbij.surjOn (hOf (hz hσ))
  have hV : IsComp (a.gapRegion (a.translate 1)) (connectedComponentIn (a.gapRegion (a.translate 1)) w) := ⟨w, hw, rfl⟩
  obtain ⟨⟨z, hz1, hz2⟩, l, hl, hdom⟩ := hlp.2.2.2.2.1 _ hV
  have hwU : w ∈ points l.dom := by rw [hdom]; exact mem_connectedComponentIn hw
  have hUg : points l.dom ⊆ gap a (a.translate 1) := by rw [hdom]; exact connectedComponentIn_subset _ _
  have hsub : pt ⁻¹' O ⊆ Complex.exp '' points l.dom := by
    rw [hdom, hz2]
    have h1 : Complex.exp w ∈ connectedComponentIn a.slitRegion z := by rw [← hz2, ← hdom]; exact ⟨w, hwU, rfl⟩
    rw [connectedComponentIn_eq h1, hwe]
    exact hpre.subset_connectedComponentIn (hz hσ) fun y hy => hOf hy
  obtain ⟨m, hm⟩ := deck_of_exp hwe
  refine ⟨l, hl, fun p hp => ?_, m, ?_⟩
  · obtain ⟨y, rfl⟩ := hOp hp
    exact mem_image_of_mem pt (hsub hp)
  -- one lift stays in the lens
  have hUo : IsOpen (points l.dom) := l.dom.isOpen
  have hdc : ∀ i : ℤ, Continuous (deck i) := fun i => by unfold deck; fun_prop
  have hJ : IsPreconnected ((fun σ => b'.pos (N29_5Fin.lt σ)) '' Ioo σ₁ σ₂) :=
    isPreconnected_Ioo.image _ (H.pb'.cont.comp_continuousOn (N29_5Fin.continuousOn_lt.mono fun σ hσ => H.mem01 hσ))
  have hne : ((fun σ => b'.pos (N29_5Fin.lt σ)) '' Ioo σ₁ σ₂ ∩ deck m ⁻¹' points l.dom).Nonempty :=
    ⟨b'.pos (N29_5Fin.lt σ), ⟨σ, hσ, rfl⟩, by show deck m (b'.pos (N29_5Fin.lt σ)) ∈ points l.dom; rw [← hm]; exact hwU⟩
  have h2 := hJ.subset_left_of_subset_union (u := deck m ⁻¹' points l.dom) (v := ⋃ i ∈ {i : ℤ | i ≠ m}, deck i ⁻¹' points l.dom)
    (hUo.preimage (hdc m)) (isOpen_biUnion fun i _ => hUo.preimage (hdc i)) ?_ ?_ hne
  · intro σ hσ
    exact h2 ⟨σ, hσ, rfl⟩
  · rw [Set.disjoint_left]
    intro y hy hy'
    obtain ⟨i, hi, hy2⟩ := mem_iUnion₂.1 hy'
    have h3 := hbij.injOn (hUg hy) (hUg hy2) (by rw [N77_5Tips.exp_deck, N77_5Tips.exp_deck])
    exact N29_5Fin.deck_ne hi y h3.symm
  · rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨y, hy, hye⟩ := hsub (hz hτ)
    obtain ⟨i, hi⟩ := deck_of_exp hye
    rcases eq_or_ne i m with rfl | him
    · left; show deck i (b'.pos (N29_5Fin.lt τ)) ∈ points l.dom; rw [← hi]; exact hy
    · right; refine mem_iUnion₂.2 ⟨i, him, ?_⟩
      show deck i (b'.pos (N29_5Fin.lt τ)) ∈ points l.dom; rw [← hi]; exact hy

/-- A place on the first stub, on both lifts. -/
theorem head_arc {y : ℝ} (hy : y ∈ Icc 0 T) (k : ℤ) : lineArc (deck k ∘ a.pos) y = lineArc (deck (k + n) ∘ a'.pos) (θ₁ y) := by
  have h1 : θ₁ y ∈ Icc 0 T' := by
    have := H.s₁.mono.monotoneOn.mapsTo_Icc hy
    rwa [H.s₁.lo, H.s₁.hi] at this
  have := lineArc_deck ⟨h1.1, h1.2.trans H.S'.mT.2.le⟩ ⟨hy.1, hy.2.trans H.S.mT.2.le⟩ (H.s₁.run y hy) k
  rw [← this, ← N77_2Fin.deck_comp]; rfl

theorem tail_arc {y : ℝ} (hy : y ∈ Icc U 1) (k : ℤ) : lineArc (deck k ∘ a.pos) y = lineArc (deck (k + n) ∘ a'.pos) (θ₂ y) := by
  have h1 : θ₂ y ∈ Icc U' 1 := by
    have := H.s₂.mono.monotoneOn.mapsTo_Icc hy
    rwa [H.s₂.lo, H.s₂.hi] at this
  have := lineArc_deck ⟨H.S'.mU.1.le.trans h1.1, h1.2⟩ ⟨H.S.mU.1.le.trans hy.1, hy.2⟩ (H.s₂.run y hy) k
  rw [← this, ← N77_2Fin.deck_comp]; rfl

/-- The start of `M` on the lifts of the first path `x.1`. -/
theorem start_on {i : ℤ} (hi : i = 0 ∨ i = 1) (m : ℤ) : ∃ u ∈ Ico 0 T, lineArc (deck m ∘ b'.pos) σ₁ = lineArc (deck (m - n + i) ∘ a.pos) u := by
  obtain ⟨u', hu', e⟩ := H.c₁ i hi
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc 0 T, θ₁ u = u' :=
    intermediate_value_Icc H.S.mT.1.le H.s₁.cont (by rw [H.s₁.lo, H.s₁.hi]; exact hu')
  have h1 : lineArc (deck m ∘ b'.pos) σ₁ = lineArc (deck (m - n + i) ∘ a.pos) u := by
    rw [lineArc_deck H.tm.h1 ⟨hu'.1, hu'.2.trans H.S'.mT.2.le⟩ e m, H.head_arc hu, show m - n + i + n = m + i by ring,
      ← N77_2Fin.deck_comp]; rfl
  refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun h => H.tip ?_⟩, h1⟩
  rw [trace_ex H.ho'.2.1, ← H.S.tT, ← h, ← ex_of_arc h1]
  exact ⟨σ₁, H.tm.h1, rfl⟩

theorem finish_on {i : ℤ} (hi : i = 0 ∨ i = 1) (m : ℤ) : ∃ u ∈ Icc U 1, lineArc (deck m ∘ b'.pos) σ₂ = lineArc (deck (m - n + i) ∘ a.pos) u := by
  obtain ⟨u', hu', e⟩ := H.c₂ i hi
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc U 1, θ₂ u = u' :=
    intermediate_value_Icc H.S.mU.2.le H.s₂.cont (by rw [H.s₂.lo, H.s₂.hi]; exact hu')
  refine ⟨u, hu, ?_⟩
  rw [lineArc_deck H.tm.h2 ⟨H.S'.mU.1.le.trans hu'.1, hu'.2⟩ e m, H.tail_arc hu, show m - n + i + n = m + i by ring, ← N77_2Fin.deck_comp]
  rfl

/-- The two lifts of the first paths and the arc of the second path between them. -/
theorem ears {i : ℤ} (hi : i = 0 ∨ i = 1) (m : ℤ) :
    ∃ u v, Ears (deck (m - n + i) ∘ a.pos) (deck (m + i) ∘ a'.pos) (deck m ∘ b'.pos) u v σ₁ σ₂ T := by
  obtain ⟨u, hu, e₁⟩ := H.start_on hi m
  obtain ⟨v, hv, e₂⟩ := H.finish_on hi m
  have hr : ∀ {s y : ℝ}, s ∈ Ioo (0 : ℝ) 1 → y ∈ 𝕀 → lineArc (deck (m - n + i) ∘ a.pos) s = lineArc (deck (m - n + i + n) ∘ a'.pos) y →
      (deck (m - n + i) ∘ a.pos) (N29_5Fin.lt s) ∈ range (deck (m + i) ∘ a'.pos) := by
    intro s y hs hy h
    have hy' := N29_5Fin.mem_Ioo_of_Diam hy (h ▸ N29_5Fin.lineArc_mem hs)
    rw [N29_5Fin.lineArc_mid hs, N29_5Fin.lineArc_mid hy', show m - n + i + n = m + i by ring] at h
    exact ⟨_, (N29_5Fin.pk_injective h).symm⟩
  have hd : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → s ≤ T → (deck (m - n + i) ∘ a.pos) (N29_5Fin.lt s) ∈ range (deck (m + i) ∘ a'.pos) := by
    intro s hs hsT
    have h1 := H.s₁.mono.monotoneOn.mapsTo_Icc ⟨hs.1.le, hsT⟩
    rw [H.s₁.lo, H.s₁.hi] at h1
    exact hr hs ⟨h1.1, h1.2.trans H.S'.mT.2.le⟩ (H.head_arc ⟨hs.1.le, hsT⟩ _)
  refine ⟨u, v, ⟨N77_2Fin.proper_deck H.pa _, N77_2Fin.proper_deck H.pa' _, N77_2Fin.proper_deck H.pb' _, ⟨hu.1, hu.2.le.trans H.hT.2⟩,
    ⟨H.hU.1.trans hv.1, hv.2⟩, H.tm.h1, H.tm.h2, H.tm.h12, e₁, e₂, ?_, ?_, ?_, ⟨hu.2, H.S.TU.trans_le hv.1⟩, hd H.S.mT le_rfl⟩⟩
  · rintro σ hσ ⟨s, hs, h⟩
    refine Set.disjoint_left.1 H.off (H.run_O hσ) ?_
    rw [← ex_of_arc h, trace_ex H.ho.1]
    exact ⟨s, hs, rfl⟩
  · rintro σ hσ ⟨s, hs, h⟩
    refine H.sepF σ hσ ?_
    rw [← ex_of_arc h, ← H.S.trA]
    exact ⟨s, ⟨hs.1, hs.2.trans hu.2.le⟩, rfl⟩
  · rintro s hs (h | h)
    · exact hd hs (h.trans hu.2.le)
    · have h0 : s ∈ Icc U 1 := ⟨hv.1.trans h, hs.2.le⟩
      have h1 := H.s₂.mono.monotoneOn.mapsTo_Icc h0
      rw [H.s₂.lo, H.s₂.hi] at h1
      exact hr hs ⟨H.S'.mU.1.le.trans h1.1, h1.2⟩ (H.tail_arc h0 _)

/-- **The lift of `M` in the lens belongs to the lift of `x'.1` which agrees with the lift of `x.1`.** -/
theorem shift_eq {l : Lens} (hl : l.incident a (a.translate 1)) {m : ℤ}
    (hm : ∀ σ ∈ Ioo σ₁ σ₂, deck m (b'.pos (N29_5Fin.lt σ)) ∈ points l.dom) : m = n := by
  obtain ⟨Tr, hab, -⟩ := N77_5Second.triple_of H.ho
  obtain ⟨Tr', -, -⟩ := N77_5Second.triple_of H.ho'
  have hUg : points l.dom ⊆ gap a (a.translate 1) := by
    obtain ⟨z, -, hz⟩ := hl.2.1
    rw [hz]; exact connectedComponentIn_subset _ _
  have pa := H.pa
  have pa1 := N77_2Fin.proper_deck pa 1
  have hA : Below a.pos (deck 1 ∘ a.pos) := N29_5Fin.below_of_up pa pa1 hab
  have pf : ∀ k : ℤ, ProperLine (deck k ∘ a.pos) := fun k => N77_2Fin.proper_deck pa k
  have disj : ∀ (k : ℤ) {z : ℂ}, z ∈ upSet (deck k ∘ a.pos) → z ∉ downSet (deck k ∘ a.pos) := fun k z h1 h2 =>
    Set.disjoint_left.1 (pf k).sides'.2.2.1 h1 h2
  rcases lt_trichotomy m n with h | h | h
  · exfalso
    obtain ⟨u, v, X⟩ := H.ears (.inr rfl) m
    have hb : Below (deck m ∘ b'.pos) (deck (m + 1) ∘ a'.pos) := by
      have := N40_4Fin.below_shift H.pb' (N77_2Fin.proper_deck H.pa' 1)
        (N29_5Fin.below_of_down H.pb' (N77_2Fin.proper_deck H.pa' 1) Tr'.bc) m
      rwa [N77_2Fin.deck_comp] at this
    refine X.down_case hb fun s _ hs h1 => ?_
    have h2 := N29_5Fin.below_deck pa hA (show m - n + 1 ≤ 0 by omega)
    rw [N29_5Fin.deck_zero_comp] at h2
    exact disj _ (h2.2 (hUg (hm s hs)).1) h1
  · exact h
  · exfalso
    obtain ⟨u, v, X⟩ := H.ears (.inl rfl) m
    have hb : Below (deck (m + 0) ∘ a'.pos) (deck m ∘ b'.pos) := by
      rw [add_zero]
      exact N40_4Fin.below_shift H.pa' H.pb' (N29_5Fin.below_of_up H.pa' H.pb' Tr'.ab) m
    refine X.up_case hb fun s _ hs h1 => ?_
    have h2 := N29_5Fin.below_deck pa hA (show 1 ≤ m - n + 0 by omega)
    exact disj _ h1 (h2.1 (hUg (hm s hs)).2)

end Cfg

end IGBlueprint.Lib.N77_5FinPrd.Fgo
