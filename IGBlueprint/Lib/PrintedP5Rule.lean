import IGBlueprint.Lib.PrintedP5Two

/-!
# IG IV, Theorem 1.7: the pair rule for the cut pieces of two flow lines

Two lines are cut as in `CutAt`: the pieces that remain are the times `A` of the first and `B` of the second line. The
pieces need not be simple. A path which reads a piece with a clock that stays before the end of the piece obeys the pair
rule with itself (`self_rule`) and with every such path of the other piece (`cross_rule`). `ae_pair_rules` puts this
together: one path for each piece, one clock for each path, and all four pairs. The simple parts of a piece are read by
clocks of their own from the one path of the piece; this is the form in which contacts of simple arcs are counted.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin IGBlueprint.Lib.N30_1Fin

variable {X Y : ℝ → ℂ} {S T Tx Ty : ℝ} {θ θ' : ℝ → ℝ}

/-- A clock with values before the time `T`. -/
structure Before (θ : ℝ → ℝ) (T : ℝ) : Prop where
  cont : Continuous θ
  mono : StrictMono θ
  lt : ∀ s, θ s < T

/-- There is a clock before every time, and it takes every earlier value. -/
theorem exists_before (T : ℝ) : ∃ θ, Before θ T ∧ ∀ r < T, ∃ s, θ s = r := by
  refine ⟨fun s => T - Real.exp (-s), ⟨by fun_prop, fun x y hxy => ?_, fun s => sub_lt_self _ (Real.exp_pos _)⟩,
    fun r hr => ⟨-Real.log (T - r), ?_⟩⟩
  · have := Real.exp_lt_exp.2 (neg_lt_neg hxy)
    show T - _ < T - _
    linarith
  · show T - Real.exp (- -Real.log (T - r)) = r
    rw [neg_neg, Real.exp_log (sub_pos.2 hr)]; ring

theorem Before.germ (h : Before θ T) (X : ℝ → ℂ) (s : ℝ) : Germ (X ∘ θ) X s (θ s) :=
  ⟨1, one_pos, θ, rfl, h.cont.continuousOn, h.mono.strictMonoOn _, fun _ _ => rfl⟩

/-- **One piece and itself.** The path does not run along its past before `T`, never runs against itself, and crosses
itself finitely often up to `T`. -/
theorem self_rule (hc : Continuous X) (ha : ∀ s, LocArc X s) (hrev : ∀ s t, ¬ Co X (neg X) s (-t))
    (hT : ∀ s r, s < r → r < T → ¬ Co X X s r)
    (hfin : {q : ℝ × ℝ | q.1 ≤ T ∧ q.2 ≤ T ∧ XP X X q.1 q.2}.Finite) (hθ : Before θ T) :
    PairRule (X ∘ θ) (X ∘ θ) := by
  have hg := hθ.germ X
  have hl : ∀ s, LocArc (X ∘ θ) s := fun s => locArc_of_germ (hg s) (ha _)
  have hc' : Continuous (X ∘ θ) := hc.comp hθ.cont
  have hone : ∀ s t, Germ (X ∘ θ) (X ∘ θ) s t → s = t := fun s t hst => by
    have h1 : Germ X X (θ s) (θ t) := ((Germ.symm (hg s)).trans hst).trans (hg t)
    rcases lt_trichotomy s t with h2 | h2 | h2
    · exact absurd h1.co (hT _ _ (hθ.mono h2) (hθ.lt t))
    · exact h2
    · exact absurd (Germ.symm h1).co (hT _ _ (hθ.mono h2) (hθ.lt s))
  refine ⟨fun J hJ => ?_, fun a b c d hab hcd hsub hinj => ?_, ?_⟩
  · have : {s | ∃ t ∈ J, Germ (X ∘ θ) (X ∘ θ) s t} = J := by
      ext s
      constructor
      · rintro ⟨t, ht, hst⟩
        exact hone s t hst ▸ ht
      · exact fun hs => ⟨s, hs, Germ.refl _ _⟩
    rw [this]; exact hJ
  · obtain ⟨s, hs, t, ht, h1 | h1⟩ := goalRun _ _ hc' hc' hl a b c d hab hcd hsub hinj
    · exact ⟨s, Ioo_subset_Icc_self hs, t, ht, h1⟩
    · exact absurd (((Germ.symm (hg s)).co.trans h1.co).trans (hg t).co_neg) (hrev _ _)
  · have hfin' : {q : ℝ × ℝ | XP (X ∘ θ) (X ∘ θ) q.1 q.2}.Finite :=
      (hfin.preimage (hθ.mono.injective.prodMap hθ.mono.injective).injOn).subset fun q hq =>
        ⟨(hθ.lt q.1).le, (hθ.lt q.2).le, hq.germ (hg q.1) (hg q.2)⟩
    refine ⟨(fun q : ℝ × ℝ => (X ∘ θ) q.2) '' {q : ℝ × ℝ | XP (X ∘ θ) (X ∘ θ) q.1 q.2},
      hfin'.image _, fun s t hst hs => ?_⟩
    obtain ⟨f, hf⟩ := exists_flat (hl t)
    refine ⟨f.F, ⟨hf.2.1, ?_⟩, noSwitch_of_not_xp hst hf fun h => hs ⟨(t, s), h, rfl⟩⟩
    obtain ⟨N, hN, -, h0⟩ := hf.2.2
    filter_upwards [hN] with u hu using h0 u hu

/-- **A piece of one line and a piece of the other**, before the cut. -/
theorem cross_rule (h : Mate X Y) (hrev : ∀ s t, ¬ Co X (neg Y) s (-t)) (hno : ∀ s < S, ∀ t < T, ¬ Co X Y s t)
    (hfin : {q : ℝ × ℝ | q.1 ≤ T ∧ q.2 ≤ S ∧ XP Y X q.1 q.2}.Finite) (hθ : Before θ S) (hθ' : Before θ' T) :
    PairRule (X ∘ θ) (Y ∘ θ') :=
  h.pairRule hrev hθ.cont hθ.mono hθ'.cont hθ'.mono (fun s t => hno _ (hθ.lt s) _ (hθ'.lt t))
    ((hfin.preimage (hθ'.mono.injective.prodMap hθ.mono.injective).injOn).subset fun q hq =>
      ⟨(hθ'.lt q.1).le, (hθ.lt q.2).le, hq⟩)

/-- The four pair rules for the pieces `A` and `B` of the paths `X` and `Y`. -/
structure PairRules (X Y : ℝ → ℂ) (A B : Set ℝ) : Prop where
  fst : ∀ S ∈ A, ∀ θ, Before θ S → PairRule (X ∘ θ) (X ∘ θ)
  snd : ∀ T ∈ B, ∀ θ, Before θ T → PairRule (Y ∘ θ) (Y ∘ θ)
  cross : ∀ S ∈ A, ∀ T ∈ B, ∀ θ θ', Before θ S → Before θ' T →
    PairRule (X ∘ θ) (Y ∘ θ') ∧ PairRule (Y ∘ θ') (X ∘ θ)

variable {p : Seed} {b : Background} {u₁ u₂ : ℂ}

/-- **The pair rule for two lines** (B3c). Almost surely, for any two last times, the two lines have cut pieces which
show all that the lines show up to these times, except possibly the two starts, and which obey the pair rule. -/
theorem ae_pair_rules (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (v₁ v₂ : ℝ)
    (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U) :
    ∀ᵐ h ∂b.law, ∀ x y, x = lg (offGraph b p u₁ v₁ h) → y = lg (offGraph b p u₂ v₂ h) →
      ∀ L L', ∃ A B, CutAt (ex x) (ex y) (Complex.exp u₁) (Complex.exp u₂) L L' A B ∧
        PairRules (ex x) (ex y) A B := by
  filter_upwards [ae_two_lines hb hp hk v₁ v₂ hu₁ hu₂, ae_two_lines hb hp hk v₁ v₁ hu₁ hu₁,
    ae_two_lines hb hp hk v₂ v₂ hu₂ hu₂] with h h1 h2 h3 x y hx hy L L'
  obtain ⟨⟨-, d2⟩, ⟨hm, hr⟩, f1, f2, hcut⟩ := h1 x y hx hy
  obtain ⟨-, ⟨-, rx⟩, fx, -⟩ := h2 x x hx hx
  obtain ⟨-, ⟨-, ry⟩, fy, -⟩ := h3 y y hy hy
  obtain ⟨A, B, hAB⟩ := hcut L L'
  refine ⟨A, B, hAB, fun S hS θ hθ => self_rule hm.cx hm.ax rx (hAB.self₁ S hS) (fx S S) hθ,
    fun T hT θ hθ => self_rule hm.cy hm.ay ry (hAB.self₂ T hT) (fy T T) hθ,
    fun S hS T hT θ θ' hθ hθ' => ⟨cross_rule hm hr (hAB.pair S hS T hT) (f2 S T) hθ hθ', ?_⟩⟩
  exact cross_rule hm.symm d2.norev (fun t ht s hs hco => hAB.pair S hS T hT s hs t ht hco.symm) (f1 S T) hθ' hθ

end IGBlueprint.PrintedP5
