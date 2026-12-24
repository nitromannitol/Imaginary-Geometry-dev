import IGBlueprint.Lib.N11_4TgoNer
import IGBlueprint.Lib.N11_4TgaCut
import IGBlueprint.Lib.N11_4Tgj

/-! # Node 11.4, `TrimGateStmt`: the clause `first`

The base points of both gates lie in `firstPart`. `Seen` is what T2 has to say for this, besides `Shut`; `seenStep` proves it from the hypotheses of `ShutStep`,
and `first_of` reads the clause off it. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tga
open IGBlueprint.Lib.N11_4Sqg (Pair Arc RefGate lft rgt)
open IGBlueprint.Lib.N11_4Scw (long)

/-- **The gates are seen from each other along `A`**, off any closed set which does not meet the gates and `A`. -/
def Seen (d : ChordData) (c : ℝ) (A : Curve) (G : Fin 2 → ℂ → Sph) : Prop :=
  ∀ T : Set Sph, IsClosed T → (∀ i, Disjoint T (G i '' withRails)) → Disjoint T (dilation c '' A.trace) →
    ∀ i, G i ⟨-2, 1/2⟩ ∈ connectedComponentIn (d.region \ ((⋃ j, G j '' transverse) ∪ T)) (G 0 ⟨-2, 1/2⟩)

/-- The two gates in the chart. -/
theorem two_of {d : ChordData} {X : Side → Set Sph} {P : Set Sph} {c : ℝ} {N₀ : Set Sph} {N C : Side → Set Sph} {A : Curve} {B : Side → Curve} {δ : ℝ} {g : Side → ℂ → Sph}
    (S : Seats d X P c N₀ N C A B) (hg : ∀ s, RefGate (N s) (C s) (lft (ori s) A (B s)) (rgt (ori s) A (B s)) δ (g s)) :
    ∃ G u v, Two d c N₀ A (fun s => dilation c ∘ g s) G u v := by
  have ends : ∀ s, pt 0 ∈ X s ∧ pole ∈ X s := fun s => by
    obtain ⟨x, hx, -, e⟩ := (S.seat s).chord
    rw [e]
    exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, hx.1⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, hx.2.1⟩⟩
  choose N' C' hN hC hG using fun s => gp_of (S.seat s) (hg s)
  choose G u v L using fun s => lf_of (S.seat s) (ends s.opp).1 (ends s.opp).2 (S.sub s) (hN s) (hC s) S.leaveA (S.leaveB s) (hG s)
  refine ⟨G, u, v, L, (S.seat .left).good.2.1, (S.seat .left).good.2.2, ?_⟩
  obtain ⟨N₁, C₁, -, n1, c1, G₁⟩ := hg .left
  obtain ⟨N₂, C₂, -, n2, c2, G₂⟩ := hg .right
  have key : ∀ (s : Side) (N₁ C₁ : Set Sph), N s ⊆ N₁ → C s ⊆ C₁ → N11_4Sqg.Good N₁ C₁ (lft (ori s) A (B s)) (rgt (ori s) A (B s)) δ (g s) → ∀ p ∈ long, g s p ∉ N₁ ∪ C₁ := by
    intro s N₁ C₁ n1 c1 G p hp
    obtain ⟨⟨s₀, s₁, a, α, a1, a2, a3⟩, t₀, t₁, b, β, b1, b2, b3⟩ := N11_4Sqo.rails_split G.rails
    rcases N11_4Sqo.inner_or hp with h | h
    · exact (gate_cut G h).2.1
    · rcases N11_4Sqo.rl_cases (ori s) h with k | k
      · rw [k, a3 _ (abs_le.1 hp.1)]; exact a.off _ (a2 (abs_le.1 hp.1))
      · rw [k, b3 _ (abs_le.1 hp.1)]; exact b.off _ (b2 (abs_le.1 hp.1))
  exact fun p hp p' hp' e => win_disj S.apart n1 c1 n2 c2 G₁ (key _ _ _ n1 c1 G₁) (key _ _ _ n2 c2 G₂) p hp p' hp' ((S.seat .left).dinj e)

/-- **What T2 has to say more**, from its own hypotheses. -/
theorem seenStep {d : ChordData} {X : Side → Set Sph} {P : Set Sph} {c : ℝ} {N₀ : Set Sph} {N C : Side → Set Sph} {A : Curve} {B : Side → Curve} {δ : ℝ} {g : Side → ℂ → Sph}
    (S : Seats d X P c N₀ N C A B) (hg : ∀ s, RefGate (N s) (C s) (lft (ori s) A (B s)) (rgt (ori s) A (B s)) δ (g s)) :
    Seen d c A fun i => dilation c ∘ g (sd i) := by
  obtain ⟨G, u, v, W⟩ := two_of S hg
  intro Z hZ h1 h2 i
  have un : (⋃ j : Fin 2, (dilation c ∘ g (sd j)) '' transverse) = (dilation c ∘ g .left) '' transverse ∪ (dilation c ∘ g .right) '' transverse := by
    ext p
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
    rfl
  show (dilation c ∘ g (sd i)) ⟨-2, 1/2⟩ ∈ connectedComponentIn (d.region \ ((⋃ j : Fin 2, (dilation c ∘ g (sd j)) '' transverse) ∪ Z)) ((dilation c ∘ g .left) ⟨-2, 1/2⟩)
  rw [un]
  exact W.base_mem hZ (fun s => by cases s; exacts [h1 0, h1 1]) h2 (sd i)

/-- **The clause `first`**: the base points of both gates lie in the part of the tip, the hull of the other end taken away. -/
theorem first_of {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows .redraw)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {A : Curve} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
    (hA : dilation (scl J₀ x) '' A.trace ⊆ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace ∩ x.P.trace)
    (S : Seen x.d (scl J₀ x) A (phys (x.key J₀ J₁ .redraw))) (T : TrimGateAt J₀ J₁ .redraw phys W x) :
    ∀ i, phys (x.key J₀ J₁ .redraw) i ⟨-2, 1/2⟩ ∈ firstPart J₀ J₁ .redraw phys x := by
  have hG := N11_4Tgj.heights E ok
  have h₁ : hull J₁ .redraw x.D₁ ⊆ J₁.e.near (x.D₁ - 13 * J₁.L) :=
    (N11_4Tgj.hull_near E.ok₁ _).trans (N11_4Rdn.near_mono (by have := E.ok₁.pos; linarith))
  exact S _ (N11_4Tff.hull_closed E.ok₁ .redraw x.D₁) (fun i => ((T.offHull i).mono_right subset_union_right).symm) (disjoint_left.2 fun p hp h =>
    N11_4Tff.path_off E hκ₀ ok (hA h).2 (subset_closure (N11_4Tgj.cross_half E.ok₀ ok (hA h).1)) (h₁ hp))

end IGBlueprint.Lib.N11_4Tgo
