
namespace IGBlueprint.Root774b
open IGBlueprint IGBlueprint.AnnularCut
open Set Filter Topology MeasureTheory
open IGBlueprint.Lib.N77_4 (Ribbons Good Serves turn)

noncomputable def cellOf (k : Ribbons) : Cell :=
  (⟨k.V, k.U, k.A, k.a.start, k.a.finish, k.E, k.a⟩,
    ⟨k.W, k.Z, k.B, k.a'.start, k.a'.finish, k.E', k.a'⟩)

theorem atInfinity_deck (j : ℤ) : atInfinity (deck j) = OnePoint.map (fun w : ℂ => w + turn j) :=
  congrArg OnePoint.map (funext fun w => IGBlueprint.Lib.N77_4.deck_eq j w)

/-- The statement of `deformation`, word for word. -/
theorem deformation_proved (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) : ∃ level : Curve → Curve → ℕ,
    (∀ X Y, I.crossing (X,Y) → 0 < level X Y →
      ∃ X', I.crossing (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → I.crossing (X'',Y) →
        ∃ Y', I.crossing (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → I.crossing (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ C : Set Cell, C.Countable ∧ (∀ k ∈ C, matchPair I k.1 k.2) ∧
      ∀ X Y, I.crossing (X,Y) → level X Y = 0 →
        ∃ k ∈ C, lands I k.1 false X ∧ I.crossing (X, k.2.model) := by
  set F : IGBlueprint.Lib.N77_4.Frame := ⟨I.modulus, I.driver, I.force⟩ with hF
  have hm : 0 < F.modulus := hI.2.2.2.1
  have hsF : F.force - F.driver ∈ Ioo 0 fullTurn := hs
  refine ⟨IGBlueprint.Lib.N77_4.level,
    IGBlueprint.Lib.N77_4.deform_xing F hm hs I.receive, ?_⟩
  obtain ⟨C, cC, good, serve⟩ := IGBlueprint.Lib.N77_4.cover F hm hsF I.receive
  refine ⟨cellOf '' C, cC.image _, ?_, fun X Y h hl => ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    have G := good k hk
    obtain ⟨sa, sa', -, -, -, -⟩ := IGBlueprint.Lib.N77_4.walls_of_xing hm hsF G.xing
    have valid : ∀ {a : Curve} {A : SphereMap} {V U E : Set Sph},
        IGBlueprint.Lib.N77_4Band.Tube I.modulus a A V U E → a.Simple →
        (⟨V, U, A, a.start, a.finish, E, a⟩ : Ribbon).valid ∧
          ribbonFull ⟨V, U, A, a.start, a.finish, E, a⟩ (I.base ∪ I.oneEdge) := by
      intro a A V U E T s
      refine ⟨⟨⟨T.ext, T.zero, T.inf⟩, T.sub, T.cl, T.front, s, rfl, rfl, T.model⟩,
        ⟨T.isOpen, T.ends, T.chord⟩, ⟨T.isOpen, T.onWalls, T.sector⟩, T.flank⟩
    obtain ⟨v1, f1⟩ := valid G.first sa
    obtain ⟨v2, f2⟩ := valid G.second sa'
    refine ⟨v1, v2, f1, f2, G.strip, fun j => ?_, fun j hj => ?_, G.xing⟩
    · rw [atInfinity_deck]
      exact G.apart j
    · rw [atInfinity_deck]
      exact G.self j hj
  · obtain ⟨k, hk, hstart, htrace, hx⟩ := serve X Y h hl
    refine ⟨cellOf k, ⟨k, hk, rfl⟩, ⟨hstart, htrace, hx.2.1, ?_, ?_⟩, hx⟩
    · rintro z hz
      exact hz.1
    · obtain ⟨-, -, pX, -, W, -⟩ := IGBlueprint.Lib.N77_4.walls_of_xing hm hsF hx
      refine le_antisymm (csInf_le ?_ (mem_insert _ _))
        (le_csInf (insert_nonempty _ _) ?_)
      · refine ⟨0, ?_⟩
        rintro t (rfl | ⟨ht, -⟩)
        exacts [zero_le_one, ht.1]
      · rintro t (rfl | ⟨ht, hin⟩)
        · exact le_rfl
        by_contra hlt
        push Not at hlt
        obtain ⟨z, hz, e⟩ := hin
        rw [IGBlueprint.Lib.N77_4.run_eq_pt pX ht] at e
        have lt := W.ult t ⟨ht.1, hlt⟩
        rw [← OnePoint.coe_injective e] at lt
        exact absurd (show z.re = I.modulus from hz) lt.ne

#print axioms deformation_proved
end IGBlueprint.Root774b
