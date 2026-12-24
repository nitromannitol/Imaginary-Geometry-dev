import IGBlueprint.Lib.N11_4RtmLaw
import IGBlueprint.Lib.N11_4Rdm2Top
import IGBlueprint.Lib.N11_4RtwTxt

/-! # Node 11.4: two twin states of the redrawn chord are twins for 11.1

`N11_4Rtw.twins_twin` over `Mid3S`, that is for flanks which are simple half chords. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rtm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Rtw
open IGBlueprint.Lib.N11_4Rgd (mcd)

variable {k : ℝ} {p : Profile} {J₀ J₁ : Junction} {A : Scheme} {L D D₀ D₁ : ℝ} {C : Copy A} {V : Set (Rec × Curve)} {W : Rec → Walks}
  {X : Rec × Curve → ChordData}

/-- Two states with the same missing ends and path, and arcs with matching labels, are twins for 11.1, before and after. -/
theorem twins_twin (Q : Mid3S k p J₀ J₁) (S : StatesA k p C L D J₀ J₁ D₀ D₁ V W X) (hP : ∀ z ∈ V, PathIn J₀ D₀ (W z.1) z.2) (hB : Based p L A J₀ J₁) (ht : Tied p L J₀ J₁ C D D₀ D₁)
    {r R : ℝ} (tw : TwinsB k p C L D J₀ J₁ D₀ D₁ (Q.H + r + 1) R) {S₁ S₂ : Walks} {b : WalkEnds} {u m m' : Curve}
    (h₁ : ((S₁, b), u) ∈ V) (h₂ : ((S₂, b), u) ∈ V)
    (a₁ : (mcd J₀ D₀ D₁ (W (S₁, b)) u (X ((S₁, b), u))).Arc J₀ J₁ .redraw m) (a₂ : (mcd J₀ D₀ D₁ (W (S₂, b)) u (X ((S₂, b), u))).Arc J₀ J₁ .redraw m')
    (hm : C.matchEnds p L D R (S₁, glue J₀ D₀ ((box₀ J₀).box.crossing u, m)) (S₂, glue J₀ D₀ ((box₀ J₀).box.crossing u, m')))
    {e e' : Curve} (c₁ : e.trace ⊆ closure half) (c₂ : e'.trace ⊆ closure half)
    (p₁ : Q.phys (sig J₀ D₀ D₁ ((S₁, b), u), e) = m) (p₂ : Q.phys (sig J₀ D₀ D₁ ((S₂, b), u), e') = m') (t : Bool) :
    TwinAt r ((Q.C (mcd J₀ D₀ D₁ (W (S₁, b)) u (X ((S₁, b), u)))).A t)
      ((Q.C (mcd J₀ D₀ D₁ (W (S₂, b)) u (X ((S₂, b), u)))).A t) e e' := by
  have k₁ := okS S _ h₁
  have k₂ := okS S _ h₂
  obtain ⟨w₁, r₁⟩ := S.back _ h₁
  obtain ⟨w₂, r₂⟩ := S.back _ h₂
  obtain ⟨hkey, n₀, n₁⟩ := tw _ w₁ _ w₂ (by rw [r₁, r₂]) _ _ u m m' (hP _ h₁) (hP _ h₂) k₁.1 k₂.1 a₁ a₂ (by rw [r₁, r₂]; exact hm)
  set x := mcd J₀ D₀ D₁ (W (S₁, b)) u (X ((S₁, b), u)) with hx
  set y := mcd J₀ D₀ D₁ (W (S₂, b)) u (X ((S₂, b), u)) with hy
  obtain ⟨l₁, l₂⟩ := Q.loc x y k₁ k₂ hkey
  have vx := Q.valid x k₁
  have vy := Q.valid y k₂
  -- the places
  have pl : ∀ i, EqOn ((Q.C x).before.place i) ((Q.C y).before.place i) withRails := fun i q hq => by
    rw [Q.gKey x k₁ i hq, Q.gKey y k₂ i hq, hkey]
  have pt : ∀ i, EqOn (((Q.C x).A t).place i) ((Q.C x).before.place i) withRails := fun i => by
    cases t
    exacts [fun _ _ => rfl, (vx.2.2.2.2.1 i).symm]
  have pt' : ∀ i, EqOn (((Q.C y).A t).place i) ((Q.C y).before.place i) withRails := fun i => by
    cases t
    exacts [fun _ _ => rfl, (vy.2.2.2.2.1 i).symm]
  have cen : rCenter ∈ withRails := by
    have := N11_1Wid.rCenter_rect
    exact ⟨this.1, this.2.1.le, this.2.2.le⟩
  -- the windows
  have wi : ∀ i, N11_4Rdm2.win ((Q.C x).A t) i r ⊆ J₀.e.near (D₀ - (Q.H + r + 1)) ∨ N11_4Rdm2.win ((Q.C x).A t) i r ⊆ J₁.e.near (D₁ - (Q.H + r + 1)) :=
    fun i => by
      unfold N11_4Rdm2.win
      rw [pt i cen]
      exact (Q.gLev x k₁ i).imp (fun h => band_sub_near _ h (by linarith)) fun h => band_sub_near _ h (by linarith)
  have nb : ((Q.C x).A t).nearby r ⊆ J₀.e.near (D₀ - (Q.H + r + 1)) ∪ J₁.e.near (D₁ - (Q.H + r + 1)) :=
    iUnion_subset fun i => (wi i).elim (fun h => h.trans subset_union_left) fun h => h.trans subset_union_right
  -- the chords
  have ag : ∀ Z : Region, IsOpen Z → x.d.agrees y.d Z → ((Q.C x).A t).d.agrees ((Q.C y).A t).d Z := fun Z hO hZ => by
    cases t
    · have e₁ := Q.d₀ x k₁
      have e₂ := Q.d₀ y k₂
      show (Q.C x).before.d.agrees (Q.C y).before.d Z
      rwa [e₁, e₂]
    · exact l₁ Z hO hZ
  have od : ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a, InOrder x.d y.d (J.e.near a) → (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
      InOrder ((Q.C x).A t).d ((Q.C y).A t).d (J.e.near a) := fun J hJ a h1 h2 => by
    cases t
    · have e₁ := Q.d₀ x k₁
      have e₂ := Q.d₀ y k₂
      show InOrder (Q.C x).before.d (Q.C y).before.d _
      rwa [e₁, e₂]
    · exact l₂ J hJ a h2
  -- the arcs
  have cm : ∀ {z : Rec × Curve} (hz : z ∈ V) {e : Curve}, e.trace ⊆ closure half →
      ((Q.C (mcd J₀ D₀ D₁ (W z.1) z.2 (X z))).A t).physical e = Q.phys (sig J₀ D₀ D₁ z, e) := fun {z} hz {e} he => by
    have ok := okS S z hz
    have i1 := Q.image _ ok e he
    have i2 := Q.common _ ok
    rw [S.trim hB ht hz] at i1 i2
    rw [i1]
    refine CurveMapCongr.map_congr fun q hq => ?_
    have i3 := i2 (he hq)
    rw [← Q.d₀ _ ok] at i3
    cases t
    · exact i3
    · exact ((Q.valid _ ok).2.2.1.1 (he hq)).symm.trans i3
  have ph₁ : ((Q.C x).A t).physical e = m := (cm h₁ c₁).trans p₁
  have ph₂ : ((Q.C y).A t).physical e' = m' := (cm h₂ c₂).trans p₂
  refine ⟨fun i q hq => ((pt i hq).trans (pl i hq)).trans (pt' i hq).symm, agrees_union nb (ag _ (N12_2Fin.near_open _ _) n₀.agree) (ag _ (N12_2Fin.near_open _ _) n₁.agree), fun i => ?_,
    fun i => ?_⟩
  · exact (wi i).elim (fun h => (od J₀ (Or.inl rfl) _ n₀.order n₀.flank).mono h) fun h => (od J₁ (Or.inr rfl) _ n₁.order n₁.flank).mono h
  · rw [ph₁, ph₂]
    exact (wi i).elim (fun h => ordered_anti h n₀.arc) fun h => ordered_anti h n₁.arc

end IGBlueprint.Lib.N11_4Rtm
