import IGBlueprint.Lib.N11_4TghArc
import IGBlueprint.Lib.N11_4Tgg
import IGBlueprint.Lib.N11_4TghLin

/-! # Node 11.4, `TrimGateStmt`, L4: the line of the chart

`order_of`: at one chord, on the side `s`, one reads from the tip on the crossing backwards, the hull, the flank, the far levels. The clause `Turns` is the last clause of `Hull`
in the corrected text (F114L3.md). `orderStep_of`: `OrderStep`, when `Hull` gives `Turns`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga IGBlueprint.Lib.N11_4Tgj
open IGBlueprint.Lib.N11_4Tgg (Turns)
open IGBlueprint.Lib.N11_4Sqg (Pair)

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {N C : Set Sph} {KA : Set Curve} {KB : Side → Set Curve}

/-- The flank ends at the goal. -/
theorem leg_goal (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {c : Curve} (hc : halfChord c) : x.d.f pole = leg J₀ c 1 := by
  have h : x.d.f pole = J₁.e.turn (pt 0) := ok.goal
  have h0 : c.run 0 = pt 0 := hc.1
  have h1 : c.run 1 = pole := hc.2.1
  have o := E.other
  rw [h]
  unfold leg N11_4Tfa.dir
  revert o
  cases J₀.e <;> cases J₁.e <;> intro o
  · exact absurd rfl o
  · rw [ite_eq_left rfl, h1]; exact N7_1C.exchange_zero
  · rw [ite_eq_right (by decide), sub_self, h0]; rfl
  · exact absurd rfl o

/-- **The line at one chord.** -/
theorem order_of (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (hP : Pair N C)
    (H : Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB) (hT : Turns J₀ .redraw (x.key J₀ J₁ .redraw).2.1 C) (s : Side) :
    ∃ ρ σ : ℝ → ℝ, ContinuousOn ρ I ∧ StrictAntiOn ρ I ∧ ρ 1 = 0 ∧
      (∀ r ∈ I, x.d.f (realPt (s.sign * ρ r)) = dilation (scl J₀ x) ((arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).run r)) ∧
      ContinuousOn σ I ∧ StrictMonoOn σ I ∧ ρ 0 ≤ σ 0 ∧
      (∀ r ∈ I, x.d.f (realPt (s.sign * σ r)) = dilation (scl J₀ x) ((arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)).run r)) ∧
      (∀ y ∈ Icc (ρ 0) (σ 0), x.d.f (realPt (s.sign * y)) ∈ dilation (scl J₀ x) '' N) ∧
      ∀ y, σ 1 ≤ y → x.d.f (realPt (s.sign * y)) ∈ dilation (scl J₀ x) '' C := by
  set k := (x.key J₀ J₁ .redraw).2.1 with hk
  set t := departSide J₀.e s with ht
  obtain ⟨P, X⟩ := cross_of E.ok₀ ok hP H
  obtain ⟨b, τ, F⟩ := flank_of E ok hx hP H hT t
  obtain ⟨θ, t1, t2, t3, t4, t5, t6⟩ := F.clock
  set A : ℝ → Sph := fun r => dilation (scl J₀ x) ((arcA J₀ .redraw k).run r) with hA
  have Ai : A '' I = dilation (scl J₀ x) '' (arcA J₀ .redraw k).trace := image_comp _ _ _
  have AX : ∀ r ∈ I, A r ∈ dilation (scl J₀ x) '' (crossA J₀ .redraw k).trace := fun r hr => mem_image_of_mem _ (X.arc ⟨r, hr, rfl⟩)
  have PA : P ∪ A '' I ⊆ x.P.trace := by
    rintro _ (h | ⟨r, hr, rfl⟩)
    · exact X.sub h
    · exact X.cross (AX r hr)
  have Rs : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    obtain ⟨z, -, e⟩ := ok.region
    rw [e]; exact connectedComponentIn_subset _ _
  have T : Two x.d.f x.d.region s P A (leg J₀ (x.c t)) b := {
    chart := ok.good.2.1
    sub := ok.good.2.2
    b0 := F.b0
    b1 := F.bτ.trans F.τ1
    contA := (dil_ct _).comp_continuousOn (N11_3Fin.run_cont _)
    injA := fun u hu v hv h => H.isA.simple hu hv (scl_inj J₀ x h)
    contG := leg_cont _ _
    injG := leg_inj (hx t).2
    closed := X.closed
    conn := X.conn
    offE := disjoint_left.2 fun p hp h => (Rs h).2 (Or.inr (X.sub hp))
    offA := fun u hu h => (Rs h).2 (Or.inr (PA (Or.inr ⟨u, hu, rfl⟩)))
    offG := fun u hu h => (Rs h).2 (Or.inl (mem_iUnion.2 ⟨t, ⟨_, dir_mem J₀ hu, rfl⟩⟩))
    start := X.start
    outE := X.out
    outG := fun u hu ⟨w, hw, e⟩ => F.off w hw (e ▸ AX u ⟨hu.1.le, hu.2⟩)
    late := fun u hu h => F.path u hu (PA h)
    tip := by
      have h2 : (arcA J₀ .redraw k).finish = (crossA J₀ .redraw k).finish := N11_4Tgg.tail_finish _ _
      have h3 : (crossA J₀ .redraw k).finish = dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) (x.cross J₀ .redraw).finish :=
        N62_6Fin.finish_map' (dil_ct _).continuousOn
      have h4 : x.d.f (pt 0) = x.P.finish := ok.tip
      show _ = dilation _ (arcA J₀ .redraw k).finish
      rw [h2, h3, dil_box, N11_4Tgg.cross_tip E.ok₀ ok, h4]
    goal := leg_goal E ok (hx t).1
    bank := fun y hy => by
      have h1 : x.d.f (realPt (s.sign * y)) ∈ bank x.d.f s := ⟨_, ⟨_, by cases s <;> simpa [Side.sign, Side.ray] using hy, rfl⟩, rfl⟩
      rcases ok.banks s h1 with h | h
      · obtain ⟨u, hu, e⟩ := (trace_path J₀ (x.c t)).1 h
        exact Or.inr ⟨u, hu, e⟩
      · rcases X.cover h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Ai ▸ h)) }
  obtain ⟨ρ, σ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := T.read
  have sub : Icc b τ ⊆ Ico b 1 := fun u hu => ⟨hu.1, hu.2.trans_lt F.τ1⟩
  refine ⟨ρ, σ ∘ θ, a1, a2, a3, a4, a5.comp t1 fun r hr => sub (t3 hr), fun u hu v hv h => a6 (sub (t3 hu)) (sub (t3 hv)) (t2 hu hv h), ?_, fun r hr => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · show ρ 0 ≤ σ (θ 0); rw [t4]; exact a7
  · rw [t6 r hr]; exact a8 _ (sub (t3 hr))
  · have hy' : y ∈ Icc (ρ 0) (σ b) := by rw [← t4]; exact hy
    have hc : x.d.f (realPt (s.sign * y)) ∈ closure half :=
      closure_mono ok.good.2.2 (((ok.good.2.1.2 _ (N7_3Fin.realPt_mem _)).mono subset_closure).mem_closure (N7_3Fin.realPt_mem _) ok.good.2.1.1.2.2.1.mapsTo)
    rcases a9 y hy' with h | ⟨u, hu, e⟩
    · exact X.back ⟨h, hc⟩
    · exact (show leg J₀ (x.c t) u = x.d.f (realPt (s.sign * y)) from e) ▸ F.early u hu
  · have hy' : σ τ ≤ y := by rw [← t5]; exact hy
    obtain ⟨u, hu, e⟩ := a10 τ ⟨F.bτ.le, F.τ1⟩ y hy'
    exact (show leg J₀ (x.c t) u = x.d.f (realPt (s.sign * y)) from e) ▸ F.late u hu

/-- **L4.** -/
theorem orderStep : OrderStep .redraw := fun _ _ E _ _ _ _ _ _ _ _ _ _ _ _ ok hx _ _ _ _ _ hP H s => order_of E ok hx hP H H.turns s

end IGBlueprint.Lib.N11_4Tgh
