import IGBlueprint.Lib.N11_4LineValues
import MoT.S16C5B
import MoT.Sk16Fib

/-!
# 16.C5b, main theorem: the map out of the sphere.

`Φ` is defined on the trace by the time and off the trace by the chart of the bead; `value_eq` says that it does not depend on the time.
The gluing lemma `continuous_glue` is in `S16C5B.lean`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint MoT.Anc
open scoped Classical

namespace MoT.S16C5

variable {γ : ℝ} {q : Dec ⊤ 1} {d : CutData} {p : ℝ → Sph} {G : ℕ → SphereMap}

/-- **Beads of the sample shrink** (`Sk16.sample_small`, here from the proved 16.C5a). -/
theorem sample_small (hd : IsSlitCut γ q d) (hg : Sk16.SlitGeometry (q.2 0) d) {ε : ℝ} (hε : 0 < ε) :
    {m | (d.out m).isSome ∧ ε < sDiam ((d.piece m).F '' half)}.Finite :=
  beads_shrink (p := (q.2 0).run) (Lib.N1_2.continuousOn_run _) (I := {m | (d.out m).isSome}) (G := fun m => (d.piece m).F)
    (fun _ hm => ⟨_, Sk16.piece_comp hd hg hm, (Sk16.piece_ext hd hm).1⟩) (fun _ hm _ hm' h => Sk16.piece_inj hd hm hm' h) hε

/-- The marks of a bead, in the sphere and in the target. -/
theorem piece_marks (hd : IsSlitCut γ q d) (hp : ContinuousOn p unitInterval)
    (hG : ∀ m, (d.out m).isSome → ContinuousOn (G m) (closure half))
    (hl : ∀ s m x, (d.out m).isSome → 0 < x → G m (realPt (s.sign * x)) = p ((d.piece m).u s x)) {m : ℕ} (hm : (d.out m).isSome)
    (s : Side) : ((d.piece m).a s ∈ unitInterval ∧ (d.piece m).b s ∈ unitInterval) ∧
      ((d.piece m).F (pt 0) = (q.2 0).run ((d.piece m).a s) ∧ (d.piece m).F pole = (q.2 0).run ((d.piece m).b s)) ∧
      G m (pt 0) = p ((d.piece m).a s) ∧ G m pole = p ((d.piece m).b s) := by
  obtain ⟨hch, h0, hab, h1, -, hmo, hi, -⟩ := (Sk16.piece_of hd hm).1.2 s
  exact ⟨⟨⟨h0, hab.le.trans h1⟩, ⟨h0.trans hab.le, h1⟩⟩, hch.2, marks (hG m hm) hp hmo hi h0 hab h1 fun x hx => hl s m x hm hx⟩

/-- **`p` is constant on the fibres of the curve.** -/
theorem value_eq (hd : IsSlitCut γ q d) (hg : Sk16.SlitGeometry (q.2 0) d) (hp : ContinuousOn p unitInterval)
    (hG : ∀ m, (d.out m).isSome → ContinuousOn (G m) (closure half))
    (hl : ∀ s m x, (d.out m).isSome → 0 < x → G m (realPt (s.sign * x)) = p ((d.piece m).u s x)) {t t' : ℝ}
    (ht : t ∈ unitInterval) (ht' : t' ∈ unitInterval) (h : (q.2 0).run t = (q.2 0).run t') : p t = p t' := by
  have hcl : closure (pinchPairs d) ⊆ {x | x ∈ unitInterval ×ˢ unitInterval ∧ p x.1 = p x.2} := by
    refine closure_minimal ?_ ?_
    · rintro _ ⟨m, hm, rfl | rfl⟩
      · have hL := piece_marks hd hp hG hl hm .left
        have hR := piece_marks hd hp hG hl hm .right
        exact ⟨⟨hL.1.1, hR.1.1⟩, hL.2.2.1.symm.trans hR.2.2.1⟩
      · have hL := piece_marks hd hp hG hl hm .left
        have hR := piece_marks hd hp hG hl hm .right
        exact ⟨⟨hL.1.2, hR.1.2⟩, hL.2.2.2.symm.trans hR.2.2.2⟩
    · have h1 : ContinuousOn (fun x : ℝ × ℝ => (p x.1, p x.2)) (unitInterval ×ˢ unitInterval) :=
        (hp.comp continuousOn_fst fun x hx => hx.1).prodMk (hp.comp continuousOn_snd fun x hx => hx.2)
      exact h1.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_diagonal
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [((hg.ends t' ht').1).1 (h ▸ ((hg.ends t ht).1).2 h0.symm), h0]
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [((hg.ends t' ht').2).1 (h ▸ ((hg.ends t ht).2).2 h1), h1]
  rcases ht'.1.eq_or_lt with h0' | h0'
  · rw [((hg.ends t ht).1).1 (h.trans (((hg.ends t' ht').1).2 h0'.symm)), h0']
  rcases ht'.2.eq_or_lt with h1' | h1'
  · rw [((hg.ends t ht).2).1 (h.trans (((hg.ends t' ht').2).2 h1')), h1']
  have hr := (Sk16.fibres hg ⟨h0, h1⟩ ⟨h0', h1'⟩).1 h
  clear h h0 h1 h0' h1' ht ht'
  induction hr with
  | rel x y h => exact (hcl h.2).2
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- **16.C5b, the sphere is the quotient of the chain** (universal property). Let `p` be a continuous path and `G m` continuous maps of the closed
half-plane whose banks run along `p` at the times of the bank points, with images which shrink. Then there is a continuous map `Φ` of the
sphere with `Φ ∘ c = p` and `Φ ∘ F m = G m`. Text: 22-zip 795 to 815. -/
theorem n16_C5b {γ : ℝ} {q : Dec ⊤ 1} {d : CutData} (hd : IsSlitCut γ q d) (hg : Sk16.SlitGeometry (q.2 0) d) {p : ℝ → Sph}
    {G : ℕ → SphereMap} (hp : ContinuousOn p unitInterval) (hG : ∀ m, (d.out m).isSome → ContinuousOn (G m) (closure half))
    (hl : ∀ s m x, (d.out m).isSome → 0 < x → G m (realPt (s.sign * x)) = p ((d.piece m).u s x))
    (hs : ∀ ε > 0, {m | (d.out m).isSome ∧ ε < sDiam (G m '' half)}.Finite) :
    ∃ Φ : SphereMap, Continuous Φ ∧ (∀ u ∈ unitInterval, Φ ((q.2 0).run u) = p u) ∧
      ∀ m, (d.out m).isSome → EqOn (Φ ∘ (d.piece m).F) (G m) (closure half) := by
  have himg : ∀ {m}, (d.out m).isSome → (d.piece m).F '' half = (d.piece m).U := fun hm => (Sk16.piece_ext hd hm).1.2.2.1.image_eq
  have hoff : ∀ {m}, (d.out m).isSome → ∀ w ∈ half, (d.piece m).F w ∉ (q.2 0).run '' unitInterval := fun {m} hm w hw =>
    Lib.SphereTopology.isComp_subset (Sk16.piece_comp hd hg hm) (himg hm ▸ mem_image_of_mem _ hw)
  let Φ : SphereMap := fun z =>
    if h : ∃ t ∈ unitInterval, (q.2 0).run t = z then p h.choose
    else if h : ∃ x : ℕ × Sph, (d.out x.1).isSome ∧ x.2 ∈ half ∧ (d.piece x.1).F x.2 = z then G h.choose.1 h.choose.2 else z
  have h1 : ∀ t ∈ unitInterval, Φ ((q.2 0).run t) = p t := fun t ht => by
    have h : ∃ t' ∈ unitInterval, (q.2 0).run t' = (q.2 0).run t := ⟨t, ht, rfl⟩
    simp only [Φ, dite_eq_left h]
    exact value_eq hd hg hp hG hl h.choose_spec.1 ht h.choose_spec.2
  have h2 : ∀ m, (d.out m).isSome → ∀ w ∈ half, Φ ((d.piece m).F w) = G m w := fun m hm w hw => by
    have h : ¬ ∃ t ∈ unitInterval, (q.2 0).run t = (d.piece m).F w := hoff hm w hw
    have h' : ∃ x : ℕ × Sph, (d.out x.1).isSome ∧ x.2 ∈ half ∧ (d.piece x.1).F x.2 = (d.piece m).F w := ⟨(m, w), hm, hw, rfl⟩
    simp only [Φ, dite_eq_right h, dite_eq_left h']
    obtain ⟨e1, e2, e3⟩ := h'.choose_spec
    generalize h'.choose = x at e1 e2 e3
    obtain ⟨n, v⟩ := x
    -- one point lies in one component only
    have hn : n = m := Sk16.piece_inj hd e1 hm (by
      rw [himg e1, himg hm]
      obtain ⟨z, -, hz⟩ := Sk16.piece_comp hd hg e1
      obtain ⟨z', -, hz'⟩ := Sk16.piece_comp hd hg hm
      have a1 : (d.piece m).F w ∈ (d.piece n).U := himg e1 ▸ ⟨v, e2, e3⟩
      have a2 : (d.piece m).F w ∈ (d.piece m).U := himg hm ▸ mem_image_of_mem _ hw
      rw [hz] at a1 ⊢
      rw [hz'] at a2 ⊢
      rw [connectedComponentIn_eq a1, connectedComponentIn_eq a2])
    subst hn
    rw [(Sk16.piece_ext hd hm).1.2.2.1.injOn e2 hw e3]
  have h3 : ∀ m, (d.out m).isSome → ∀ w ∈ closure half, Φ ((d.piece m).F w) = G m w := fun m hm w hw => by
    by_cases hwh : w ∈ half
    · exact h2 m hm w hwh
    obtain ⟨⟨ha, hb⟩, ⟨f1, f2⟩, g1, g2⟩ := piece_marks hd hp hG hl hm .left
    rcases Lib.N11_4F.boundary_cases hw hwh with rfl | rfl | ⟨s, y, hy, rfl⟩
    · rw [f1, h1 _ ha, g1]
    · rw [f2, h1 _ hb, g2]
    · have hy' : 0 < s.sign * y := hy
      have e : y = s.sign * (s.sign * y) := by cases s <;> simp [Side.sign]
      obtain ⟨r1, r2, r3, r4⟩ := Sk16.piece_run hd hm s hy'
      rw [e, r1, h1 _ ⟨r3.trans r2.1.le, r2.2.le.trans r4⟩, hl s m _ hm hy']
  refine ⟨Φ, ?_, h1, fun m hm w hw => h3 m hm w hw⟩
  refine continuous_glue (c := (q.2 0).run) (p := p) (Lib.N1_2.continuousOn_run _) hp (I := {m | (d.out m).isSome})
    (F := fun m => (d.piece m).F) (G := G) (fun m hm => (Sk16.piece_ext hd hm).2) hG (fun z => ?_) (fun m hm => ?_)
    (fun ε hε => sample_small hd hg hε) hs h1 h3
  · by_cases hz : z ∈ (q.2 0).run '' unitInterval
    · exact .inl hz
    · obtain ⟨m, ⟨hm, hU⟩, -⟩ := hg.comps _ ⟨z, hz, rfl⟩
      exact .inr ⟨m, hm, by rw [himg hm, hU]; exact mem_connectedComponentIn hz⟩
  · obtain ⟨⟨ha, -⟩, ⟨f1, -⟩, -⟩ := piece_marks hd hp hG hl hm .left
    exact ⟨_, ha, f1.symm⟩

end MoT.S16C5
