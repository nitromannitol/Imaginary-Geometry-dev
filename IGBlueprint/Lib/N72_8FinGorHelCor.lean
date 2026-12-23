import IGBlueprint.Lib.N72_8FinGorHel
import IGBlueprint.Lib.N72_8FinGorHelMir
import IGBlueprint.Lib.N72_7FinCrtDefs
import IGBlueprint.Lib.N15_5FinJoin

/-!
# Node 72.8: a clause for the corner at the critical weight

`SeenP` is `Seen` (`seenP_iff`), and the chart of `Corner` is not a chart of `ClearP` (`Corner.not_past`). So the corner is a second case of the clause at real points.
* `CorLeft`: the left bank at the corner of an increasing collision. `CorAt`: this, or for the right bank the mirror image: the reflected pair has `CorLeft`.
* `HeldC`: `Held'` with this second case. `GoRealC`: `GoReal` for it.
* `goRealC_of`: `GoRealC` follows from the two cases with a corner, `GoCorner` (both samples are at a corner) and `GoMixed` (one is at a corner, the other is seen), which speak of the
  left bank only. The case without a corner is `goReal_at`.
* `corAt_mir`: a corner of the reflected pair is a corner of the pair, with the same tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead arc_run)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full Reflects)
open IGBlueprint.Lib.N72_3Fin (reflected reverseDriver)
open IGBlueprint.Lib.N72_7Fin (Corner)

/-- **At the critical weight the left bank `X` is at a corner at the time `t`**: it comes down a wall to the circle and goes on as its walk. -/
def CorLeft (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  s = .left ∧ p.c = crit p.K ∧ ∃ (t₀ : ℝ) (Φ : SphereMap) (U : Region) (a : ℂ → ℝ) (h : ℝ) (G : HField), Corner p S x X t t₀ Φ U a h G

/-- **At the critical weight the bank `X` is at a corner at the time `t`.** The left bank at the increasing collision, or the right bank at the decreasing collision: then the
mirrored curve is the left bank of the reflected pair. -/
def CorAt (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  CorLeft p S x s X t ∨ s = .right ∧ ∃ g : DiskField, Reflects p x g ∧ CorLeft (reflected p) S (reverseDriver p x.1, g) s.opp (X.map mirror) t

/-- `Held'`, but at a real time the curve may be at a corner. -/
structure HeldC (C : Set Sample) (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (X : Curve) : Prop where
  simple : X.Simple
  half : halfChord X
  inner : ∀ t ∈ Ioo (0 : ℝ) 1, Rid C p x s X t
  real : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, X.run t = realPt y → SeenP p S x s X t ∨ CorAt p S x s X t

/-- A clause for a curve at one time. -/
abbrev Clause := ConeProfile → WalkTests → DiskPair → Side → Curve → ℝ → Prop

/-- **Two chords go on together at a real point**, if the first has there the clause `P` and the second the clause `P'`. -/
def GoPair (P P' : Clause) : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ∃ S : WalkTests, Full (dual p.K) S ∧ ∀ (x y : DiskPair) (s : Side) (X Y : Curve),
  X.Simple → halfChord X → Y.Simple → halfChord Y →
  ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, P p S x s X t → P' p S y s Y v → X.part 0 t = Y.part 0 v →
      X.run t ∈ realPt '' {y | y ≠ 0} → coneProjection (X.run t) ∈ onSphere U → Ahead X Y t v

/-- **Part 1 (open): both samples are at a corner**, with the left bank. -/
def GoCorner : Prop := GoPair CorLeft CorLeft

/-- **Part 2 (open): the first sample is at a corner, the second is seen**, for the left bank. -/
def GoMixed : Prop := GoPair CorLeft SeenP

/-- `GoReal` for the clause with corners. -/
def GoRealC : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ∃ S : WalkTests, Full (dual p.K) S ∧ ∃ A : Set DiskPair, (∀ᵐ x ∂markedLaw p, x ∈ A) ∧
  ∀ C : Set Sample, ∀ x ∈ A, ∀ y ∈ A, ∀ (s : Side) (X Y : Curve), HeldC C p S x s X → HeldC C p S y s Y →
    ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, X.part 0 t = Y.part 0 v → X.run t ∈ realPt '' {y | y ≠ 0} → coneProjection (X.run t) ∈ onSphere U → Ahead X Y t v

variable {p : ConeProfile} {S S' : WalkTests} {x : DiskPair} {s : Side} {X : Curve} {t : ℝ}

theorem SeenP.mono (hS : ∀ b u, S b u ⊆ S' b u) (h : SeenP p S x s X t) : SeenP p S' x s X t := by
  obtain ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, q⟩ := h
  exact ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, hS _ _ p13, q⟩

theorem CorLeft.mono (hS : ∀ b u, S b u ⊆ S' b u) (h : CorLeft p S x s X t) : CorLeft p S' x s X t := by
  obtain ⟨h1, h2, t₀, Φ, U, a, h, G, hC⟩ := h
  exact ⟨h1, h2, t₀, Φ, U, a, h, G, { hC with mem := hS _ _ hC.mem }⟩

/-- The path of the pair is not used. -/
theorem CorLeft.path {r r' : Radial} {g : DiskField} (h : CorLeft p S (r, g) s X t) : CorLeft p S (r', g) s X t := by
  obtain ⟨h1, h2, t₀, Φ, U, a, h, G, hC⟩ := h
  exact ⟨h1, h2, t₀, Φ, U, a, h, G, { hC with field := hC.field }⟩

/-- **A corner of the reflected pair is a corner of the pair.** -/
theorem corAt_mir {g : DiskField} (hg : Reflects p x g) (h : CorAt (reflected p) S (reverseDriver p x.1, g) s.opp (X.map mirror) t) : CorAt p S x s X t := by
  cases s with
  | right =>
    rcases h with h | ⟨h, -⟩
    · exact Or.inr ⟨rfl, g, hg, h⟩
    · exact absurd h (by decide)
  | left =>
    rcases h with ⟨h, -⟩ | ⟨-, g', hg', h⟩
    · exact absurd h (by decide)
    · have e : g' = x.2 := (N72_4Fin.mf_unique hg').trans (N72_4Fin.mf_unique (refl_inv hg)).symm
      subst e
      rw [Mi.refl_refl, Mi.mir_eq, Mi.mir_eq, N8_4Fin.mir_mir] at h
      exact Or.inl h.path

/-! ### The assembly -/

theorem full_inter {k : ℝ} (h : Full k S) (h' : Full k S') : Full k fun b u => S b u ∩ S' b u := fun b u hb hu hk => (h b u hb hu hk).and (h' b u hb hu hk)

/-- What `GoPair` says for one profile, the tests `S` and one side. -/
def GoFor (P P' : Clause) (p : ConeProfile) (S : WalkTests) (s : Side) : Prop := ∀ (x y : DiskPair) (X Y : Curve),
  X.Simple → halfChord X → Y.Simple → halfChord Y →
  ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, P p S x s X t → P' p S y s Y v → X.part 0 t = Y.part 0 v →
      X.run t ∈ realPt '' {y | y ≠ 0} → coneProjection (X.run t) ∈ onSphere U → Ahead X Y t v

/-- **From the reflected pairs to the pairs.** -/
theorem GoFor.mir {P P' : Clause} {s : Side} (h : GoFor P P' (reflected p) S s.opp) {y : DiskPair} {g g' : DiskField} (hg : Reflects p x g) (hg' : Reflects p y g')
    {Y : Curve} (hX : X.Simple) (hXh : halfChord X) (hY : Y.Simple) (hYh : halfChord Y) {U : Window}
    (hU : restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y)) {v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hP : P (reflected p) S (reverseDriver p x.1, g) s.opp (X.map mirror) t) (hP' : P' (reflected p) S (reverseDriver p y.1, g') s.opp (Y.map mirror) v)
    (e : X.part 0 t = Y.part 0 v) (hz : X.run t ∈ realPt '' {y | y ≠ 0}) (hzU : coneProjection (X.run t) ∈ onSphere U) : Ahead X Y t v := by
  refine ahead_mir (h _ _ _ _ (mir_simple hX) (N15_5Fin.half_mirror hXh) (mir_simple hY) (N15_5Fin.half_mirror hYh) (cjW U) (signed_mir hg hg' hU) t ht v hv hP hP' (part_mirror e) ?_ ?_)
  · obtain ⟨z, hz, h1⟩ := hz
    exact ⟨-z, neg_ne_zero.2 hz, by rw [run_mirror, ← h1, N8_4Fin.mirror_real]⟩
  · rw [run_mirror, N72_6Fin.cone_mir, cjW_sphere]
    rw [mem_preimage, N72_3Fin.cj_cj]
    exact hzU

/-- The other order. -/
theorem GoFor.symm {P P' : Clause} (h : GoFor P P' p S s) : GoFor P' P p S s := by
  intro x y X Y hX hXh hY hYh U e t ht v hv hP hP' e1 hz hU
  have e2 : X.run t = Y.run v := (arc_run e1).2
  obtain ⟨a, ha, b, hb, h⟩ := h y x Y X hY hYh hX hXh U e.symm v hv t ht hP' hP e1.symm (e2 ▸ hz) (e2 ▸ hU)
  exact ⟨b, hb, a, ha, h.symm⟩

/-- **`GoRealC`** from the two parts. The mirrored case is the case of the left bank for the reflected profile. -/
theorem goRealC_of (h1 : GoCorner) (h2 : GoMixed) : GoRealC := by
  intro p hp ha
  have hk := N47_2Fin.dual_flowing hp.1
  have hp' : (reflected p).good := N72_3Fin.good_rfl hp
  obtain ⟨S₀, hS₀, k0⟩ := goReal_at hp
  obtain ⟨S₁, hS₁, k1⟩ := h1 p hp ha
  obtain ⟨S₂, hS₂, k2⟩ := h2 p hp ha
  obtain ⟨S₃, hS₃, k3⟩ := h1 (reflected p) hp' ha
  obtain ⟨S₄, hS₄, k4⟩ := h2 (reflected p) hp' ha
  obtain ⟨C₀, hC₀, -⟩ := N59_1Fin.exists_loaded hk.1
  have hH := hitStep p.K hp.1 C₀ hC₀
  have k2' : ∀ s, GoFor SeenP CorLeft p S₂ s := fun s => GoFor.symm fun x y => k2 x y s
  have k4' : ∀ s, GoFor SeenP CorLeft (reflected p) S₄ s := fun s => GoFor.symm fun x y => k4 x y s
  set S : WalkTests := fun b u => (S₀ b u ∩ (S₁ b u ∩ S₂ b u)) ∩ ((S₃ b u ∩ S₄ b u) ∩ (hitWalk C₀ (dual p.K) b u ∩ Mi.mS S₄ (dual p.K) b u))
  have i0 : ∀ b u, S b u ⊆ S₀ b u := fun _ _ _ h => h.1.1
  have i1 : ∀ b u, S b u ⊆ S₁ b u := fun _ _ _ h => h.1.2.1
  have i2 : ∀ b u, S b u ⊆ S₂ b u := fun _ _ _ h => h.1.2.2
  have i3 : ∀ b u, S b u ⊆ S₃ b u := fun _ _ _ h => h.2.1.1
  have i4 : ∀ b u, S b u ⊆ S₄ b u := fun _ _ _ h => h.2.1.2
  have i5 : ∀ b u, S b u ⊆ hitWalk C₀ (dual p.K) b u := fun _ _ _ h => h.2.2.1
  have i6 : ∀ b u, S b u ⊆ Mi.mS S₄ (dual p.K) b u := fun _ _ _ h => h.2.2.2
  have hM : Mvs (dual p.K) S := fun b u G hG => mvs_hit b u G (i5 b u hG)
  -- a bank which is seen, in the reflected pair
  have hsee : ∀ {x : DiskPair} {g : DiskField} {X : Curve} {t : ℝ}, X.Simple → Reflects p x g → SeenP p S x .right X t →
      SeenP (reflected p) S₄ (reverseDriver p x.1, g) Side.right.opp (X.map mirror) t := fun hX hg h => by
    obtain ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, q⟩ := (seenP_iff hX hM).1 h
    obtain ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, q⟩ := seen_mir (s := Side.right.opp) hp' hg
      ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, i6 _ _ p13, q⟩
    exact ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, fun y hy => Or.inl (p10 y hy), q⟩
  refine ⟨S, full_inter (full_inter hS₀ (full_inter hS₁ hS₂)) (full_inter (full_inter hS₃ hS₄) (full_inter hH (Mi.full_mS hk hS₄))), univ, Filter.univ_mem, ?_⟩
  rintro C x - y - s X Y hX hY U e t ht v hv e1 hz hU
  obtain ⟨z, hz0, hzt⟩ := id hz
  have e2 : X.run t = Y.run v := (arc_run e1).2
  have a1 := hX.simple
  have a2 := hX.half
  have a3 := hY.simple
  have a4 := hY.half
  have hr : ∀ x : DiskPair, ∃ g, Reflects p x g := fun x => ⟨_, refl_iff.2 rfl⟩
  rcases hX.real t ht z hzt.symm with hx | hx | ⟨rfl, g, hg, hx⟩ <;> rcases hY.real v hv z (e2 ▸ hzt.symm) with hy | hy | ⟨hs, g', hg', hy⟩
  · exact k0 x y s X Y a1 a2 a3 a4 U e t ht v hv (hx.mono i0) (hy.mono i0) e1 hz hU
  · exact k2' s x y X Y a1 a2 a3 a4 U e t ht v hv (hx.mono i2) (hy.mono i2) e1 hz hU
  · subst hs
    obtain ⟨g, hg⟩ := hr x
    exact (k4' _).mir (s := .right) hg hg' a1 a2 a3 a4 e ht hv (hsee a1 hg hx) (hy.mono i4) e1 hz hU
  · exact k2 x y s X Y a1 a2 a3 a4 U e t ht v hv (hx.mono i2) (hy.mono i2) e1 hz hU
  · exact k1 x y s X Y a1 a2 a3 a4 U e t ht v hv (hx.mono i1) (hy.mono i1) e1 hz hU
  · exact absurd (hx.1.symm.trans hs) (by decide)
  · obtain ⟨g', hg'⟩ := hr y
    exact GoFor.mir (P := CorLeft) (P' := SeenP) (s := .right) (fun x y => k4 x y _) hg hg' a1 a2 a3 a4 e ht hv (hx.mono i4) (hsee a3 hg' hy) e1 hz hU
  · exact absurd hy.1 (by decide)
  · exact GoFor.mir (P := CorLeft) (P' := CorLeft) (s := .right) (fun x y => k3 x y _) hg hg' a1 a2 a3 a4 e ht hv (hx.mono i3) (hy.mono i3) e1 hz hU

end IGBlueprint.Lib.N72_8Fin
