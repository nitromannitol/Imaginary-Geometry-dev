import IGBlueprint.Lib.N11_4SqfTip
import IGBlueprint.Lib.N11_4ScwAsm

/-! # Node 11.4, the middle of a walk, `RecStep`: the chord with several gates shut

`Cl d d' G`: `d'` is the chord `d` with the gates of `G` shut one after the other. `Cl.step`: one more gate. `last`: the last chord of a state. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqb IGBlueprint.Lib.N11_4Sdm

/-- The closed gates. -/
def gts (G : Set (ℂ → Sph)) : Set Sph := ⋃ γ ∈ G, γ '' long

theorem mem_gts {G : Set (ℂ → Sph)} {q : Sph} : q ∈ gts G ↔ ∃ γ ∈ G, q ∈ γ '' long := by simp [gts]

theorem tip_long : (⟨4, 1/2⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩

structure Cl (d d' : ChordData) (G : Set (ℂ → Sph)) : Prop where
  good : d'.good
  dn : ∃ R, Dn d d' (gts G) R
  sub : d'.region ⊆ d.region
  bd : ∀ p ∈ closure d'.region, p ∈ d.region → p ∈ d'.region ∨ ∃ γ ∈ G, ∃ y ∈ Ioo (0 : ℝ) 1, p = γ ⟨4, y⟩
  out : ∀ γ ∈ G, ∀ y ∈ Ioo (0 : ℝ) 1, γ ⟨4, y⟩ ∉ d'.region
  lau : d'.launch = d.launch
  marks : ∀ v ∈ d'.w.marks, v ≠ 0 → (∃ u ∈ d.w.marks, u ≠ 0 ∧ d'.f (realPt v) = d.f (realPt u)) ∨ ∃ γ ∈ G, d'.f (realPt v) = γ ⟨4, 1/2⟩
  tu : ∀ γ ∈ G, ∀ u ∈ closure half, ∀ v ∈ closure half, d'.f u = γ ⟨4, 1/2⟩ → d'.f v = γ ⟨4, 1/2⟩ → u = v

theorem Cl.refl {d : ChordData} (h : d.good) : Cl d d ∅ where
  good := h
  dn := ⟨fun x v => x = v ∧ x ≠ 0, {
    pair := by
      rintro x _ ⟨rfl, h0⟩
      rcases lt_or_gt_of_ne h0 with k | k
      · exact ⟨h0, h0, rfl, .left, by simpa [Side.ray, Side.sign] using k, by simpa [Side.ray, Side.sign] using k, rfl⟩
      · exact ⟨h0, h0, rfl, .right, by simpa [Side.ray, Side.sign] using k, by simpa [Side.ray, Side.sign] using k, rfl⟩
    ex := fun v h0 _ => ⟨v, rfl, h0⟩
    inj := by rintro x v v' ⟨rfl, -⟩ ⟨rfl, -⟩; rfl
    iv := fun a b hab h0 _ => ⟨a, b, hab, fun x hx => ⟨x, hx, rfl, fun k => h0 (k ▸ hx)⟩⟩ }⟩
  sub := Subset.rfl
  bd := fun _ _ h => .inl h
  out := fun _ h => absurd h (notMem_empty _)
  lau := rfl
  marks := fun v hv h0 => .inl ⟨v, hv, h0, rfl⟩
  tu := fun _ h => absurd h (notMem_empty _)

theorem Cl.step {d d' : ChordData} {G : Set (ℂ → Sph)} (h : Cl d d' G) {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} (e : E.before.d = d')
    (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) (ha : ∀ γ ∈ G, Disjoint (γ '' long) (g '' long)) : Cl d E.alt.d (insert g G) := by
  subst e
  have S := stp hv hs
  have eG : gts (insert g G) = gts G ∪ g '' long := by
    ext q; simp only [mem_gts, mem_union, mem_insert_iff, exists_eq_or_imp]; exact or_comm
  refine ⟨S.good true, ?_, S.sub.trans h.sub, fun p hp hr => ?_, ?_, hs.launch.trans h.lau, fun v hv h0 => ?_, ?_⟩
  · obtain ⟨R, hR⟩ := h.dn
    exact ⟨_, eG ▸ hR.trans S.dn⟩
  · rcases h.bd p (closure_mono S.sub hp) hr with k | ⟨γ, hγ, k⟩
    · rcases S.bd hp k with k | k
      · exact .inl k
      · exact .inr ⟨g, mem_insert _ _, k⟩
    · exact .inr ⟨γ, mem_insert_of_mem _ hγ, k⟩
  · rintro γ (rfl | hγ) y hy
    · exact S.end_out hy
    · exact fun k => h.out γ hγ y hy (S.sub k)
  · rcases hs.marks v hv h0 with k | ⟨u, hu, hu0, k⟩
    · exact .inr ⟨g, mem_insert _ _, k⟩
    · rcases h.marks u hu hu0 with ⟨u', h1, h2, h3⟩ | ⟨γ, hγ, h3⟩
      · exact .inl ⟨u', h1, h2, k.trans h3⟩
      · exact .inr ⟨γ, mem_insert_of_mem _ hγ, k.trans h3⟩
  · rintro γ (rfl | hγ) u hu v hv eu ev
    · exact S.tip_uniq hu hv eu ev
    · have hn : γ ⟨4, 1/2⟩ ∉ g '' long := fun k => disjoint_left.1 (ha γ hγ) ⟨_, tip_long, rfl⟩ k
      obtain ⟨w, hw, e1⟩ := S.down hu (by rw [eu]; exact hn)
      obtain ⟨w', hw', e1'⟩ := S.down hv (by rw [ev]; exact hn)
      have f1 : E.before.d.f (E.before.core w) = γ ⟨4, 1/2⟩ := (S.same hw).trans (by rw [← eu, ← e1]; rfl)
      have f2 : E.before.d.f (E.before.core w') = γ ⟨4, 1/2⟩ := (S.same hw').trans (by rw [← ev, ← e1']; rfl)
      rw [← e1, ← e1', S.ci false hw hw' (h.tu γ hγ _ (S.cmc false hw) _ (S.cmc false hw') f1 f2)]

/-! ### The last chord of a state -/

/-- The gates which are used at the state. -/
def used (z : Pt) (g : Fin 3 → ℂ → Sph) : Set (ℂ → Sph) := {γ | ∃ j, Act j z ∧ γ = g j}

theorem last {N : ℕ} {B δ : ℝ} {z : Pt} {g : Fin 3 → ℂ → Sph} {E : Fin 3 → Comparison 1} (hd : z.d.good) (r : Row3 N B δ z g E) (c : Cut3 δ z g) :
    Cl z.d (E 2).alt.d (used z g) := by
  have a1 := act_one z
  have a2 := act_two z
  have two : ∀ G : Set (ℂ → Sph), Cl z.d (E 1).before.d G → (∀ γ ∈ G, Disjoint (γ '' long) (g 1 '' long) ∧ Disjoint (γ '' long) (g 2 '' long)) →
      Cl z.d (E 2).alt.d (insert (g 2) (insert (g 1) G)) := fun G h hG => by
    refine (h.step rfl (r.valid 1 a1) (r.shut 1 a1) fun γ hγ => (hG γ hγ).1).step r.next₁.symm (r.valid 2 a2) (r.shut 2 a2) ?_
    rintro γ (rfl | hγ)
    · exact (c.apart 1 2 a1 a2 (by decide)).disj
    · exact (hG γ hγ).2
  by_cases hf : z.μ = .fresh
  · have a0 : Act 0 z := fun _ => hf
    have h0 : Cl z.d (E 1).before.d (insert (g 0) ∅) := by
      rw [← r.next₀ hf]
      exact (Cl.refl hd).step (r.dom_fresh hf) (r.valid 0 a0) (r.shut 0 a0) fun γ h => absurd h (notMem_empty _)
    have h := two _ h0 (by
      rintro γ (rfl | h)
      · exact ⟨(c.apart 0 1 a0 a1 (by decide)).disj, (c.apart 0 2 a0 a2 (by decide)).disj⟩
      · exact absurd h (notMem_empty _))
    convert h using 1
    ext γ
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j <;> simp
    · rintro (rfl | rfl | rfl | h)
      · exact ⟨2, a2, rfl⟩
      · exact ⟨1, a1, rfl⟩
      · exact ⟨0, a0, rfl⟩
      · exact absurd h (notMem_empty _)
  · have h0 : Cl z.d (E 1).before.d ∅ := by rw [r.dom_else hf]; exact Cl.refl hd
    have h := two _ h0 fun γ h => absurd h (notMem_empty _)
    convert h using 1
    ext γ
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j
      · exact absurd (hj rfl) hf
      · simp
      · simp
    · rintro (rfl | rfl | h)
      · exact ⟨2, a2, rfl⟩
      · exact ⟨1, a1, rfl⟩
      · exact absurd h (notMem_empty _)

end IGBlueprint.Lib.N11_4Sqf
