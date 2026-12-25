import MoT.S13C0B
import MoT.SrfGroup

/-!
# 13.C0: two lists give the same ordered chain
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S13C0

variable {γ : ℝ} {K : Region} {V : Window} {n : ℕ} {A : (Fin n → Curve) → Side → Curve} {r : RawChain (Dec V n)}

/-- The coordinate change sees the chart on its window only. -/
theorem chg_congr {U W : Window} {f g : ℂ → ℂ} (h : Fld U) (e : EqOn f g (points W)) :
    chg γ W f h = chg γ W g h := by
  refine Lib.N21_2Fin.pullAdd_congr_window h e fun z hz => ?_
  simp only [corr, e.deriv W.isOpen hz]

/-- Two lists of fields with a bijection of the entries, under which the fields are the same surfaces and the order
is the same, are the same chain. -/
theorem plainBeads_eq {s t : RawChain HField} (e : {m // (s m).isSome} ≃ {m // (t m).isSome})
    (h1 : ∀ m l g l' g', s m.1 = some (l, g) → t (e m).1 = some (l', g') → Bead.of γ g = Bead.of γ g')
    (h2 : ∀ m m', lab s m.1 < lab s m'.1 ↔ lab t (e m).1 < lab t (e m').1) :
    plainBeads γ s = plainBeads γ t := by
  have hs : ∀ (u : RawChain HField) (m : ℕ), (u.map (Bead.of γ) m).isSome ↔ (u m).isSome := fun u m => by
    simp [RawChain.map]
  have hl : ∀ (u : RawChain HField) (m : ℕ) (hm : (u.map (Bead.of γ) m).isSome),
      ((u.map (Bead.of γ) m).get hm).1 = lab u m := fun u m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    simp [RawChain.map, hg, lab]
  have hl2 : ∀ (u : RawChain HField) (m : ℕ) (hm : (u.map (Bead.of γ) m).isSome),
      ∃ l g, u m = some (l, g) ∧ ((u.map (Bead.of γ) m).get hm).2 = Bead.of γ g := fun u m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    exact ⟨l, g, hg, by simp [RawChain.map, hg]⟩
  refine Quotient.sound ⟨(Equiv.subtypeEquivRight (hs s)).trans (e.trans (Equiv.subtypeEquivRight (hs t)).symm),
    fun m => ?_, fun m m' => ?_⟩
  · have hm := (hs s m.1).1 m.2
    obtain ⟨l, g, hg, e1⟩ := hl2 s m.1 m.2
    obtain ⟨l', g', hg', e2⟩ := hl2 t (e ⟨m.1, hm⟩).1 ((hs t _).2 (e ⟨m.1, hm⟩).2)
    exact e1.trans ((h1 ⟨m.1, hm⟩ l g l' g' hg hg').trans e2.symm)
  · have hm := (hs s m.1).1 m.2
    have hm' := (hs s m'.1).1 m'.2
    have e1 := hl t (e ⟨m.1, hm⟩).1 ((hs t _).2 (e ⟨m.1, hm⟩).2)
    have e2 := hl t (e ⟨m'.1, hm'⟩).1 ((hs t _).2 (e ⟨m'.1, hm'⟩).2)
    have e3 := h2 ⟨m.1, hm⟩ ⟨m'.1, hm'⟩
    rw [← e1, ← e2, ← hl s m.1 m.2, ← hl s m'.1 m'.2] at e3
    exact e3

/-- The charts of two pieces with one domain give the same surface. -/
theorem same_surface {B : Side → Curve} (hB : GoodWalls B) (hKV : K ⊆ onSphere V) {p p' : Piece}
    (hp : IsPiece K B p) (hp' : IsPiece K B p') (hU : p.U = p'.U) (h : Fld V) :
    Bead.of γ (chg γ hWin (localCoord p.F) h) = Bead.of γ (chg γ hWin (localCoord p'.F) h) := by
  have hK : pole ∉ K := fun hx => by
    obtain ⟨z, -, e⟩ := hKV hx
    exact OnePoint.coe_ne_infty z e
  have hsub : p.U ⊆ K := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨α, hα, h1, -⟩ := determined hB hp' hp hU.symm hK
  obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 (fun h => hK (hsub h))
  have hc : Conf (localCoord p.F) hWin V := ⟨d1, b1.injOn, fun z hz => by
    obtain ⟨w, hw, e⟩ := hKV (hsub (b1.mapsTo hz))
    exact OnePoint.coe_injective e ▸ hw⟩
  refine (DBead.mk_eq_iff γ _ _).2 ⟨α, hα, Prod.ext ?_ (funext fun i => i.elim0)⟩
  show _ = chg γ hWin (mulChart α) (chg γ hWin (localCoord p.F) h)
  rw [chg_comp γ hc (conf_mul_half hα)]
  exact chg_congr h fun z hz => congrArg value (h1 z hz)

/-- **Any two lists give the same ordered chain.** -/
theorem list_unique (hKV : K ⊆ onSphere V) (hA : ∀ i l h c, r i = some (l, h, c) → GoodWalls (A c))
    {d d' : CutData} (hd : d.Of γ K A r) (hd' : d'.Of γ K A r) :
    plainBeads γ d.out = plainBeads γ d'.out := by
  have hK : pole ∉ K := fun hx => by
    obtain ⟨z, -, e⟩ := hKV hx
    exact OnePoint.coe_ne_infty z e
  -- entries with the same bead and the same domain correspond
  have ex : ∀ {d d' : CutData}, d.Of γ K A r → d'.Of γ K A r → ∀ m : {m // (d.out m).isSome},
      ∃ m' : {m // (d'.out m).isSome}, d'.idx m' = d.idx m ∧ (d'.piece m').U = (d.piece m).U := by
    intro d d' hd hd' m
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 m.2
    obtain ⟨l, h, c, h1, h2, -⟩ := hd.1 _ _ _ hg
    obtain ⟨m', h3, h4, h5⟩ := hd'.2.2.1 _ _ _ _ h1 _ h2
    exact ⟨⟨m', h3⟩, h4, h5⟩
  choose f hf1 hf2 using ex hd hd'
  choose g hg1 hg2 using ex hd' hd
  let e : {m // (d.out m).isSome} ≃ {m // (d'.out m).isSome} :=
    { toFun := f
      invFun := g
      left_inv := fun m => Subtype.ext (hd.2.1 _ _ (g (f m)).2 m.2 ((hg1 _).trans (hf1 _))
        ((hg2 _).trans (hf2 _)))
      right_inv := fun m => Subtype.ext (hd'.2.1 _ _ (f (g m)).2 m.2 ((hf1 _).trans (hg1 _))
        ((hf2 _).trans (hg2 _))) }
  have ha : ∀ m, (d'.piece (f m)).a = (d.piece m).a := by
    intro m
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 m.2
    obtain ⟨⟨l'', g'⟩, hg'⟩ := Option.isSome_iff_exists.1 (f m).2
    obtain ⟨l, h, c, h1, h2, -⟩ := hd.1 _ _ _ hg
    obtain ⟨l2, h', c', h1', h2', -⟩ := hd'.1 _ _ _ hg'
    rw [hf1, h1] at h1'
    simp only [Option.some.injEq, Prod.mk.injEq] at h1'
    obtain ⟨rfl, rfl, rfl⟩ := h1'
    obtain ⟨α, -, -, -, -, h3, -⟩ := determined (hA _ _ _ _ h1) h2' h2 (hf2 m) hK
    exact h3
  refine plainBeads_eq e (fun m l1 g l2 g' hg hg' => ?_) fun m m' => ?_
  · obtain ⟨l, h, c, h1, h2, rfl⟩ := hd.1 _ _ _ hg
    obtain ⟨l2, h', c', h1', h2', rfl⟩ := hd'.1 _ _ _ hg'
    rw [show d'.idx (e m).1 = d.idx m from hf1 m, h1] at h1'
    simp only [Option.some.injEq, Prod.mk.injEq] at h1'
    obtain ⟨rfl, rfl, rfl⟩ := h1'
    exact same_surface (hA _ _ _ _ h1) hKV h2 h2' (hf2 m).symm h
  · rw [hd.2.2.2 _ _ m.2 m'.2, hd'.2.2.2 _ _ (e m).2 (e m').2]
    show _ ↔ lab r (d'.idx (f m)) < lab r (d'.idx (f m')) ∨
      (d'.idx (f m) = d'.idx (f m') ∧ (d'.piece (f m)).a .left < (d'.piece (f m')).a .left)
    rw [hf1, hf1, ha, ha]

end MoT.S13C0
