import MoT.S09HC
import MoT.Anc6EDef
import MoT.S08EC
import MoT.S08ED

/-!
# Piece 9h, part D: `coneCut` for one ray

`thick_chain`: one component; `gap_piece`, `thin_chain`: the ordered chain of the components of the gaps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (slit)
open InteractingSLE.WangWu (jordanIn)
open scoped Real

namespace MoT.S09H

open Anc6 Anc8 S08C S08D S08S1 S13C0 Sk09

section
variable {a : PlaneRay} {τ : ℝ → ℝ} (c : Clock a τ) (hO : OnceDense (inwardCurve a))
include c hO

/-- **`w ≥ k/2`, one ray**: `coneCut` is the one component of the slit plane. -/
theorem thick_chain (γ : ℝ) (k : PlaneField) (h1 : ∃ ψ, S08G.SlitChart a ψ)
    (h2 : ∀ ψ, S08G.SlitChart a ψ → ∃ x₁ x₂, S08G.Walls a ψ x₁ x₂) :
    coneCut γ (k, fun _ => inwardCurve a) = plainBeads γ (RawChain.single (slitField γ a k)) := by
  have hψ : S08G.SlitChart a (slitMap a) := Classical.epsilon_spec h1
  obtain ⟨x₁, x₂, hw⟩ := h2 _ hψ
  obtain ⟨w, sp⟩ := thick_piece c hψ hw
  obtain ⟨P, hU, -, hP, hF⟩ := sp.exists_piece
  have hf : slitField γ a k = chg γ hWin (localCoord P.F) k := sp.field_eq γ hF k
  let d : CutData := ⟨fun _ => 0, fun _ => P, RawChain.single (slitField γ a k)⟩
  have occ : ∀ m, (d.out m).isSome → m = 0 := fun m hm => by
    by_contra h; simp [d, RawChain.single, h] at hm
  refine (coneCut_chain (γ := γ) (k, fun _ => inwardCurve a) hO).2 d ⟨fun m l' g hm => ?_, fun m m' hm hm' _ _ => ?_, fun i l h' c' hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨rfl, rfl⟩ := single_eq hm
    exact ⟨0, k, fun _ => inwardCurve a, rfl, hP, hf⟩
  · rw [occ m hm, occ m' hm']
  · obtain ⟨rfl, e⟩ := single_eq hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨0, rfl, rfl, ?_⟩
    show P.U = p.U
    -- the slit region is connected
    obtain ⟨z, hz, e1⟩ := hp.1
    obtain ⟨z', hz', e2⟩ := hP.1
    have h3 : P.U = slitReg (inwardCurve a) := by rw [hU, slitReg_inward c]
    have h4 : z ∈ P.U := by rw [h3]; exact hz
    rw [e1, e2] at *
    exact connectedComponentIn_eq h4
  · rw [occ m hm, occ m' hm']
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => h.elim (fun h => absurd h (lt_irrefl _)) fun h => absurd h.2 (lt_irrefl _)⟩

end

/-! ### Collisions -/

/-- The component of two contact pairs, on the sphere. -/
def cell (a : PlaneRay) (x y : ℝ × ℝ) : Region := pt '' (Inv.inv '' (Complex.exp '' jordanIn (wallLoop a.tipLog x y)))

/-- What is needed of 8d for one ray: contacts of the gaps, components, no component is missed. -/
structure GapGeom (a : PlaneRay) : Prop where
  ln : N37_4Fin.Ln a
  pairs : ∀ v₀ v₁, TimeGap (repeatTimes a.η) v₀ v₁ →
    ∃ x ∈ contactPairs a.tipLog, ∃ y ∈ contactPairs a.tipLog, max x.1 x.2 = v₀ ∧ max y.1 y.2 = v₁
  comp : ∀ x ∈ contactPairs a.tipLog, ∀ y ∈ contactPairs a.tipLog, TimeGap (repeatTimes a.η) (max x.1 x.2) (max y.1 y.2) →
    IsComp (slit a) (Complex.exp '' jordanIn (wallLoop a.tipLog x y))
  all : ∀ U, IsComp (slit a) U → ∃! z : (ℝ × ℝ) × (ℝ × ℝ), z.1 ∈ contactPairs a.tipLog ∧ z.2 ∈ contactPairs a.tipLog ∧
    TimeGap (repeatTimes a.η) (max z.1.1 z.1.2) (max z.2.1 z.2.2) ∧ Complex.exp '' jordanIn (wallLoop a.tipLog z.1 z.2) = U

section
variable {a : PlaneRay} (G : GapGeom a)
include G

theorem collisions_eq : collisions a = repeatTimes a.η := (repeatTimes_eq G.ln).symm

/-- Each gap has a lens chart. -/
theorem exists_field (γ : ℝ) (k : PlaneField) (g : SlitGap a) : ∃ f, g.IsField γ k f := by
  have hg : TimeGap (repeatTimes a.η) g.1.1 g.1.2 := collisions_eq G ▸ g.2
  obtain ⟨x, hx, y, hy, e0, e1⟩ := G.pairs _ _ hg
  rw [← e0, ← e1] at hg
  have hc := G.ln.fine.cont
  have he := G.ln.fine.exp
  obtain ⟨Ψ, x₁, x₂, ch⟩ := S08E.exists_lensChart G.ln hc he hx hy hg
  obtain ⟨h1, h2⟩ := (gap_iff G.ln hc he hx hy).1 hg
  have po := fun {x y : ℝ × ℝ} (hx : x ∈ contactPairs a.tipLog) (hy : y ∈ contactPairs a.tipLog) => pair_order G.ln hc he hx hy
  exact ⟨_, a.tipLog, hc, G.ln.fine.line.inj, he, x.2, x.1, y.2, y.1,
    ⟨hx, hy, (po hx hy).1 h1, fun z hz hzI => h2 z hz ⟨(po hx hz).2 hzI.1, (po hz hy).2 hzI.2⟩⟩,
    (max_comm _ _).trans e0, (max_comm _ _).trans e1, Ψ, x₁, x₂, ch, rfl⟩

/-- **The piece of a gap.** -/
theorem gap_piece {τ : ℝ → ℝ} (c : Clock a τ) {γ : ℝ} {k : PlaneField} (g : SlitGap a) {f : HField} (hf : g.IsField γ k f) :
    ∃ x ∈ contactPairs a.tipLog, ∃ y ∈ contactPairs a.tipLog, max x.1 x.2 = g.1.1 ∧ max y.1 y.2 = g.1.2 ∧
      ∃ P : Piece, P.U = cell a x y ∧ P.a .left = τ y.1 ∧ IsPiece planeRegion (slitWalls fun _ => inwardCurve a) P ∧
        f = chg γ hWin (localCoord P.F) k := by
  obtain ⟨l', hl', -, he', s₀, u₀, s₁, u₁, co', m0, m1, Ψ', x₁, x₂, ch', rfl⟩ := hf
  have h := G.ln
  have hc := h.fine.cont
  have he := h.fine.exp
  -- the lift of the library
  obtain ⟨n, hn⟩ := lift_eq h hl' he'
  have hn' : l' = fun t => a.tipLog t + n * (2 * π * Complex.I) := funext fun t => by
    rw [hn]; simp only [IGBlueprint.deck, fullTurn]; push_cast; ring
  subst hn'
  have co := consecutive_shift _ co'
  have ch := lens_shift n ch'
  have e : (fun z => Complex.exp (Ψ' z)) = fun z => Complex.exp (Ψ' z + n * (2 * π * Complex.I)) := funext fun z => by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e]
  set Ψ : ℂ → ℂ := fun z => Ψ' z + n * (2 * π * Complex.I) with hΨ
  obtain ⟨hu, hg⟩ := S08E.gap_of_consecutive h hc he co
  have hg' : max s₀ u₀ < max s₁ u₁ := by rw [max_comm s₀, max_comm s₁]; exact hg.lt
  obtain ⟨v, hv⟩ := exists_between hg'
  have C : S08E.Cut a a.tipLog s₀ u₀ s₁ u₁ Ψ x₁ x₂ v := ⟨h, hc, he, co, ch, hv⟩
  have him : (fun z => Complex.exp (Ψ z)) '' S = Inv.inv '' (Complex.exp '' jordanIn (wallLoop a.tipLog (u₀, s₀) (u₁, s₁))) := by
    rw [← C.image_eq, image_image, image_image]
    refine image_congr fun z _ => ?_
    show Complex.exp (Ψ z) = (Complex.exp (-Ψ z + 2 * π * Complex.I))⁻¹
    rw [Complex.exp_add (-Ψ z), Complex.exp_two_pi_mul_I, mul_one, Complex.exp_neg, inv_inv]
  have hU : IsComp (S08G.slitPlane a) ((fun z => Complex.exp (Ψ z)) '' S) := by
    rw [him]; exact comp_plane (G.comp _ co.first _ co.second hg)
  obtain ⟨w, sp⟩ := lens_piece c he co.lt hu co.first co.second ch hU
  obtain ⟨P, p1, p2, p3, p4⟩ := sp.exists_piece
  refine ⟨(u₀, s₀), co.first, (u₁, s₁), co.second, (max_comm _ _).trans m0, (max_comm _ _).trans m1, P, ?_, by rw [p2]; rfl, p3, sp.field_eq γ p4 k⟩
  rw [p1, him]; rfl

/-- **`w < k/2`, one ray**: `coneCut` is the ordered chain of the components of the gaps. -/
theorem thin_chain {τ : ℝ → ℝ} (c : Clock a τ) (hO : OnceDense (inwardCurve a)) (γ : ℝ) (k : PlaneField) (Ch : Chain (Bead γ))
    (hC : IsChainOf SlitGap.before (fun g : SlitGap a => Bead.of γ (gapField γ k g)) Ch) :
    coneCut γ (k, fun _ => inwardCurve a) = Ch := by
  have hc := G.ln.fine.cont
  have he := G.ln.fine.exp
  have hgood : GoodWalls (slitWalls fun _ => inwardCurve a) := goodWalls_slit hO
  have hpole : pole ∉ planeRegion := fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h
  have hfield : ∀ g : SlitGap a, g.IsField γ k (gapField γ k g) := fun g => Classical.epsilon_spec (exists_field G γ k g)
  choose x hx y hy mx my P hU hA hP hF using fun g => gap_piece G c g (hfield g)
  -- order of the opening times of the left banks
  have hord : ∀ g g' : SlitGap a, (P g).a .left < (P g').a .left ↔ g.before g' := fun g g' => by
    rw [hA, hA, c.anti.lt_iff_gt, max_lt_iff_lt G.ln hc he (hy g') (hy g), my, my]; rfl
  have htg : ∀ g : SlitGap a, TimeGap (repeatTimes a.η) (max (x g).1 (x g).2) (max (y g).1 (y g).2) := fun g => by
    rw [mx, my]; exact collisions_eq G ▸ g.2
  have hinv : ∀ {A B : Set ℂ}, pt '' (Inv.inv '' A) = pt '' (Inv.inv '' B) → A = B := fun h =>
    inv_injective.image_injective (OnePoint.coe_injective.image_injective h)
  -- different gaps have different components
  have hinj : ∀ g g' : SlitGap a, (P g).U = (P g').U → g = g' := fun g g' h => by
    rw [hU, hU] at h
    have h2 := (G.all _ (G.comp _ (hx g) _ (hy g) (htg g))).unique (y₁ := (x g, y g)) (y₂ := (x g', y g'))
      ⟨hx g, hy g, htg g, rfl⟩ ⟨hx g', hy g', htg g', (hinv h).symm⟩
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← mx, ← mx, h3]
    · rw [← my, ← my, h4]
  -- each component belongs to a gap
  have hsurj : ∀ U, IsComp (slitReg (inwardCurve a)) U → ∃ g, (P g).U = U := fun U h => by
    obtain ⟨V, hV, rfl⟩ := comp_of_sphere c h
    obtain ⟨z, ⟨z1, z2, z3, z4⟩, -⟩ := G.all _ (comp_slit hV)
    let g : SlitGap a := ⟨(max z.1.1 z.1.2, max z.2.1 z.2.2), (collisions_eq G).symm ▸ z3⟩
    have inj : ∀ {p q : ℝ × ℝ}, p ∈ contactPairs a.tipLog → q ∈ contactPairs a.tipLog → max p.1 p.2 = max q.1 q.2 → p = q := by
      intro p q hp hq hpq
      have h1 : p.1 = q.1 := le_antisymm (not_lt.1 fun h => ((max_lt_iff_lt G.ln hc he hq hp).1 h).ne' hpq)
        (not_lt.1 fun h => ((max_lt_iff_lt G.ln hc he hp hq).1 h).ne hpq)
      have h2 : p.2 = q.2 := le_antisymm (not_lt.1 fun h => ((pair_order G.ln hc he hq hp).2 h).ne' h1)
        (not_lt.1 fun h => ((pair_order G.ln hc he hp hq).2 h).ne h1)
      exact Prod.ext h1 h2
    refine ⟨g, ?_⟩
    have h1 : Inv.inv '' (Inv.inv '' V) = V := by rw [image_image]; simp
    rw [hU, inj (hx g) z1 (mx g), inj (hy g) z2 (my g), cell, z4, h1]
  -- a list of the pieces
  obtain ⟨⟨d, hd⟩, hcut⟩ := coneCut_chain (γ := γ) (k, fun _ => inwardCurve a) hO
  rw [hcut d hd]
  have hent : ∀ m, (d.out m).isSome → ∃ l g, d.out m = some (l, g) ∧ d.idx m = 0 ∧
      IsPiece planeRegion (slitWalls fun _ => inwardCurve a) (d.piece m) ∧ g = chg γ hWin (localCoord (d.piece m).F) k := by
    intro m hm
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l', h', c', h1, h2, h3⟩ := hd.1 _ _ _ hg
    obtain ⟨h4, h5⟩ := single_eq h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
    exact ⟨l, g, hg, h4, h2, h3⟩
  have hs : ∀ m, (d.out.map (Bead.of γ) m).isSome ↔ (d.out m).isSome := fun m => by simp [RawChain.map]
  have hm : ∀ m : {m // (d.out.map (Bead.of γ) m).isSome}, ∃ g, (P g).U = (d.piece m).U := fun m => by
    obtain ⟨_, _, _, _, h2, _⟩ := hent m ((hs m).1 m.2)
    exact hsurj _ h2.1
  choose φ hφ using hm
  have hbij : Function.Bijective φ := by
    refine ⟨fun m m' h => Subtype.ext ?_, fun g => ?_⟩
    · obtain ⟨_, _, _, i1, _⟩ := hent m ((hs m).1 m.2)
      obtain ⟨_, _, _, i2, _⟩ := hent m' ((hs m').1 m'.2)
      exact hd.2.1 _ _ ((hs m).1 m.2) ((hs m').1 m'.2) (i1.trans i2.symm) ((hφ m).symm.trans ((congrArg (fun g => (P g).U) h).trans (hφ m')))
    · obtain ⟨m, h1, -, h2⟩ := hd.2.2.1 0 0 k (fun _ => inwardCurve a) rfl (P g) (hP g)
      refine ⟨⟨m, (hs m).2 h1⟩, hinj _ _ ((hφ _).trans h2)⟩
  refine (hC.2 (d.out.map (Bead.of γ)) ⟨Equiv.ofBijective φ hbij, fun m => ?_, fun m m' => ?_⟩).symm
  · obtain ⟨l, g, h1, -, h2, h3⟩ := hent m ((hs m).1 m.2)
    have h4 : ((d.out.map (Bead.of γ) m).get m.2).2 = Bead.of γ g := by simp [RawChain.map, h1]
    rw [h4, h3]
    show _ = Bead.of γ (gapField γ k (φ m))
    rw [hF (φ m)]
    exact same_surface hgood (V := ⊤) Subset.rfl h2 (hP _) (hφ m).symm k
  · have hl : ∀ m : {m // (d.out.map (Bead.of γ) m).isSome}, ((d.out.map (Bead.of γ) m).get m.2).1 = lab d.out m := fun m => by
      obtain ⟨l, g, h1, -⟩ := hent m ((hs m).1 m.2)
      simp [RawChain.map, h1, lab]
    have ha : ∀ m, (d.piece m.1).a = (P (φ m)).a := fun m => by
      obtain ⟨_, _, _, _, h2, _⟩ := hent m ((hs m).1 m.2)
      obtain ⟨_, _, _, _, _, h3, _⟩ := determined hgood h2 (hP (φ m)) (hφ m).symm hpole
      exact h3
    obtain ⟨_, _, _, i1, _⟩ := hent m ((hs m).1 m.2)
    obtain ⟨_, _, _, i2, _⟩ := hent m' ((hs m').1 m'.2)
    rw [hl, hl, hd.2.2.2 _ _ ((hs m).1 m.2) ((hs m').1 m'.2), i1, i2, ha, ha, hord]
    simp

end

end MoT.S09H
