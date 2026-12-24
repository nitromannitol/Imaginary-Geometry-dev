import IGBlueprint.Lib.N11_4Tgg

/-! # Node 11.4: how far from the first end the gates may lie

For the gates of `N11_4Tga.ReadStep` (not only their transverse arcs, also the rails), at one chord:
* `low_of`: they lie within the level `14 L` over the base height `D₀` (`Hull.far`: the levels beyond it are in `C`, and the gates miss `C`);
* `early_of`: they meet a flank only before its first visit of the level `20 L` of the shields (`N11_4Tgg.flank_near`, from `Hull.turns`: what comes later within `14 L` is in `C`; on a side
  without a label nothing comes back).
`low_early`: both, from the hypotheses of `ReadStep .redraw`. This file does not import `N11_4Tgj`, so that `readStep` can use it. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tga IGBlueprint.Lib.N11_4Tgj

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {N C : Set Sph} {KA : Set Curve} {KB : Side → Set Curve} {C' : Side → Set Sph} {G : Fin 2 → ℂ → Sph}

/-- The gates lie in the closed half plane. -/
theorem gate_half (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (H : Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB)
    (S : Shut x.d (scl J₀ x) (backN J₀ .redraw) C' (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (fun s => arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)) G)
    (i : Fin 2) : G i '' withRails ⊆ closure half := by
  rintro _ ⟨w, hw, rfl⟩
  by_cases h : w ∈ rect
  · exact subset_closure (ok.good.2.2 ((S.clear i).maps h))
  · obtain ⟨q, hq, e⟩ := S.rails i w ⟨hw, h⟩
    rw [← e]
    exact (dil_cl' _).2 (hq.elim (fun k => H.isA.sub k) fun k => (H.isB _).sub k)

/-- A point of a gate is not in `C`. -/
theorem gate_off (S : Shut x.d (scl J₀ x) (backN J₀ .redraw) C' (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1)
    (fun s => arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)) G) (hC : ∀ s, C ⊆ C' s) {i : Fin 2} {p : Sph} (hp : p ∈ G i '' withRails) :
    dilation (Real.exp (-(J₀.e.sign * x.D₀))) p ∉ C := fun h => disjoint_left.1 (S.offC i) hp ((mem_dil _).2 (hC _ h))

/-- **The gates lie within the level `14 L`.** -/
theorem low_of (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (H : Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB) (hC : ∀ s, C ⊆ C' s)
    (S : Shut x.d (scl J₀ x) (backN J₀ .redraw) C' (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (fun s => arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)) G)
    (i : Fin 2) : G i '' withRails ⊆ J₀.e.near (x.D₀ - 14 * J₀.L) := fun p hp => by
  by_contra k
  refine gate_off S hC hp (H.far ⟨(dil_cl' _).2 (gate_half ok H S i hp), fun h => k ?_⟩)
  rw [N11_4F.near_dil] at h
  rwa [show x.D₀ - 14 * J₀.L = -(14 * J₀.L) + x.D₀ by ring]

/-- The arc of the key, from the base coordinates and from those of the shields. -/
theorem key_arc {t : Side} {p : Sph} (h : dilation (Real.exp (-(J₀.e.sign * x.D₀))) p ∈ (flankB J₀ (x.key J₀ J₁ .redraw).2.1 t).trace) :
    p ∈ dilation (Real.exp (J₀.e.sign * J₀.deep x.D₀)) '' (J₀.nearArc (J₀.deep x.D₀) (x.c t)).trace := by
  have e : (flankB J₀ (x.key J₀ J₁ .redraw).2.1 t).trace =
      dilation (Real.exp (J₀.e.sign * (((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L))) '' (J₀.nearArc (J₀.deep x.D₀) (x.c t)).trace := N30_2Trace.trace_map _ (dil_ct _)
  rw [e] at h
  obtain ⟨q, hq, e'⟩ := h
  refine ⟨q, hq, ?_⟩
  rw [← dil_neg (J₀.e.sign * x.D₀) p, ← e', dil_add, ← mul_add]
  rfl

/-- **The gates meet a flank only before its first visit of the level `20 L`.** -/
theorem early_of (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x)
    (H : Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB) (hC : ∀ s, C ⊆ C' s)
    (S : Shut x.d (scl J₀ x) (backN J₀ .redraw) C' (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (fun s => arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)) G)
    (i : Fin 2) (t : Side) : G i '' withRails ∩ (x.c t).trace ⊆
      dilation (Real.exp (J₀.e.sign * J₀.deep x.D₀)) '' (J₀.nearArc (J₀.deep x.D₀) (x.c t)).trace := by
  rintro p ⟨hp, hc⟩
  refine key_arc (J₁ := J₁) ((N11_4Tgg.flank_near E.ok₀ (hx t).1 (hx t).2 (ok.flanks₀ t) (k := (x.key J₀ J₁ .redraw).2.1) rfl H.turns ?_ ?_).resolve_right (gate_off S hC hp))
  · rw [N11_4F.near_dil, show -(14 * J₀.L) + x.D₀ = x.D₀ - 14 * J₀.L by ring]
    exact low_of ok H hC S i hp
  · rw [dil_neg]; exact hc

/-- **The two clauses**, from the hypotheses of `N11_4Tga.ReadStep .redraw`. -/
theorem low_early : MidSetupAt .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => J₀.LabelRoom .redraw →
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    ∀ (N C : Set Sph) (KA : Set Curve) (KB : Side → Set Curve), N11_4Sqg.Pair N C → Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB →
      ∀ (C' : Side → Set Sph) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph), (∀ s, C ⊆ C' s) →
        dilation (scl J₀ x) '' (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace ⊆
          dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace ∩ x.P.trace →
        (∀ t, dilation (scl J₀ x) '' (arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 t).trace ⊆ ((trim J₀ J₁ .redraw x).2.1 t).trace) →
        (∀ i, EqOn (W (trim J₀ J₁ .redraw x) i) (phys (x.key J₀ J₁ .redraw) i) withRails) →
        Shut x.d (scl J₀ x) (backN J₀ .redraw) C' (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1)
          (fun s => arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)) (phys (x.key J₀ J₁ .redraw)) →
        (∀ i, phys (x.key J₀ J₁ .redraw) i '' withRails ⊆ J₀.e.near (x.D₀ - 14 * J₀.L)) ∧
        ∀ i t, phys (x.key J₀ J₁ .redraw) i '' withRails ∩ (x.c t).trace ⊆
          dilation (Real.exp (J₀.e.sign * J₀.deep x.D₀)) '' (J₀.nearArc (J₀.deep x.D₀) (x.c t)).trace :=
  fun _ _ E _ _ _ _ _ _ _ _ _ _ _ _ ok hx _ _ _ _ _ H _ _ _ hC _ _ _ S => ⟨low_of ok H hC S, early_of E ok hx H hC S⟩

end IGBlueprint.Lib.N11_4Tgr
