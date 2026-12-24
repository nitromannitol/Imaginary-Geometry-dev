import IGBlueprint.Lib.N78_MscSid

/-! Node 78.1, the Markov step, `SideChartStep`: the chart of the pocket followed by the chart of the lens is the chart of a side lens.
`exists_data`: this map satisfies the short list of data `SeedM.Data`. `exists_side`: so there is an incident lens with this chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.E3.Msc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.SeedM hiding Core
open IGBlueprint.Lib.N77_2Fin (Core proper_deck)

variable {a b : Passage} {l : Lens} {X : Curve} {χ : ℝ → ℝ} {𝔭 : Pocket} {f g : ℝ → ℂ}

/-- The copy of `Core` in the seed measurability files has the same fields. -/
theorem to_core (h : Core f g) : SeedM.Core f g := ⟨h.lf, h.lg, h.lo, h.hi, h.n1, h.n2⟩

/-- The ends of the pocket on the moving line, in the right order. -/
theorem ends_line (T : Tra l b X χ) (hp : 𝔭.ofChord X) : ∃ t₀ ∈ Icc (0 : ℝ) 1, ∃ t₁ ∈ Icc (0 : ℝ) 1, t₀ < t₁ ∧
    cmp l 𝔭 (pt 0) = pt (lineArc b.pos t₀) ∧ cmp l 𝔭 pole = pt (lineArc b.pos t₁) := by
  have m0 : 𝔭.first ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩
  have m1 : 𝔭.last ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩
  refine ⟨_, T.time _ m0, _, T.time _ m1, T.mono m0 m1 hp.2.1, ?_, ?_⟩
  · rw [cmp, hp.2.2.2.2.1.1.2.1]; exact T.val _ m0
  · rw [cmp, hp.2.2.2.2.1.1.2.2]; exact T.val _ m1

theorem lineArc_eq {s t : ℝ} {x : Sph} (h : x = pt (lineArc f s)) (h' : x = pt (lineArc g t)) : lineArc f s = lineArc g t :=
  OnePoint.coe_injective (h.symm.trans h')

theorem exists_data (hfg : Core f g) (hv : l.valid) (hL : LiftOK l) (T : Tra l b X χ) (hp : 𝔭.ofChord X)
    (hb : b.pos = f ∨ b.pos = g) (hR : ∀ x ∈ Side.right.ray, cmp l 𝔭 (realPt x) ∈ arcSet f)
    (hG : ∀ x ∈ Side.left.ray, cmp l 𝔭 (realPt x) ∈ arcSet g) (hgap : ∀ ζ ∈ points 𝔭.dom, l.liftMap ζ ∈ Gap f g)
    {u₀ : ℂ} (hu : u₀ ∈ H) (h1 : u₀.im = 1) :
    ∃ d : Dt, Data f g (l.liftMap (localCoord 𝔭.chart u₀)) d ∧ ∀ q : Kh, d.c q = cmp l 𝔭 q.1 := by
  have hcc := cmp_cont hv hp
  have hci := cmp_inj hv hp
  obtain ⟨s₀, ms0, s₁, ms1, es0, es1, hs⟩ := ray_arc hfg.lf hcc hci .right hR
  obtain ⟨t₀, mt0, t₁, mt1, et0, et1, ht⟩ := ray_arc hfg.lg hcc hci .left hG
  have hiff := contact_lt_iff hfg.lf hfg.lg hfg.lo ms0 mt0 ms1 mt1 (lineArc_eq es0 et0) (lineArc_eq es1 et1)
  have hlt : s₀ < s₁ ∧ t₀ < t₁ := by
    obtain ⟨r₀, m0, r₁, m1, hr, e0, e1⟩ := ends_line T hp
    rcases hb with hb | hb <;> rw [hb] at e0 e1
    · have a0 := lineArc_injOn hfg.lf ms0 m0 (lineArc_eq es0 e0)
      have a1 := lineArc_injOn hfg.lf ms1 m1 (lineArc_eq es1 e1)
      have h2 : s₀ < s₁ := by rw [a0, a1]; exact hr
      exact ⟨h2, hiff.1 h2⟩
    · have a0 := lineArc_injOn hfg.lg mt0 m0 (lineArc_eq et0 e0)
      have a1 := lineArc_injOn hfg.lg mt1 m1 (lineArc_eq et1 e1)
      have h2 : t₀ < t₁ := by rw [a0, a1]; exact hr
      exact ⟨hiff.2 h2, h2⟩
  rw [uIcc_of_le hlt.1.le] at hs
  rw [uIcc_of_le hlt.2.le] at ht
  choose! τ hτ hτe using hs
  choose! σ hσ hσe using ht
  have pf := N4_5J.pocket_facts hp
  have hmap : MapsTo (localCoord 𝔭.chart) H H := pf.2.1
  have hdiff : DifferentiableOn ℂ (fun w => l.liftMap (localCoord 𝔭.chart w)) H := hL.diff.comp pf.1 hmap
  let F : C(Hs, ℂ) := ⟨fun w => l.liftMap (localCoord 𝔭.chart w.1), hdiff.continuousOn.domRestrict⟩
  let c : C(Kh, Sph) := ⟨fun q => cmp l 𝔭 q.1, hcc.domRestrict⟩
  have hgap' : ∀ w : Hs, F w ∈ Gap f g := fun w => hgap _ (coord_dom hp w.2)
  refine ⟨((F, c), (s₀, s₁, t₀, t₁), (fun q => τ q, fun q => σ q), ⟨u₀, hu⟩), ?_, fun q => rfl⟩
  refine ⟨hdiff.congr fun x hx => ext0_eq _ hx, fun w => cmp_pt hL hp w.2, fun x y e => Subtype.ext (hci x.2 y.2 e),
    fun w t => ⟨fun e => notMem_of_up (hgap' w).1 ⟨t, e.symm⟩, fun e => notMem_of_down (hgap' w).2 ⟨t, e.symm⟩⟩,
    ⟨ms0.1, hlt.1, ms1.2⟩, ⟨mt0.1, hlt.2, mt1.2⟩, ⟨?_, ?_⟩, ⟨es1, et1⟩, fun q hq => ?_, fun q hq => ?_, ⟨h1, rfl⟩,
    (hgap' ⟨u₀, hu⟩).1, (hgap' ⟨u₀, hu⟩).2⟩
  · show cmp l 𝔭 (pt ((0 : ℝ) : ℂ)) = _
    rw [Complex.ofReal_zero]; exact es0
  · show cmp l 𝔭 (pt ((0 : ℝ) : ℂ)) = _
    rw [Complex.ofReal_zero]; exact et0
  · have hq' : (q : ℝ) ∈ Side.right.ray := mem_ray.1.2 (by exact_mod_cast hq)
    exact ⟨hτ _ hq', hτe _ hq'⟩
  · have hq' : (q : ℝ) ∈ Side.left.ray := mem_ray.2.2 (by exact_mod_cast hq)
    exact ⟨hσ _ hq', hσe _ hq'⟩

theorem valid_packed {M : Lens} (hM : M.valid) {v : ℂ} (hv : v ∈ H) : M.chart (pt v) = packed (M.liftMap v) := by
  obtain ⟨y, -, he⟩ := hM.2.1 (show pt v ∈ half from ⟨v, hv, rfl⟩)
  show M.chart (pt v) = packed (unpack (M.chart (pt v)))
  rw [← he, N29_5.unpack_packed]

/-- **The side lens** of a pocket. -/
theorem exists_side (hfg : Core f g) (hv : l.valid) (hL : LiftOK l) (T : Tra l b X χ) (hp : 𝔭.ofChord X)
    (hb : b.pos = f ∨ b.pos = g) (hR : ∀ x ∈ Side.right.ray, cmp l 𝔭 (realPt x) ∈ arcSet f)
    (hG : ∀ x ∈ Side.left.ray, cmp l 𝔭 (realPt x) ∈ arcSet g) (hgap : ∀ ζ ∈ points 𝔭.dom, l.liftMap ζ ∈ Gap f g)
    {u₀ : ℂ} (hu : u₀ ∈ H) (h1 : u₀.im = 1) :
    ∃ M : Lens, M.incident (pas f) (pas g) ∧ l.liftMap (localCoord 𝔭.chart u₀) ∈ points M.dom ∧
      EqOn M.chart (cmp l 𝔭) (closure half) ∧ M.liftMap u₀ = l.liftMap (localCoord 𝔭.chart u₀) := by
  obtain ⟨d, hd, hc⟩ := exists_data hfg hv hL T hp hb hR hG hgap hu h1
  obtain ⟨M, hM, hlift, hz⟩ := lens_of_data (to_core hfg) hd
  have key : EqOn M.chart (cmp l 𝔭) half := by
    rintro _ ⟨v, hv', rfl⟩
    rw [valid_packed hM.1 hv', hlift ⟨v, hv'⟩, ← hd.chart, hc]
    rfl
  have hE : EqOn M.chart (cmp l 𝔭) (closure half) :=
    key.of_subset_closure hM.1.2.2.1 (cmp_cont hv hp) subset_closure subset_rfl
  refine ⟨M, hM, hz, hE, ?_⟩
  show unpack (M.chart (pt u₀)) = _
  rw [hE (subset_closure ⟨u₀, hu, rfl⟩), cmp_pt hL hp hu, N29_5.unpack_packed]

end IGBlueprint.E3.Msc
end
