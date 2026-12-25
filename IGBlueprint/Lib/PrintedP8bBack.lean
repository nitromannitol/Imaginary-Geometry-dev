import IGBlueprint.S29Off
import IGBlueprint.S27Common
import IGBlueprint.Lib.N29_12Fin

/-!
# A line which crosses the line from the singularity never crosses it back

* `conic_one_side`: almost surely all crossings of the line from the singularity and a line started
  away from it have one side.
* `conic_no_cross_back`: in the plane, no later crossing goes in the opposite direction.
* `conic_no_cross_back_domain`: the same in every domain `b.U` which holds both starting points.

The lifts of the line from the singularity are ordered by height. A lift at a height which agrees
with that of the other line modulo the period is not crossed at all. At every other lift the
direction is fixed, and two lifts crossed in opposite directions would force a crossing of one of
them in the wrong direction (`two_cross`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair LocallyOneSided Switches)
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)

/-- A crossing with its side. -/
def XPs (x y : ℝ → ℂ) (s t : ℝ) (e : Side) : Prop :=
  x s = y t ∧ ∃ F : Flattening, F.straight (pass x) s ∧ F.switched e (pass y) t

theorem XPs.germ {x x' y y' : ℝ → ℂ} {s s' t t' : ℝ} {e : Side} (hx : Germ x x' s s')
    (hy : Germ y y' t t') (h : XPs x y s t e) : XPs x' y' s' t' e := by
  obtain ⟨h0, F, hF, hs⟩ := h
  exact ⟨by rw [hx.pos, hy.pos, h0], F, (Germ.symm hx).straight hF, switched_germ hy hs⟩

theorem XPs.of_cross {a b : Passage} {s t : ℝ} {e : Side} (h : a.crossesAt b s t e) :
    XPs a.pos b.pos s t e := by
  obtain ⟨hp, F, hF, hs⟩ := h
  exact ⟨hp.2.2, F, hF, hs⟩

/-- Two lines ordered by height cannot be crossed in opposite directions, the first only upward
and the second only downward. -/
theorem two_cross {f g b : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hb : Continuous b)
    (harcf : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f)
    (harcg : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range g)
    (hord : upSet g ⊆ upSet f ∧ downSet f ⊆ downSet g ∨
      upSet f ⊆ upSet g ∧ downSet g ⊆ downSet f)
    {t₁ t₂ : ℝ} (h1 : Switches b (downSet f) (upSet f) t₁)
    (h2 : Switches b (upSet g) (downSet g) t₂)
    (nf : ∀ t, b t ∈ range f → ¬ Switches b (upSet f) (downSet f) t)
    (ng : ∀ t, b t ∈ range g → ¬ Switches b (downSet g) (upSet g) t) : False := by
  have upf : ∀ u v, u < v → b u ∈ upSet f → b v ∈ downSet f → False := fun u v huv hu hv => by
    obtain ⟨t, -, ht, hs⟩ := N29_1.exists_switch hf hb harcf (Or.inl ⟨rfl, rfl⟩) huv hu hv
    exact nf t ht hs
  have dng : ∀ u v, u < v → b u ∈ downSet g → b v ∈ upSet g → False := fun u v huv hu hv => by
    obtain ⟨t, -, ht, hs⟩ := N29_1.exists_switch hg hb harcg (Or.inr ⟨rfl, rfl⟩) huv hu hv
    exact ng t ht hs
  have before : ∀ (S : Set ℂ) (t a : ℝ), (∃ᶠ u in 𝓝[<] t, b u ∈ S) → a < t →
      ∃ u, a < u ∧ u < t ∧ b u ∈ S := fun S t a h ha => by
    obtain ⟨u, h3, h4⟩ := (h.and_eventually (Ioo_mem_nhdsLT ha)).exists
    exact ⟨u, h4.1, h4.2, h3⟩
  have after : ∀ (S : Set ℂ) (t c : ℝ), (∃ᶠ u in 𝓝[>] t, b u ∈ S) → t < c →
      ∃ u, t < u ∧ u < c ∧ b u ∈ S := fun S t c h hc => by
    obtain ⟨u, h3, h4⟩ := (h.and_eventually (Ioo_mem_nhdsGT hc)).exists
    exact ⟨u, h4.1, h4.2, h3⟩
  rcases hord with ⟨hU, hD⟩ | ⟨hU, hD⟩
  · rcases le_or_gt t₁ t₂ with h | h
    · obtain ⟨u₁, -, hu₁, m₁⟩ := before _ _ (t₁ - 1) h1.1 (by linarith)
      obtain ⟨u₂, hu₂, -, m₂⟩ := before _ _ u₁ h2.1 (hu₁.trans_le h)
      exact dng u₁ u₂ hu₂ (hD m₁) m₂
    · obtain ⟨u₂, -, hu₂, m₂⟩ := before _ _ (t₂ - 1) h2.1 (by linarith)
      obtain ⟨u₁, hu₁, -, m₁⟩ := before _ _ u₂ h1.1 (hu₂.trans h)
      exact upf u₂ u₁ hu₁ (hU m₂) m₁
  · rcases le_or_gt t₂ t₁ with h | h
    · obtain ⟨u₁, hu₁, -, m₁⟩ := after _ _ (t₁ + 1) h1.2 (by linarith)
      obtain ⟨u₂, -, hu₂, m₂⟩ := after _ _ u₁ h2.2 (h.trans_lt hu₁)
      exact dng u₂ u₁ hu₂ m₂ (hU m₁)
    · obtain ⟨u₂, hu₂, -, m₂⟩ := after _ _ (t₂ + 1) h2.2 (by linarith)
      obtain ⟨u₁, -, hu₁, m₁⟩ := after _ _ u₂ h1.2 (h.trans hu₂)
      exact upf u₁ u₂ hu₁ m₁ (hD m₂)

variable {b : ℝ → ℂ} {k r v : ℝ} {T : Set ℝ} {p : ℝ → ℝ → ℂ}

/-- **All crossings of one projected line of the family have one side.** -/
theorem strip_side (G : Grid r T p)
    (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hR : ∀ t ∈ T, ∀ s u, p t s = b u → Con k (t - v) (ex (p t)) (ex b) s u) {τ : ℝ} (hτ : τ ∈ T)
    {s u s' u' : ℝ} {e e' : Side} (h : XPs (ex (p τ)) (ex b) s u e)
    (h' : XPs (ex (p τ)) (ex b) s' u' e') : e = e' := by
  have key : ∀ s u e, XPs (ex (p τ)) (ex b) s u e → ∃ i : ℤ,
      (∀ a c, a < c → ¬ b '' Icc a c ⊆ range (p (τ + i * r))) ∧
      Switches b (sd1 (p (τ + i * r)) e) (sd1 (p (τ + i * r)) e.opp) u ∧
      ∀ t, b t ∈ range (p (τ + i * r)) →
        ¬ Switches b (sd1 (p (τ + i * r)) e.opp) (sd1 (p (τ + i * r)) e) t := by
    rintro s u e ⟨h0, Fa, hF, hs⟩
    obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (b u) = Complex.exp (p τ s) from h0.symm)
    have h1 : p (τ + i * r) s = b u := by
      rw [G.shift τ hτ, deck_eq, hi]; push_cast; ring
    have hm := G.mem τ hτ i
    have hf := G.line _ hm
    have hex : ex (p (τ + i * r)) = ex (p τ) := funext fun s => by
      show Complex.exp _ = _
      rw [G.shift τ hτ, N29_1.exp_deck]; rfl
    rw [← hex] at hF
    have hno : ¬ ∃ m : ℤ, τ + i * r - v = m * period k := fun hmm => by
      have hside := one_sided hf hb hloc fun s u h => (hR _ hm s u h).1 hmm
      exact no_cross_of_side (z := 0) hf hb h1 hside
        ⟨e, Fa, by rw [prj_zero]; exact hF, by rw [prj_zero]; exact hs⟩
    have hN : ∀ s u, p (τ + i * r) s = b u →
        NR k (τ + i * r - v) (ex (p (τ + i * r))) (ex b) s u := fun s u h => (hR _ hm s u h).2 hno
    have harc : ∀ a c, a < c → ¬ b '' Icc a c ⊆ range (p (τ + i * r)) := fun a c hac hsub => by
      obtain ⟨t, -, q, hq, h2⟩ := exists_run hf hb (z := 0) (by rw [prj_zero]; exact hloc) hac hsub
      rw [prj_zero, prj_zero] at h2
      exact h2.elim (hN q t hq).out (hN q t hq).rev
    refine ⟨i, harc, (switched_iff (z := 0) hf hb h1 (by rw [prj_zero]; exact hF) e).1
      (by rw [prj_zero]; exact hs), ?_⟩
    rintro t ⟨q, hq⟩ hsw
    obtain ⟨F₂, hF₂⟩ := exists_flat (x := prj 0 (p (τ + i * r))) (s := q) (locArc_line hf 0 q)
    have h4 : F₂.switched e.opp (pass (prj 0 b)) t := by
      refine (switched_iff hf hb hq hF₂ e.opp).2 ?_
      have : e.opp.opp = e := by cases e <;> rfl
      rw [this]; exact hsw
    rw [prj_zero] at hF₂ h4
    have h5 := ((hN q t hq).dir e.opp F₂ hF₂ h4).unique ((hN s u h1).dir e Fa hF hs)
    cases e <;> exact Side.noConfusion h5
  obtain ⟨i, ha, hs1, hn1⟩ := key _ _ _ h
  obtain ⟨j, ha', hs2, hn2⟩ := key _ _ _ h'
  have hm := G.mem τ hτ i
  have hm' := G.mem τ hτ j
  have hord : upSet (p (τ + j * r)) ⊆ upSet (p (τ + i * r)) ∧
        downSet (p (τ + i * r)) ⊆ downSet (p (τ + j * r)) ∨
      upSet (p (τ + i * r)) ⊆ upSet (p (τ + j * r)) ∧
        downSet (p (τ + j * r)) ⊆ downSet (p (τ + i * r)) := by
    rcases le_total (τ + i * r) (τ + j * r) with hij | hij
    · exact Or.inl ⟨G.up hm hm' hij, G.mono _ hm _ hm' hij⟩
    · exact Or.inr ⟨G.up hm' hm hij, G.mono _ hm' _ hm hij⟩
  cases e <;> cases e'
  · rfl
  · exact (two_cross (G.line _ hm') (G.line _ hm) hb ha' ha hord.symm hs2 hs1 hn2 hn1).elim
  · exact (two_cross (G.line _ hm) (G.line _ hm') hb ha ha' hord hs1 hs2 hn1 hn2).elim
  · rfl

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
  {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {φ θ : ℝ}
  {w : ℂ} {U : Window} {h : Fld U} {γ : Ray} {H : PlaneField}

theorem pln_side (hp : p.good) (h : Pln hk hG F φ w Φ S θ H) {j : ℤ} {b : ℝ → ℂ}
    (hc : Continuous b) (hb : ∀ s, Fl hk hG F (φ + j * p.r / p.σ) w p H b s)
    {s u s' u' : ℝ} {e e' : Side} (h1 : XPs (pos (con Φ θ H) 0) (ex b) s u e)
    (h2 : XPs (pos (con Φ θ H) 0) (ex b) s' u' e') : e = e' := by
  rw [← h.path] at h1 h2
  exact strip_side h.grid hc (fun t => (hb t).locArc) (h.con hp hb) (mem_hts₀ _ _) h1 h2

/-- Two crossings of the conic ray and the flow path have the same side. -/
theorem conic_side (hp : p.good) (hN : Near p Φ θ (Pln hk hG F φ w Φ S θ) h γ)
    (hrg : Rg p (around U 0) γ) (hfi : Fine (around U 0) γ) (h0 : (0 : ℂ) ∈ points U)
    (hUc : IsConnected (points U)) {a : OffRay} (hc : Continuous a.u) (hU : range a.pos ⊆ points U)
    (hu : ∀ t > 0, Fl hk hG F φ w p h a.u t) {s₁ t₁ s₂ t₂ : ℝ} {e₁ e₂ : Side}
    (h1 : (Passage.fromRay U 0 γ p θ).crossesAt a.passage s₁ t₁ e₁)
    (h2 : (Passage.fromRay U 0 γ p θ).crossesAt a.passage s₂ t₂ e₂) : e₁ = e₂ := by
  set A := Passage.fromRay U 0 γ p θ with hA
  have hA1 : ∀ {s t : ℝ} {e : Side}, A.crossesAt a.passage s t e →
      s ∈ N25_6Fin.Alive (around U 0) γ := fun {s t e} hq => by
    obtain ⟨⟨⟨d, hd, hI, -⟩, -, -⟩, -⟩ := hq
    exact hI ⟨by linarith, by linarith⟩
  have hA2 : ∀ {s t : ℝ} {e : Side}, A.crossesAt a.passage s t e → 0 < t := fun {s t e} hq => by
    obtain ⟨⟨-, ⟨d, hd, hI, -⟩, -⟩, -⟩ := hq
    exact hI ⟨by linarith, by linarith⟩
  have htm : max s₁ s₂ ∈ N25_6Fin.Alive (around U 0) γ := by
    rcases max_choice s₁ s₂ with hm | hm <;> rw [hm]
    exacts [hA1 h1, hA1 h2]
  set X := max t₁ t₂ + 1 with hX
  have hX0 : 0 < X := by have := hA2 h1; have := le_max_left t₁ t₂; linarith
  have hpc : Continuous a.pos := Complex.continuous_exp.comp hc
  have hpconn : IsPathConnected (points U) := (U.isOpen.isConnected_iff_isPathConnected).1 hUc
  obtain ⟨ζ, hζ⟩ := hpconn.joinedIn 0 h0 (a.pos 0) (hU ⟨0, rfl⟩)
  set K : Set ℂ := range ζ ∪ a.pos '' Icc 0 X with hK
  have hKcpt : IsCompact K := (isCompact_range ζ.continuous).union (isCompact_Icc.image hpc)
  have hKc : IsConnected K := by
    refine ⟨⟨0, Or.inl ⟨0, ζ.source⟩⟩, IsPreconnected.union (a.pos 0) ⟨1, ζ.target⟩
      ⟨0, ⟨le_rfl, hX0.le⟩, rfl⟩ (isPreconnected_range ζ.continuous)
      ((isPreconnected_Icc).image _ hpc.continuousOn)⟩
  have hKU : K ⊆ points U := union_subset (by rintro _ ⟨r, rfl⟩; exact hζ r)
    ((image_subset_range _ _).trans hU)
  obtain ⟨c, H, c1, c2, hH, hf, T, T', htT, i, hi⟩ := near_iso hN hrg hfi hKcpt hKc hKU
    (Or.inl ⟨0, ζ.source⟩) htm
  obtain ⟨j, hj⟩ := Fl.plane hX0 (subset_closure.trans c2.2) hf hu
    fun q hq => c1 (Or.inr ⟨q, hq, rfl⟩)
  -- the crossings go to the plane
  have move : ∀ (s t : ℝ) (e : Side), A.crossesAt a.passage s t e → s ≤ max s₁ s₂ →
      t ≤ max t₁ t₂ → ∃ s' t', XPs (pos (con Φ θ H) 0) (ex fun r => a.u (stretch X r)) s' t' e := by
    intro s t e hq hs ht
    have hlt : s < T := hs.trans_lt htT
    obtain ⟨x, hx⟩ := exists_stretch hX0 (t := t) ⟨hA2 hq, by linarith⟩
    have g1 := germ_of_iso i hi ⟨s, hlt.le⟩ hlt
    have g2 := germ_stretch hX0 a.u x
    rw [hx] at g2
    exact ⟨_, x, (XPs.of_cross hq).germ g1 (Germ.symm g2)⟩
  obtain ⟨q₁, x₁, k1⟩ := move _ _ _ h1 (le_max_left _ _) (le_max_left _ _)
  obtain ⟨q₂, x₂, k2⟩ := move _ _ _ h2 (le_max_right _ _) (le_max_right _ _)
  exact pln_side hp hH (hc.comp (stretch_cont X)) hj k1 k2

/-- **All crossings of the line from the singularity and a line started away from it have one
side.** -/
theorem conic_one_side (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hw : Complex.exp u ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ : ℝ) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hs : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P,
      let a := Passage.fromRay b.U 0 (γ x) p θ
      let F := (offGraph b p u v (h x)).passage
      ∃ e : Side, ∀ s t e', a.crossesAt F s t e' → e' = e := by
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  have h273 : Frozen27_3 := frozen27_3
  have h29 : N29_11Fin.Frozen29_2 := N29_2Closed.n29_2_of @h27 h28
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hf
  obtain ⟨Φ, hΦ⟩ := N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk
  choose S hS using fun α => exists_smp hp hk hΦ α
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  set φ := v / (sd p.q).σ with hφ
  have h1 := part_one h273 h27 h28 hp hk hb v hw
  have hfl : ∀ᵐ h ∂b.law, Continuous (offGraph b p u v h).u ∧
      range (offGraph b p u v h).pos ⊆ points b.U ∧
      ∀ t > 0, Fl hf hG F φ (Complex.exp u) p h (offGraph b p u v h).u t := by
    filter_upwards [h1.2, ae_gh h273 h27 h28 hp hf hb hG hF φ (Complex.exp u)] with h h2 h3
    exact ⟨h2.1.1.1, h2.1.1.2.2.1.trans sdiff_subset,
      fun t ht => fl_of_cont (div_mul_cancel₀ v hσ) h3 h2.1 ht⟩
  have h2 : ∀ᵐ x ∂P, Continuous (offGraph b p u v (h x)).u ∧
      range (offGraph b p u v (h x)).pos ⊆ points b.U ∧
      ∀ t > 0, Fl hf hG F φ (Complex.exp u) p (h x) (offGraph b p u v (h x)).u t := by
    have h3 := hfl
    rw [← hl.2] at h3
    exact ae_of_ae_map hl.1 h3
  filter_upwards [h2, ae_rg_one hp hb hs,
    ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hk hb hs,
    ae_carry hp hk hΦ hb (ae_pln h273 h27 h28 h29 hp hf hG hF hΦ hS φ θ (Complex.exp u)) hl hs]
    with x ⟨a1, a2, a3⟩ a4 a5 a6
  intro A B
  by_cases hex : ∃ s t e, A.crossesAt B s t e
  · obtain ⟨s, t, e, he⟩ := hex
    exact ⟨e, fun s' t' e' h' => conic_side hp a6 a4 a5 h₀ hb.2.1 a1 a2 a3 h' he⟩
  · exact ⟨Side.left, fun s t e' h' => absurd ⟨s, t, e', h'⟩ hex⟩

end IGBlueprint.Lib.N29_12Fin

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- In the plane, a line which crosses the line from the singularity never crosses
it back: no later crossing goes in the opposite direction. -/
theorem conic_no_cross_back (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (hU : b.U = ⊤)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ : ℝ) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P,
      let a := Passage.fromRay b.U 0 (γ x) p θ
      let F := (offGraph b p u v (h x)).passage
      ∀ s t s' t' : ℝ, ∀ e : Side, a.crossesAt F s t e → t < t' →
        ¬ a.crossesAt F s' t' e.opp := by
  have h₀ : (0 : ℂ) ∈ points b.U := by rw [hU]; exact trivial
  have hw : Complex.exp u ∈ points b.U := by rw [hU]; exact trivial
  filter_upwards [IGBlueprint.Lib.N29_12Fin.conic_one_side b p u v hp hk hb h₀ hw P h θ γ hl hr]
    with x hx
  intro a F s t s' t' e h1 _ h2
  obtain ⟨c, hc⟩ := hx
  have h3 := (hc _ _ _ h2).trans (hc _ _ _ h1).symm
  cases e <;> exact Side.noConfusion h3

/-- In every domain that holds both starting points, a line which crosses the line from the
singularity never crosses it back: no later crossing goes in the opposite direction. -/
theorem conic_no_cross_back_domain (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ : ℝ) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P,
      let a := Passage.fromRay b.U 0 (γ x) p θ
      let F := (offGraph b p u v (h x)).passage
      ∀ s t s' t' : ℝ, ∀ e : Side, a.crossesAt F s t e → t < t' →
        ¬ a.crossesAt F s' t' e.opp := by
  filter_upwards [IGBlueprint.Lib.N29_12Fin.conic_one_side b p u v hp hk hb h₀ hu P h θ γ hl hr]
    with x hx
  intro a F s t s' t' e h1 _ h2
  obtain ⟨c, hc⟩ := hx
  have h3 := (hc _ _ _ h2).trans (hc _ _ _ h1).symm
  cases e <;> exact Side.noConfusion h3

end IGBlueprint.PrintedIV
