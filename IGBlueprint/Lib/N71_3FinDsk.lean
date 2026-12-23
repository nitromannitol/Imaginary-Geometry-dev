import IGBlueprint.Lib.N71_3FinAsm
import IGBlueprint.Lib.N69_4FinSid

/-!
# Node 71.3: `DiskStep`

`Runs W L b`: the curve `W` runs along the image of the line `L`, left of `b`. Both banks of the opposite band do (`runs_left`, `runs_right`). `wall_real`: the walls of
a bounded lens in the time of the lines. `lchart`: the chart of the image of a lens in the cover. `diskStep`: this image is a disk of the opposite band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N71_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (Grm Pr Fi Om trn ctr over_mm fi_cont fi_inj lg_mm mm_lg Mm lg)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below pk unpack_pk pk_injective continuous_pk lineArc lineArc_mid mem_Ioo_of_Diam pk_mem)
open IGBlueprint.Lib.N29_8Geo (il il_mem il_mono lt_il il_lt)

local notation "I" => unitInterval

variable {u : ℂ} {Z : BankPair} {X W : Curve} {a c : Passage} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {j : Lens} {L : ℝ → ℂ}

/-- **The curve runs along the image of the line**, left of `b`. -/
def Runs (u : ℂ) (W : Curve) (L : ℝ → ℂ) (b : ℝ) : Prop := ∀ x₀ x₁ : ℝ, x₀ < x₁ → (∀ x ∈ Icc x₀ x₁, (L x).re < b) →
  ∃ t₀ ∈ I, ∃ t₁ ∈ I, t₀ < t₁ ∧ W.run t₀ = Fi u (L x₀) ∧ W.run t₁ = Fi u (L x₁) ∧ W.run '' Ioo t₀ t₁ = (fun x => Fi u (L x)) '' Ioo x₀ x₁

theorem runs_of (G : Grm u Z X a c 0 b T T' κ) (s : Side) : Runs u (Z s) (N69_1Fin.sh a c 0 s) b := by
  intro x₀ x₁ h hb
  obtain ⟨t₀, h0, e0⟩ := G.sur s x₀ (hb _ ⟨le_rfl, h.le⟩)
  obtain ⟨t₁, h1, e1⟩ := G.sur s x₁ (hb _ ⟨h.le, le_rfl⟩)
  have II : ∀ {t}, t ∈ Ioo 0 T' → t ∈ I := fun ht => ⟨ht.1.le, (ht.2.trans G.T1).le⟩
  refine ⟨t₀, II h0, t₁, II h1, ((G.km s).lt_iff_lt h0 h1).1 (by rw [e0, e1]; exact h), ?_, ?_, ?_⟩
  · rw [← e0]; exact (G.run s _ h0).2
  · rw [← e1]; exact (G.run s _ h1).2
  · ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ Ioo 0 T' := ⟨h0.1.trans ht.1, ht.2.trans h1.2⟩
      exact ⟨κ s t, ⟨e0 ▸ (G.km s) h0 ht' ht.1, e1 ▸ (G.km s) ht' h1 ht.2⟩, ((G.run s _ ht').2).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, ht, rfl⟩ := G.sur s x (hb _ (Ioo_subset_Icc_self hx))
      exact ⟨t, ⟨((G.km s).lt_iff_lt h0 ht).1 (e0 ▸ hx.1), ((G.km s).lt_iff_lt ht h1).1 (e1 ▸ hx.2)⟩, (G.run s _ ht).2⟩

theorem shift_fi (hu : u ∈ H) {ζ : ℂ} (h : ζ ∈ Om u) : coverShift 1 (Fi u ζ) = Fi u (deck 1 ζ) := by
  obtain ⟨h1, h2⟩ := lg_mm hu h
  obtain ⟨v, hv, e1, e2⟩ := N69_4Fin.lg_shift (u := u) h1
  show coverShift 1 (pt (Mm u ζ)) = pt (Mm u (deck 1 ζ))
  have e3 : Mm u (deck 1 ζ) = v := by rw [h2] at e2; rw [← e2]; exact (mm_lg hu hv).2
  rw [e1, e3]

theorem Runs.shift (h : Runs u W L b) (hu : u ∈ H) (hO : ∀ ζ : ℂ, ζ.re < b → ζ ∈ Om u) : Runs u (W.map (coverShift 1)) (deck 1 ∘ L) b := by
  intro x₀ x₁ hx hb
  have hb' : ∀ x ∈ Icc x₀ x₁, (L x).re < b := fun x h => by
    have := hb x h
    rwa [Function.comp_apply, N69_4Fin.deck_re] at this
  obtain ⟨t₀, h0, t₁, h1, hlt, e0, e1, e2⟩ := h x₀ x₁ hx hb'
  obtain ⟨σ, S⟩ := N47_2Fin.exists_seen (c := W) (N59_2Fin.continuous_coverShift 1).continuousOn (N59_2Fin.shift_inj 1).injOn
  have hm : ∀ t ∈ I, σ t ∈ I := fun t ht => ⟨S.zero ▸ S.mono.monotoneOn N47_2Fin.mem0 ht ht.1, S.one ▸ S.mono.monotoneOn ht N47_2Fin.mem1 ht.2⟩
  have hsub : ∀ t ∈ Ioo t₀ t₁, t ∈ I := fun t ht => ⟨h0.1.trans ht.1.le, ht.2.le.trans h1.2⟩
  refine ⟨σ t₀, hm _ h0, σ t₁, hm _ h1, S.mono h0 h1 hlt, ?_, ?_, ?_⟩
  · rw [S.run _ h0, e0]; exact shift_fi hu (hO _ (hb' _ ⟨le_rfl, hx.le⟩))
  · rw [S.run _ h1, e1]; exact shift_fi hu (hO _ (hb' _ ⟨hx.le, le_rfl⟩))
  · have e3 : Ioo (σ t₀) (σ t₁) = σ '' Ioo t₀ t₁ := by
      refine Subset.antisymm (intermediate_value_Ioo hlt.le S.cont.continuousOn) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨S.mono h0 (hsub t ht) ht.1, S.mono (hsub t ht) h1 ht.2⟩
    have e4 : (W.map (coverShift 1)).run '' (σ '' Ioo t₀ t₁) = coverShift 1 '' (W.run '' Ioo t₀ t₁) := by
      rw [image_image, image_image]; exact image_congr fun t ht => S.run t (hsub t ht)
    rw [e3, e4, e2, image_image]
    exact image_congr fun x hx => shift_fi hu (hO _ (hb' _ (Ioo_subset_Icc_self hx)))

theorem op_right (Z : BankPair) : oppositeBank' Z .right = Z .left := by unfold oppositeBank'; exact ite_eq_right (by simp)
theorem op_left (Z : BankPair) : oppositeBank' Z .left = (Z .right).map (coverShift 1) := by unfold oppositeBank'; exact ite_eq_left rfl

/-- The lines of the walls of the opposite region. -/
def ow (a c : Passage) : Side → ℝ → ℂ
  | .right => c.pos
  | .left => deck 1 ∘ a.pos

theorem op_runs (G : Grm u Z X a c 0 b T T' κ) (s : Side) : Runs u (oppositeBank' Z s) (ow a c s) b := by
  cases s
  · rw [op_left]; exact (runs_of G .right).shift G.hu G.om
  · rw [op_right]
    have h := runs_of G .left
    rwa [show N69_1Fin.sh a c 0 .left = c.pos from N29_5Fin.deck_zero_comp _] at h

theorem op_simple (G : Grm u Z X a c 0 b T T' κ) (s : Side) : (oppositeBank' Z s).Simple := by
  cases s
  · rw [op_left]
    exact N9_3Fin.simple_map' isCompact_univ (G.wk.simple .right) (subset_univ _) (N59_2Fin.continuous_coverShift 1).continuousOn (N59_2Fin.shift_inj 1).injOn
  · rw [op_right]; exact G.wk.simple .left

/-! ### The walls of a bounded lens -/

/-- The point of the plane over a point of the chart. -/
def lp (j : Lens) (q : Sph) : ℂ := unpack (j.chart q)

theorem wall_real {p : Passage} (hp : ProperLine p.pos) (hv : j.valid) (hK : IsCompact (closure (points j.dom))) {s : Side}
    (h1 : p.packedLine.precedes j.entry j.exit) (h2 : (p.packedLine.between j.entry j.exit).openTrace = bank j.chart s) :
    ∃ x₀ x₁, x₀ < x₁ ∧ lp j (pt 0) = p.pos x₀ ∧ lp j pole = p.pos x₁ ∧ lp j '' s.physicalRay = p.pos '' Ioo x₀ x₁ := by
  obtain ⟨s₀, s₁, a0, a1, a2, e0, e1, e2⟩ := N29_7Fin.wall_times hp (N29_7Fin.entry_ne_exit hv) h1 h2
  have q0 := (N29_8Prop.chart_eq hv hK N6_6.pt_zero_mem_closure_half).2
  have q1 := (N29_8Prop.chart_eq hv hK N17_2Chart.pole_mem).2
  have k0 : lineArc p.pos s₀ = pk (lp j (pt 0)) := OnePoint.coe_injective (e0.symm.trans q0)
  have k1 : lineArc p.pos s₁ = pk (lp j pole) := OnePoint.coe_injective (e1.symm.trans q1)
  have i0 := mem_Ioo_of_Diam ⟨a0, a1.le.trans a2⟩ (k0 ▸ pk_mem _)
  have i1 := mem_Ioo_of_Diam ⟨a0.trans a1.le, a2⟩ (k1 ▸ pk_mem _)
  have hl : ∀ {x y : ℝ}, x ∈ Ioo (0:ℝ) 1 → y ∈ Ioo (0:ℝ) 1 → x < y → N29_5Fin.lt x < N29_5Fin.lt y := fun hx hy h =>
    il_mono.lt_iff_lt.1 (by rwa [il_lt hx, il_lt hy])
  refine ⟨N29_5Fin.lt s₀, N29_5Fin.lt s₁, hl i0 i1 a1, ?_, ?_, ?_⟩
  · rw [lineArc_mid i0] at k0; exact (pk_injective k0).symm
  · rw [lineArc_mid i1] at k1; exact (pk_injective k1).symm
  · have e3 : lp j '' s.physicalRay = unpack '' bank j.chart s := (image_image unpack j.chart _).symm
    rw [e3, e2, image_image, image_image]
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨i0.1.trans ht.1, ht.2.trans i1.2⟩
      refine ⟨N29_5Fin.lt t, ⟨hl i0 ht' ht.1, hl ht' i1 ht.2⟩, ?_⟩
      show _ = unpack (pt (lineArc p.pos t))
      rw [lineArc_mid ht', unpack_pk]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨il x, ⟨?_, ?_⟩, ?_⟩
      · rw [← il_lt i0]; exact il_mono hx.1
      · rw [← il_lt i1]; exact il_mono hx.2
      · show unpack (pt (lineArc p.pos (il x))) = _
        rw [lineArc_mid (il_mem x), lt_il, unpack_pk]

/-! ### The chart -/

section Chart
variable (hu : u ∈ H) (hv : j.valid) (hK : IsCompact (closure (points j.dom))) (hO : ∀ ζ ∈ closure (points j.dom), ζ ∈ Om u)

include hv hK in
theorem lp_mem {q : Sph} (hq : q ∈ closure half) : lp j q ∈ closure (points j.dom) := (N29_8Prop.chart_eq hv hK hq).1

include hv hK in
theorem lp_cont : ContinuousOn (lp j) (closure half) := by
  have h1 : InjOn packed (closure (points j.dom)) := fun x _ y _ e => pk_injective (OnePoint.coe_injective e)
  have h2 := N54_1Fin.inverse_cont hK (OnePoint.continuous_coe.comp continuous_pk).continuousOn h1
  refine (h2.comp hv.2.2.1 fun q hq => ⟨_, lp_mem hv hK hq, (N29_8Prop.chart_eq hv hK hq).2.symm⟩).congr fun q hq => ?_
  have h3 := (N29_8Prop.chart_eq hv hK hq).2
  show lp j q = Function.invFunOn packed _ (j.chart q)
  rw [h3]; exact (h1.leftInvOn_invFunOn (lp_mem hv hK hq)).symm

include hv hK in
theorem lp_inj : InjOn (lp j) (closure half) := fun x hx y hy e => hv.2.2.2.1.injOn hx hy (by
  rw [(N29_8Prop.chart_eq hv hK hx).2, (N29_8Prop.chart_eq hv hK hy).2]; exact congrArg (fun z => pt (pk z)) e)

include hv in
theorem lp_half : lp j '' half = points j.dom := by
  have h := hv.1.2.2.1.image_eq
  have h1 : pt '' (lp j '' half) = pt '' points j.dom := by rw [image_image]; exact h
  exact (OnePoint.coe_injective (X := ℂ)).image_injective h1

/-- **The chart of the image of a lens in the cover.** -/
def lchart (u : ℂ) (j : Lens) (q : Sph) : Sph := Fi u (lp j q)

include hu hv hK hO in
theorem lchart_strip : StripChart (lchart u j) (Fi u '' points j.dom) (lchart u j (pt 0)) (lchart u j pole) := by
  have hc : ContinuousOn (lchart u j) (closure half) := (fi_cont hu).comp (lp_cont hv hK) fun q hq => hO _ (lp_mem hv hK hq)
  have hi : InjOn (lchart u j) (closure half) := fun x hx y hy e =>
    lp_inj hv hK hx hy (fi_inj hu (hO _ (lp_mem hv hK hx)) (hO _ (lp_mem hv hK hy)) e)
  have him : lchart u j '' half = Fi u '' points j.dom := by rw [← lp_half hv, image_image]; rfl
  have hR := hv.1.1
  have hsub : points j.dom ⊆ Om u := fun ζ h => hO ζ (subset_closure h)
  have hop : IsOpen (Fi u '' points j.dom) := by
    have h1 : Fi u '' points j.dom = pt '' (Mm u '' points j.dom) := (image_image pt (Mm u) _).symm
    rw [h1]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn' j.dom.isOpen ((N69_1Fin.mm_diff hu).mono hsub)
      ((N69_1Fin.mm_inj hu).mono hsub))
  refine ⟨⟨⟨⟨hR, ⟨hop, him ▸ hR.2.image _ (hc.mono subset_closure)⟩, him ▸ (hi.mono subset_closure).bijOn_image, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, rfl, rfl⟩, hi⟩
  have h1 : DifferentiableAt ℂ (localCoord (pt ∘ unpack ∘ j.chart)) z := hv.1.2.2.2.2 z hz (OnePoint.coe_ne_infty _)
  have h2 : lp j (pt z) ∈ Om u := hO _ (lp_mem hv hK (subset_closure hz))
  have h3 : DifferentiableAt ℂ (Mm u) (localCoord (pt ∘ unpack ∘ j.chart) z) := (N69_1Fin.mm_diff hu).differentiableAt (N69_1Fin.om_open.mem_nhds h2)
  have h4 : DifferentiableAt ℂ (Mm u ∘ localCoord (pt ∘ unpack ∘ j.chart)) z := DifferentiableAt.comp z h3 h1
  exact h4

end Chart

/-- **`DiskStep`.** -/
theorem diskStep : DiskStep := by
  intro u Z X a c b T T' κ G j hj hK hb
  have hu := G.hu
  have H := pr_opp G.pr
  have hv := hj.1
  have hO : ∀ ζ ∈ closure (points j.dom), ζ ∈ Om u := fun ζ h => G.om ζ (hb ζ h)
  have hW : ∀ s, ∃ x₀ x₁, x₀ < x₁ ∧ lp j (pt 0) = ow a c s x₀ ∧ lp j pole = ow a c s x₁ ∧ lp j '' s.physicalRay = ow a c s '' Ioo x₀ x₁ := fun s => by
    cases s
    · exact wall_real H.lc hv hK hj.2.2.2.1 hj.2.2.2.2.2
    · exact wall_real H.la hv hK hj.2.2.1 hj.2.2.2.2.1
  choose x₀ x₁ hx e0 e1 e2 using hW
  have hray : ∀ s : Side, s.physicalRay ⊆ closure half := fun s q hq => by
    obtain ⟨x, -, rfl⟩ := N69_1Fin.side_real' s hq; exact N69_1Fin.real_cl _
  have hre : ∀ s, ∀ x ∈ Icc (x₀ s) (x₁ s), (ow a c s x).re < b := fun s x h => by
    rcases h.1.eq_or_lt with h1 | h1
    · rw [← h1, ← e0]; exact hb _ (lp_mem hv hK N6_6.pt_zero_mem_closure_half)
    rcases h.2.eq_or_lt with h2 | h2
    · rw [h2, ← e1]; exact hb _ (lp_mem hv hK N17_2Chart.pole_mem)
    · obtain ⟨q, hq, e⟩ : ow a c s x ∈ lp j '' s.physicalRay := by rw [e2]; exact ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [← e]; exact hb _ (lp_mem hv hK (hray s hq))
  choose t₀ h0 t₁ h1 hlt r0 r1 r2 using fun s => op_runs G s (x₀ s) (x₁ s) (hx s) (hre s)
  have k0 : ∀ s, (oppositeBank' Z s).run (t₀ s) = lchart u j (pt 0) := fun s => by rw [r0, ← e0]; rfl
  have k1 : ∀ s, (oppositeBank' Z s).run (t₁ s) = lchart u j pole := fun s => by rw [r1, ← e1]; rfl
  refine ⟨⟨Fi u '' points j.dom, lchart u j pole, lchart u j (pt 0)⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun s => ?_, lchart u j, lchart_strip hu hv hK hO, fun s => ?_⟩, rfl⟩
  · rw [← k1 .left]; exact N47_2Fin.run_mem _ (h1 _)
  · rw [← k1 .right]; exact N47_2Fin.run_mem _ (h1 _)
  · rw [← k0 .left]; exact N47_2Fin.run_mem _ (h0 _)
  · rw [← k0 .right]; exact N47_2Fin.run_mem _ (h0 _)
  · show (oppositeBank' Z s).precedes (lchart u j (pt 0)) (lchart u j pole)
    rw [← k0 s, ← k1 s]; exact (N47_2Fin.prec_iff (op_simple G s) (h0 s) (h1 s)).2 (hlt s).le
  · show lchart u j '' s.physicalRay = ((oppositeBank' Z s).between (lchart u j (pt 0)) (lchart u j pole)).openTrace
    rw [← k0 s, ← k1 s, (N15_8Fin.run_arc (op_simple G s) (h0 s) (h1 s) (hlt s)).2, r2]
    show (fun q => Fi u (lp j q)) '' _ = _
    rw [← image_image (Fi u) (lp j), e2, image_image]

end IGBlueprint.Lib.N71_3Fin
