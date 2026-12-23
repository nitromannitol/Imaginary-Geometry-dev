import IGBlueprint.Lib.N11_4RdgDefs
import IGBlueprint.Lib.S2_N11_4FreAsm
import IGBlueprint.Lib.S2_N11_4FrJoinDep

/-!
# Node 11.4: the departure of the redrawn chord from its parts

`redrawDesign_of_steps`: the nine parts of `N11_4RdgDefs` give `RedrawDesign`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rdg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r : Side → ℝ} {r₀ ε : ℝ} {K₁ U U₀ S : Set Sph} {k : Key} {a : ChordData} {b ℓ : Side → ℝ}

theorem abs_mark (h : ∀ s, 0 < b s) (s : Side) : |s.sign * b s| = b s := by
  cases s <;> simp [Side.sign, abs_of_pos (h _)]

/-- Before its second mark each side reads the whole weight. -/
theorem read_box (C : BoxChart J r r₀ U a b) {s : Side} {y : ℝ} (h : |y| < b s) : a.w.cum s |y| = r s := by
  rw [cum_eq, C.word s]
  simp [abs_mark C.pos s, not_le.2 h]

/-- The word of every alternative chord is bounded by the reading. -/
theorem bounded_box (C : BoxChart J r r₀ U a b) : a.bounded 2 (|r .left| + |r .right| + 1) := by
  intro s
  have h1 : |r s| ≤ |r .left| + |r .right| + 1 := by
    cases s
    · linarith [abs_nonneg (r .right)]
    · linarith [abs_nonneg (r .left)]
  refine ⟨by rw [C.word s]; simp, fun y hy => ?_⟩
  by_cases h : y < b s
  · have := read_box C (s := s) (y := y) (by rwa [abs_of_nonneg hy])
    rw [abs_of_nonneg hy] at this
    rwa [this]
  · rw [cum_eq, C.word s]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_mark C.pos s, abs_zero, hy,
      not_lt.1 h, ite_true]
    simp
    positivity

/-- A point of the line in the first parts of the flanks. -/
theorem mem_seg {s : Side} {y : ℝ} (hy : y ∈ s.ray) (h : realPt y ∈ half ∪ seg ℓ) : |y| < ℓ s := by
  rcases h with h | ⟨x, hx, e⟩
  · exact absurd h (seg_boundary (ℓ := fun _ => |y| + 1)
      ⟨y, ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩, rfl⟩).2
  · have e1 : x = y := by exact_mod_cast OnePoint.coe_injective e
    subst e1
    have h1 : 0 < s.sign * x := hy
    cases s
    · have h2 : x < 0 := by simpa [Side.sign] using h1
      rw [abs_of_neg h2]; linarith [hx.1]
    · have h2 : 0 < x := by simpa [Side.sign] using h1
      rw [abs_of_pos h2]; exact hx.2

/-- The images of the core lie in the closed domain, off the cut. -/
theorem image_off (hJ : J.OK) (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U)
    (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) {q : Sph} (hq : q ∈ half ∪ seg ℓ) :
    a.f q ∈ closure U ∧ a.f q ∉ K₁ := by
  have hcl : q ∈ closure half := by
    rcases hq with h | h
    · exact subset_closure h
    · exact (seg_boundary h).1
  have h1 : a.f q ∈ closure U := by
    have h : a.f '' half = U := C.region
    rw [← h]
    exact C.good.2.1.2.image_closure (mem_image_of_mem _ hcl)
  refine ⟨h1, ?_⟩
  rcases hq with h | ⟨y, hy, rfl⟩
  · have : a.f q ∈ U := C.region ▸ mem_image_of_mem _ h
    exact fun hk => region_sub D (R.sub this) (Or.inr hk)
  · rcases lt_trichotomy y 0 with h | h | h
    · refine (C.shore .left y (by show 0 < (-1 : ℝ) * y; linarith) ?_).2.2.1
      rw [abs_of_neg h]; linarith [hy.1]
    · subst h
      have h0 : a.f (realPt 0) = J.e.turn (pt 0) := by
        have e0 : (realPt 0 : Sph) = pt 0 := by simp [realPt]
        rw [e0]
        exact C.launch.trans (congrArg (fun e => End.turn e (pt 0)) (hJ.models.midBox J.i).side)
      rw [h0]
      exact fun hk => disjoint_left.1 D.hull_off D.base hk
    · refine (C.shore .right y (by show 0 < (1 : ℝ) * y; linarith) ?_).2.2.1
      rw [abs_of_pos h]; exact hy.2

theorem rcut_closed (D : FreeDomain J r₀ K₁ U₀ S) (k : Key) : IsClosed (rcut J K₁ k) :=
  isClosed_keyCut (N17_2Far.isOpen_half.isClosed_compl.union D.closed) _ _

theorem depFlank_eq (x : DepChord) (s : Side) : depFlank J .redraw x s.opp = flk J x (departSide J.e s).opp := by
  rw [← side_opp]
  rfl

/-- R9 with one more hypothesis: the box lies off the set `P` which holds the flanks (`N11_4RusRoot`). `UseStep` of
`N11_4RdgDefs` lacks it and is not used any more. -/
def UseStepA : Prop := ∀ J : Junction, J.OK → ∀ (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph),
  Disjoint P (J.box .free).F.box.area →
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(5 * J.L)) →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J .redraw r N₀ B₀ → FlankFacts J P x → KeyFits J K₁ x →
  ∀ (ε : ℝ) (U : Set Sph) (Q : Partition 1) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
    RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ → (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → Placed J K₁ S ℓ Q →
      (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J .redraw).region) ∧
      (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (depCut J .redraw x \ rcut J K₁ (x.key J))) ∧
      (∃ T : Set Sph, IsPreconnected T ∧ T ⊆ closure half ∧ pole ∈ T ∧
        (∃ u ∈ T, (x.zoomed J .redraw).f u = Q.d.f (Q.gate 0 (1 + rCenter))) ∧
        Disjoint ((x.zoomed J .redraw).f '' T) (Q.d.f '' (Q.gate 0 '' transverse))) ∧
      ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
        (J.box .redraw).F.front (c.map (x.zoomed J .redraw).f) →
          (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
            c'.map Q.d.f = c.map (x.zoomed J .redraw).f ∧
            (x.zoomed J .redraw).f '' c.trace ⊆ Q.d.f '' c'.trace) ∧
          ∀ u ∈ c.trace, ∀ v ∈ closure half,
            (x.zoomed J .redraw).f v = (x.zoomed J .redraw).f u → v = u

/-- R2 with one more clause: the flanks meet the cut only beyond the window (KM2, `BaseStep'`). -/
def BaseStepA : Prop := ∀ J : Junction, J.OK → (∃ c, Uses (J.box .redraw).X J.e c) →
  ∀ P : Set Sph, IsClosed P → halfᶜ ⊆ P → Disjoint P (J.box .free).F.box.area →
    (∀ c ∈ J.midK J.i, Disjoint P c.trace) →
    ∃ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S ∧ S ⊆ J.e.near (-(5 * J.L)) ∧ P ∩ K₁ ⊆ (Win J)ᶜ ∧
      ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J .redraw r N₀ B₀ → FlankFacts J P x →
        KeyFits J K₁ x ∧ ∃ U, RedrawDomain J r₀ K₁ U₀ S (x.key J) U

/-- R3 with two more hypotheses on `P` (KM2, `N11_4Rch.ChartStepR'`, same words). -/
def ChartStepA : Prop := ∀ J : Junction, J.OK → ∀ (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph),
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(5 * J.L)) →
  Disjoint P (J.box .free).F.box.area → P ∩ K₁ ⊆ (Win J)ᶜ → ∀ r : Side → ℝ, (∀ s, -2 < r s) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J .redraw r N₀ B₀ → FlankFacts J P x → KeyFits J K₁ x →
        ∀ U, RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
          ∃ (a : ChordData) (b ℓ : Side → ℝ), RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ

/-- **`RedrawDesign` from its nine parts.** -/
theorem redrawDesign_of_steps (P1 : FlankStep) (P2 : BaseStepA) (P3 : ChartStepA) (P4 : MeasStep) (P5 : GateStepU)
    (P6 : MarkStepU) (P7 : ReverseStepU) (P8 : FrontRoomStepU) (P9 : UseStepA) : RedrawDesign := by
  classical
  intro J hJ hU r hr N₀ B₀
  obtain ⟨P, hPc, hPh, hPb, hPm, hF⟩ := P1 J hJ hU
  obtain ⟨r₀, K₁, U₀, S, D, hS, hPK, hK⟩ := P2 J hJ hU P hPc hPh hPb hPm
  obtain ⟨ε, hε, hC⟩ := P3 J hJ P r₀ K₁ U₀ S D hS hPb hPK r hr
  obtain ⟨alt, hm, halt⟩ := P4 J hJ r₀ K₁ U₀ S D r ε hε
  obtain ⟨δ₁, H₁, hδ₁, hH₁, hG⟩ := P5 J hJ r₀ K₁ U₀ S D hS r ε
  obtain ⟨δ₂, hδ₂, hM⟩ := P6 J hJ r₀ K₁ U₀ S D r
  obtain ⟨N₃, B₃, δ₃, H₃, hδ₃, hR⟩ := P7 J hJ r₀ K₁ U₀ S D r
  obtain ⟨δ₄, hδ₄, hW⟩ := P8 J hJ r₀ K₁ U₀ S D r
  -- the gate of a key
  let Pr : Key → SphereMap × (Fin 1 → Gate) → Prop := fun k p => ∃ (U : Set Sph) (b ℓ : Side → ℝ),
    RedrawDomain J r₀ K₁ U₀ S k U ∧ RedrawChart J r r₀ K₁ ε k U (alt k) b ℓ ∧
      (∀ N B, (alt k).bounded N B → Partition.validW ⟨alt k, p.1, p.2⟩ N B δ₁) ∧
      Placed J K₁ S ℓ ⟨alt k, p.1, p.2⟩ ∧ |level ((alt k).f (p.2 0 rCenter))| ≤ H₁
  let G : Key → SphereMap × (Fin 1 → Gate) := fun k => if h : ∃ p, Pr k p then h.choose else default
  have hPr : ∀ x : DepChord, x.OK J .redraw r N₀ B₀ → Pr (x.key J) (G (x.key J)) := by
    intro x ok
    have hf := hF r N₀ B₀ x ok
    obtain ⟨hk, U, R⟩ := hK r N₀ B₀ x ok hf
    obtain ⟨a, b, ℓ, C⟩ := hC N₀ B₀ x ok hf hk U R
    obtain ⟨b', ℓ', C'⟩ := halt _ U a b ℓ R C
    obtain ⟨core, gate, h1, h2, h3⟩ := hG _ U _ b' ℓ' R C'
    have h : ∃ p, Pr (x.key J) p := ⟨(core, gate), U, b', ℓ', R, C', h1, h2, h3⟩
    show Pr _ (if h : ∃ p, Pr (x.key J) p then h.choose else default)
    rw [dite_eq_left h]
    exact h.choose_spec
  obtain ⟨δ, hδ, d1, d2, d3, d4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ :=
    ⟨min δ₁ (min δ₂ (min δ₃ δ₄)), lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  set B := max (|r .left| + |r .right| + 1) B₃ with hB
  have hB0 : 0 < B := lt_max_of_lt_left (by positivity)
  refine ⟨max 2 N₃, B, δ, max H₁ H₃, hB0, hδ, lt_max_of_lt_left hH₁, alt, fun k => (G k).1, fun k => (G k).2, hm,
    fun x ok => ?_⟩
  obtain ⟨U, b, ℓ, R, C, hv, hp, hl⟩ := hPr x ok
  have hf := hF r N₀ B₀ x ok
  have hk := (hK r N₀ B₀ x ok hf).1
  set k := x.key J with hkd
  set Q : Partition 1 := altPart alt (fun k => (G k).1) (fun k => (G k).2) k with hQ
  have hbd := bounded_box C.toBoxChart
  have hv0 := hv _ _ (bounded_mono hbd (le_max_left 2 N₃) (le_max_left _ B₃))
  have hvQ : Partition.validW Q (max 2 N₃) B δ := validW_anti hv0 d1
  have hoff : ∀ q ∈ fitDom Q, (alt k).f q ∈ closure U ∧ (alt k).f q ∉ K₁ := fun q hq =>
    image_off hJ D R C (hp.fit hq)
  have hwin : ∀ q ∈ fitDom Q, (alt k).f q ∈ Win J := fun q hq => off_cut_win D (hoff q hq).2
  obtain ⟨hM1, hM2⟩ := hM U _ b R.sub R.inner C.toBoxChart C.unit
  obtain ⟨E, hE1, hE2, hE3, hE4, hE5⟩ := hR U _ b R.sub R.inner C.toBoxChart
  obtain ⟨u1, u2, u3, u4⟩ := P9 J hJ P r₀ K₁ U₀ S hPb D hS r N₀ B₀ x ok hf hk ε U Q b ℓ R C ⟨_, _, _, hδ, hvQ⟩ hp
  have hreg : (alt k).region ⊆ half := C.good.2.2
  have hcl : ∀ u ∈ closure half, (alt k).f u ∈ closure half := fun u hu =>
    closure_mono (show (alt k).f '' half ⊆ half from hreg) (C.good.2.1.2.image_closure (mem_image_of_mem _ hu))
  refine ⟨⟨hvQ, C.launch, ⟨C.goal, b, fun s => ⟨?_, C.word s⟩, ?_⟩, ?_, ?_, fun h => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨d2.trans (hM1 s).1, (hM1 s).2.trans (inv_anti₀ hδ d2)⟩
  · intro c hc hs z hz hz' s
    exact (hM2 c hc hs hz hz' s).mono_right fun y hy => lt_of_lt_of_le hy d2
  · exact fun c hc h => beyond_anti (hW U _ b R.sub R.inner C.toBoxChart c hc h) d4
  · exact ⟨E, comparison_anti (comparison_validW_mono hE1 (le_max_right _ _) (le_max_right _ _)) d3,
      bands_mono hE2 (le_max_right _ _), hE3, hE4, hE5⟩
  · exact absurd h (by simp)
  · intro i
    rw [Subsingleton.elim i 0]
    exact hl.trans (le_max_left _ _)
  -- the images of the chart
  · refine ⟨rcut J K₁ k, rcut_closed D k, fun p hp => Or.inl (Or.inl hp), ?_, ?_, u1, u2, fun q hq hK => ?_⟩
    · have h : (alt k).region = U := C.region
      rw [h]
      exact R.comp
    · have h : (alt k).f pole = (J.box .free).F.box.F ⟨r₀, 0⟩ := C.goal.trans D.launch
      rw [h]
      refine Or.inl (Or.inr (D.block ⟨⟨r₀, 0⟩, ⟨⟨le_rfl, ?_⟩, ?_⟩, rfl⟩))
      · exact D.range.2.le.trans (by norm_num)
      · show |(0 : ℝ)| ≤ 8 / 5
        norm_num
    · exact ⟨hk.low _ hK (hoff q hq).2, R.punct _ (hoff q hq).1 (hoff q hq).2⟩
  -- the line
  · intro s y hy hq
    have hyl := mem_seg hy (hp.fit hq)
    obtain ⟨h1, h2, -, h4⟩ := C.shore s y hy hyl
    refine ⟨win_sub hJ h2, fun h => h4 ?_, ?_, ?_, read_box C.toBoxChart (hyl.trans (C.short s).2)⟩
    · rw [depFlank_eq] at h
      exact hk.apart _ _ (hcl _ (N2_9.realPt_mem_closure_half y)) h2 h1 h
    · rwa [show (x.zoomed J .redraw).launch = J.e.turn (pt 0) from ok.launch]
    · rw [show (x.zoomed J .redraw).goal = J.e.turn pole from ok.goal]
      exact fun h => goal_out J.e _ (h ▸ h2)
  -- the goal
  · exact ⟨hp.pole_off, 0, hp.cap, u3⟩
  -- the fronts
  · intro c hc hc0 hch
    refine ⟨fun hfr => ?_, u4 c hc hc0 hch⟩
    have htr : (c.map (alt k).f).trace = (alt k).f '' c.trace := N53_2Fin.trace_map_on (C.good.2.1.2.mono hch)
    have hcS := front_hull hJ D hfr (by
      rw [htr]
      rintro _ ⟨u, hu, rfl⟩
      exact hcl u (hch hu))
    rw [htr] at hcS
    refine hp.holds _ ?_ hch ?_ hcS
    · exact isPreconnected_Icc.image _ (N1_2.continuousOn_run c)
    · rw [← hc0]
      exact ⟨0, by simp, rfl⟩

#print axioms redrawDesign_of_steps

end Lib.N11_4Rdg
end IGBlueprint
