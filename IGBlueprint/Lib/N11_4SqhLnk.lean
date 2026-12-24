import IGBlueprint.Lib.N11_4SqhTxt
import IGBlueprint.Lib.N11_4SqhNbr
import IGBlueprint.Lib.N11_4SsbStg

/-! # Node 11.4, the middle of a walk: the link between a chord and the chord with the gate shut

`Lk k g far U a b T ψ G M`: `a` is the old chord (after a part of the stroke), `b` the new one, `T` the rest of the stroke; `ψ` is the change of charts, `G`, `M` the gate
in the two charts. A point `v` of the new line is old (`Old ψ v x`: it is the point `x` of the old line, with a half neighbourhood) or lies on the end of the gate.
`See J a T O`: `O` is what one sees of the domain of `a` off `T` inside the open set `J`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N14_1 (inverseOn_spec)

/-- The point `v` of the new line is the point `x` of the old line. -/
def Now (ψ : SphereMap) (v x : ℝ) : Prop := ψ (realPt v) = realPt x ∧ ∀ N ∈ 𝓝[half] realPt v, ψ '' N ∈ 𝓝[half] realPt x

/-- The same for all points near `v`. -/
def Old (ψ : SphereMap) (v x : ℝ) : Prop := Now ψ v x ∧ ∀ᶠ v' in 𝓝 v, ∃ x', Now ψ v' x'

/-- The rail next to the point `y` of the end. -/
def rl (y : ℝ) : ℝ := if y ≤ 1/2 then 0 else 1

theorem rl_or (y : ℝ) : rl y = 0 ∨ rl y = 1 := by unfold rl; split_ifs <;> simp

/-- The gate in the two charts. -/
structure Gt (k : ℝ) (g : ℂ → Sph) (far : Bool) (a b : ChordData) (ψ : SphereMap) (G M : ℂ → Sph) : Prop where
  gc : ContinuousOn G long
  gi : InjOn G long
  gp : EqOn (a.f ∘ G) g long
  gu : MapsTo G rect half
  gr : ∀ p ∈ long, p.im = 0 ∨ p.im = 1 → ∃ v : ℝ, v ≠ 0 ∧ G p = realPt v
  mc : ContinuousOn M long
  mi : InjOn M long
  mp : EqOn (ψ ∘ M) G long
  mu : MapsTo M rect half
  mr : ∀ p ∈ long, p.im = 0 ∨ p.im = 1 ∨ p.re = 4 → p ≠ ⟨4, 1/2⟩ → ∃ v : ℝ, v ≠ 0 ∧ M p = realPt v
  mf : far = false → ∃ v : ℝ, v ≠ 0 ∧ M ⟨4, 1/2⟩ = realPt v
  mt : far = true → M ⟨4, 1/2⟩ = pole
  hgt : ∀ y ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, M ⟨4, y⟩ = realPt v → v ∉ b.w.marks → ∀ x : ℝ, G ⟨0, rl y⟩ = realPt x →
    x ∉ a.w.marks ∧ b.w.heights k v = a.w.heights k x

/-- **The link.** -/
structure Lk (k : ℝ) (g : ℂ → Sph) (far : Bool) (U : Region) (a b : ChordData) (T : Set Sph) (ψ : SphereMap) (G M : ℂ → Sph) : Prop where
  ea : Extended a.f half a.region
  ha : a.region ⊆ half
  eb : Extended b.f half b.region
  hb : b.region ⊆ half
  cont : ContinuousOn ψ (closure half)
  inj : InjOn ψ (closure half)
  maps : MapsTo ψ half half
  pic : EqOn (a.f ∘ ψ) b.f half
  zero : ψ (pt 0) = pt 0
  region : b.region = U ∩ a.region
  old : ∀ v : ℝ, (g '' rect ⊆ a.region ∧ ∃ y ∈ Icc (0 : ℝ) 1, M ⟨4, y⟩ = realPt v) ∨
    ((g '' rect ⊆ a.region → ∀ y ∈ Icc (0 : ℝ) 1, M ⟨4, y⟩ ≠ realPt v) ∧ ∃ x, Old ψ v x)
  ord : ∀ v w x y : ℝ, ψ (realPt v) = realPt x → ψ (realPt w) = realPt y → v < w → x < y
  heq : ∀ v x : ℝ, Old ψ v x → v ∉ b.w.marks → x ∉ a.w.marks → b.w.heights k v = a.w.heights k x
  mrk : ∀ v x : ℝ, Old ψ v x → v ∉ b.w.marks → x ∈ a.w.marks → realPt x ∉ closure (half ∩ a.f ⁻¹' T)
  thin : ∀ x y : ℝ, x < y → ∃ z ∈ Ioo x y, a.f (realPt z) ∉ T
  gate : g '' rect ⊆ a.region → Gt k g far a b ψ G M

/-- `O` is a part of the domain of `a` off `T` which is seen inside `J`. -/
structure See (J : Set Sph) (a : ChordData) (T : Set Sph) (O : Region) : Prop where
  sub : O ⊆ a.region
  off : Disjoint O T
  clos : IsClosed T
  grow : ∀ S : Set Sph, IsPreconnected S → S ⊆ (a.region ∩ J) \ T → (S ∩ O).Nonempty → S ⊆ O

/-- What is seen of `O` in the chart of `a`. -/
abbrev wn (a : ChordData) (O : Region) : Set Sph := half ∩ a.f ⁻¹' O

/-- The change of charts. -/
abbrev ch (a a' : ChordData) : SphereMap := InverseOn a'.f half ∘ a.f

section
variable {k : ℝ} {g : ℂ → Sph} {far : Bool} {U : Region} {a b : ChordData} {T : Set Sph} {ψ : SphereMap} {G M : ℂ → Sph} {O J : Set Sph}

theorem real_cl (v : ℝ) : realPt v ∈ closure half := N7_3Fin.realPt_mem v

theorem inv_eq {a : ChordData} (h : Extended a.f half a.region) {w : Sph} (hw : w ∈ half) : InverseOn a.f half (a.f w) = w := by
  obtain ⟨h1, h2⟩ := inverseOn_spec (f := a.f) (K := half) ⟨w, hw, rfl⟩
  exact h.1.2.2.1.injOn h1 hw h2

theorem ch_spec {a a' : ChordData} (h : O ⊆ a'.region) {q : Sph} (hq : q ∈ wn a O) : ch a a' q ∈ wn a' O ∧ a'.f (ch a a' q) = a.f q := by
  obtain ⟨h1, h2⟩ := inverseOn_spec (f := a'.f) (K := half) (y := a.f q) (h hq.2)
  exact ⟨⟨h1, by show a'.f _ ∈ O; rw [show a'.f (ch a a' q) = a.f q from h2]; exact hq.2⟩, h2⟩

theorem ch_back {a a' : ChordData} (e : Extended a.f half a.region) (h : O ⊆ a'.region) {q : Sph} (hq : q ∈ wn a O) : ch a' a (ch a a' q) = q := by
  show InverseOn a.f half (a'.f (ch a a' q)) = q
  rw [(ch_spec h hq).2]; exact inv_eq e hq.1

namespace Lk
variable (L : Lk k g far U a b T ψ G M)
include L

theorem cl : MapsTo ψ (closure half) (closure half) := fun p hp =>
  closure_mono L.maps.image_subset (L.cont.image_closure ⟨p, hp, rfl⟩)

theorem pic' : EqOn (a.f ∘ ψ) b.f (closure half) :=
  L.pic.of_subset_closure (L.ea.2.comp L.cont L.cl) L.eb.2 subset_closure subset_rfl

theorem img {v x : ℝ} (h : Old ψ v x) : a.f (realPt x) = b.f (realPt v) := by
  rw [← h.1.1]; exact L.pic' (real_cl v)

/-- What is seen in the new chart is what is seen in the old one. -/
theorem wn_iff {w : Sph} (hw : w ∈ half) : w ∈ wn b (O ∩ U) ↔ ψ w ∈ wn a O := by
  have e : a.f (ψ w) = b.f w := L.pic hw
  constructor
  · exact fun h => ⟨L.maps hw, by show a.f (ψ w) ∈ O; rw [e]; exact h.2.1⟩
  · intro h
    have h1 : b.f w ∈ b.region := ⟨w, hw, rfl⟩
    exact ⟨hw, by rw [← e]; exact h.2, (L.region ▸ h1).1⟩

theorem old_map {v x : ℝ} (h : Old ψ v x) : map ψ (𝓝[wn b (O ∩ U)] realPt v) = 𝓝[wn a O] realPt x := by
  apply le_antisymm
  · have h1 : Tendsto ψ (𝓝[half] realPt v) (𝓝 (realPt x)) := h.1.1 ▸ ((L.cont _ (real_cl v)).mono_left (nhdsWithin_mono _ subset_closure))
    refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left (nhdsWithin_mono _ inter_subset_left), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using (L.wn_iff hw.1).1 hw
  · intro S hS
    have h1 : ∃ N ∈ 𝓝 (realPt v), N ∩ wn b (O ∩ U) ⊆ ψ ⁻¹' S := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hS
    obtain ⟨N, hN, hS⟩ := h1
    have h2 := h.1.2 (N ∩ half) (inter_mem_nhdsWithin' hN)
    have h3 : ψ '' (N ∩ half) ∈ 𝓝[wn a O] realPt x := nhdsWithin_mono _ inter_subset_left h2
    filter_upwards [h3, self_mem_nhdsWithin] with q hq hq'
    obtain ⟨w, hw, rfl⟩ := hq
    exact hS ⟨hw.1, (L.wn_iff hw.2).2 hq'⟩
where
  inter_mem_nhdsWithin' {N : Set Sph} {p : Sph} (h : N ∈ 𝓝 p) : N ∩ half ∈ 𝓝[half] p := by
    rw [inter_comm]; exact inter_mem_nhdsWithin _ h

omit L in
theorem old_inj {v x x' : ℝ} (h : ψ (realPt v) = realPt x) (h' : ψ (realPt v) = realPt x') : x = x' := by
  have : realPt x = realPt x' := h.symm.trans h'
  exact Complex.ofReal_injective (OnePoint.coe_injective this)

/-- All points of the old line near `x` come from points of the new line near `v`. -/
theorem near {v x : ℝ} (h : Old ψ v x) {V : Set ℝ} (hV : V ∈ 𝓝 v) : ∀ᶠ x' in 𝓝 x, ∃ v' ∈ V, Old ψ v' x' := by
  have h1 : ∀ᶠ v' in 𝓝 v, v' ∈ V ∧ ∃ x', Old ψ v' x' := by
    filter_upwards [hV, h.2.eventually_nhds] with v' a b
    obtain ⟨x', hx'⟩ := b.self_of_nhds
    exact ⟨a, x', hx', b⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hI : ∀ v' ∈ Icc (v - ε/2) (v + ε/2), v' ∈ V ∧ ∃ x', Old ψ v' x' := fun v' hv' => hb v' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv'.1, hv'.2])
  let A : Set ℝ := {x' | ∃ v' ∈ Icc (v - ε/2) (v + ε/2), ψ (realPt v') = realPt x'}
  have hA : A.OrdConnected := by
    have e : realPt '' A = (ψ ∘ realPt) '' Icc (v - ε/2) (v + ε/2) := by
      apply subset_antisymm
      · rintro _ ⟨x', ⟨v', hv', e⟩, rfl⟩; exact ⟨v', hv', e⟩
      · rintro _ ⟨v', hv', rfl⟩
        obtain ⟨-, x', hx'⟩ := hI v' hv'
        exact ⟨x', ⟨v', hv', hx'.1.1⟩, hx'.1.1.symm⟩
    refine (rp_emb.isInducing.isPreconnected_image.1 (e ▸ isPreconnected_Icc.image _ ?_)).ordConnected
    exact L.cont.comp rp_emb.continuous.continuousOn fun v' _ => real_cl v'
  obtain ⟨-, x₁, h₁⟩ := hI (v - ε/2) ⟨le_rfl, by linarith⟩
  obtain ⟨-, x₂, h₂⟩ := hI (v + ε/2) ⟨by linarith, le_rfl⟩
  have l1 : x₁ < x := L.ord _ _ _ _ h₁.1.1 h.1.1 (by linarith)
  have l2 : x < x₂ := L.ord _ _ _ _ h.1.1 h₂.1.1 (by linarith)
  filter_upwards [Ioo_mem_nhds l1 l2] with x' hx'
  obtain ⟨v', hv', e⟩ := hA.out ⟨_, ⟨le_rfl, by linarith⟩, h₁.1.1⟩ ⟨_, ⟨by linarith, le_rfl⟩, h₂.1.1⟩ ⟨hx'.1.le, hx'.2.le⟩
  obtain ⟨hV', x'', hx''⟩ := hI v' hv'
  exact ⟨v', hV', by rwa [old_inj e hx''.1.1]⟩

end Lk

namespace Gt
variable (W : Gt k g far a b ψ G M)
include W

/-- Near the boundary points of the gate, off its back side, the new half plane is the gate. -/
theorem mnbr {p : ℂ} (hp : p ∈ long) (h : -4 < p.re) : M '' rect ∈ 𝓝[half] M p := by
  by_cases hr : p ∈ rect
  · have ho : IsOpen (M '' rect) := N11_4Sqa.open_rect (W.mc.mono N11_4Scw.rect_sub_long) (W.mi.mono N11_4Scw.rect_sub_long) W.mu
    exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨p, hr, rfl⟩)
  refine nbr W.mc W.mi W.mu hp (C := {q | q.re = -4}) (isClosed_eq Complex.continuous_re continuous_const) (fun e => h.ne' e) fun q hq hC => ?_
  by_cases hi : q.im = 0 ∨ q.im = 1 ∨ q.re = 4
  · right
    by_cases e : q = ⟨4, 1/2⟩
    · subst e
      cases far with
      | false => obtain ⟨v, -, e⟩ := W.mf rfl; rw [e]; exact N7_3Fin.realPt_not_half v
      | true => rw [W.mt rfl]; exact N14_1FinTrcFwd.pole_not
    · obtain ⟨v, -, e⟩ := W.mr q hq hi e
      rw [e]; exact N7_3Fin.realPt_not_half v
  · left
    push Not at hi
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨lt_of_le_of_ne h1 fun e => ?_, lt_of_le_of_ne h2 (Ne.symm hi.1), lt_of_le_of_ne h3 hi.2.1⟩
    rcases (abs_eq (by norm_num)).1 e with e | e
    · exact hi.2.2 e
    · exact hC e

/-- The same in the old chart at the rails. -/
theorem gnbr {p : ℂ} (hp : p ∈ long) (h : |p.re| < 4) : G '' rect ∈ 𝓝[half] G p := by
  by_cases hr : p ∈ rect
  · have ho : IsOpen (G '' rect) := N11_4Sqa.open_rect (W.gc.mono N11_4Scw.rect_sub_long) (W.gi.mono N11_4Scw.rect_sub_long) W.gu
    exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨p, hr, rfl⟩)
  refine nbr W.gc W.gi W.gu hp (C := {q | |q.re| = 4}) (isClosed_eq (continuous_abs.comp Complex.continuous_re) continuous_const) (fun e => h.ne e) fun q hq hC => ?_
  by_cases hi : q.im = 0 ∨ q.im = 1
  · right
    obtain ⟨v, -, e⟩ := W.gr q hq hi
    rw [e]; exact N7_3Fin.realPt_not_half v
  · left
    push Not at hi
    obtain ⟨h1, h2, h3⟩ := hq
    exact ⟨lt_of_le_of_ne h1 hC, lt_of_le_of_ne h2 (Ne.symm hi.1), lt_of_le_of_ne h3 hi.2⟩

end Gt
end
end IGBlueprint.Lib.N11_4Sqh
