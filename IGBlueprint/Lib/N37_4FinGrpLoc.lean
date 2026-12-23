import IGBlueprint.Lib.N37_4FinGrpGl
import IGBlueprint.Lib.N37_4FinGrpSam
import IGBlueprint.Lib.N29_8PropTwin
import IGBlueprint.Lib.N37_4FinEnd

/-!
# Node 37.4, `LocalStep`: a change of the field in another face, the past and the pockets

`Linked`: in the window `W` the first ray `a` and the two second rays `q`, `q'` are rays of the plane; the planar second rays have the
same past as long as they do not visit `K`, and the same crossings of the lenses which do not meet `K`, if the first ray misses `K`.
`agr_of_link`: then `q` and `q'` have the same past as long as `q` does not visit `K`. `pinch_plane`, `before_ext`, `after_ext`: the
opening of a face, seen on the ray of the plane.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real Classical
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)
open IGBlueprint.Lib.N28_4Fin (Nice)

variable {p : Seed} {θ φ : ℝ} {U W C V : Window} {K : Set ℂ} {a q q' : Ray} {t T : ℝ} {e E E' : PlaneRay}

/-- The rays `a`, `q`, `q'` in the window `W` are rays of the plane for two fields which differ on `K` only. -/
def Linked (p : Seed) (θ φ : ℝ) (U W : Window) (K : Set ℂ) (a q q' : Ray) : Prop :=
  ∃ e E E' : PlaneRay, Nice e ∧ Ln e ∧ Same U W a e.η ∧ Same U W q E.η ∧ Same U W q' E'.η ∧
    (∀ T, (K ⊆ (E.trace T)ᶜ ∨ K ⊆ (E'.trace T)ᶜ) → ∀ t ≤ T, E'.η t = E.η t) ∧
    ((∀ T, K ⊆ (e.trace T)ᶜ) → ∃ i j, Pair p θ φ e (E.addIndex i) ∧ Pair p θ φ e (E'.addIndex j) ∧
      ∀ l : Lens, l.based p θ e.sequence → l.scaled → Disjoint l.physical K →
        l.transit p φ (E.addIndex i).sequence = l.transit p φ (E'.addIndex j).sequence)

theorem Linked.symm (h : Linked p θ φ U W K a q q') : Linked p θ φ U W K a q' q := by
  obtain ⟨e, E, E', h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨e, E', E, h1, h2, h3, h5, h4, fun T hT t ht => (h6 T hT.symm t ht).symm, fun hK => ?_⟩
  obtain ⟨i, j, k1, k2, k3⟩ := h7 hK
  exact ⟨j, i, k2, k1, fun l a1 a2 a3 => (k3 l a1 a2 a3).symm⟩

/-- As long as the ray stays in the window, the ray of the plane has the same positions. -/
theorem same_fwd {η : ℝ → ℂ} (h : Same U W q η) (hW : ∀ s ≤ t, posAt U q s ∈ points W) : ∀ s ≤ t, η s = posAt U q s := by
  obtain ⟨τ, -, h1, h2, -⟩ := h
  have hlt : t < τ := by
    by_contra hc
    exact h2 (hW τ (not_lt.1 hc))
  exact fun s hs => h1 s (hs.trans hlt.le)

/-- As long as the ray of the plane stays in the window, the ray has the same positions. -/
theorem same_back {η : ℝ → ℂ} (h : Same U W q η) (hW : ∀ s ≤ t, η s ∈ points W) :
    t ∈ Alive U q ∧ ∀ s ≤ t, posAt U q s = η s := by
  obtain ⟨τ, hτ, h1, h2, -⟩ := h
  have hlt : t < τ := by
    by_contra hc
    have h3 := hW τ (not_lt.1 hc)
    rw [h1 τ le_rfl] at h3
    exact h2 h3
  exact ⟨low_alive hτ hlt.le, fun s hs => (h1 s (hs.trans hlt.le)).symm⟩

/-- **The same past before the visits of `K`.** -/
theorem agr_of_link (L : Linked p θ φ U W K a q q') (h0 : (0 : ℂ) ∉ K) (hW : ∀ s ≤ t, posAt U q s ∈ points W)
    (hK : ∀ s ≤ t, posAt U q s ∉ K) : Agr U q q' t := by
  obtain ⟨e, E, E', -, -, -, h4, h5, h6, -⟩ := L
  have h1 := same_fwd h4 hW
  have h2 : K ⊆ (E.trace t)ᶜ := by
    rintro x hx (rfl | ⟨s, hs, rfl⟩)
    · exact h0 hx
    · rw [h1 s hs] at hx; exact hK s hs hx
  have h3 := h6 t (Or.inl h2)
  obtain ⟨h7, h8⟩ := same_back (t := t) h5 fun s hs => by rw [h3 s hs, h1 s hs]; exact hW s hs
  exact ⟨h7, fun s hs => by rw [h8 s hs, h3 s hs, h1 s hs]⟩

/-- The past of a ray is in a compact set. -/
theorem past_cpt (h : Fine U q) (h0 : (0 : ℂ) ∈ points U) (ht : t ∈ Alive U q) :
    ∃ L ⊆ points U, IsCompact L ∧ ∀ s ≤ t, posAt U q s ∈ L := by
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds h0)
  obtain ⟨m, hm⟩ := eventually_atBot.1 ((pos_atBot h).eventually (Metric.closedBall_mem_nhds 0 hR))
  refine ⟨Metric.closedBall 0 R ∪ posAt U q '' Icc m t, union_subset hball ?_, (isCompact_closedBall 0 R).union
    (isCompact_Icc.image_of_continuousOn fun s hs => (h.walks.continuousAt_pos (low_alive ht hs.2)).continuousWithinAt), fun s hs => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact h.walks.pos_mem (low_alive ht hs.2)
  · rcases le_total s m with h1 | h1
    · exact Or.inl (hm s h1)
    · exact Or.inr ⟨s, ⟨h1, hs⟩, rfl⟩

/-! ### The opening of a face on the ray of the plane -/

theorem ext_of_trace {e e' : PlaneRay} (h : e.trace T = e'.trace T) : e.exterior T = e'.exterior T := by
  unfold PlaneRay.exterior PlaneRay.domain
  rw [h]

/-- A pinch of `a` is a contact of the line of the plane ray. -/
theorem pinch_plane (hf : Fine U a) (hn : Nice e) (L : Ln e) (he : ∀ s ≤ T, e.η s = posAt U a s) {c : ℝ × ℝ} (hc : pinchAt U a c)
    (hT : T ∈ Alive U a) (h1 : c.1 ≤ T) (h2 : c.2 ≤ T) : e.tipLog c.1 = deck 1 (e.tipLog c.2) := by
  obtain ⟨j, hj⟩ := N29_8Prop.exists_turns hf (fine_plane hn 0) hT (alive_plane L.fine 0 T) fun t ht => by
    rw [posAt_plane L.fine]; exact he t ht
  have h3 := hc.2.2
  rw [hj _ h1, hj _ h2, N29_1.logPath_sequence L.fine.log.toTipProps, N29_1.logPath_sequence L.fine.log.toTipProps,
    N29_1.deck_deck, N29_1.deck_deck, N29_1.deck_deck] at h3
  have h4 := congrArg (deck (-(0 + j))) h3
  rw [N29_1.deck_deck, N29_1.deck_deck] at h4
  have e1 : (0 : ℤ) + j + -(0 + j) = 0 := by ring
  have e2 : (0 : ℤ) + (j + 1) + -(0 + j) = 1 := by ring
  rw [e1, e2] at h4
  simpa only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero] using h4

section Faces
variable (r : Rays U a) {d b : SlitFace} (hd : d.valid p U a) (hb : b.valid p U a) {v c : ℝ × ℝ}
include r

/-- Up to the clock, the traces are the same. -/
theorem mate_trace {e₀ : PlaneRay} (m : Mate U a T e₀) (he : ∀ s ≤ T, e.η s = posAt U a s) : e.trace T = e₀.trace T := by
  unfold PlaneRay.trace
  congr 1
  exact image_congr fun s hs => (he s hs).trans (m.eta r.fine hs)

/-- A face which was closed before the clock does not meet the exterior. -/
theorem before_ext (hd : d.valid p U a) (hv : d.closes = some v) (hT : T ∈ Alive U a) (h1 : v.1 ≤ T) (h2 : v.2 ≤ T)
    (he : ∀ s ≤ T, e.η s = posAt U a s) : Disjoint (points d.C) (e.exterior T) := by
  obtain ⟨e₀, m⟩ := r.mate T hT
  obtain ⟨s₀, s₁, t₀, t₁, P, -, -, hC⟩ := r.of_valid hd hv m h1 h2
  rw [ext_of_trace (mate_trace r m he), hC]
  exact disjoint_left.2 fun z hz => P.not_ext m.ln hz.1

/-- A face which opens at the clock is in the exterior. -/
theorem after_ext (hb : b.valid p U a) (hc : b.opens = some c) (hT : max c.1 c.2 ∈ Alive U a)
    (he : ∀ s ≤ max c.1 c.2, e.η s = posAt U a s) : points b.C ⊆ e.exterior (max c.1 c.2) := by
  obtain ⟨e₀, m⟩ := r.mate _ hT
  rw [ext_of_trace (mate_trace r m he)]
  intro z hz
  cases hv : b.closes with
  | none =>
    have h1 : z ∈ Out U a := by
      have := hb.2.2.2.2 hv
      rw [this] at hz; exact hz
    exact r.out_iff m h1 le_rfl
  | some v =>
    have hpv := (hb.2.2.1 v hv).1
    obtain ⟨T', hT', h1, h2⟩ : ∃ T' ∈ Alive U a, max c.1 c.2 ≤ T' ∧ max v.1 v.2 ≤ T' := by
      have h3 : max v.1 v.2 ∈ Alive U a := by
        rcases max_choice v.1 v.2 with h | h <;> rw [h]
        · exact hpv.1
        · exact hpv.2.1
      rcases le_total (max c.1 c.2) (max v.1 v.2) with h | h
      · exact ⟨_, h3, h, le_rfl⟩
      · exact ⟨_, hT, le_rfl, h⟩
    obtain ⟨e₁, m₁⟩ := r.mate T' hT'
    have htr : e₁.trace (max c.1 c.2) = e₀.trace (max c.1 c.2) :=
      mate_trace r m fun s hs => (m₁.eta r.fine (hs.trans h1)).symm
    rw [← ext_of_trace htr]
    obtain ⟨s₀, s₁, t₀, t₁, P, ho, -, hC⟩ := r.of_valid hb hv m₁ ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2)
    rw [hc] at ho
    obtain ⟨hs0, rfl⟩ := opn_some ho.symm
    rw [hC] at hz
    by_contra hext
    have hzt : z ∉ e₁.trace (max (lt s₀) (lt t₀)) := fun h3 =>
      disjoint_left.1 (P.reg_trace m₁.ln) hz.1 (by
        rcases h3 with h3 | ⟨x, hx, h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨x, le_trans hx h1, h3⟩)
    obtain ⟨s₀', s₁', t₀', t₁', P', hz'⟩ := pocket m₁.ln p hzt hext
    obtain ⟨rfl, rfl, rfl, rfl⟩ := reg_inj m₁.ln P P' hz.1 hz'
    obtain ⟨hs, ht, -⟩ := P.pinch₀ m₁.ln hs0
    have h4 : lt s₀ < lt s₁ := lt_strictMono hs ⟨hs.1.trans P.cell.slt, P.s1⟩ P.cell.slt
    have h5 : lt t₀ < lt t₁ := lt_strictMono ht ⟨ht.1.trans P.cell.tlt, P.t1⟩ P.cell.tlt
    rcases max_choice (lt s₀) (lt t₀) with h | h
    · have := P'.st; rw [h] at this; linarith
    · have := P'.tt; rw [h] at this; linarith

end Faces

end IGBlueprint.Lib.N37_4Fin
