import IGBlueprint.Lib.N11_4SsnFin

/-! # Node 11.4, `SeenPart`: `Matched` from the parts -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ H : ℝ} {z z' : Pt} {σ m m' : Curve} {j : Fin 3} {g : ℂ → Sph}

theorem tip_turn (e : End) : N12_2Fin.tip e = e.turn (pt 0) := by
  cases e
  · rfl
  · exact N15_7.stripChart_exchange.1.2.1.symm

/-- The path of an idle state is its way along the flank, up to a piece of the flank. -/
theorem idle_path (h : Ready Φ N₀ B₀ z) (hi : z.μ = .idle) (hm : z.m.Prefix m) (hs : m.Simple) (Z : Set Sph) :
    OffSame (wal Φ z.y) Z z.P (way z.u z.m) := by
  obtain ⟨-, -, i1, -, i2, i3, -⟩ := h.idle hi
  have hl := way_links h
  have h0 : z.d.launch ≠ (way z.u z.m).start := fun e => i3 (Or.inl (N12_2Fin.near_iff.2 (Or.inl (by rw [e, h.way.start, tip_turn]))))
  obtain ⟨t, ht, ⟨-, h1⟩ | ⟨α, h1, -⟩⟩ := pre_clock hs hm
  · have e1 : z.d.launch = z.m.finish := (h1 i2).trans (h1 ⟨1, N11_3Fin.I1, rfl⟩).symm
    have : z.P = (way z.u z.m).through {(way z.u z.m).finish} := by rw [way_finish h, ← e1]; rfl
    rw [this, thr_finish h.way.simple]; exact OffSame.rfl' _
  · have sm : z.m.Simple := fun u hu v hv e => by
      rw [h1.run u hu, h1.run v hv] at e
      exact h1.mono.injOn hu hv (hs (h1.maps u hu) (h1.maps v hv) e)
    exact off_tail h.way.simple rfl hl.2 sm i1 i2 h0 Z

/-- **The last chord of a walk.** -/
theorem last_of (hA : AfterStep) (h : Ready Φ N₀ B₀ z) (hP : Posed Φ (zone Φ z) z) (hL : LastOf Φ z σ m) (ho : Over Φ z.y z.u m)
    (hs : (way z.u m).Simple) : ∃ w, Last Φ H z σ (way z.u m) w := by
  rcases hL with ⟨h1, h2, h3⟩ | ⟨h1, rfl, rfl⟩
  · exact last_stroke hA h h2 hP h1 hs (follow_way h h2 h1 h3)
  · exact ⟨z, last_still hP fun Z => idle_path h h1 (prefix_refl _) (ho.2.2.2 ▸ ho.2.1.simple) Z⟩

/-- The paths of two first states are the same off the flank. -/
theorem first_path (h : Ready Φ N₀ B₀ z) (h' : Ready Φ N₀ B₀ z') (hu : z.u = z'.u) (f : FirstOf Φ z) (f' : FirstOf Φ z') (hm : z.m.Prefix m)
    (hm' : z'.m.Prefix m') (hs : m.Simple) (hs' : m'.Simple) {Z : Set Sph} (hw : wal Φ z.y ∩ Z = wal Φ z'.y ∩ Z) : OffSame (wal Φ z.y) Z z.P z'.P := by
  have fr : ∀ {z}, Ready Φ N₀ B₀ z → z.μ = .fresh → z.P = (way z.u (Curve.const z.u.1.finish)).through {z.u.1.finish} := fun {z} h hf => by
    obtain ⟨-, e1, e2⟩ := h.fresh hf
    show (way z.u z.m).through {z.d.launch} = _
    rw [e1, e2]
  rcases f with f | ⟨f1, f2⟩ <;> rcases f' with f' | ⟨f1', f2'⟩
  · rw [fr h f, fr h' f', hu]; exact OffSame.rfl' _
  · exact absurd (h.fresh f).1 f1'
  · exact absurd (h'.fresh f').1 f1
  · have key : ∀ {z m}, Ready Φ N₀ B₀ z → z.m.Prefix m → m.Simple → OffSame (wal Φ z.y) Z z.P (way z.u z.m) := fun {z m} h hm hs => by
      by_cases hi : z.μ = .idle
      · exact idle_path h hi hm hs Z
      · rw [(linked h hi).path]; exact OffSame.rfl' _
    refine ((key h hm hs).trans ?_).trans ((key h' hm' hs').congr hw.symm).symm
    have l := (way_links h).2
    have l' := (way_links h').2
    refine OffSame.of_pre h.way.simple h'.way.simple (N10_9Fin.prefix_join l) (by rw [hu]; exact N10_9Fin.prefix_join l') ?_ ?_
    · rw [show (way z.u z.m).trace = _ from N7_3Fin.trace_join l]
      exact inter_subset_left.trans (union_subset_union_right _ f2)
    · rw [show (way z'.u z'.m).trace = _ from N7_3Fin.trace_join l', hu]
      rintro p ⟨hp | hp, hZ⟩
      · exact Or.inl hp
      · exact Or.inr (hw.symm.subset ⟨f2' hp, hZ⟩).1

/-- Both banks of the gate `0` are in sight, before the first stroke. -/
theorem sees_zero (h : Ready Φ N₀ B₀ z) (hf : z.μ = .fresh) (hP : Posed Φ (zone Φ z) z) (S : Seat Φ H z 0 g) (hH : H < Φ.h (gEnd Φ 0)) {r : ℝ}
    (hr : 2 * H < r) : Sees z.d (seenOf z.d.region (g rCenter) r) (g rCenter) r (wal Φ z.y \ z.P.trace) ∧
      Sees z.d (seenOf z.d.region (g rCenter) r) (g rCenter) r z.P.trace := by
  obtain ⟨p, hp, q, hq, b1, b2⟩ := seat_rails S
  have c2 : g q ∈ z.P.trace := by
    rw [bk₂, ite_eq_right (by decide), ite_eq_left (h.fresh hf).1] at b2
    rw [(linked h (by rw [hf]; decide)).path]
    exact (front_link h.way.front).2 b2
  rw [bk₁, ite_eq_left rfl] at b1
  exact ⟨seat_sees S hH hP S.inside hr hp b1 fun h1 => (hP.off_cut h1).2 (Or.inl (Or.inl b1.1)),
    seat_sees S hH hP S.inside hr hq c2 fun h1 => (hP.off_cut h1).2 (Or.inr c2)⟩

/-- The window of a gate lies where the readings are known. -/
theorem win_zone {R : ℝ} (hD : ∀ e, Φ.D ≤ Φ.h e) (hR : R ≤ Φ.D / 2) (z : Pt) (j : Fin 3) :
    (gEnd Φ j).near (Φ.h (gEnd Φ j) - R) ⊆ zone Φ z := by
  unfold zone
  split_ifs
  · have h1 : ∀ e : End, e.near (Φ.h e - R) ⊆ e.near (Φ.D / 2) := fun e => near_mono (by linarith [hD e])
    unfold gEnd
    split_ifs
    · exact (h1 _).trans subset_union_right
    · exact (h1 _).trans subset_union_left
  · exact subset_univ _

/-- Two first states of boxed walks agree in the window. -/
theorem zero_alike (h : Ready Φ N₀ B₀ z) (h' : Ready Φ N₀ B₀ z') (f : z.μ = .fresh) (f' : z'.μ = .fresh) (hu : z.u = z'.u) (hx : z.x = z'.x)
    {Z : Set Sph} (hw : wal Φ z.y ∩ Z = wal Φ z'.y ∩ Z) : Alike Φ Z z z' ∧ z.P = z'.P := by
  have e : z.P = z'.P := by
    obtain ⟨-, e1, e2⟩ := h.fresh f
    obtain ⟨-, e1', e2'⟩ := h'.fresh f'
    show (way z.u z.m).through {z.d.launch} = (way z'.u z'.m).through {z'.d.launch}
    rw [e1, e2, e1', e2', hu]
  exact ⟨⟨hx, hw, e ▸ OffSame.rfl' _⟩, e⟩

/-- **Seen twins at the gate `0`, after the first strokes.** -/
theorem twn_zero (hR : RimStep) {Z : Set Sph} (P : Posed Φ Z z) (P' : Posed Φ Z z') (Al : Alike Φ Z z z') (e : z.P = z'.P) {r r' : ℝ} (hr : 0 < r)
    (r1 : r ≤ r') (b1 : band (level (g rCenter)) r' ⊆ Z) (S : Seat Φ H z 0 g) (S' : Seat Φ H z' 0 g) (hH : H < Φ.h (gEnd Φ 0)) (hσ : Stroke Φ z σ)
    (hs : Sees z.d (seenOf z.d.region (g rCenter) r') (g rCenter) r' (wal Φ z.y \ z.P.trace) ∧
      Sees z.d (seenOf z.d.region (g rCenter) r') (g rCenter) r' z.P.trace) {σ' : Curve}
    (k1 : seenOf (z.d.region \ σ.trace) (g rCenter) r = seenOf (z'.d.region \ σ'.trace) (g rCenter) r)
    (k2 : OrderedMatch (closure (seenOf (z.d.region \ σ.trace) (g rCenter) r)) σ σ') : Twn Φ.k (g rCenter) r z.d σ z'.d σ' := by
  have n := seat_ne S hH (rect_sub center_mem)
  have hc : g rCenter ∈ g '' rect := mem_image_of_mem g center_mem
  have hc' : g rCenter ∈ g '' withRails := mem_image_of_mem g (rect_sub center_mem)
  have c1 := S.inside hc
  have c2 := S'.inside hc
  obtain ⟨a1, a2, a3⟩ := hR A Φ Z z z' _ r' P P' Al (hr.trans_le r1) b1 c1 c2 (seen_same P P' Al b1 c1 c2) (Or.inr ⟨e, hs⟩)
  have hO : seenOf (z.d.region \ σ.trace) (g rCenter) r ⊆ seenOf z.d.region (g rCenter) r' := seen_mono sdiff_subset r1
  have hm : g rCenter ∈ z.d.region \ σ.trace := ⟨c1, fun h1 => disjoint_left.1 (S.off σ hσ) h1 hc'⟩
  exact Twn.strands z.d z'.d σ σ' (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (self_seen hm n.1 n.2 hr) k1 (rim_sub a1 a2 hO r1) (side_sub a1 (a3 e) hO r1) k2

theorem gEnd_zero : gEnd Φ 0 = Φ.a := ite_eq_right (by decide)

/-- What `RecStep` gives for two walks. -/
structure Recs (Φ : Strand A) (R : ℝ) (z z' : Pt) (m m' : Curve) : Prop where
  x : z.x = z'.x
  flank : ∀ e : End, OrderedMatch (e.near (Φ.h e - R)) (flk Φ z.x z.y Φ.s) (flk Φ z'.x z'.y Φ.s)
  path : ∀ e : End, OrderedMatch (e.near (Φ.h e - R)) (way z.u m) (way z'.u m')
  key₀ : ∀ t, Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (flk Φ z.x z.y t) = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (flk Φ z'.x z'.y t)
  key₁ : ∀ t, Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ z.x z.y t) = Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ z'.x z'.y t)

/-- What `PocketStep` gives. -/
def Pockets (Φ : Strand A) (H R r : ℝ) (z z' : Pt) (m m' : Curve) : Prop :=
  z.μ = .fresh → z'.μ = .fresh → ∀ σ σ', Stroke Φ z σ → Stroke Φ z' σ' → (z.m.join σ).Prefix m → (z'.m.join σ').Prefix m' →
    ∀ g, Seat Φ H z 0 g → Seat Φ H z' 0 g → band (level (g rCenter)) r ⊆ Φ.a.near (Φ.h Φ.a - R) →
      seenOf (z.d.region \ σ.trace) (g rCenter) r = seenOf (z'.d.region \ σ'.trace) (g rCenter) r ∧
      OrderedMatch (closure (seenOf (z.d.region \ σ.trace) (g rCenter) r)) σ σ'

/-- **The conclusions of `Matched`.** -/
theorem matched_core (hA : AfterStep) (hR : RimStep) (h : Ready Φ N₀ B₀ z) (h' : Ready Φ N₀ B₀ z') (hP : Posed Φ (zone Φ z) z)
    (hP' : Posed Φ (zone Φ z') z') (o : Over Φ z.y z.u m) (o' : Over Φ z'.y z'.u m') (s : (way z.u m).Simple) (s' : (way z'.u m').Simple)
    (hm : z.m.Prefix m) (hm' : z'.m.Prefix m') (hu : z.u = z'.u) {r R : ℝ} (hr : 0 < r) (hH : ∀ e, H < Φ.h e) (hD : ∀ e, Φ.D ≤ Φ.h e)
    (hRD : R ≤ Φ.D / 2) (hRr : H + max r (2 * H + 1) < R) (K : Recs Φ R z z' m m') (hK : Pockets Φ H R r z z' m m') :
    key Φ z = key Φ z' ∧
    (FirstOf Φ z → FirstOf Φ z' → ∀ j, Act j z → Act j z' → ∀ g, Seat Φ H z j g → Seat Φ H z' j g →
      Twn Φ.k (g rCenter) r z.d (Curve.const z.d.launch) z'.d (Curve.const z'.d.launch)) ∧
    (z.μ = .fresh → z'.μ = .fresh → ∀ σ σ', Stroke Φ z σ → Stroke Φ z' σ' → (z.m.join σ).Prefix m → (z'.m.join σ').Prefix m' →
      ∀ g, Seat Φ H z 0 g → Seat Φ H z' 0 g → Twn Φ.k (g rCenter) r z.d σ z'.d σ') ∧
    ∀ σ σ', LastOf Φ z σ m → LastOf Φ z' σ' m' → ∀ j : Fin 3, j ≠ 0 → ∀ g, Seat Φ H z j g → Seat Φ H z' j g → Twn Φ.k (g rCenter) r z.d σ z'.d σ' := by
  set r' := max r (2 * H + 1) with hr'
  have r1 : r ≤ r' := le_max_left _ _
  have r2 : 2 * H < r' := (lt_add_one _).trans_le (le_max_right _ _)
  have hw : ∀ e : End, wal Φ z.y ∩ e.near (Φ.h e - R) = wal Φ z'.y ∩ e.near (Φ.h e - R) := fun e => by
    rw [wal_eq z.x, wal_eq z'.x]; exact match_set (K.flank e)
  have ms : m.Simple := o.2.2.2 ▸ o.2.1.simple
  have ms' : m'.Simple := o'.2.2.2 ▸ o'.2.1.simple
  have bd : ∀ {j g}, Seat Φ H z j g → band (level (g rCenter)) r' ⊆ (gEnd Φ j).near (Φ.h (gEnd Φ j) - R) := fun {j g} S =>
    band_near (S.near _ (rect_sub center_mem)) hRr
  have b0 : ∀ {g}, Seat Φ H z 0 g → band (level (g rCenter)) r' ⊆ Φ.a.near (Φ.h Φ.a - R) := fun {g} S => by
    have := bd S; rwa [gEnd_zero] at this
  have w0 : ∀ z, Φ.a.near (Φ.h Φ.a - R) ⊆ zone Φ z := fun z => by
    have := win_zone hD hRD z 0; rwa [gEnd_zero] at this
  have still : ∀ {z}, Posed Φ (zone Φ z) z → Last Φ H z (Curve.const z.d.launch) z.P z := fun hP => last_still hP fun _ => OffSame.rfl' _
  refine ⟨?_, fun f f' j a a' g S S' => ?_, fun f f' σ σ' t t' p p' g S S' => ?_, fun σ σ' l l' j hj g S S' => ?_⟩
  · unfold key
    rw [funext K.key₀, funext K.key₁, hu]
  · by_cases hj : j = 0
    · subst hj
      obtain ⟨Al, e⟩ := zero_alike h h' (a rfl) (a' rfl) hu K.x (hw Φ.a)
      have n := seat_ne S (hH _) (rect_sub center_mem)
      have hc := mem_image_of_mem g center_mem
      exact twn_rest hR (hP.mono (w0 z)) (hP'.mono (w0 z')) Al hr r1 (b0 S) (S.inside hc) (S'.inside hc) n.1 n.2
        (Or.inr ⟨e, sees_zero h (a rfl) hP S (hH _) r2⟩) (Or.inl rfl) (Or.inl rfl) (still hP).on (still hP').on
    · exact twn_last hR h hP (still hP) (still hP') K.x (hw _) (first_path h h' hu f f' hm hm' ms ms' (hw _)) (win_zone hD hRD z j)
        (win_zone hD hRD z' j) hj S S' (hH _) hr r1 r2 (bd S)
  · obtain ⟨Al, e⟩ := zero_alike h h' f f' hu K.x (hw Φ.a)
    have b1 : band (level (g rCenter)) r' ⊆ Φ.a.near (Φ.h Φ.a - R) := b0 S
    obtain ⟨k1, k2⟩ := hK f f' σ σ' t t' p p' g S S' fun q hq =>
      b1 (mem_band.2 ⟨(mem_band.1 hq).1, (mem_band.1 hq).2.1, (mem_band.1 hq).2.2.trans r1⟩)
    exact twn_zero hR (hP.mono (w0 z)) (hP'.mono (w0 z')) Al e hr r1 b1 S S' (hH _) t (sees_zero h f hP S (hH _) r2) k1 k2
  · obtain ⟨w, T⟩ := last_of (H := H) hA h hP l o s
    obtain ⟨w', T'⟩ := last_of (H := H) hA h' hP' l' o' s'
    exact twn_last hR h hP T T' K.x (hw _) (OffSame.of_match (K.path _)) (win_zone hD hRD z j) (win_zone hD hRD z' j) hj S S' (hH _) hr r1 r2 (bd S)

end IGBlueprint.Lib.N11_4Ssn
