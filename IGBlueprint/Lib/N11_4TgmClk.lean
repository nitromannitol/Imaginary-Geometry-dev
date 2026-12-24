import IGBlueprint.Lib.N11_4TgmLvl

/-! # Node 11.4, `TrimLaneStep`: two flanks with the same near arc run through the same points

`clocks`: if the near arcs of two flanks agree, there is an increasing change of clock `φ` from `[0, τ]` onto `[0, τ']` with the same points, `φ s = s'` and `φ α = α'`.
`low_piece`: the part of a flank up to the level `10L`, as used in `lowPart`, is the piece of the path on `[0, α]`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa

local notation "I" => unitInterval

/-- An increasing change of clock from `[0, T]` onto `[0, T']`. -/
structure Clock (T T' : ℝ) (φ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn φ (Icc 0 T)
  maps : MapsTo φ (Icc 0 T) (Icc 0 T')
  surj : SurjOn φ (Icc 0 T) (Icc 0 T')

variable {J : Junction} {t : Side} {D : ℝ} {c c' : Curve} {s α τ s' α' τ' : ℝ}

theorem Low.sτ (h : Low J t D c s α τ) : s < τ := h.sα.trans h.ατ
theorem Low.τ0 (h : Low J t D c s α τ) : 0 < τ := h.s0.trans_lt h.sτ
theorem Low.sI (h : Low J t D c s α τ) : s ∈ I := ⟨h.s0, h.sτ.le.trans h.τ1⟩
theorem Low.α0 (h : Low J t D c s α τ) : 0 < α := h.s0.trans_lt h.sα
theorem Low.αI (h : Low J t D c s α τ) : α ∈ I := ⟨h.α0.le, h.ατ.le.trans h.τ1⟩
theorem Low.τI (h : Low J t D c s α τ) : τ ∈ I := ⟨h.τ0.le, h.τ1⟩

theorem Low.arc_eq (h : Low J t D c s α τ) : J.nearArc (J.deep D) c = seg (path J D c) 0 τ := near_eq h.τI h.reach h.top'

/-- **The change of clock.** -/
theorem clocks (sc : c.Simple) (sc' : c'.Simple) (h : Low J t D c s α τ) (h' : Low J t D c' s' α' τ')
    (e : J.nearArc (J.deep D) c = J.nearArc (J.deep D) c') :
    ∃ φ : ℝ → ℝ, Clock τ τ' φ ∧ (∀ u ∈ Icc 0 τ, path J D c u = path J D c' (φ u)) ∧ φ s = s' ∧ φ α = α' := by
  rw [h.arc_eq, h'.arc_eq] at e
  obtain ⟨θ, a1, a2, a3, -, -, a6⟩ := run_seg (path_cont J D c) (pth_inj J.e (J.deep D) sc) le_rfl h.τ0 h.τ1
  obtain ⟨η, b1, b2, b3, -, -, b6⟩ := run_seg (path_cont J D c') (pth_inj J.e (J.deep D) sc') le_rfl h'.τ0 h'.τ1
  have a4 : ∀ y, y ∈ Icc 0 τ → ∃ x, x ∈ I ∧ θ x = y := fun y hy => a3 hy
  choose! g g1 g2 using a4
  have gm : StrictMonoOn g (Icc 0 τ) := fun u hu v hv huv => by
    by_contra k
    have := a1.monotoneOn (g1 _ hv) (g1 _ hu) (not_lt.1 k)
    rw [g2 _ hu, g2 _ hv] at this
    exact absurd huv (not_lt.2 this)
  have C : Clock τ τ' (fun u => η (g u)) := by
    refine ⟨fun u hu v hv huv => b1 (g1 _ hu) (g1 _ hv) (gm hu hv huv), fun u hu => b2 (g1 _ hu), fun v hv => ?_⟩
    obtain ⟨z, hz, rfl⟩ := b3 hv
    refine ⟨θ z, a2 hz, ?_⟩
    show η (g (θ z)) = η z
    rw [a1.injOn (g1 _ (a2 hz)) hz (g2 _ (a2 hz))]
  have P : ∀ u ∈ Icc 0 τ, path J D c u = path J D c' (η (g u)) := fun u hu => by
    rw [← b6 _ (g1 _ hu), ← e, a6 _ (g1 _ hu), g2 _ hu]
  have sm : s ∈ Icc 0 τ := ⟨h.s0, h.sτ.le⟩
  have sm' : s' ∈ Icc 0 τ' := ⟨h'.s0, h'.sτ.le⟩
  have am : α ∈ Icc 0 τ := ⟨h.α0.le, h.ατ.le⟩
  have am' : α' ∈ Icc 0 τ' := ⟨h'.α0.le, h'.ατ.le⟩
  have R : ∀ u ∈ Icc 0 τ, c.run (N11_4Tfa.dir J u) = c'.run (N11_4Tfa.dir J (η (g u))) := fun u hu => by
    rw [← up_path J D c, ← up_path J D c', P u hu]
  refine ⟨fun u => η (g u), C, P, ?_, ?_⟩
  · refine le_antisymm (le_of_not_gt fun k => ?_) (le_of_not_gt fun k => ?_)
    · exact h'.after _ ⟨(C.maps sm).1, (C.maps sm).2.trans h'.τ1⟩ k (R s sm ▸ h.cut)
    · obtain ⟨v, hv, e1⟩ := C.surj sm'
      have e1 : η (g v) = s' := e1
      refine h.after v ⟨hv.1, hv.2.trans h.τ1⟩ ((C.mono.lt_iff_lt sm hv).1 ?_) ?_
      · show η (g s) < η (g v); rw [e1]; exact k
      · rw [R v hv, e1]; exact h'.cut
  · refine le_antisymm (le_of_not_gt fun k => ?_) (le_of_not_gt fun k => ?_)
    · obtain ⟨v, hv, e1⟩ := C.surj am'
      have e1 : η (g v) = α' := e1
      refine top_not h.pos le_rfl ?_ (h.rise v ⟨hv.1, (C.mono.lt_iff_lt hv am).1 ?_⟩)
      · rw [P v hv, e1]; exact h'.top
      · show η (g v) < η (g α); rw [e1]; exact k
    · refine top_not h.pos le_rfl ?_ (h'.rise _ ⟨(C.maps am).1, k⟩)
      rw [← P α am]; exact h.top

/-- A change of clock with the same points gives the same pieces. -/
theorem Clock.image {F F' : ℝ → Sph} {T T' a b : ℝ} {φ : ℝ → ℝ} (C : Clock T T' φ) (P : ∀ u ∈ Icc 0 T, F u = F' (φ u)) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    F '' Icc a b = F' '' Icc (φ a) (φ b) := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc 0 T := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    exact ⟨φ u, ⟨C.mono.monotoneOn ha hu' hu.1, C.mono.monotoneOn hu' hb hu.2⟩, (P u hu').symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := C.surj ⟨(C.maps ha).1.trans hv.1, hv.2.trans (C.maps hb).2⟩
    exact ⟨u, ⟨(C.mono.le_iff_le ha hu).1 hv.1, (C.mono.le_iff_le hu hb).1 hv.2⟩, P u hu⟩

/-- **The lower part of a flank** is its piece up to the level `10L`. -/
theorem low_piece (h : Low J t D c s α τ) : N11_4Tgb.lowPart J D c = (fun u => c.run (N11_4Tfa.dir J u)) '' Icc 0 α := by
  unfold N11_4Tgb.lowPart
  rw [outward_zoom]
  have hF := path_cont J D c
  have e : (seg (path J D c) 0 1).through (extendedLevel J.e (-(10 * J.L))) = seg (path J D c) 0 α := by
    have := seg_through_eq (x := α) hF I0 I1 (level_closed J 10) h.αI (fun y hy hyx k => ?_) (by simpa using h.top)
    · simpa using this
    · have k : path J D c y ∈ extendedLevel J.e (-(10 * J.L)) := by simpa using k
      exact top_not h.pos le_rfl k (h.rise y ⟨hy.1, hyx⟩)
  show up J D '' _ = _
  change up J D '' ((seg (path J D c) 0 1).through (extendedLevel J.e (-(10 * J.L)))).trace = _
  rw [e]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (seg_mem hF I0 h.αI h.α0.le).1 hq
    exact ⟨u, hu, (up_path J D c u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (seg_mem hF I0 h.αI h.α0.le).2 ⟨u, hu, rfl⟩, up_path J D c u⟩

end IGBlueprint.Lib.N11_4Tgm
