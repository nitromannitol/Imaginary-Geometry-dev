import IGBlueprint.Lib.N11_4SqfClk
import IGBlueprint.Lib.N11_4ShgPar

/-! # Node 11.4, the middle of a walk, `EdgeStep`: the first walk between the feet

For the second walk (`Φ.i = false`). `Sn`: seen, that is on the record of the first walk, or on the ray in the window of a boxed end.
`path_sn`: a point of the path after a seen point of it is seen, if it lies on the first walk. `flank_sn`: so is a point of the first walk before a seen point in the
window of the last end. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdj (Geo Zn oth states)

local notation "I" => Icc (0 : ℝ) 1

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

/-- The ray in the windows of the boxed ends (the words of `rayNear`). -/
def ryn (Φ : Strand A) : Set Sph :=
  {q | q ∈ closure Φ.s.physicalRay ∧ (Boxed Φ.i Φ.a Φ.u ∧ q ∈ wnd Φ Φ.a ∨ Boxed Φ.i Φ.b Φ.u ∧ q ∈ wnd Φ Φ.b)}

/-- What is seen of the first walk. -/
def Sn (Φ : Strand A) (y : Curve) : Set Sph := (Φ.seen y).1.trace ∪ ryn Φ

theorem wnd_dj (G : Geo Φ) {q : Sph} (ha : q ∈ wnd Φ Φ.a) (hb : q ∈ wnd Φ Φ.b) : False := by
  have h := G.dj Φ.a
  rw [show oth Φ.a = Φ.b from N11_4Sdj.oth_A _] at h
  exact disjoint_left.1 h ha hb

variable {r₀ r₁ : ℝ}

/-- In the window of a boxed end the first walk is seen. -/
theorem box_sn (hi : Φ.i = false) (h : Ready Φ N₀ B₀ z) {e : End} (hb : Boxed Φ.i e Φ.u) (he : e = Φ.a ∨ e = Φ.b) {q : Sph} (hq : q ∈ z.y.trace) (hw : q ∈ wnd Φ e) :
    q ∈ Sn Φ z.y := by
  have h1 := (N11_4Sha.ray_wal h.around.first (e := e) fun hi => by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact le_of_lt hb).subset ⟨N11_4Sha.wal_down hi z.y ▸ hq, hw⟩
  refine .inr ⟨h1.1, ?_⟩
  rcases he with rfl | rfl
  · exact .inl ⟨hb, hw⟩
  · exact .inr ⟨hb, hw⟩

/-- Off the pieces before and after the record. -/
theorem mid_sn (C : ClkY Φ z.y r₀ r₁) {t : ℝ} (h0 : r₀ ≤ t) (h1 : t ≤ r₁) : fr Φ.a z.y t ∈ Sn Φ z.y := .inl (C.seen ▸ ⟨t, ⟨h0, h1⟩, rfl⟩)

/-- A seen point off the window of the first end is not before the record. -/
theorem sn_ge (G : Geo Φ) (hs : z.y.Simple) (C : ClkY Φ z.y r₀ r₁) (hB : ¬Boxed Φ.i Φ.a Φ.u) {t : ℝ} (ht : t ∈ I) (h : fr Φ.a z.y t ∈ Sn Φ z.y) : r₀ ≤ t := by
  rcases h with h | ⟨-, h | h⟩
  · rw [C.seen] at h
    obtain ⟨u, hu, e⟩ := h
    exact fr_inj _ hs ⟨C.h0.trans hu.1, hu.2.trans C.h1⟩ ht e ▸ hu.1
  · exact absurd h.1 hB
  · by_contra k
    exact wnd_dj G (C.pre t ⟨ht.1, (not_le.1 k).le⟩) h.2

theorem sn_le (G : Geo Φ) (hs : z.y.Simple) (C : ClkY Φ z.y r₀ r₁) (hB : ¬Boxed Φ.i Φ.b Φ.u) {t : ℝ} (ht : t ∈ I) (h : fr Φ.a z.y t ∈ Sn Φ z.y) : t ≤ r₁ := by
  rcases h with h | ⟨-, h | h⟩
  · rw [C.seen] at h
    obtain ⟨u, hu, e⟩ := h
    exact fr_inj _ hs ⟨C.h0.trans hu.1, hu.2.trans C.h1⟩ ht e ▸ hu.2
  · by_contra k
    exact wnd_dj G h.2 (C.post t ⟨(not_le.1 k).le, ht.2⟩)
  · exact absurd h.1 hB

/-- **The first walk between two points**: the first one is off the windows or the first end is boxed, the last one is seen. -/
theorem flank_sn (G : Geo Φ) (hi : Φ.i = false) (h : Ready Φ N₀ B₀ z) (C : ClkY Φ z.y r₀ r₁) {t₀ t t₂ : ℝ} (h0 : t₀ ∈ I) (h2 : t₂ ∈ I) (h01 : t₀ ≤ t) (h12 : t ≤ t₂)
    (hw : ¬Boxed Φ.i Φ.a Φ.u → fr Φ.a z.y t₀ ∉ wnd Φ Φ.a) (hs : fr Φ.a z.y t₂ ∈ Sn Φ z.y) : fr Φ.a z.y t ∈ Sn Φ z.y := by
  have ht : t ∈ I := ⟨h0.1.trans h01, h12.trans h2.2⟩
  have sy : z.y.Simple := (h.around.first hi).1
  have hm : fr Φ.a z.y t ∈ z.y.trace := fr_img Φ.a z.y ▸ mem_image_of_mem _ ht
  rcases le_total t r₀ with k | k
  · have hwt := C.pre t ⟨ht.1, k⟩
    by_cases hB : Boxed Φ.i Φ.a Φ.u
    · exact box_sn hi h hB (.inl rfl) hm hwt
    · exact absurd (C.pre t₀ ⟨h0.1, h01.trans k⟩) (hw hB)
  · rcases le_total t r₁ with k' | k'
    · exact mid_sn C k k'
    · by_cases hB : Boxed Φ.i Φ.b Φ.u
      · exact box_sn hi h hB (.inr rfl) hm (C.post t ⟨k', ht.2⟩)
      · have := sn_le G sy C hB h2 hs
        rw [le_antisymm (h12.trans this) k'] 
        exact mid_sn C C.le le_rfl

/-- What is seen of the path is off the window of a last end without a box. -/
theorem seen_off (G : Geo Φ) {σ τ : ℝ} (P : ClkP Φ z σ τ) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hB : ¬Boxed Φ.i Φ.b Φ.u) {q : Sph} (hq : q ∈ recP z) : q ∉ wnd Φ Φ.b := by
  intro hw
  have cr := N11_3Fin.run_cont z.P
  have near : ∀ x ∈ Icc 0 τ, z.P.run x ∈ wnd Φ Φ.a := fun x hx => P.near (by rw [P.path]; exact (N11_4Rdn.seg_mem cr i0 P.t0 P.t0.1).2 ⟨x, hx, rfl⟩)
  have hm : q ∈ z.m.trace := by
    refine hq.resolve_left fun k => ?_
    rw [P.one] at k
    obtain ⟨x, hx, rfl⟩ := (N11_4Rdn.seg_mem cr ⟨P.s0.1, P.s0.2.trans P.t0.2⟩ P.t0 P.s0.2).1 k
    exact wnd_dj G (near x ⟨P.s0.1.trans hx.1, hx.2⟩) hw
  cases hz : z.μ with
  | fresh =>
    rw [(h.fresh hz).2.1, N7_3Base.curve_trace_const, mem_singleton_iff] at hm
    have e : z.u.1.finish = z.P.run τ := by
      rw [P.one]; exact (N11_3Fin.seg_ends cr ⟨P.s0.1, P.s0.2.trans P.t0.2⟩ P.t0).2
    exact wnd_dj G (near τ ⟨P.t0.1, le_rfl⟩) (e ▸ hm ▸ hw)
  | launch =>
    have := (h.launch hz).2.2.2.2
    unfold core at this
    rw [ite_eq_right hB] at this
    exact disjoint_left.1 this hm hw
  | idle => exact hi hz

/-- **The path after a seen point of it.** -/
theorem path_sn (G : Geo Φ) (hi : Φ.i = false) (h : Ready Φ N₀ B₀ z) (hm : z.μ ≠ .idle) (C : ClkY Φ z.y r₀ r₁) {σ τ : ℝ} (P : ClkP Φ z σ τ) {p s : ℝ} (hp : p ∈ I) (hs : s ∈ I)
    (hps : p ≤ s) (hr : z.P.run s ∈ recP z) (hy : z.P.run s ∈ z.y.trace) (hw : ¬Boxed Φ.i Φ.a Φ.u → z.P.run p ∈ z.y.trace ∧ z.P.run p ∈ Sn Φ z.y) :
    z.P.run s ∈ Sn Φ z.y ∨ (Boxed Φ.i Φ.a Φ.u ∧ z.P.run s ∈ wnd Φ Φ.a ∧ z.P.run s ∈ z.P.trace) := by
  have sy : z.y.Simple := (h.around.first hi).1
  have sP : z.P.Simple := (P_eq h hm).1 ▸ h.way.simple
  have yc := fr_cont Φ.a z.y
  have yi := fr_inj Φ.a sy
  have yh : halfChord z.y := (h.around.first hi).2.1
  have y0 := (fr_ends Φ.a yh).1
  have p0 : z.P.run 0 = Φ.a.turn (pt 0) := (congrArg Curve.start (P_eq h hm).1).trans h.way.start
  have cP := N11_3Fin.run_cont z.P
  obtain ⟨t, ht, e⟩ : z.P.run s ∈ fr Φ.a z.y '' I := fr_img Φ.a z.y ▸ hy
  rcases le_or_gt r₀ t with k | k
  · rcases le_or_gt t r₁ with k' | k'
    · exact .inl (e ▸ mid_sn C k k')
    · have hwb := C.post t ⟨k'.le, ht.2⟩
      by_cases hB : Boxed Φ.i Φ.b Φ.u
      · exact .inl (box_sn hi h hB (.inr rfl) hy (e ▸ hwb))
      · exact absurd (e ▸ hwb) (seen_off G P h hm hB hr)
  · have hwa := C.pre t ⟨ht.1, k.le⟩
    by_cases hB : Boxed Φ.i Φ.a Φ.u
    · exact .inr ⟨hB, e ▸ hwa, ⟨s, hs, rfl⟩⟩
    exfalso
    obtain ⟨w1, w2⟩ := hw hB
    obtain ⟨t', ht', e'⟩ : z.P.run p ∈ fr Φ.a z.y '' I := fr_img Φ.a z.y ▸ w1
    have ge : r₀ ≤ t' := sn_ge G sy C hB ht' (e' ▸ w2)
    have hd := head_P P h hm hB hs (e ▸ hwa)
    have cs : ContinuousOn z.P.run (Icc 0 s) := cP.mono (Icc_subset_Icc le_rfl hs.2)
    have is : InjOn z.P.run (Icc 0 s) := sP.mono (Icc_subset_Icc le_rfl hs.2)
    -- up to `s` the path is the first walk up to `t`
    have main : z.P.run '' Icc 0 s ⊆ fr Φ.a z.y '' Icc 0 t := by
      rcases states Φ.i Φ.a Φ.u with j | j | j
      · exact absurd j hB
      · have hR := fr_cont Φ.a (alongRay Φ.s)
        have iR := fr_inj Φ.a (N7_3Fin.alongRay_simple Φ.s)
        have R0 := (fr_ends Φ.a (N11_4Shg.ray_half Φ.s)).1
        have RI : fr Φ.a (alongRay Φ.s) '' I = closure Φ.s.physicalRay := by rw [fr_img, N11_4Sdy.ray_tr]
        have ys : ∀ x ∈ Icc 0 t, fr Φ.a z.y x ∈ closure Φ.s.physicalRay := fun x hx => C.flat j x ⟨hx.1, hx.2.trans k.le⟩
        obtain ⟨c, hc, ec⟩ : fr Φ.a z.y t ∈ fr Φ.a (alongRay Φ.s) '' I := RI ▸ ys t ⟨ht.1, le_rfl⟩
        rw [run_in hR iR hs.1 cs is (fun x hx => RI ▸ hd.1 j ⟨x, hx, rfl⟩) (p0.trans R0.symm) hc (e.symm.trans ec.symm),
          run_in hR iR ht.1 (yc.mono (Icc_subset_Icc le_rfl ht.2)) (yi.mono (Icc_subset_Icc le_rfl ht.2)) (fun x hx => RI ▸ ys x hx) (y0.trans R0.symm) hc ec.symm]
      · rw [run_in yc yi hs.1 cs is (fun x hx => fr_img Φ.a z.y ▸ hd.2 j ⟨x, hx, rfl⟩) (p0.trans y0.symm) ht e.symm]
    obtain ⟨x, hx, ex⟩ := main ⟨p, ⟨hp.1, hps⟩, rfl⟩
    have := yi ⟨hx.1, hx.2.trans ht.2⟩ ht' (ex.trans e'.symm)
    linarith [hx.2]

end IGBlueprint.Lib.N11_4Sqf
